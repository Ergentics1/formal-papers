module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Lautum Information and Markov Channel Reverse Mutual Information

This module develops Palomar–Verdú lautum information $L(\rho) = D(\rho_1 \otimes \rho_2 \Vert
\rho)$ on binary product measurable spaces, random-variable lautum information $L_P(X; Y)$, and
Markov channel lautum information $L(\mu, \kappa) = L(\mu \otimes_m \kappa)$, together with its
symmetry, independence characterization, two-sided data processing inequality, conditional KL
integral representation, finite log-likelihood-ratio integral bridges, and a concrete binary
symmetric channel witness separating lautum information from mutual information.

## Main declarations

* `InformationTheory.lautumInfo`, `InformationTheory.lautumInfo_def`,
  `InformationTheory.lautumInfo_zero`, `InformationTheory.lautumInfo_prod`,
  `InformationTheory.lautumInfo_eq_zero_iff`, `InformationTheory.lautumInfo_swap`,
  `InformationTheory.lautumInfo_map_prodMap_le`: lautum information
  $L(\rho) = D(\rho_1 \otimes \rho_2 \Vert \rho)$, vanishing and independence characterization,
  coordinate-swap symmetry, and two-sided data processing inequality.
* `InformationTheory.lautumInfoRV`, `InformationTheory.lautumInfoRV_def`,
  `InformationTheory.lautumInfoRV_comm`, `InformationTheory.lautumInfoRV_eq_zero_iff_indepFun`,
  `InformationTheory.lautumInfoRV_comp_le`: random-variable lautum information $L_P(X; Y)$,
  symmetry, equivalence with `ProbabilityTheory.IndepFun`, and data processing.
* `InformationTheory.channelLautumInfo`, `InformationTheory.channelLautumInfo_def`,
  `InformationTheory.channelLautumInfo_zero_left`,
  `InformationTheory.channelLautumInfo_zero_right`, `InformationTheory.channelLautumInfo_dirac`,
  `InformationTheory.channelLautumInfo_const`,
  `InformationTheory.channelLautumInfo_eq_klDiv_prod_compProd`,
  `InformationTheory.channelLautumInfo_eq_zero_iff`,
  `InformationTheory.channelLautumInfo_eq_lintegral_klDiv`,
  `InformationTheory.channelLautumInfo_eq_zero_iff_ae_eq`: Markov channel lautum information
  $L(\mu, \kappa) = L(\mu \otimes_m \kappa)$ and its conditional KL integral identity
  $L(\mu, \kappa) = \int^- x,\, D(\kappa \circ_m \mu \Vert \kappa(x))\,\mathrm{d}\mu(x)$.
* `InformationTheory.toReal_channelLautumInfo_eq_integral_toReal_klDiv`,
  `InformationTheory.toReal_channelLautumInfo_eq_integral_llr`,
  `InformationTheory.toReal_channelMutualInfo_eq_integral_toReal_klDiv`,
  `InformationTheory.toReal_channelMutualInfo_eq_integral_llr`: Bochner integral representations
  of finite channel lautum and mutual information in terms of `klDiv` and `MeasureTheory.llr`.
* `InformationTheory.bscQuarterKernel`, `InformationTheory.exists_channelLautumInfo_ne_mutualInfo`:
  binary symmetric channel witness on `Bool` showing $0 < I(\mu, \kappa) < L(\mu, \kappa) < \infty$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo)
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Joint and random-variable lautum information -/

section LautumInfo

variable {α β γ δ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace Ω]

/-- The **lautum information** (Palomar–Verdú reverse mutual information) of a joint measure $\rho$
on $\alpha \times \beta$, defined as the relative entropy $D(\rho_1 \otimes \rho_2 \Vert \rho)$ of
the product of its marginals with respect to $\rho$. -/
noncomputable def lautumInfo (ρ : Measure (α × β)) : ℝ≥0∞ :=
  klDiv (ρ.fst.prod ρ.snd) ρ

/-- Definitional unfolding of `lautumInfo` as `klDiv (ρ.fst.prod ρ.snd) ρ`. -/
theorem lautumInfo_def (ρ : Measure (α × β)) :
    lautumInfo ρ = klDiv (ρ.fst.prod ρ.snd) ρ := by
  rfl

/-- The **lautum information of two random variables** $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ under a measure $P$ on $\Omega$, defined as the lautum information of their
joint pushforward law. -/
noncomputable def lautumInfoRV (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  lautumInfo (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `lautumInfoRV` as `lautumInfo` of the joint pushforward law. -/
theorem lautumInfoRV_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    lautumInfoRV X Y P = lautumInfo (P.map fun ω ↦ (X ω, Y ω)) := by
  rfl

/-- The lautum information of the zero measure on `α × β` is zero. -/
@[simp, grind =]
theorem lautumInfo_zero : lautumInfo (0 : Measure (α × β)) = 0 := by
  simp [lautumInfo]

/-- The lautum information of an independent product of two probability measures vanishes. -/
@[simp, grind =]
theorem lautumInfo_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : lautumInfo (μ.prod ν) = 0 := by
  simp [lautumInfo]

/-- For a probability measure $\rho$ on $\alpha \times \beta$, the lautum information vanishes if
and only if $\rho$ equals the product of its marginals. -/
@[simp, grind =]
theorem lautumInfo_eq_zero_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] :
    lautumInfo ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [lautumInfo_def, klDiv_eq_zero_iff, eq_comm]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Lautum information is invariant under swapping the two coordinates of a probability measure. -/
theorem lautumInfo_swap (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    lautumInfo (ρ.map Prod.swap) = lautumInfo ρ := by
  rw [lautumInfo_def, lautumInfo_def, Measure.fst_map_swap, Measure.snd_map_swap,
    ← Measure.prod_swap]
  exact klDiv_map_measurableEquiv (ρ.fst.prod ρ.snd) ρ MeasurableEquiv.prodComm

/-- Lautum information of two almost-everywhere measurable random variables is symmetric. -/
theorem lautumInfoRV_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    lautumInfoRV X Y P = lautumInfoRV Y X P := by
  have hswap : (P.map fun ω ↦ (Y ω, X ω)) = (P.map fun ω ↦ (X ω, Y ω)).map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]
    rfl
  rw [lautumInfoRV_def, lautumInfoRV_def, hswap, lautumInfo_swap]

/-- Two almost-everywhere measurable random variables under a probability measure $P$ are
independent if and only if their lautum information vanishes. -/
theorem lautumInfoRV_eq_zero_iff_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    lautumInfoRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [lautumInfoRV_def, lautumInfo_eq_zero_iff, Measure.fst_map_prodMk₀ hX hY,
    Measure.snd_map_prodMk₀ hX hY, ← indepFun_iff_map_prod_eq_prod_map_map hX hY]

/-- **Two-sided data processing inequality** for lautum information: pushing a probability measure
$\rho$ on $\alpha \times \beta$ forward along a product of measurable maps $f \times g$ cannot
increase lautum information. -/
theorem lautumInfo_map_prodMap_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    lautumInfo (ρ.map (Prod.map f g)) ≤ lautumInfo ρ := by
  have hfst : (ρ.map (Prod.map f g)).fst = ρ.fst.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
      show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst from rfl, ← Measure.map_map hf measurable_fst,
      ← Measure.fst]
  have hsnd : (ρ.map (Prod.map f g)).snd = ρ.snd.map g := by
    rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
      show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl, ← Measure.map_map hg measurable_snd,
      ← Measure.snd]
  rw [lautumInfo_def, lautumInfo_def, hfst, hsnd, Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le (ρ.fst.prod ρ.snd) ρ (hf.prodMap hg)

/-- **Two-sided data processing inequality** for random-variable lautum information. -/
theorem lautumInfoRV_comp_le {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hf : Measurable f) (hg : Measurable g) :
    lautumInfoRV (f ∘ X) (g ∘ Y) P ≤ lautumInfoRV X Y P := by
  have hmap : (P.map fun ω ↦ (f (X ω), g (Y ω))) =
      (P.map fun ω ↦ (X ω, Y ω)).map (Prod.map f g) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg).aemeasurable (hX.prodMk hY)]
    rfl
  rw [lautumInfoRV_def, lautumInfoRV_def]
  change lautumInfo (P.map fun ω ↦ (f (X ω), g (Y ω))) ≤ _
  rw [hmap]
  exact lautumInfo_map_prodMap_le _ hf hg

end LautumInfo

/-! ### Markov channel lautum information and integral representations -/

section ChannelLautumInfo

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **Markov channel lautum information** $L(\mu, \kappa)$ of an input measure $\mu$ on $\alpha$
transmitted across a kernel $\kappa : \alpha \leadsto \beta$, defined as the lautum information
$L(\mu \otimes_m \kappa)$ of their semi-direct product measure on $\alpha \times \beta$. -/
noncomputable def channelLautumInfo (μ : Measure α) (κ : Kernel α β) : ℝ≥0∞ :=
  lautumInfo (μ ⊗ₘ κ)

/-- Definitional unfolding of `channelLautumInfo` as `lautumInfo (μ ⊗ₘ κ)`. -/
theorem channelLautumInfo_def (μ : Measure α) (κ : Kernel α β) :
    channelLautumInfo μ κ = lautumInfo (μ ⊗ₘ κ) := by
  rfl

/-- Channel lautum information vanishes when the input measure is zero. -/
@[simp, grind =]
theorem channelLautumInfo_zero_left (κ : Kernel α β) :
    channelLautumInfo (0 : Measure α) κ = 0 := by
  rw [channelLautumInfo_def, Measure.compProd_zero_left, lautumInfo_zero]

/-- Channel lautum information vanishes when the channel kernel is zero. -/
@[simp, grind =]
theorem channelLautumInfo_zero_right (μ : Measure α) :
    channelLautumInfo μ (0 : Kernel α β) = 0 := by
  rw [channelLautumInfo_def, Measure.compProd_zero_right, lautumInfo_zero]

private lemma dirac_compProd_eq_prod (a : α) (κ : Kernel α β) [IsMarkovKernel κ] :
    Measure.dirac a ⊗ₘ κ = (Measure.dirac a).prod (κ a) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs,
    lintegral_dirac' a ((Kernel.measurable_coe κ ht).indicator hs),
    Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s <;> simp [ha]

/-- Deterministic (Dirac) input measures carry zero lautum information across any Markov kernel. -/
@[simp, grind =]
theorem channelLautumInfo_dirac (a : α) (κ : Kernel α β) [IsMarkovKernel κ] :
    channelLautumInfo (Measure.dirac a) κ = 0 := by
  rw [channelLautumInfo_def, dirac_compProd_eq_prod, lautumInfo_prod]

/-- Constant probability kernels carry zero lautum information for any input probability measure. -/
@[simp, grind =]
theorem channelLautumInfo_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    channelLautumInfo μ (Kernel.const α ν) = 0 := by
  rw [channelLautumInfo_def, Measure.compProd_const, lautumInfo_prod]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel lautum
information equals the relative entropy $D(\mu \otimes (\kappa \circ_m \mu) \Vert \mu \otimes_m
\kappa)$ of the marginal product with respect to the semi-direct product. -/
theorem channelLautumInfo_eq_klDiv_prod_compProd (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelLautumInfo μ κ = klDiv (μ.prod (κ ∘ₘ μ)) (μ ⊗ₘ κ) := by
  rw [channelLautumInfo_def, lautumInfo_def, Measure.fst_compProd, Measure.snd_compProd]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel lautum
information vanishes if and only if $\mu \otimes_m \kappa = \mu \otimes (\kappa \circ_m \mu)$. -/
theorem channelLautumInfo_eq_zero_iff {μ : Measure α} {κ : Kernel α β}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelLautumInfo μ κ = 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  rw [channelLautumInfo_eq_klDiv_prod_compProd, klDiv_eq_zero_iff, eq_comm]

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Conditional relative-entropy representation** of channel lautum information:
$L(\mu, \kappa) = \int^- x,\, D(\kappa \circ_m \mu \Vert \kappa(x))\,\mathrm{d}\mu(x)$. -/
theorem channelLautumInfo_eq_lintegral_klDiv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelLautumInfo μ κ = ∫⁻ x, klDiv (κ ∘ₘ μ) (κ x) ∂μ := by
  rw [channelLautumInfo_eq_klDiv_prod_compProd, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]
  simp only [Kernel.const_apply]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel lautum
information vanishes if and only if $\kappa(x) = \kappa \circ_m \mu$ for $\mu$-almost every $x$. -/
theorem channelLautumInfo_eq_zero_iff_ae_eq {μ : Measure α} {κ : Kernel α β}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelLautumInfo μ κ = 0 ↔ ∀ᵐ x ∂μ, κ x = κ ∘ₘ μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ ∘ₘ μ) (κ x) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv (Kernel.const α (κ ∘ₘ μ)) κ
  rw [channelLautumInfo_eq_lintegral_klDiv, lintegral_eq_zero_iff hmeas]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.zero_apply, klDiv_eq_zero_iff, eq_comm]

/-- Finite Bochner-integral representation of `channelLautumInfo` in terms of `(klDiv ...).toReal`:
when $L(\mu, \kappa) < \infty$,
$L(\mu, \kappa).\mathrm{toReal} = \int D(\kappa \circ_m \mu \Vert \kappa(x)).\mathrm{toReal}
\,\mathrm{d}\mu(x)$ and the integrand is $\mu$-integrable. -/
theorem toReal_channelLautumInfo_eq_integral_toReal_klDiv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (hfin : channelLautumInfo μ κ ≠ ∞) :
    Integrable (fun x ↦ (klDiv (κ ∘ₘ μ) (κ x)).toReal) μ ∧
      (channelLautumInfo μ κ).toReal = ∫ x, (klDiv (κ ∘ₘ μ) (κ x)).toReal ∂μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ ∘ₘ μ) (κ x) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv (Kernel.const α (κ ∘ₘ μ)) κ
  have hlt : ∫⁻ x, klDiv (κ ∘ₘ μ) (κ x) ∂μ ≠ ∞ := by
    rwa [← channelLautumInfo_eq_lintegral_klDiv]
  have hae : ∀ᵐ x ∂μ, klDiv (κ ∘ₘ μ) (κ x) < ∞ := ae_lt_top hmeas hlt
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlt, ?_⟩
  rw [channelLautumInfo_eq_lintegral_klDiv, integral_toReal hmeas.aemeasurable hae]

/-- Finite Bochner-integral representation of `channelLautumInfo` in terms of log-likelihood ratios:
when $L(\mu, \kappa) < \infty$,
$L(\mu, \kappa).\mathrm{toReal} = \int \int \log\bigl(\frac{\mathrm{d}(\kappa \circ_m \mu)}
{\mathrm{d}\kappa(x)}(y)\bigr)\,\mathrm{d}(\kappa \circ_m \mu)(y)\,\mathrm{d}\mu(x)$. -/
theorem toReal_channelLautumInfo_eq_integral_llr (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (hfin : channelLautumInfo μ κ ≠ ∞) :
    Integrable (fun x ↦ ∫ y, MeasureTheory.llr (κ ∘ₘ μ) (κ x) y ∂(κ ∘ₘ μ)) μ ∧
      (channelLautumInfo μ κ).toReal =
        ∫ x, ∫ y, MeasureTheory.llr (κ ∘ₘ μ) (κ x) y ∂(κ ∘ₘ μ) ∂μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ ∘ₘ μ) (κ x) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv (Kernel.const α (κ ∘ₘ μ)) κ
  have hlt : ∫⁻ x, klDiv (κ ∘ₘ μ) (κ x) ∂μ ≠ ∞ := by
    rwa [← channelLautumInfo_eq_lintegral_klDiv]
  have hae : ∀ᵐ x ∂μ, klDiv (κ ∘ₘ μ) (κ x) < ∞ := ae_lt_top hmeas hlt
  have hae_eq : (fun x ↦ (klDiv (κ ∘ₘ μ) (κ x)).toReal) =ᵐ[μ]
      fun x ↦ ∫ y, MeasureTheory.llr (κ ∘ₘ μ) (κ x) y ∂(κ ∘ₘ μ) := by
    filter_upwards [hae] with x hx
    obtain ⟨hxac, _⟩ := klDiv_ne_top_iff.mp hx.ne
    exact toReal_klDiv_of_measure_eq hxac (by simp)
  obtain ⟨hint, heq⟩ := toReal_channelLautumInfo_eq_integral_toReal_klDiv μ κ hfin
  exact ⟨hint.congr hae_eq, heq.trans (integral_congr_ae hae_eq)⟩

/-- Finite Bochner-integral representation of `channelMutualInfo` in terms of `(klDiv ...).toReal`:
when $I(\mu, \kappa) < \infty$,
$I(\mu, \kappa).\mathrm{toReal} = \int D(\kappa(x) \Vert \kappa \circ_m \mu).\mathrm{toReal}
\,\mathrm{d}\mu(x)$ and the integrand is $\mu$-integrable. -/
theorem toReal_channelMutualInfo_eq_integral_toReal_klDiv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (hfin : channelMutualInfo μ κ ≠ ∞) :
    Integrable (fun x ↦ (klDiv (κ x) (κ ∘ₘ μ)).toReal) μ ∧
      (channelMutualInfo μ κ).toReal = ∫ x, (klDiv (κ x) (κ ∘ₘ μ)).toReal ∂μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ x) (κ ∘ₘ μ) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const α (κ ∘ₘ μ))
  have hlt : ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ ≠ ∞ := by
    rwa [← channelMutualInfo_eq_lintegral_klDiv]
  have hae : ∀ᵐ x ∂μ, klDiv (κ x) (κ ∘ₘ μ) < ∞ := ae_lt_top hmeas hlt
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlt, ?_⟩
  rw [channelMutualInfo_eq_lintegral_klDiv, integral_toReal hmeas.aemeasurable hae]

/-- Finite Bochner-integral representation of `channelMutualInfo` in terms of log-likelihood ratios:
when $I(\mu, \kappa) < \infty$,
$I(\mu, \kappa).\mathrm{toReal} = \int \int \log\bigl(\frac{\mathrm{d}\kappa(x)}
{\mathrm{d}(\kappa \circ_m \mu)}(y)\bigr)\,\mathrm{d}\kappa(x)(y)\,\mathrm{d}\mu(x)$. -/
theorem toReal_channelMutualInfo_eq_integral_llr (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (hfin : channelMutualInfo μ κ ≠ ∞) :
    Integrable (fun x ↦ ∫ y, MeasureTheory.llr (κ x) (κ ∘ₘ μ) y ∂(κ x)) μ ∧
      (channelMutualInfo μ κ).toReal =
        ∫ x, ∫ y, MeasureTheory.llr (κ x) (κ ∘ₘ μ) y ∂(κ x) ∂μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ x) (κ ∘ₘ μ) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const α (κ ∘ₘ μ))
  have hlt : ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ ≠ ∞ := by
    rwa [← channelMutualInfo_eq_lintegral_klDiv]
  have hae : ∀ᵐ x ∂μ, klDiv (κ x) (κ ∘ₘ μ) < ∞ := ae_lt_top hmeas hlt
  have hae_eq : (fun x ↦ (klDiv (κ x) (κ ∘ₘ μ)).toReal) =ᵐ[μ]
      fun x ↦ ∫ y, MeasureTheory.llr (κ x) (κ ∘ₘ μ) y ∂(κ x) := by
    filter_upwards [hae] with x hx
    obtain ⟨hxac, _⟩ := klDiv_ne_top_iff.mp hx.ne
    exact toReal_klDiv_of_measure_eq hxac (by simp)
  obtain ⟨hint, heq⟩ := toReal_channelMutualInfo_eq_integral_toReal_klDiv μ κ hfin
  exact ⟨hint.congr hae_eq, heq.trans (integral_congr_ae hae_eq)⟩

end ChannelLautumInfo

/-! ### Non-vacuity and separation witness on a binary symmetric channel -/

section Witness

/-- Binary symmetric channel on `Bool` with crossover probability $1 / 4$: each input bit is
preserved with probability $3 / 4$ and flipped with probability $1 / 4$. -/
noncomputable def bscQuarterKernel : Kernel Bool Bool :=
  ⟨fun b ↦ ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac b +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (!b),
    measurable_of_countable _⟩

/-- `bscQuarterKernel` is a Markov kernel. -/
theorem isMarkovKernel_bscQuarterKernel : IsMarkovKernel bscQuarterKernel := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  change (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac b +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (!b)) Set.univ = 1
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

private lemma bscQuarterKernel_apply (b : Bool) :
    bscQuarterKernel b =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac b +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (!b) :=
  rfl

private lemma bscQuarterKernel_singleton (b y : Bool) :
    bscQuarterKernel b {y} =
      if y = b then ENNReal.ofReal (3 / 4 : ℝ) else ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [bscQuarterKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  cases b <;> cases y <;> simp

private lemma bscQuarterKernel_real_singleton (b y : Bool) :
    (bscQuarterKernel b).real {y} = if y = b then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
  rw [measureReal_def, bscQuarterKernel_singleton]
  split_ifs <;> rw [ENNReal.toReal_ofReal (by norm_num)]

private lemma bscQuarterKernel_comp_uniformBoolMeasure :
    bscQuarterKernel ∘ₘ uniformBoolMeasure = uniformBoolMeasure := by
  have : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) bscQuarterKernel.aemeasurable,
    lintegral_fintype, Fintype.sum_bool]
  simp only [bscQuarterKernel_singleton, uniformBoolMeasure_singleton]
  have hsum : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  cases y with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ← add_mul]
    rw [show ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (3 / 4 : ℝ) = 1 by
          rw [add_comm]; exact hsum, one_mul]
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, ← add_mul, hsum, one_mul]

private lemma bscQuarterKernel_singleton_ne_zero (b y : Bool) :
    bscQuarterKernel b {y} ≠ 0 := by
  rw [bscQuarterKernel_singleton]
  split_ifs <;> simp

private lemma klDiv_bscQuarter_uniform (b : Bool) :
    klDiv (bscQuarterKernel b) uniformBoolMeasure =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
  have : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  have hne : ∀ y : Bool, uniformBoolMeasure {y} ≠ 0 := fun y ↦ by
    rw [uniformBoolMeasure_singleton]; simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  have hreal : ∀ y : Bool, uniformBoolMeasure.real {y} = 2⁻¹ := fun y ↦ by
    rw [measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases b <;>
    · simp only [Fintype.sum_bool, bscQuarterKernel_real_singleton, hreal, probReal_univ,
        add_sub_cancel_right, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      ring_nf

private lemma klDiv_uniform_bscQuarter (b : Bool) :
    klDiv uniformBoolMeasure (bscQuarterKernel b) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (2 / 3) + (1 / 2 : ℝ) * Real.log 2) := by
  have : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (bscQuarterKernel_singleton_ne_zero b)]
  have hreal : ∀ y : Bool, uniformBoolMeasure.real {y} = 2⁻¹ := fun y ↦ by
    rw [measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases b <;>
    · simp only [Fintype.sum_bool, bscQuarterKernel_real_singleton, hreal, probReal_univ,
        add_sub_cancel_right, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      ring_nf

/-- **Non-vacuity and separation witness**: on the binary symmetric channel `bscQuarterKernel`
with uniform input `uniformBoolMeasure`, both mutual information and lautum information are
strictly positive and finite, and lautum information strictly exceeds mutual information:
$0 < I(\mu, \kappa) < L(\mu, \kappa) < \infty$. -/
theorem exists_channelLautumInfo_ne_mutualInfo :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
      0 < channelMutualInfo μ κ ∧
        channelMutualInfo μ κ < channelLautumInfo μ κ ∧
        channelLautumInfo μ κ ≠ ∞ := by
  have : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  refine ⟨bscQuarterKernel, this, uniformBoolMeasure, inferInstance, ?_, ?_, ?_⟩
  · have hI : channelMutualInfo uniformBoolMeasure bscQuarterKernel =
        ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
      rw [channelMutualInfo_eq_lintegral_klDiv, bscQuarterKernel_comp_uniformBoolMeasure]
      simp_rw [klDiv_bscQuarter_uniform]
      rw [lintegral_const, measure_univ, mul_one]
    rw [hI, ENNReal.ofReal_pos]
    have hpow : (1 : ℝ) < (3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have hI : channelMutualInfo uniformBoolMeasure bscQuarterKernel =
        ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
      rw [channelMutualInfo_eq_lintegral_klDiv, bscQuarterKernel_comp_uniformBoolMeasure]
      simp_rw [klDiv_bscQuarter_uniform]
      rw [lintegral_const, measure_univ, mul_one]
    have hL : channelLautumInfo uniformBoolMeasure bscQuarterKernel =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (2 / 3) + (1 / 2 : ℝ) * Real.log 2) := by
      rw [channelLautumInfo_eq_lintegral_klDiv, bscQuarterKernel_comp_uniformBoolMeasure]
      simp_rw [klDiv_uniform_bscQuarter]
      rw [lintegral_const, measure_univ, mul_one]
    rw [hI, hL]
    have hL_pos : 0 < (1 / 2 : ℝ) * Real.log (2 / 3) + (1 / 2 : ℝ) * Real.log 2 := by
      have h1 : (1 : ℝ) < (2 / 3 : ℝ) * 2 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) h1
      rw [Real.log_one, Real.log_mul (by positivity) (by positivity)] at hlog
      linarith
    refine (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr ?_
    have hlt : (3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) < (2 / 3 : ℝ) ^ 2 * (2 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [channelLautumInfo_eq_lintegral_klDiv, bscQuarterKernel_comp_uniformBoolMeasure]
    simp_rw [klDiv_uniform_bscQuarter]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top

end Witness

end InformationTheory
