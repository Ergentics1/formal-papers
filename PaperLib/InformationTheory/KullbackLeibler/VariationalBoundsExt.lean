module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Barber–Agakov Variational Bounds and Yeung Interaction Information

Variational decompositions and lower bounds for mutual information and conditional mutual
information via regular conditional distributions (`ProbabilityTheory.condDistrib`) and
reference-density change of measure, together with Yeung's interaction information and signed
witness constructions on `Bool`.

## Main declarations

* `InformationTheory.mutualInfoRV_eq_channelMutualInfo_condDistrib`: identifies `mutualInfoRV X Y P`
  with `channelMutualInfo (P.map X) (condDistrib Y X P)`.
* `InformationTheory.mutualInfoRV_add_klDiv_map_eq_lintegral_klDiv_condDistrib`,
  `InformationTheory.mutualInfoRV_eq_lintegral_klDiv_condDistrib`,
  `InformationTheory.mutualInfoRV_le_lintegral_klDiv_condDistrib`: variational decomposition and
  dual upper bound $I_P(X; Y) + D(Y_\# P \Vert \nu) = \int D(P_{Y\mid X=x} \Vert \nu)\,d(X_\# P)$.
* `InformationTheory.klDiv_ne_top_of_ac_of_integrable_llr`,
  `InformationTheory.toReal_klDiv_eq_add_integral_llr`,
  `InformationTheory.integral_llr_le_toReal_klDiv`,
  `InformationTheory.llr_withDensity_div_ae_eq`,
  `InformationTheory.toReal_klDiv_withDensity_eq_add_integral_log`,
  `InformationTheory.integral_log_div_le_toReal_klDiv`: fiberwise Barber–Agakov identity and
  lower bound for relative entropy against variational reference measures and base-measure
  densities.
* `InformationTheory.condMutualInfoRV_eq_lintegral_klDiv_condDistrib`,
  `InformationTheory.lintegral_klDiv_condDistrib_withDensity_ne_top`,
  `InformationTheory.toReal_condMutualInfoRV_eq_add_integral_log_div`,
  `InformationTheory.integral_log_div_le_toReal_condMutualInfoRV`: conditional mutual information
  as an average conditional KL divergence and the conditional Barber–Agakov identity and lower
  bound.
* `InformationTheory.interactionInfoRV`, `InformationTheory.interactionInfoRV_def`,
  `InformationTheory.interactionInfoRV_comm_left`,
  `InformationTheory.toReal_mutualInfoRV_eq_toReal_condMutualInfoRV_add_interactionInfoRV`,
  `InformationTheory.toReal_mutualInfoRV_prod_right_eq_add`,
  `InformationTheory.interactionInfoRV_eq_add_sub_prod`,
  `InformationTheory.interactionInfoRV_comm_right`,
  `InformationTheory.interactionInfoRV_nonneg_iff`,
  `InformationTheory.interactionInfoRV_nonpos_of_indepFun`,
  `InformationTheory.interactionInfoRV_nonneg_of_condMutualInfoRV_eq_zero`,
  `InformationTheory.interactionInfoRV_eq_zero_of_indepFun`: Yeung's interaction information
  $I_P(A; B; C) = I_P(A; B) - I_P(A; B \mid C)$, chain-rule identities, symmetry, and sign
  criteria.
* `InformationTheory.exists_bool_interactionInfoRV_neg`,
  `InformationTheory.exists_bool_interactionInfoRV_pos`: signed non-vacuity witnesses on `Bool`
  giving $-\log 2 < 0$ (XOR of two uniform independent coins) and $\log 2 > 0$ (identical copy).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)
open scoped ENNReal NNReal

namespace InformationTheory

private lemma klDiv_map_measurableEquiv_vb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

section MutualInfoCondDistrib

variable {α β Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace Ω]

/-- Mutual information of two random variables equals the Markov channel mutual information of the
marginal law `P.map X` and the regular conditional distribution `condDistrib Y X P`. -/
theorem mutualInfoRV_eq_channelMutualInfo_condDistrib {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = channelMutualInfo (P.map X) (condDistrib Y X P) := by
  rw [mutualInfoRV_def, channelMutualInfo_def, compProd_map_condDistrib hX hY]

/-- **Kemperman–Golden variational identity for random variables**: for any probability measure
$P$, almost-everywhere measurable $X, Y$, and reference probability measure $\nu$ on $\beta$,
$I_P(X; Y) + D(Y_\# P \Vert \nu) = \int^- x,\, D(P_{Y \mid X = x} \Vert \nu)\,d(X_\# P)(x)$. -/
theorem mutualInfoRV_add_klDiv_map_eq_lintegral_klDiv_condDistrib {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (ν : Measure β) [IsProbabilityMeasure ν] :
    mutualInfoRV X Y P + klDiv (P.map Y) ν =
      ∫⁻ x, klDiv (condDistrib Y X P x) ν ∂(P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [mutualInfoRV_eq_channelMutualInfo_condDistrib hX hY, ← condDistrib_comp_map hX hY]
  exact channelMutualInfo_add_klDiv_comp (P.map X) (condDistrib Y X P) ν

/-- **Conditional KL representation** of mutual information:
$I_P(X; Y) = \int^- x,\, D(P_{Y \mid X = x} \Vert Y_\# P)\,d(X_\# P)(x)$. -/
theorem mutualInfoRV_eq_lintegral_klDiv_condDistrib {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = ∫⁻ x, klDiv (condDistrib Y X P x) (P.map Y) ∂(P.map X) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  simpa only [klDiv_self, add_zero] using
    mutualInfoRV_add_klDiv_map_eq_lintegral_klDiv_condDistrib hX hY (P.map Y)

/-- **Dual KL upper bound** for mutual information against an arbitrary probability measure $\nu$:
$I_P(X; Y) \le \int^- x,\, D(P_{Y \mid X = x} \Vert \nu)\,d(X_\# P)(x)$. -/
theorem mutualInfoRV_le_lintegral_klDiv_condDistrib {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (ν : Measure β) [IsProbabilityMeasure ν] :
    mutualInfoRV X Y P ≤ ∫⁻ x, klDiv (condDistrib Y X P x) ν ∂(P.map X) := by
  rw [← mutualInfoRV_add_klDiv_map_eq_lintegral_klDiv_condDistrib hX hY ν]
  exact le_self_add

end MutualInfoCondDistrib

section BarberAgakovFiberwise

variable {α : Type*} [MeasurableSpace α]

/-- Finiteness transfer for Kullback–Leibler divergence under change of reference measure: if
$P \ll Q$, $\log(dQ / dR) \in L^1(P)$, and $D(P \Vert R) < \infty$, then $D(P \Vert Q) < \infty$. -/
theorem klDiv_ne_top_of_ac_of_integrable_llr {P Q R : Measure α}
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite R] (hPQ : P ≪ Q)
    (hQR_int : Integrable (llr Q R) P) (hPR_fin : klDiv P R ≠ ∞) :
    klDiv P Q ≠ ∞ := by
  obtain ⟨hPR, hPR_int⟩ := klDiv_ne_top_iff.mp hPR_fin
  have hchain : llr P Q + llr Q R =ᵐ[P] llr P R := TauCeti.llr_add_llr hPQ hPR
  have hPQ_int : Integrable (llr P Q) P :=
    (integrable_add_iff_integrable_left' hQR_int).mp ((integrable_congr hchain).mpr hPR_int)
  exact klDiv_ne_top hPQ hPQ_int

/-- **Fiberwise Barber–Agakov identity** (log-likelihood-ratio form): for probability measures
$P, Q, R$ with $P \ll Q$, $\log(dQ / dR) \in L^1(P)$, and $D(P \Vert R) < \infty$,
$D(P \Vert R) = D(P \Vert Q) + \int \log(dQ / dR)\,dP$. -/
theorem toReal_klDiv_eq_add_integral_llr {P Q R : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hPQ : P ≪ Q) (hQR_int : Integrable (llr Q R) P) (hPR_fin : klDiv P R ≠ ∞) :
    (klDiv P R).toReal = (klDiv P Q).toReal + ∫ x, llr Q R x ∂P := by
  obtain ⟨hPR, hPR_int⟩ := klDiv_ne_top_iff.mp hPR_fin
  have hchain : llr P Q + llr Q R =ᵐ[P] llr P R := TauCeti.llr_add_llr hPQ hPR
  have hPQ_int : Integrable (llr P Q) P :=
    (integrable_add_iff_integrable_left' hQR_int).mp ((integrable_congr hchain).mpr hPR_int)
  rw [toReal_klDiv_of_measure_eq hPR (by simp), toReal_klDiv_of_measure_eq hPQ (by simp),
    ← integral_congr_ae hchain, Pi.add_def, integral_add hPQ_int hQR_int]

/-- **Fiberwise Barber–Agakov lower bound** (log-likelihood-ratio form): for probability measures
$P, Q, R$ with $P \ll Q$, $\log(dQ / dR) \in L^1(P)$, and $D(P \Vert R) < \infty$,
$\int \log(dQ / dR)\,dP \le D(P \Vert R)$. -/
theorem integral_llr_le_toReal_klDiv {P Q R : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hPQ : P ≪ Q) (hQR_int : Integrable (llr Q R) P) (hPR_fin : klDiv P R ≠ ∞) :
    ∫ x, llr Q R x ∂P ≤ (klDiv P R).toReal := by
  rw [toReal_klDiv_eq_add_integral_llr hPQ hQR_int hPR_fin]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- For two $\sigma$-finite measures $Q = q\,\mu_0$ and $R = r\,\mu_0$ on $\alpha$ and any
$\sigma$-finite measure $P$ satisfying $P \ll Q$ and $P \ll R$, the log-likelihood ratio
$\mathrm{llr}(Q, R)$ equals $\log(q / r)$ $P$-almost everywhere. -/
theorem llr_withDensity_div_ae_eq {μ₀ P : Measure α} [SigmaFinite μ₀] [SigmaFinite P]
    {q r : α → ℝ} (hq : Measurable q) (hr : Measurable r)
    (hPQ : P ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hPR : P ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (r x)) :
    llr (μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))
      (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x)) =ᵐ[P]
        fun x ↦ Real.log (q x / r x) := by
  let fq : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x)
  let fr : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (r x)
  let Q := μ₀.withDensity fq
  let R := μ₀.withDensity fr
  have : SigmaFinite Q :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have : SigmaFinite R :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hPμ₀ : P ≪ μ₀ := hPQ.trans (withDensity_absolutelyContinuous _ _)
  have h1 : llr P Q + llr Q R =ᵐ[P] llr P R := TauCeti.llr_add_llr hPQ hPR
  have h2 : llr P Q + llr Q μ₀ =ᵐ[P] llr P μ₀ := TauCeti.llr_add_llr hPQ hPμ₀
  have h3 : llr P R + llr R μ₀ =ᵐ[P] llr P μ₀ := TauCeti.llr_add_llr hPR hPμ₀
  have hQ_rn : Q.rnDeriv μ₀ =ᵐ[P] fq :=
    hPμ₀.ae_eq (Measure.rnDeriv_withDensity μ₀ hq.ennreal_ofReal)
  have hR_rn : R.rnDeriv μ₀ =ᵐ[P] fr :=
    hPμ₀.ae_eq (Measure.rnDeriv_withDensity μ₀ hr.ennreal_ofReal)
  have hq_pos : ∀ᵐ x ∂P, 0 < q x := by
    have hQs : Q {x | q x ≤ 0} = 0 := by
      rw [withDensity_apply _ (measurableSet_le hq measurable_const),
        setLIntegral_eq_zero_iff (measurableSet_le hq measurable_const) hq.ennreal_ofReal]
      exact ae_of_all _ fun x hx ↦ ENNReal.ofReal_of_nonpos hx
    rw [ae_iff]
    convert hPQ hQs using 2
    ext x
    simp
  have hr_pos : ∀ᵐ x ∂P, 0 < r x := by
    have hRs : R {x | r x ≤ 0} = 0 := by
      rw [withDensity_apply _ (measurableSet_le hr measurable_const),
        setLIntegral_eq_zero_iff (measurableSet_le hr measurable_const) hr.ennreal_ofReal]
      exact ae_of_all _ fun x hx ↦ ENNReal.ofReal_of_nonpos hx
    rw [ae_iff]
    convert hPR hRs using 2
    ext x
    simp
  filter_upwards [h1, h2, h3, hQ_rn, hR_rn, hq_pos, hr_pos] with x hx1 hx2 hx3 hQx hRx hqx hrx
  have hadd : llr Q R x = llr Q μ₀ x - llr R μ₀ x := by
    dsimp only [Pi.add_apply] at hx1 hx2 hx3
    linarith
  rw [hadd]
  dsimp only [llr]
  rw [hQx, hRx]
  dsimp only [fq, fr]
  rw [ENNReal.toReal_ofReal hqx.le, ENNReal.toReal_ofReal hrx.le, Real.log_div hqx.ne' hrx.ne']

/-- **Fiberwise Barber–Agakov identity** (density form): given a $\sigma$-finite base measure
$\mu_0$ and measurable functions $q, r : \alpha \to \mathbb{R}$ forming probability densities via
$\mathrm{ofReal}$, if $P \ll q\,\mu_0$, $\log(q / r) \in L^1(P)$, and
$D(P \Vert r\,\mu_0) < \infty$, then
$D(P \Vert r\,\mu_0) = D(P \Vert q\,\mu_0) + \int \log(q / r)\,dP$. -/
theorem toReal_klDiv_withDensity_eq_add_integral_log {μ₀ P : Measure α} [SigmaFinite μ₀]
    [IsProbabilityMeasure P] {q r : α → ℝ} (hq : Measurable q) (hr : Measurable r)
    [IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))]
    [IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x))]
    (hPQ : P ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hint : Integrable (fun x ↦ Real.log (q x / r x)) P)
    (hPR_fin : klDiv P (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x)) ≠ ∞) :
    (klDiv P (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x))).toReal =
      (klDiv P (μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal +
        ∫ x, Real.log (q x / r x) ∂P := by
  have hPR : P ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (r x) := (klDiv_ne_top_iff.mp hPR_fin).1
  have hae := llr_withDensity_div_ae_eq hq hr hPQ hPR
  have hllr_int : Integrable (llr (μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))
      (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x))) P :=
    (integrable_congr hae).mpr hint
  rw [toReal_klDiv_eq_add_integral_llr hPQ hllr_int hPR_fin, integral_congr_ae hae]

/-- **Fiberwise Barber–Agakov lower bound** (density form): under the hypotheses of
`toReal_klDiv_withDensity_eq_add_integral_log`,
$\int \log(q / r)\,dP \le D(P \Vert r\,\mu_0)$. -/
theorem integral_log_div_le_toReal_klDiv {μ₀ P : Measure α} [SigmaFinite μ₀]
    [IsProbabilityMeasure P] {q r : α → ℝ} (hq : Measurable q) (hr : Measurable r)
    [IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))]
    [IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x))]
    (hPQ : P ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hint : Integrable (fun x ↦ Real.log (q x / r x)) P)
    (hPR_fin : klDiv P (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x)) ≠ ∞) :
    ∫ x, Real.log (q x / r x) ∂P ≤
      (klDiv P (μ₀.withDensity fun x ↦ ENNReal.ofReal (r x))).toReal := by
  rw [toReal_klDiv_withDensity_eq_add_integral_log hq hr hPQ hint hPR_fin]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

end BarberAgakovFiberwise

section BarberAgakovConditional

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [MeasurableSpace Ω]

private lemma fst_condKernel_ae_eq_condDistrib {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) :
    Kernel.fst (P.map fun ω ↦ (W ω, (U ω, Y ω))).condKernel =ᵐ[P.map W]
      condDistrib U W P := by
  let ρ := P.map fun ω ↦ (W ω, (U ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (W ω, (U ω, Y ω))) P := hW.prodMk (hU.prodMk hY)
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hWU : P.map (fun ω ↦ (W ω, U ω)) = ρ.fst ⊗ₘ Kernel.fst ρ.condKernel := by
    have hproj : P.map (fun ω ↦ (W ω, U ω)) = ρ.map (Prod.map id Prod.fst) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap measurable_fst).aemeasurable hm_ρ]
      rfl
    rw [hproj]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_id.prodMap measurable_fst) hs)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
    rfl
  have hfst_eq : ρ.fst = P.map W := Measure.fst_map_prodMk₀ hW (hU.prodMk hY)
  rw [hfst_eq] at hWU
  exact (condDistrib_ae_eq_of_measure_eq_compProd hW hU hWU).symm

private lemma snd_condKernel_ae_eq_condDistrib {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) :
    Kernel.snd (P.map fun ω ↦ (W ω, (U ω, Y ω))).condKernel =ᵐ[P.map W]
      condDistrib Y W P := by
  let ρ := P.map fun ω ↦ (W ω, (U ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (W ω, (U ω, Y ω))) P := hW.prodMk (hU.prodMk hY)
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hWY : P.map (fun ω ↦ (W ω, Y ω)) = ρ.fst ⊗ₘ Kernel.snd ρ.condKernel := by
    have hproj : P.map (fun ω ↦ (W ω, Y ω)) = ρ.map (Prod.map id Prod.snd) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap measurable_snd).aemeasurable hm_ρ]
      rfl
    rw [hproj]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_id.prodMap measurable_snd) hs)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.snd_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
    rfl
  have hfst_eq : ρ.fst = P.map W := Measure.fst_map_prodMk₀ hW (hU.prodMk hY)
  rw [hfst_eq] at hWY
  exact (condDistrib_ae_eq_of_measure_eq_compProd hW hY hWY).symm

/-- **Conditional KL representation of conditional mutual information**:
$I_P(U; Y \mid W) = \int^-_{(w, y)} D(P_{U \mid W = w, Y = y} \Vert P_{U \mid W = w})\,
d((W, Y)_\# P)(w, y)$. -/
theorem condMutualInfoRV_eq_lintegral_klDiv_condDistrib {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV U Y W P =
      ∫⁻ p : γ × β, klDiv (condDistrib U (fun ω ↦ (W ω, Y ω)) P p) (condDistrib U W P p.1)
        ∂(P.map fun ω ↦ (W ω, Y ω)) := by
  classical
  let ρ := P.map fun ω ↦ (W ω, (U ω, Y ω))
  let ν := P.map fun ω ↦ (W ω, Y ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (W ω, (U ω, Y ω))) P := hW.prodMk (hU.prodMk hY)
  have hm_WY : AEMeasurable (fun ω ↦ (W ω, Y ω)) P := hW.prodMk hY
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let κ₁ : Kernel (γ × β) α := condDistrib U (fun ω ↦ (W ω, Y ω)) P
  let κ₂ : Kernel (γ × β) α := Kernel.comap (condDistrib U W P) Prod.fst measurable_fst
  have hrhs : ∫⁻ p : γ × β, klDiv (κ₁ p) (condDistrib U W P p.1) ∂ν =
      klDiv (ν ⊗ₘ κ₁) (ν ⊗ₘ κ₂) := by
    rw [TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply]
  have hlhs : condMutualInfoRV U Y W P =
      klDiv (ρ.fst ⊗ₘ ρ.condKernel)
        (ρ.fst ⊗ₘ Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel)) := by
    rw [condMutualInfoRV_def, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun w ↦ ?_
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  let e : (γ × β) × α ≃ᵐ γ × (α × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.1, (p.2, p.1.2))
          invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
      measurable_invFun := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst }
  have hmap₁ : (ν ⊗ₘ κ₁).map e = ρ.fst ⊗ₘ ρ.condKernel := by
    rw [compProd_map_condDistrib hm_WY hU,
      AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hm_WY.prodMk hU),
      ρ.disintegrate ρ.condKernel]
    rfl
  have hmap₂ : (ν ⊗ₘ κ₂).map e =
      ρ.fst ⊗ₘ Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel) := by
    have hfst_eq : ρ.fst = P.map W := Measure.fst_map_prodMk₀ hW (hU.prodMk hY)
    have hν_dis : ν = P.map W ⊗ₘ condDistrib Y W P := (compProd_map_condDistrib hW hY).symm
    have hae_fst := fst_condKernel_ae_eq_condDistrib hU hY hW
    have hae_snd := snd_condKernel_ae_eq_condDistrib hU hY hW
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      Measure.compProd_apply hs, hν_dis, Measure.lintegral_compProd]
    · have hswap : ∀ w : γ,
          (∫⁻ y, κ₂ (w, y) (Prod.mk (w, y) ⁻¹' (⇑e ⁻¹' s)) ∂(condDistrib Y W P w)) =
            ∫⁻ u, condDistrib Y W P w {y : β | (w, (u, y)) ∈ s} ∂(condDistrib U W P w) := by
        intro w
        calc
          (∫⁻ y, κ₂ (w, y) (Prod.mk (w, y) ⁻¹' (⇑e ⁻¹' s)) ∂(condDistrib Y W P w))
            = ∫⁻ y, ∫⁻ u, ({q : α × β | (w, q) ∈ s}).indicator 1 (u, y)
                ∂(condDistrib U W P w) ∂(condDistrib Y W P w) := by
              refine lintegral_congr fun y ↦ ?_
              rw [Kernel.comap_apply, ← lintegral_indicator_one]
              · refine lintegral_congr fun u ↦ ?_
                simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply,
                  e]
                rfl
              · exact measurable_prodMk_left (e.measurable hs)
          _ = ∫⁻ u, ∫⁻ y, ({q : α × β | (w, q) ∈ s}).indicator 1 (u, y)
                ∂(condDistrib Y W P w) ∂(condDistrib U W P w) := by
              refine lintegral_lintegral_swap ?_
              have hset : MeasurableSet {q : α × β | (w, q) ∈ s} :=
                (measurable_const.prodMk measurable_id) hs
              exact ((measurable_const.indicator hset).comp measurable_swap).aemeasurable
          _ = ∫⁻ u, condDistrib Y W P w {y : β | (w, (u, y)) ∈ s} ∂(condDistrib U W P w) := by
              refine lintegral_congr fun u ↦ ?_
              rw [← lintegral_indicator_one]
              · refine lintegral_congr fun y ↦ ?_
                simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
              · exact measurable_prodMk_left (measurable_prodMk_left hs)
      simp_rw [hswap]
      rw [hfst_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fst, hae_snd] with w hwf hws
      rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs), hwf, hws]
      rfl
    · exact (Kernel.measurable_kernel_prodMk_left (e.measurable hs))
  rw [hlhs, hrhs, ← klDiv_map_measurableEquiv_vb (ν ⊗ₘ κ₁) (ν ⊗ₘ κ₂) e, hmap₁, hmap₂]

private lemma lintegral_klDiv_condDistrib_withDensity_ne_top_aux
    {U : Ω → α} {Y : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (μ₀ : Measure α) [SigmaFinite μ₀] {q : γ × β → α → ℝ} {p₀ : γ → α → ℝ}
    (hq : Measurable (Function.uncurry q)) (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)))
    (hp₀_eq : ∀ᵐ w ∂(P.map W),
      condDistrib U W P w = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ w u))
    (hfin : condMutualInfoRV U Y W P ≠ ∞)
    (hac : ∀ᵐ p ∂(P.map fun ω ↦ (W ω, Y ω)),
      condDistrib U (fun ω ↦ (W ω, Y ω)) P p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
    (hint : Integrable (fun ω ↦ Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω))) P) :
    ∫⁻ p : γ × β,
      klDiv (condDistrib U (fun ω ↦ (W ω, Y ω)) P p)
        (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
      ∂(P.map fun ω ↦ (W ω, Y ω)) ≠ ∞ ∧
    (condMutualInfoRV U Y W P).toReal =
      (∫⁻ p : γ × β,
        klDiv (condDistrib U (fun ω ↦ (W ω, Y ω)) P p)
          (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
        ∂(P.map fun ω ↦ (W ω, Y ω))).toReal +
        ∫ ω, Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω)) ∂P := by
  let ν := P.map fun ω ↦ (W ω, Y ω)
  let κ_post : Kernel (γ × β) α := condDistrib U (fun ω ↦ (W ω, Y ω)) P
  let κ_prior : Kernel (γ × β) α := Kernel.comap (condDistrib U W P) Prod.fst measurable_fst
  let ηq : Kernel (γ × β) α :=
    (Kernel.const (γ × β) μ₀).withDensity fun p u ↦ ENNReal.ofReal (q p u)
  have hfq_meas : Measurable (Function.uncurry fun p u ↦ ENNReal.ofReal (q p u)) :=
    hq.ennreal_ofReal
  have hηq_apply : ∀ p, ηq p = μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u) := fun p ↦ by
    rw [Kernel.withDensity_apply _ hfq_meas, Kernel.const_apply]
  have : IsMarkovKernel ηq := ⟨fun p ↦ by rw [hηq_apply p]; exact hq_prob p⟩
  have hm_WY : AEMeasurable (fun ω ↦ (W ω, Y ω)) P := hW.prodMk hY
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hcm_eq : condMutualInfoRV U Y W P = ∫⁻ p, klDiv (κ_post p) (κ_prior p) ∂ν := by
    rw [condMutualInfoRV_eq_lintegral_klDiv_condDistrib hU hY hW]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply]
  have hfin_int : ∫⁻ p, klDiv (κ_post p) (κ_prior p) ∂ν ≠ ∞ := hcm_eq ▸ hfin
  have hmeas_post_prior : Measurable fun p ↦ klDiv (κ_post p) (κ_prior p) :=
    Kernel.measurable_klDiv κ_post κ_prior
  have hae_fin : ∀ᵐ p ∂ν, klDiv (κ_post p) (κ_prior p) ≠ ∞ := by
    filter_upwards [ae_lt_top hmeas_post_prior hfin_int] with p hp
    exact hp.ne
  have hint_prior : Integrable (fun p ↦ (klDiv (κ_post p) (κ_prior p)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hmeas_post_prior.aemeasurable hfin_int
  have htoReal_prior : (∫⁻ p, klDiv (κ_post p) (κ_prior p) ∂ν).toReal =
      ∫ p, (klDiv (κ_post p) (κ_prior p)).toReal ∂ν :=
    (integral_toReal hmeas_post_prior.aemeasurable (ae_lt_top hmeas_post_prior hfin_int)).symm
  let f : (γ × β) × α → ℝ := fun z ↦ Real.log (q z.1 z.2 / p₀ z.1.1 z.2)
  have hf_meas : Measurable f := by
    have hq' : Measurable (fun z : (γ × β) × α ↦ q z.1 z.2) := hq
    have hp₀' : Measurable (fun z : (γ × β) × α ↦ p₀ z.1.1 z.2) :=
      hp₀.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (hq'.div hp₀').log
  have hf_comp_int : Integrable f (ν ⊗ₘ κ_post) := by
    rw [compProd_map_condDistrib hm_WY hU]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable (hm_WY.prodMk hU)).mpr hint
  have hf_ae_int : ∀ᵐ p ∂ν, Integrable (fun u ↦ f (p, u)) (κ_post p) :=
    Integrable.condDistrib_ae_map hm_WY hU (compProd_map_condDistrib hm_WY hU ▸ hf_comp_int)
  have hf_int_map : Integrable (fun p ↦ ∫ u, f (p, u) ∂(κ_post p)) ν :=
    Integrable.integral_condDistrib_map hm_WY hU (compProd_map_condDistrib hm_WY hU ▸ hf_comp_int)
  have hint_eq : ∫ ω, Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω)) ∂P =
      ∫ p, ∫ u, f (p, u) ∂(κ_post p) ∂ν := by
    have h1 : ∫ ω, Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω)) ∂P =
        ∫ z, f z ∂(P.map fun ω ↦ ((W ω, Y ω), U ω)) :=
      (integral_map (hm_WY.prodMk hU) hf_meas.aestronglyMeasurable).symm
    rw [h1, ← compProd_map_condDistrib hm_WY hU, Measure.integral_compProd hf_comp_int]
  have hfst_map : ν.map Prod.fst = P.map W := Measure.fst_map_prodMk₀ hW hY
  have hp₀_ae : ∀ᵐ p ∂ν, κ_prior p = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u) := by
    have h1 : ∀ᵐ p ∂ν, condDistrib U W P p.1 = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u) :=
      ae_of_ae_map measurable_fst.aemeasurable (hfst_map ▸ hp₀_eq)
    filter_upwards [h1] with p hp
    rwa [Kernel.comap_apply]
  have hfiber_eq : ∀ᵐ p ∂ν,
      klDiv (κ_post p) (ηq p) ≠ ∞ ∧
      (klDiv (κ_post p) (κ_prior p)).toReal =
        (klDiv (κ_post p) (ηq p)).toReal + ∫ u, f (p, u) ∂(κ_post p) := by
    filter_upwards [hae_fin, hac, hf_ae_int, hp₀_ae] with p hp_fin hp_ac hp_fint hp_p₀
    have : IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)) := hq_prob p
    have : IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u)) := by
      rw [← hp_p₀]
      infer_instance
    have hqp : Measurable (q p) := hq.comp (measurable_const.prodMk measurable_id)
    have hp₀p : Measurable (p₀ p.1) := hp₀.comp (measurable_const.prodMk measurable_id)
    have hp_fin' : klDiv (κ_post p) (μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u)) ≠ ∞ := by
      rwa [← hp_p₀]
    have hPR_p : κ_post p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u) :=
      (klDiv_ne_top_iff.mp hp_fin').1
    have hae_llr := llr_withDensity_div_ae_eq hqp hp₀p hp_ac hPR_p
    have hllr_int : Integrable (llr (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
        (μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ p.1 u))) (κ_post p) :=
      (integrable_congr hae_llr).mpr hp_fint
    have hne : klDiv (κ_post p) (ηq p) ≠ ∞ := by
      rw [hηq_apply p]
      exact klDiv_ne_top_of_ac_of_integrable_llr hp_ac hllr_int hp_fin'
    refine ⟨hne, ?_⟩
    rw [hηq_apply p, hp_p₀]
    exact toReal_klDiv_withDensity_eq_add_integral_log hqp hp₀p hp_ac hp_fint hp_fin'
  have hae_q_fin : ∀ᵐ p ∂ν, klDiv (κ_post p) (ηq p) ≠ ∞ := hfiber_eq.mono fun _ h ↦ h.1
  have hae_q_eq : (fun p ↦ (klDiv (κ_post p) (ηq p)).toReal) =ᵐ[ν]
      fun p ↦ (klDiv (κ_post p) (κ_prior p)).toReal - ∫ u, f (p, u) ∂(κ_post p) := by
    filter_upwards [hfiber_eq] with p ⟨_, hp⟩
    linarith
  have hint_q : Integrable (fun p ↦ (klDiv (κ_post p) (ηq p)).toReal) ν :=
    (integrable_congr hae_q_eq).mpr (hint_prior.sub hf_int_map)
  have hlint_q_eq : ∫⁻ p, klDiv (κ_post p) (ηq p) ∂ν =
      ENNReal.ofReal (∫ p, (klDiv (κ_post p) (ηq p)).toReal ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_q_fin] with p hp
    exact (ENNReal.ofReal_toReal hp).symm
  have hq_ne_top : ∫⁻ p, klDiv (κ_post p) (ηq p) ∂ν ≠ ∞ := by
    rw [hlint_q_eq]
    exact ENNReal.ofReal_ne_top
  have hq_toReal : (∫⁻ p, klDiv (κ_post p) (ηq p) ∂ν).toReal =
      ∫ p, (klDiv (κ_post p) (ηq p)).toReal ∂ν := by
    rw [hlint_q_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  refine ⟨?_, ?_⟩
  · simpa only [hηq_apply] using hq_ne_top
  · simp_rw [← hηq_apply]
    rw [hcm_eq, htoReal_prior, hq_toReal, hint_eq, ← integral_add hint_q hf_int_map]
    refine integral_congr_ae ?_
    filter_upwards [hfiber_eq] with p ⟨_, hp⟩
    exact hp

/-- Finiteness of the averaged conditional KL divergence against a variational density family
$q(u \mid w, y)\,\mu_0(du)$ whenever $I_P(U; Y \mid W) < \infty$ and $\log(q/p_0) \in L^1(P)$. -/
theorem lintegral_klDiv_condDistrib_withDensity_ne_top {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) (μ₀ : Measure α) [SigmaFinite μ₀]
    {q : γ × β → α → ℝ} {p₀ : γ → α → ℝ}
    (hq : Measurable (Function.uncurry q)) (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)))
    (hp₀_eq : ∀ᵐ w ∂(P.map W),
      condDistrib U W P w = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ w u))
    (hfin : condMutualInfoRV U Y W P ≠ ∞)
    (hac : ∀ᵐ p ∂(P.map fun ω ↦ (W ω, Y ω)),
      condDistrib U (fun ω ↦ (W ω, Y ω)) P p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
    (hint : Integrable (fun ω ↦ Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω))) P) :
    ∫⁻ p : γ × β,
      klDiv (condDistrib U (fun ω ↦ (W ω, Y ω)) P p)
        (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
      ∂(P.map fun ω ↦ (W ω, Y ω)) ≠ ∞ :=
  (lintegral_klDiv_condDistrib_withDensity_ne_top_aux hU hY hW μ₀ hq hp₀ hq_prob hp₀_eq
    hfin hac hint).1

/-- **Conditional Barber–Agakov variational identity**: for a variational density family
$q(\cdot \mid w, y)$ and conditional marginal density $p_0(\cdot \mid w)$ with respect to a
$\sigma$-finite base measure $\mu_0$, under $I_P(U; Y \mid W) < \infty$, almost-everywhere
absolute continuity $P_{U \mid W, Y} \ll q(\cdot \mid W, Y)\,\mu_0$, and
$\log(q(W, Y)(U) / p_0(W)(U)) \in L^1(P)$,
$I_P(U; Y \mid W) = \int^- D(P_{U \mid W = w, Y = y} \Vert q(\cdot \mid w, y)\,\mu_0)\,dP_{W,Y}
+ \int \log(q(W, Y)(U) / p_0(W)(U))\,dP$. -/
theorem toReal_condMutualInfoRV_eq_add_integral_log_div {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) (μ₀ : Measure α) [SigmaFinite μ₀]
    {q : γ × β → α → ℝ} {p₀ : γ → α → ℝ}
    (hq : Measurable (Function.uncurry q)) (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)))
    (hp₀_eq : ∀ᵐ w ∂(P.map W),
      condDistrib U W P w = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ w u))
    (hfin : condMutualInfoRV U Y W P ≠ ∞)
    (hac : ∀ᵐ p ∂(P.map fun ω ↦ (W ω, Y ω)),
      condDistrib U (fun ω ↦ (W ω, Y ω)) P p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
    (hint : Integrable (fun ω ↦ Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω))) P) :
    (condMutualInfoRV U Y W P).toReal =
      (∫⁻ p : γ × β,
        klDiv (condDistrib U (fun ω ↦ (W ω, Y ω)) P p)
          (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
        ∂(P.map fun ω ↦ (W ω, Y ω))).toReal +
        ∫ ω, Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω)) ∂P :=
  (lintegral_klDiv_condDistrib_withDensity_ne_top_aux hU hY hW μ₀ hq hp₀ hq_prob hp₀_eq
    hfin hac hint).2

/-- **Conditional Barber–Agakov lower bound**: under the hypotheses of
`toReal_condMutualInfoRV_eq_add_integral_log_div`,
$\int \log(q(W, Y)(U) / p_0(W)(U))\,dP \le I_P(U; Y \mid W)$. -/
theorem integral_log_div_le_toReal_condMutualInfoRV {U : Ω → α} {Y : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) (μ₀ : Measure α) [SigmaFinite μ₀]
    {q : γ × β → α → ℝ} {p₀ : γ → α → ℝ}
    (hq : Measurable (Function.uncurry q)) (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)))
    (hp₀_eq : ∀ᵐ w ∂(P.map W),
      condDistrib U W P w = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ w u))
    (hfin : condMutualInfoRV U Y W P ≠ ∞)
    (hac : ∀ᵐ p ∂(P.map fun ω ↦ (W ω, Y ω)),
      condDistrib U (fun ω ↦ (W ω, Y ω)) P p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u))
    (hint : Integrable (fun ω ↦ Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω))) P) :
    ∫ ω, Real.log (q (W ω, Y ω) (U ω) / p₀ (W ω) (U ω)) ∂P ≤
      (condMutualInfoRV U Y W P).toReal := by
  rw [toReal_condMutualInfoRV_eq_add_integral_log_div hU hY hW μ₀ hq hp₀ hq_prob hp₀_eq
    hfin hac hint]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

end BarberAgakovConditional

section InteractionInformation

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [MeasurableSpace Ω]

/-- **Yeung's interaction information** of three random variables $A, B, C$ under a finite
measure $P$:
$I_P(A; B; C) = I_P(A; B) - I_P(A; B \mid C) \in \mathbb{R}$. -/
noncomputable def interactionInfoRV (A : Ω → α) (B : Ω → β) (C : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ :=
  (mutualInfoRV A B P).toReal - (condMutualInfoRV A B C P).toReal

/-- Definitional unfolding of `interactionInfoRV`. -/
theorem interactionInfoRV_def (A : Ω → α) (B : Ω → β) (C : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    interactionInfoRV A B C P =
      (mutualInfoRV A B P).toReal - (condMutualInfoRV A B C P).toReal := by
  rfl

/-- Symmetry of interaction information in its first two arguments:
$I_P(A; B; C) = I_P(B; A; C)$. -/
theorem interactionInfoRV_comm_left {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) :
    interactionInfoRV A B C P = interactionInfoRV B A C P := by
  rw [interactionInfoRV_def, interactionInfoRV_def, mutualInfoRV_comm hA hB,
    condMutualInfoRV_comm hA hB hC]

/-- Decomposition of real-valued mutual information into conditional mutual information plus
interaction information: $I_P(A; B) = I_P(A; B \mid C) + I_P(A; B; C)$. -/
theorem toReal_mutualInfoRV_eq_toReal_condMutualInfoRV_add_interactionInfoRV (A : Ω → α)
    (B : Ω → β) (C : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    (mutualInfoRV A B P).toReal =
      (condMutualInfoRV A B C P).toReal + interactionInfoRV A B C P := by
  rw [interactionInfoRV_def]
  ring

/-- Real-valued chain rule for mutual information when $I_P(A; (B, C)) < \infty$:
$I_P(A; (B, C)) = I_P(A; C) + I_P(A; B \mid C)$. -/
theorem toReal_mutualInfoRV_prod_right_eq_add {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hfin : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≠ ∞) :
    (mutualInfoRV A (fun ω ↦ (B ω, C ω)) P).toReal =
      (mutualInfoRV A C P).toReal + (condMutualInfoRV A B C P).toReal := by
  have hchain := mutualInfoRV_prod_right_eq_add hA hB hC
  rw [hchain] at hfin ⊢
  obtain ⟨hAC_fin, hABC_fin⟩ := ENNReal.add_ne_top.mp hfin
  exact ENNReal.toReal_add hAC_fin hABC_fin

/-- Three-term mutual-information expansion of Yeung's interaction information when
$I_P(A; (B, C)) < \infty$:
$I_P(A; B; C) = I_P(A; B) + I_P(A; C) - I_P(A; (B, C))$. -/
theorem interactionInfoRV_eq_add_sub_prod {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hfin : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≠ ∞) :
    interactionInfoRV A B C P =
      (mutualInfoRV A B P).toReal + (mutualInfoRV A C P).toReal -
        (mutualInfoRV A (fun ω ↦ (B ω, C ω)) P).toReal := by
  rw [interactionInfoRV_def, toReal_mutualInfoRV_prod_right_eq_add hA hB hC hfin]
  ring

/-- Symmetry of interaction information in its last two arguments when $I_P(A; (B, C)) < \infty$:
$I_P(A; B; C) = I_P(A; C; B)$. -/
theorem interactionInfoRV_comm_right [StandardBorelSpace γ] [Nonempty γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hfin : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≠ ∞) :
    interactionInfoRV A B C P = interactionInfoRV A C B P := by
  have hswap : mutualInfoRV A (fun ω ↦ (C ω, B ω)) P =
      mutualInfoRV A (fun ω ↦ (B ω, C ω)) P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le (X := A) (Y := fun ω ↦ (B ω, C ω)) (P := P)
        hA (hB.prodMk hC) measurable_id measurable_swap
    · exact mutualInfoRV_comp_le (X := A) (Y := fun ω ↦ (C ω, B ω)) (P := P)
        hA (hC.prodMk hB) measurable_id measurable_swap
  have hfin' : mutualInfoRV A (fun ω ↦ (C ω, B ω)) P ≠ ∞ := hswap ▸ hfin
  rw [interactionInfoRV_eq_add_sub_prod hA hB hC hfin,
    interactionInfoRV_eq_add_sub_prod hA hC hB hfin', hswap]
  ring

/-- Characterization of nonnegativity of interaction information under finiteness:
$0 \le I_P(A; B; C) \iff I_P(A; B \mid C) \le I_P(A; B)$. -/
theorem interactionInfoRV_nonneg_iff (A : Ω → α) (B : Ω → β) (C : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] (hAB : mutualInfoRV A B P ≠ ∞)
    (hABC : condMutualInfoRV A B C P ≠ ∞) :
    0 ≤ interactionInfoRV A B C P ↔ condMutualInfoRV A B C P ≤ mutualInfoRV A B P := by
  rw [interactionInfoRV_def, sub_nonneg, ENNReal.toReal_le_toReal hABC hAB]

/-- When $A$ is independent of $C$ (and both mutual informations are finite), conditioning on $C$
cannot decrease mutual information with $B$, so $I_P(A; B; C) \le 0$. -/
theorem interactionInfoRV_nonpos_of_indepFun {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hind : A ⟂ᵢ[P] C)
    (hAB : mutualInfoRV A B P ≠ ∞) (hABC : condMutualInfoRV A B C P ≠ ∞) :
    interactionInfoRV A B C P ≤ 0 := by
  have hle : mutualInfoRV A B P ≤ condMutualInfoRV A B C P :=
    mutualInfoRV_le_condMutualInfoRV_of_indepFun hA hB hC hind
  rw [interactionInfoRV_def, sub_nonpos]
  exact (ENNReal.toReal_le_toReal hAB hABC).mpr hle

/-- Along a Markov chain $A \text{---} B \text{---} C$ (expressed as $I_P(A; C \mid B) = 0$) with
$I_P(A; (B, C)) < \infty$, interaction information is nonnegative:
$0 \le I_P(A; B; C)$. -/
theorem interactionInfoRV_nonneg_of_condMutualInfoRV_eq_zero [StandardBorelSpace γ] [Nonempty γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hfin : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P ≠ ∞)
    (hmarkov : condMutualInfoRV A C B P = 0) :
    0 ≤ interactionInfoRV A B C P := by
  rw [interactionInfoRV_comm_right hA hB hC hfin, interactionInfoRV_def, hmarkov,
    ENNReal.toReal_zero, sub_zero]
  exact ENNReal.toReal_nonneg

/-- If $A$ is independent of $(B, C)$, then $I_P(A; B; C) = 0$. -/
theorem interactionInfoRV_eq_zero_of_indepFun {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hind : A ⟂ᵢ[P] fun ω ↦ (B ω, C ω)) :
    interactionInfoRV A B C P = 0 := by
  have hAB : A ⟂ᵢ[P] B := hind.comp measurable_id measurable_fst
  have h0 : mutualInfoRV A B P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hA hB).mpr hAB
  have h1 : condMutualInfoRV A B C P = 0 := condMutualInfoRV_eq_zero_of_indepFun hA hB hC hind
  rw [interactionInfoRV_def, h0, h1, ENNReal.toReal_zero, sub_self]

/-- **Strict negativity witness** on `Bool × Bool`: taking two independent uniform `Bool` coins
$A, B$ and their XOR $C = A \oplus B$ yields $I_P(A; B; C) = -\log 2 < 0$. -/
theorem exists_bool_interactionInfoRV_neg :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (A B C : Bool × Bool → Bool),
      Measurable A ∧ Measurable B ∧ Measurable C ∧
      interactionInfoRV A B C P = -Real.log 2 ∧
      interactionInfoRV A B C P < 0 := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let A : Bool × Bool → Bool := Prod.fst
  let B : Bool × Bool → Bool := Prod.snd
  let C : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hA : Measurable A := measurable_fst
  have hB : Measurable B := measurable_snd
  have hC : Measurable C := Measurable.of_discrete
  have hAB_map : P.map (fun ω ↦ (A ω, B ω)) = uniformBoolMeasure.prod uniformBoolMeasure := by
    exact Measure.map_id
  have hAB : mutualInfoRV A B P = 0 := by
    rw [mutualInfoRV_def, hAB_map, mutualInfo_prod]
  have hAC_map : P.map (fun ω ↦ (A ω, C ω)) = uniformBoolMeasure.prod uniformBoolMeasure := by
    refine Measure.ext_iff_singleton.mpr fun p ↦ ?_
    rcases p with ⟨a, c⟩
    have hpre : (fun ω : Bool × Bool ↦ (A ω, C ω)) ⁻¹' {(a, c)} = {(a, xor a c)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> cases a <;> cases c <;> simp [A, C]
    rw [Measure.map_apply (hA.prodMk hC) (measurableSet_singleton (a, c)), hpre,
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hAC : mutualInfoRV A C P = 0 := by
    rw [mutualInfoRV_def, hAC_map, mutualInfo_prod]
  have hρ_sing : ∀ q : Bool × (Bool × Bool),
      (P.map fun ω ↦ (A ω, (B ω, C ω))) {q} =
        if q.1 = xor q.2.1 q.2.2 then (4 : ℝ≥0∞)⁻¹ else 0 := by
    rintro ⟨a, b, c⟩
    rw [Measure.map_apply (hA.prodMk (hB.prodMk hC)) (measurableSet_singleton (a, (b, c)))]
    by_cases h : a = xor b c
    · have hpre : (fun ω : Bool × Bool ↦ (A ω, (B ω, C ω))) ⁻¹' {(a, (b, c))} = {(a, b)} := by
        ext ⟨x, y⟩
        cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> simp_all [A, B, C]
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)), hpre,
        ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
        uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    · have hpre : (fun ω : Bool × Bool ↦ (A ω, (B ω, C ω))) ⁻¹' {(a, (b, c))} = ∅ := by
        ext ⟨x, y⟩
        cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> simp_all [A, B, C]
      rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), hpre, measure_empty]
  have hρ_fst : (P.map fun ω ↦ (A ω, (B ω, C ω))).fst = uniformBoolMeasure := by
    rw [Measure.fst_map_prodMk hA (hB.prodMk hC), Measure.map_fst_prod, measure_univ, one_smul]
  have hBC_map : P.map (fun ω ↦ (B ω, C ω)) = uniformBoolMeasure.prod uniformBoolMeasure := by
    refine Measure.ext_iff_singleton.mpr fun p ↦ ?_
    rcases p with ⟨b, c⟩
    have hpre : (fun ω : Bool × Bool ↦ (B ω, C ω)) ⁻¹' {(b, c)} = {(xor b c, b)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> cases b <;> cases c <;> simp [B, C]
    rw [Measure.map_apply (hB.prodMk hC) (measurableSet_singleton (b, c)), hpre,
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hρ_snd : (P.map fun ω ↦ (A ω, (B ω, C ω))).snd =
      uniformBoolMeasure.prod uniformBoolMeasure := by
    rw [Measure.snd_map_prodMk hA (hB.prodMk hC)]
    exact hBC_map
  have hprod_sing : ∀ q : Bool × (Bool × Bool),
      ((P.map fun ω ↦ (A ω, (B ω, C ω))).fst.prod
        (P.map fun ω ↦ (A ω, (B ω, C ω))).snd) {q} = (8 : ℝ≥0∞)⁻¹ := by
    rintro ⟨a, b, c⟩
    rw [hρ_fst, hρ_snd, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp), ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hprod_ne : ∀ q : Bool × (Bool × Bool),
      ((P.map fun ω ↦ (A ω, (B ω, C ω))).fst.prod
        (P.map fun ω ↦ (A ω, (B ω, C ω))).snd) {q} ≠ 0 := by
    intro q
    rw [hprod_sing q]
    simp
  have hA_BC : mutualInfoRV A (fun ω ↦ (B ω, C ω)) P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real, hρ_sing, hprod_sing,
      measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    norm_num
    ring_nf
  have hABC : condMutualInfoRV A B C P = ENNReal.ofReal (Real.log 2) := by
    have hchain := mutualInfoRV_prod_right_eq_add (P := P)
      hA.aemeasurable hB.aemeasurable hC.aemeasurable
    rw [hA_BC, hAC, zero_add] at hchain
    exact hchain.symm
  have hinter : interactionInfoRV A B C P = -Real.log 2 := by
    rw [interactionInfoRV_def, hAB, hABC, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two), zero_sub]
  refine ⟨P, inferInstance, A, B, C, hA, hB, hC, hinter, ?_⟩
  rw [hinter, neg_lt_zero]
  exact Real.log_pos one_lt_two

/-- **Strict positivity witness** on `Bool`: taking a uniform coin $b$ and three identical
copies $A = B = C = \mathrm{id}$ yields $I_P(A; B; C) = \log 2 > 0$. -/
theorem exists_bool_interactionInfoRV_pos :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (A B C : Bool → Bool),
      Measurable A ∧ Measurable B ∧ Measurable C ∧
      interactionInfoRV A B C P = Real.log 2 ∧
      0 < interactionInfoRV A B C P := by
  let P : Measure Bool := uniformBoolMeasure
  let A : Bool → Bool := id
  let B : Bool → Bool := id
  let C : Bool → Bool := id
  have hA : Measurable A := measurable_id
  have hB : Measurable B := measurable_id
  have hC : Measurable C := measurable_id
  have hAB : mutualInfoRV A B P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def]
    change mutualInfo (uniformBoolMeasure.map fun b ↦ (b, b)) = ENNReal.ofReal (Real.log 2)
    rw [← diagonalBoolMeasure_def, mutualInfo_diagonalBoolMeasure]
  have hABC : condMutualInfoRV A B C P = 0 := by
    have hcomp := condMutualInfoRV_eq_zero_of_indepFun_of_comp
      (A := A) (B := C) (N := fun _ : Bool ↦ ()) (P := P)
      hA.aemeasurable hC.aemeasurable measurable_const.aemeasurable
      (g := Prod.fst) measurable_fst (indepFun_const_left () (fun ω ↦ (A ω, C ω)))
    simpa [B] using hcomp
  have hinter : interactionInfoRV A B C P = Real.log 2 := by
    rw [interactionInfoRV_def, hAB, hABC, ENNReal.toReal_zero, sub_zero,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  refine ⟨P, inferInstance, A, B, C, hA, hB, hC, hinter, ?_⟩
  rw [hinter]
  exact Real.log_pos one_lt_two

end InteractionInformation

end InformationTheory
