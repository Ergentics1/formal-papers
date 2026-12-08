/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.ConditionalDifferential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Kernel.Randomization

/-!
# Additive-Noise Channels, Translation Invariance of Differential Entropy, and Mutual Information

This module develops measure-preserving and Euclidean-isometry invariance of differential entropy,
the additive-noise Markov channel kernel `InformationTheory.addNoiseKernel`, and its exact
differential-entropy mutual-information decomposition, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Invariance of differential entropy**: invariance of `relDiffEntropy` under measurable
   embeddings and measure-preserving measurable equivalences, together with right/left Haar
   translation invariance, inversion/reflection invariance, and finite-dimensional linear-isometry
   invariance of `relDiffEntropy` and `multivariateDiffEntropy`.
2. **Additive-noise transition kernel**: `InformationTheory.addNoiseKernel` (`x ↦ ν.map (x + ·)`),
   its `s`-finite and Markov kernel instances, semi-direct product law `(μ.prod ν).map (x, x + n)`,
   output convolution law `addNoiseKernel ν ∘ₘ μ = μ ∗ ν`, and random-vector mutual-information
   identification for independent `X` and `N`.
3. **Differential-entropy mutual-information bridge**: `L²` closure of convolution, constant
   conditional differential entropy `condDiffEntropyReal`, finiteness of mutual information and
   output differential entropy, and the exact identities
   `(channelMutualInfo μ (addNoiseKernel ν)).toReal = (multivariateDiffEntropy (μ ∗ ν)).toReal -
   (multivariateDiffEntropy ν).toReal` (plus `EReal` and random-vector counterparts).
4. **Dirac and Gaussian evaluations**: vanishing mutual information for Dirac inputs and the closed
   form `(Fintype.card ι : ℝ) / 2 * Real.log 2` for independent standard multivariate Gaussians
   (evaluating to `Real.log 2` in dimension `2`).

## Main definitions

* `InformationTheory.addNoiseKernel`: additive-noise transition kernel `x ↦ ν.map (x + ·)` modeling
  `Y = x + N` with noise distribution `ν`.

## Main results

* `InformationTheory.relDiffEntropy_map_measurableEmbedding`,
  `InformationTheory.relDiffEntropy_map_equiv`,
  `InformationTheory.relDiffEntropy_map_add_const`,
  `InformationTheory.relDiffEntropy_map_const_add`,
  `InformationTheory.relDiffEntropy_map_neg`,
  `InformationTheory.relDiffEntropy_map_linearIsometryEquiv`,
  `InformationTheory.multivariateDiffEntropy_map_add_const`,
  `InformationTheory.multivariateDiffEntropy_map_const_add`,
  `InformationTheory.multivariateDiffEntropy_map_neg`,
  `InformationTheory.multivariateDiffEntropy_map_linearIsometryEquiv`: invariance of differential
  entropy under measurable embeddings, measure-preserving equivalences, group translations,
  reflections, and Euclidean linear isometries.
* `InformationTheory.addNoiseKernel_def`, `InformationTheory.addNoiseKernel_apply`,
  `InformationTheory.instIsSFiniteKernelAddNoiseKernel`,
  `InformationTheory.instIsMarkovKernelAddNoiseKernel`,
  `InformationTheory.compProd_addNoiseKernel`, `InformationTheory.comp_addNoiseKernel`,
  `InformationTheory.map_add_eq_compProd_addNoiseKernel`,
  `InformationTheory.mutualInfoRV_add_eq_channelMutualInfo`: fiber evaluation, kernel instances,
  convolution marginal, and joint-law factorization for `addNoiseKernel`.
* `InformationTheory.memLp_id_conv`, `InformationTheory.condDiffEntropyReal_addNoiseKernel`,
  `InformationTheory.channelMutualInfo_addNoiseKernel_ne_top`,
  `InformationTheory.toReal_channelMutualInfo_addNoiseKernel_eq_sub`,
  `InformationTheory.coe_channelMutualInfo_addNoiseKernel_eq_sub`,
  `InformationTheory.toReal_mutualInfoRV_add_eq_sub`: convolution square-integrability,
  conditional differential entropy evaluation, finiteness, and mutual-information decomposition
  for additive-noise channels.
* `InformationTheory.channelMutualInfo_dirac_addNoiseKernel`,
  `InformationTheory.toReal_channelMutualInfo_stdGaussian`,
  `InformationTheory.toReal_channelMutualInfo_stdGaussian_fin_two`: deterministic Dirac and
  standard multivariate Gaussian mutual-information evaluations.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN 978-3-030-61871-1.

## Tags

differential entropy, additive-noise channel, Markov kernel, mutual information, convolution
-/

public section

open MeasureTheory ProbabilityTheory
open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)
open scoped ENNReal

namespace InformationTheory

/-! ### 1. Measurable-Embedding, Translation, Reflection, and Isometry Invariance -/

section Invariance

/-- Differential entropy is invariant under pushing both measures forward along a
`MeasurableEmbedding`. -/
theorem relDiffEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    relDiffEntropy (m.map f) (μ.map f) = relDiffEntropy m μ := by
  have : SigmaFinite (m.map f) := hf.sigmaFinite_map
  have : SigmaFinite (μ.map f) := hf.sigmaFinite_map
  rw [relDiffEntropy_def, relDiffEntropy_def]
  congr 1
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Differential entropy is invariant under a measurable equivalence preserving the reference
measure. -/
theorem relDiffEntropy_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {m' : Measure Y} {μ : Measure X} [SigmaFinite m] [SigmaFinite μ]
    (e : X ≃ᵐ Y) (he : MeasurePreserving e m m') :
    relDiffEntropy m' (μ.map e) = relDiffEntropy m μ := by
  rw [← he.map_eq]
  exact relDiffEntropy_map_measurableEmbedding e.measurableEmbedding

/-- Right-translation invariance of differential entropy relative to any right-invariant
$\sigma$-finite measure `m`. -/
theorem relDiffEntropy_map_add_const {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] (m μ : Measure G) [SigmaFinite m] [SigmaFinite μ]
    [m.IsAddRightInvariant] (b : G) :
    relDiffEntropy m (μ.map (· + b)) = relDiffEntropy m μ :=
  relDiffEntropy_map_equiv (MeasurableEquiv.addRight b) (measurePreserving_add_right m b)

/-- Left-translation invariance of differential entropy relative to any left-invariant
$\sigma$-finite measure `m`. -/
theorem relDiffEntropy_map_const_add {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] (m μ : Measure G) [SigmaFinite m] [SigmaFinite μ]
    [m.IsAddLeftInvariant] (b : G) :
    relDiffEntropy m (μ.map (b + ·)) = relDiffEntropy m μ :=
  relDiffEntropy_map_equiv (MeasurableEquiv.addLeft b) (measurePreserving_add_left m b)

/-- Reflection invariance of differential entropy relative to any inversion-invariant
$\sigma$-finite measure `m`. -/
theorem relDiffEntropy_map_neg {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableNeg G] (m μ : Measure G) [SigmaFinite m] [SigmaFinite μ]
    [Measure.IsNegInvariant m] :
    relDiffEntropy m (μ.map Neg.neg) = relDiffEntropy m μ :=
  relDiffEntropy_map_equiv (MeasurableEquiv.neg G) (Measure.measurePreserving_neg m)

/-- Orthogonal / linear-isometry invariance of Lebesgue differential entropy between
finite-dimensional real inner-product spaces. -/
theorem relDiffEntropy_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [SigmaFinite μ] :
    relDiffEntropy volume (μ.map e) = relDiffEntropy volume μ :=
  relDiffEntropy_map_equiv e.toHomeomorph.toMeasurableEquiv e.measurePreserving

/-- Right-translation invariance of `multivariateDiffEntropy` on `EuclideanSpace ℝ ι`. -/
theorem multivariateDiffEntropy_map_add_const {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [SigmaFinite μ] (b : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (μ.map (· + b)) = multivariateDiffEntropy μ :=
  relDiffEntropy_map_add_const volume μ b

/-- Left-translation invariance of `multivariateDiffEntropy` on `EuclideanSpace ℝ ι`. -/
theorem multivariateDiffEntropy_map_const_add {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [SigmaFinite μ] (b : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (μ.map (b + ·)) = multivariateDiffEntropy μ :=
  relDiffEntropy_map_const_add volume μ b

/-- Reflection invariance of `multivariateDiffEntropy` on `EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem multivariateDiffEntropy_map_neg {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [SigmaFinite μ] :
    multivariateDiffEntropy (μ.map Neg.neg) = multivariateDiffEntropy μ :=
  relDiffEntropy_map_neg volume μ

/-- Linear-isometry invariance of `multivariateDiffEntropy` across finite Euclidean spaces. -/
theorem multivariateDiffEntropy_map_linearIsometryEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (μ : Measure (EuclideanSpace ℝ ι))
    [SigmaFinite μ] :
    multivariateDiffEntropy (μ.map e) = multivariateDiffEntropy μ :=
  relDiffEntropy_map_linearIsometryEquiv e μ

end Invariance

/-! ### 2. Additive-Noise Markov Kernel and Joint-Law Identification -/

section AddNoiseKernel

section

variable {E : Type*} [MeasurableSpace E] [Add E]

/-- Additive-noise transition kernel `x ↦ ν.map (x + ·)` modeling the additive vector channel
$Y = x + N$ with noise distribution `ν`. -/
@[expose] noncomputable def addNoiseKernel (ν : Measure E) : Kernel E E :=
  Kernel.map (Kernel.deterministic id measurable_id ×ₖ Kernel.const E ν)
    (fun p : E × E ↦ p.1 + p.2)

/-- Definitional unfolding of `addNoiseKernel`. -/
theorem addNoiseKernel_def (ν : Measure E) :
    addNoiseKernel ν =
      Kernel.map (Kernel.deterministic id measurable_id ×ₖ Kernel.const E ν)
        (fun p : E × E ↦ p.1 + p.2) :=
  rfl

/-- Applying `addNoiseKernel ν` at `x` yields the translated noise distribution
`ν.map (x + ·)` whenever `ν` is `s`-finite and addition is jointly measurable. -/
@[simp, grind =]
theorem addNoiseKernel_apply (ν : Measure E) [MeasurableAdd₂ E] [SFinite ν] (x : E) :
    addNoiseKernel ν x = ν.map (x + ·) := by
  rw [addNoiseKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- `addNoiseKernel ν` is unconditionally an `s`-finite kernel. -/
instance instIsSFiniteKernelAddNoiseKernel (ν : Measure E) :
    IsSFiniteKernel (addNoiseKernel ν) := by
  rw [addNoiseKernel_def]
  infer_instance

/-- `addNoiseKernel ν` is a Markov kernel whenever `ν` is a probability measure and addition is
jointly measurable. -/
instance instIsMarkovKernelAddNoiseKernel (ν : Measure E) [MeasurableAdd₂ E]
    [IsProbabilityMeasure ν] :
    IsMarkovKernel (addNoiseKernel ν) := by
  refine ⟨fun x ↦ ?_⟩
  rw [addNoiseKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add x).aemeasurable).mpr
    inferInstance

/-- Composition-product of an `s`-finite input measure `μ` with `addNoiseKernel ν` equals the
pushforward of `μ.prod ν` under `(x, n) ↦ (x, x + n)`. -/
theorem compProd_addNoiseKernel (μ ν : Measure E) [MeasurableAdd₂ E] [SFinite μ] [SFinite ν] :
    μ ⊗ₘ addNoiseKernel ν = (μ.prod ν).map (fun p : E × E ↦ (p.1, p.1 + p.2)) :=
  (Kernel.map_prod_eq_compProd_of_map (addNoiseKernel ν) ν (fun x y ↦ x + y) measurable_add
    fun x ↦ (addNoiseKernel_apply ν x).symm).symm

/-- For independent random vectors `X, N : Ω → E` under a finite measure `P`, the joint law of
`(X, X + N)` equals `(P.map X) ⊗ₘ addNoiseKernel (P.map N)`. -/
theorem map_add_eq_compProd_addNoiseKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableAdd₂ E] {X N : Ω → E} (hindep : IndepFun X N P)
    (hX : AEMeasurable X P) (hN : AEMeasurable N P) :
    P.map (fun ω ↦ (X ω, X ω + N ω)) = (P.map X) ⊗ₘ addNoiseKernel (P.map N) :=
  hindep.map_prodMk_eq_compProd_of_map hX ⟨hN, rfl⟩ (addNoiseKernel (P.map N))
    (fun x y ↦ x + y) measurable_add fun x ↦ (addNoiseKernel_apply (P.map N) x).symm

/-- The mutual information between an input random vector `X` and the additive output `X + N`
driven by an independent noise vector `N` equals `channelMutualInfo (P.map X) (addNoiseKernel
(P.map N))`. -/
theorem mutualInfoRV_add_eq_channelMutualInfo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableAdd₂ E] {X N : Ω → E} (hindep : IndepFun X N P)
    (hX : AEMeasurable X P) (hN : AEMeasurable N P) :
    mutualInfoRV X (fun ω ↦ X ω + N ω) P =
      channelMutualInfo (P.map X) (addNoiseKernel (P.map N)) := by
  rw [mutualInfoRV_def, channelMutualInfo_def, map_add_eq_compProd_addNoiseKernel hindep hX hN]

end

/-- Pushing an `s`-finite input measure `μ` through `addNoiseKernel ν` gives the measure
convolution `μ ∗ ν`. -/
@[simp, grind =]
theorem comp_addNoiseKernel {E : Type*} [MeasurableSpace E] [AddMonoid E] [MeasurableAdd₂ E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    addNoiseKernel ν ∘ₘ μ = μ ∗ ν := by
  rw [← Measure.snd_compProd, compProd_addNoiseKernel, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop), Measure.conv]
  rfl

end AddNoiseKernel

/-! ### 3. Differential-Entropy Mutual-Information Bridge for Additive-Noise Channels -/

section Bridge

/-- Convolution of two square-integrable probability measures on a second-countable measurable
normed additive group is square-integrable. -/
theorem memLp_id_conv {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    MemLp (id : E → E) 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ.comp_measurePreserving measurePreserving_fst).add
    (hν.comp_measurePreserving measurePreserving_snd)

variable {ι : Type*} [Fintype ι]

private lemma relDiffEntropy_addNoiseKernel_apply (ν : Measure (EuclideanSpace ℝ ι))
    [SigmaFinite ν] (x : EuclideanSpace ℝ ι) :
    relDiffEntropy volume (addNoiseKernel ν x) = multivariateDiffEntropy ν := by
  rw [addNoiseKernel_apply, ← multivariateDiffEntropy_def, multivariateDiffEntropy_map_const_add]

/-- Under any probability input `μ` on `EuclideanSpace ℝ ι`, the conditional differential entropy
of `addNoiseKernel ν` equals `(multivariateDiffEntropy ν).toReal`. -/
@[simp, grind =]
theorem condDiffEntropyReal_addNoiseKernel (μ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [SigmaFinite ν] :
    condDiffEntropyReal volume μ (addNoiseKernel ν) = (multivariateDiffEntropy ν).toReal :=
  condDiffEntropyReal_of_forall_eq fun x ↦
    congrArg EReal.toReal (relDiffEntropy_addNoiseKernel_apply ν x)

private lemma memLp_id_comp_addNoiseKernel
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ν) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (addNoiseKernel ν ∘ₘ μ) := by
  rw [comp_addNoiseKernel]
  exact memLp_id_conv hμ hν

private lemma ae_relDiffEntropy_addNoiseKernel_ne_bot
    (μ : Measure (EuclideanSpace ℝ ι)) {ν : Measure (EuclideanSpace ℝ ι)} [SigmaFinite ν]
    (hν_bot : multivariateDiffEntropy ν ≠ ⊥) :
    ∀ᵐ x ∂μ, relDiffEntropy volume (addNoiseKernel ν x) ≠ ⊥ :=
  ae_of_all _ fun x ↦ by
    rw [relDiffEntropy_addNoiseKernel_apply]
    exact hν_bot

private lemma integrable_toReal_relDiffEntropy_addNoiseKernel
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] [SigmaFinite ν] :
    Integrable (fun x ↦ (relDiffEntropy volume (addNoiseKernel ν x)).toReal) μ := by
  simp only [relDiffEntropy_addNoiseKernel_apply]
  exact integrable_const _

/-- Finiteness of channel mutual information and output differential entropy for additive-noise
channels on `EuclideanSpace ℝ ι`: whenever `μ` and `ν` are square-integrable probability measures
with `multivariateDiffEntropy ν ≠ ⊥`, the channel mutual information is finite (`≠ ∞`) and the
output differential entropy `multivariateDiffEntropy (μ ∗ ν)` is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem channelMutualInfo_addNoiseKernel_ne_top
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ν)
    (hν_bot : multivariateDiffEntropy ν ≠ ⊥) :
    channelMutualInfo μ (addNoiseKernel ν) ≠ ∞ ∧
      multivariateDiffEntropy (μ ∗ ν) ≠ ⊥ ∧
      multivariateDiffEntropy (μ ∗ ν) ≠ ⊤ := by
  have hres := mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot
    (memLp_id_comp_addNoiseKernel hμ hν)
    (ae_relDiffEntropy_addNoiseKernel_ne_bot μ hν_bot)
    (integrable_toReal_relDiffEntropy_addNoiseKernel μ ν)
  simpa only [channelMutualInfo_def, comp_addNoiseKernel, ← multivariateDiffEntropy_def] using
    hres

/-- **Differential-entropy formula for additive-noise channel mutual information** (`.toReal`):
under `MemLp id 2 μ`, `MemLp id 2 ν`, and `multivariateDiffEntropy ν ≠ ⊥`,
`(channelMutualInfo μ (addNoiseKernel ν)).toReal = (multivariateDiffEntropy (μ ∗ ν)).toReal -
(multivariateDiffEntropy ν).toReal`. -/
theorem toReal_channelMutualInfo_addNoiseKernel_eq_sub
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ν)
    (hν_bot : multivariateDiffEntropy ν ≠ ⊥) :
    (channelMutualInfo μ (addNoiseKernel ν)).toReal =
      (multivariateDiffEntropy (μ ∗ ν)).toReal - (multivariateDiffEntropy ν).toReal := by
  have hbr := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal
    (memLp_id_comp_addNoiseKernel hμ hν)
    (ae_relDiffEntropy_addNoiseKernel_ne_bot μ hν_bot)
    (integrable_toReal_relDiffEntropy_addNoiseKernel μ ν)
  simpa only [channelMutualInfo_def, comp_addNoiseKernel, ← multivariateDiffEntropy_def,
    condDiffEntropyReal_addNoiseKernel] using hbr

/-- **`EReal` differential-entropy formula for additive-noise channel mutual information**: under
`MemLp id 2 μ`, `MemLp id 2 ν`, and `multivariateDiffEntropy ν ≠ ⊥`,
`channelMutualInfo μ (addNoiseKernel ν)` equals
`multivariateDiffEntropy (μ ∗ ν) - multivariateDiffEntropy ν` in `EReal`. -/
theorem coe_channelMutualInfo_addNoiseKernel_eq_sub
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ν)
    (hν_bot : multivariateDiffEntropy ν ≠ ⊥) :
    ((channelMutualInfo μ (addNoiseKernel ν) : ℝ≥0∞) : EReal) =
      multivariateDiffEntropy (μ ∗ ν) - multivariateDiffEntropy ν := by
  obtain ⟨hmi_ne, hout_bot, hout_top⟩ :=
    channelMutualInfo_addNoiseKernel_ne_top hμ hν hν_bot
  have hν_top : multivariateDiffEntropy ν ≠ ⊤ := multivariateDiffEntropy_ne_top_of_memLp_two hν
  rw [← EReal.coe_ennreal_toReal hmi_ne,
    toReal_channelMutualInfo_addNoiseKernel_eq_sub hμ hν hν_bot,
    EReal.coe_sub, EReal.coe_toReal hout_top hout_bot, EReal.coe_toReal hν_top hν_bot]

/-- **Random-vector differential-entropy formula for additive-noise mutual information**: if
`X, N : Ω → EuclideanSpace ℝ ι` are independent square-integrable random vectors on a probability
space `P` and `multivariateDiffEntropy (P.map N) ≠ ⊥`, then `mutualInfoRV X (X + N) P` is finite,
`multivariateDiffEntropy (P.map (X + N))` is finite, and `(mutualInfoRV X (X + N) P).toReal =
(multivariateDiffEntropy (P.map (X + N))).toReal - (multivariateDiffEntropy (P.map N)).toReal`. -/
theorem toReal_mutualInfoRV_add_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X N P)
    (hX : MemLp X 2 P) (hN : MemLp N 2 P)
    (hN_bot : multivariateDiffEntropy (P.map N) ≠ ⊥) :
    mutualInfoRV X (fun ω ↦ X ω + N ω) P ≠ ∞ ∧
      multivariateDiffEntropy (P.map fun ω ↦ X ω + N ω) ≠ ⊥ ∧
      multivariateDiffEntropy (P.map fun ω ↦ X ω + N ω) ≠ ⊤ ∧
      (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal =
        (multivariateDiffEntropy (P.map fun ω ↦ X ω + N ω)).toReal -
          (multivariateDiffEntropy (P.map N)).toReal := by
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hN_meas : AEMeasurable N P := hN.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN_meas).mpr inferInstance
  have hX_mem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas).mpr hX
  have hN_mem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (P.map N) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hN_meas).mpr hN
  have hconv : P.map (fun ω ↦ X ω + N ω) = (P.map X) ∗ (P.map N) :=
    hindep.map_add_eq_map_conv_map₀ hX_meas hN_meas
  obtain ⟨hmi, hbot, htop⟩ :=
    channelMutualInfo_addNoiseKernel_ne_top hX_mem hN_mem hN_bot
  have hto := toReal_channelMutualInfo_addNoiseKernel_eq_sub hX_mem hN_mem hN_bot
  rw [← mutualInfoRV_add_eq_channelMutualInfo hindep hX_meas hN_meas] at hmi hto
  rw [← hconv] at hbot htop hto
  exact ⟨hmi, hbot, htop, hto⟩

end Bridge

/-! ### 4. Dirac and Standard Gaussian Evaluations -/

section Evaluation

/-- Deterministic (Dirac) input carries zero mutual information across any additive-noise
channel. -/
theorem channelMutualInfo_dirac_addNoiseKernel {E : Type*} [MeasurableSpace E] [Add E]
    [MeasurableAdd₂ E] (x : E) (ν : Measure E) [IsProbabilityMeasure ν] :
    channelMutualInfo (Measure.dirac x) (addNoiseKernel ν) = 0 :=
  channelMutualInfo_dirac x (addNoiseKernel ν)

/-- Standard isotropic Gaussian input and noise on `EuclideanSpace ℝ ι` yield mutual
information `(Fintype.card ι : ℝ) / 2 * Real.log 2`. -/
theorem toReal_channelMutualInfo_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (channelMutualInfo (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
      (addNoiseKernel (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1))).toReal =
      (Fintype.card ι : ℝ) / 2 * Real.log 2 := by
  let G : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  let G2 : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix ι ι ℝ))
  have hpd2 : ((2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef := posDef_smul_one two_pos
  have hconv : G ∗ G = G2 := by
    refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
    rw [charFun_conv, charFun_multivariateGaussian Matrix.PosSemidef.one ω,
      charFun_multivariateGaussian hpd2.posSemidef ω]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    push_cast
    ring
  have hbot : multivariateDiffEntropy G ≠ ⊥ := by
    rw [multivariateDiffEntropy_def, relDiffEntropy_multivariateGaussian_one 0]
    exact EReal.coe_ne_bot _
  rw [toReal_channelMutualInfo_addNoiseKernel_eq_sub IsGaussian.memLp_two_id
      IsGaussian.memLp_two_id hbot,
    hconv, multivariateDiffEntropy_def, multivariateDiffEntropy_def,
    toReal_relDiffEntropy_multivariateGaussian_smul_one 0 two_pos,
    toReal_relDiffEntropy_multivariateGaussian_one 0,
    Real.log_mul (by positivity) two_ne_zero]
  ring

/-- Bivariate standard Gaussian evaluation: independent `N(0, I₂)` input and noise on
`EuclideanSpace ℝ (Fin 2)` yield `I(X; X + N) = log 2`. -/
theorem toReal_channelMutualInfo_stdGaussian_fin_two :
    (channelMutualInfo (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (addNoiseKernel (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      Real.log 2 := by
  simpa using toReal_channelMutualInfo_stdGaussian (ι := Fin 2)

end Evaluation

end InformationTheory
