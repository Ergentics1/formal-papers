/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Pairwise KL Mutual Information Bounds and Verdú's Generalized Fano Inequality

This module establishes pairwise relative-entropy upper bounds on Markov channel mutual information
under uniform discrete inputs and derives Han–Verdú's generalized Fano estimation-error lower
bounds on arbitrary (possibly continuous or infinite-dimensional) observation spaces $\beta$,
proved unconditionally under standard Lean axioms:

1. **Pairwise KL channel mutual information bounds**:
   * `InformationTheory.channelMutualInfo_mul_sq_card_le_sum_klDiv`: extended-nonnegative-real
     bound $|\alpha|^2 I(\mu_{\mathrm{unif}}, \kappa) \le \sum_{x, x' \in \alpha}
     D(\kappa(x) \Vert \kappa(x'))$ without finiteness assumptions on pairwise divergences.
   * `InformationTheory.channelMutualInfo_le_average_klDiv` and
     `InformationTheory.channelMutualInfo_le_average_klDiv_of_uniform`: real-valued average
     pairwise KL upper bound
     $I(\mu_{\mathrm{unif}}, \kappa) \le \frac{1}{|\alpha|^2} \sum_{x, x'} D(\kappa(x) \Vert
     \kappa(x'))$, together with the pairwise diameter corollary
     `InformationTheory.channelMutualInfo_le_of_forall_klDiv_le`.
2. **Generalized Fano inequalities on general observation spaces**:
   * `InformationTheory.log_card_sub_average_klDiv_le_qaryEntropy`: sharp $q$-ary entropy
     generalized Fano bound $\log |\alpha| - \frac{1}{|\alpha|^2} \sum_{x, x'} D(\kappa(x) \Vert
     \kappa(x')) \le h_{|\alpha|}(p_e)$ for any measurable estimator $\hat{g} : \beta \to \alpha$.
   * `InformationTheory.verdu_average_fano_error_ge` and
     `InformationTheory.verdu_generalized_fano_error_ge`: explicit probability-of-error lower
     bounds $1 - \frac{\overline{D} + \log 2}{\log |\alpha|} \le p_e$ and
     $1 - \frac{D_{\max} + \log 2}{\log |\alpha|} \le p_e$ under uniform pairwise KL diameter
     $D(\kappa(x) \Vert \kappa(x')) \le D_{\max}$.
3. **Intended-domain non-vacuity benchmark**:
   * `InformationTheory.verdu_generalized_fano_fin_four_const_witness`: on
     $\alpha = \mathrm{Fin}\,4$ with zero KL diameter ($D_{\max} = 0$), every measurable estimator
     incurs error probability at least $1/2 > 0$.

## Main results

* `InformationTheory.channelMutualInfo_mul_sq_card_le_sum_klDiv`,
  `InformationTheory.channelMutualInfo_le_average_klDiv`,
  `InformationTheory.channelMutualInfo_le_average_klDiv_of_uniform`,
  `InformationTheory.channelMutualInfo_le_of_forall_klDiv_le`.
* `InformationTheory.log_card_sub_average_klDiv_le_qaryEntropy`,
  `InformationTheory.verdu_average_fano_error_ge`,
  `InformationTheory.verdu_generalized_fano_error_ge`.
* `InformationTheory.verdu_generalized_fano_fin_four_const_witness`.

## References

* T. S. Han and S. Verdú, *Generalizing the Fano inequality*, IEEE Transactions on Information
  Theory **40** (1994), 1247–1251, doi:10.1109/18.335943.
* B. Yu, *Assouad, Fano, and Le Cam*, Festschrift for Lucien Le Cam (1997), 423–435,
  doi:10.1007/978-1-4612-1880-7_29.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation* (2008), Springer,
  doi:10.1007/b13794.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.

## Tags

generalized Fano inequality, Kullback-Leibler divergence, channel mutual information,
data processing inequality, minimax lower bound
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### 1. Pairwise KL Upper Bounds on Uniform-Input Channel Mutual Information -/

private lemma average_klDiv_le_of_forall_le {γ δ : Type*} [Fintype γ] [MeasurableSpace δ]
    [Nonempty γ] (κ : γ → Measure δ) {D_max : ℝ}
    (hD_le : ∀ x x' : γ, (klDiv (κ x) (κ x')).toReal ≤ D_max) :
    (∑ x : γ, ∑ x' : γ, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card γ : ℝ) ^ 2) ≤ D_max := by
  have hsq_pos : (0 : ℝ) < (Fintype.card γ : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [div_le_iff₀ hsq_pos]
  calc ∑ x : γ, ∑ x' : γ, (klDiv (κ x) (κ x')).toReal
      ≤ ∑ _x : γ, ∑ _x' : γ, D_max :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ hD_le x x'
    _ = D_max * (Fintype.card γ : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

section AverageKLBound

variable {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β]

private lemma eq_uniformOfFinset_univ_of_forall_singleton {μ : Measure α}
    (hunif : ∀ x : α, μ {x} = (Fintype.card α : ℝ≥0∞)⁻¹) :
    μ = Measure.uniformOfFinset (Finset.univ : Finset α) := by
  classical
  ext s _
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext x; simp
  rw [hs, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hunif x, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
    Finset.card_univ]

private lemma isProbabilityMeasure_uniformOfFinset_univ [Nonempty α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- **Extended-real pairwise KL bound** on channel mutual information under the uniform input
distribution on a nonempty finite alphabet `α`:
`(|α| : ℝ≥0∞) ^ 2 * I(μ_unif, κ) ≤ ∑ x, ∑ x', D(κ x ‖ κ x')`. -/
theorem channelMutualInfo_mul_sq_card_le_sum_klDiv [Nonempty α] (κ : Kernel α β)
    [IsMarkovKernel κ] :
    (Fintype.card α : ℝ≥0∞) ^ 2 *
        channelMutualInfo (Measure.uniformOfFinset (Finset.univ : Finset α)) κ ≤
      ∑ x : α, ∑ x' : α, klDiv (κ x) (κ x') := by
  let μ_unif : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  let _ : IsProbabilityMeasure μ_unif := isProbabilityMeasure_uniformOfFinset_univ
  have hcard_ne_zero : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_ne_top : (Fintype.card α : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hpoint : ∀ x' : α,
      (Fintype.card α : ℝ≥0∞) * channelMutualInfo μ_unif κ ≤ ∑ x : α, klDiv (κ x) (κ x') := by
    intro x'
    have hdual := channelMutualInfo_le_lintegral_klDiv μ_unif κ (κ x')
    rw [lintegral_fintype] at hdual
    have hsum : (∑ x : α, klDiv (κ x) (κ x') * μ_unif {x}) =
        (∑ x : α, klDiv (κ x) (κ x')) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x), Finset.card_univ]
    calc (Fintype.card α : ℝ≥0∞) * channelMutualInfo μ_unif κ
        ≤ (Fintype.card α : ℝ≥0∞) *
            ((∑ x : α, klDiv (κ x) (κ x')) * (Fintype.card α : ℝ≥0∞)⁻¹) :=
          mul_le_mul_right (hdual.trans_eq hsum) _
      _ = (∑ x : α, klDiv (κ x) (κ x')) *
            ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
          rw [← mul_assoc, mul_comm (Fintype.card α : ℝ≥0∞), mul_assoc]
      _ = ∑ x : α, klDiv (κ x) (κ x') := by
          rw [ENNReal.mul_inv_cancel hcard_ne_zero hcard_ne_top, mul_one]
  calc (Fintype.card α : ℝ≥0∞) ^ 2 * channelMutualInfo μ_unif κ
      = ∑ _x' : α, (Fintype.card α : ℝ≥0∞) * channelMutualInfo μ_unif κ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ ∑ x' : α, ∑ x : α, klDiv (κ x) (κ x') := Finset.sum_le_sum fun x' _ ↦ hpoint x'
    _ = ∑ x : α, ∑ x' : α, klDiv (κ x) (κ x') := Finset.sum_comm

private lemma channelMutualInfo_uniformOfFinset_ne_top [Nonempty α] (κ : Kernel α β)
    [IsMarkovKernel κ] (hfin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞) :
    channelMutualInfo (Measure.uniformOfFinset (Finset.univ : Finset α)) κ ≠ ∞ := by
  let μ_unif : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  let _ : IsProbabilityMeasure μ_unif := isProbabilityMeasure_uniformOfFinset_univ
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hle := channelMutualInfo_le_lintegral_klDiv μ_unif κ (κ x₀)
  rw [lintegral_fintype] at hle
  have hsum_lt : (∑ x : α, klDiv (κ x) (κ x₀) * μ_unif {x}) < ∞ :=
    ENNReal.sum_lt_top.mpr fun x _ ↦
      ENNReal.mul_lt_top (hfin x x₀).lt_top (measure_lt_top μ_unif {x})
  exact (hle.trans_lt hsum_lt).ne

/-- **Average pairwise KL upper bound on channel mutual information**: for a Markov kernel
`κ : Kernel α β` on a nonempty finite alphabet `α` with pairwise finite KL divergences
`klDiv (κ x) (κ x') ≠ ∞`, the mutual information under the uniform input distribution
`Measure.uniformOfFinset Finset.univ` is at most the average pairwise KL divergence
`(∑ x, ∑ x', (klDiv (κ x) (κ x')).toReal) / |α| ^ 2`. -/
theorem channelMutualInfo_le_average_klDiv [Nonempty α] (κ : Kernel α β) [IsMarkovKernel κ]
    (hfin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞) :
    (channelMutualInfo (Measure.uniformOfFinset (Finset.univ : Finset α)) κ).toReal ≤
      (∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) := by
  let μ_unif : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  have hsq_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [le_div_iff₀ hsq_pos, mul_comm]
  have hsum_ne_top : (∑ x : α, ∑ x' : α, klDiv (κ x) (κ x')) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.sum_ne_top.mpr fun x' _ ↦ hfin x x'
  have hle := ENNReal.toReal_mono hsum_ne_top (channelMutualInfo_mul_sq_card_le_sum_klDiv κ)
  have hlhs : ((Fintype.card α : ℝ≥0∞) ^ 2 * channelMutualInfo μ_unif κ).toReal =
      (Fintype.card α : ℝ) ^ 2 * (channelMutualInfo μ_unif κ).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hsum_toReal : (∑ x : α, ∑ x' : α, klDiv (κ x) (κ x')).toReal =
      ∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal := by
    rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.sum_ne_top.mpr fun x' _ ↦ hfin x x']
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_sum fun x' _ ↦ hfin x x'
  rwa [hlhs, hsum_toReal] at hle

/-- Uniform-singleton form of `channelMutualInfo_le_average_klDiv` for any measure `μ` on `α`
assigning mass `(|α| : ℝ≥0∞)⁻¹` to each singleton. -/
theorem channelMutualInfo_le_average_klDiv_of_uniform [Nonempty α] {μ : Measure α}
    (hunif : ∀ x : α, μ {x} = (Fintype.card α : ℝ≥0∞)⁻¹) (κ : Kernel α β) [IsMarkovKernel κ]
    (hfin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞) :
    (channelMutualInfo μ κ).toReal ≤
      (∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) := by
  rw [eq_uniformOfFinset_univ_of_forall_singleton hunif]
  exact channelMutualInfo_le_average_klDiv κ hfin

/-- **Pairwise KL-diameter mutual information bound**: if `D(κ x ‖ κ x') ≤ D_max` (and `< ∞`) for
all `x, x' : α`, then `(channelMutualInfo μ κ).toReal ≤ D_max` for uniform `μ`. -/
theorem channelMutualInfo_le_of_forall_klDiv_le [Nonempty α] {μ : Measure α}
    (hunif : ∀ x : α, μ {x} = (Fintype.card α : ℝ≥0∞)⁻¹) (κ : Kernel α β) [IsMarkovKernel κ]
    {D_max : ℝ} (hD_le : ∀ x x' : α, (klDiv (κ x) (κ x')).toReal ≤ D_max)
    (hD_fin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞) :
    (channelMutualInfo μ κ).toReal ≤ D_max :=
  (channelMutualInfo_le_average_klDiv_of_uniform hunif κ hD_fin).trans
    (average_klDiv_le_of_forall_le (fun x ↦ κ x) hD_le)

end AverageKLBound

/-! ### 2. Verdú's Generalized Fano Inequality on Arbitrary Observation Spaces -/

private lemma isMarkovKernel_ofFunOfCountable {γ δ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [MeasurableSpace δ] (κ : γ → Measure δ)
    [∀ x, IsProbabilityMeasure (κ x)] :
    IsMarkovKernel (Kernel.ofFunOfCountable κ) :=
  ⟨fun x ↦ by change IsProbabilityMeasure (κ x); infer_instance⟩

private lemma inv_card_ne_one {γ : Type*} [Fintype γ] (hcard : 2 ≤ Fintype.card γ) :
    (Fintype.card γ : ℝ≥0∞)⁻¹ ≠ 1 := by
  rw [ne_eq, ENNReal.inv_eq_one]
  exact_mod_cast (by omega : Fintype.card γ ≠ 1)

section GeneralizedFano

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace β]

private lemma aemeasurable_of_uniform_singleton (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α}
    (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹) :
    AEMeasurable U P := by
  by_contra hnot
  have _ : Nonempty α := Measure.nonempty_of_not_aemeasurable hnot
  let x₀ : α := Classical.ofNonempty
  have hdirac : P.map U = Measure.dirac x₀ :=
    Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  have hx := hunif x₀
  rw [hdirac, Measure.dirac_apply' x₀ (measurableSet_singleton x₀),
    Set.indicator_of_mem (Set.mem_singleton x₀), Pi.one_apply] at hx
  exact inv_card_ne_one hcard hx.symm

private lemma aemeasurable_obs_of_joint_eq_compProd (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α}
    (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} {κ : α → Measure β} [∀ x, IsProbabilityMeasure (κ x)]
    (hjoint : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ) :
    AEMeasurable Y P := by
  let _ : IsMarkovKernel (Kernel.ofFunOfCountable κ) := isMarkovKernel_ofFunOfCountable κ
  have hUY : AEMeasurable (fun ω ↦ (U ω, Y ω)) P := by
    by_contra hnot
    have _ : Nonempty (α × β) := Measure.nonempty_of_not_aemeasurable hnot
    let z₀ : α × β := Classical.ofNonempty
    have hdirac : P.map (fun ω ↦ (U ω, Y ω)) = Measure.dirac z₀ :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
    have hfst : (P.map (fun ω ↦ (U ω, Y ω))).fst {z₀.1} = (P.map U) {z₀.1} := by
      rw [hjoint, Measure.fst_compProd]
    rw [hdirac, Measure.fst, Measure.map_apply measurable_fst (measurableSet_singleton z₀.1),
      Measure.dirac_apply' z₀ (measurable_fst (measurableSet_singleton z₀.1)),
      Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton z₀.1)), Pi.one_apply,
      hunif z₀.1] at hfst
    exact inv_card_ne_one hcard hfst.symm
  exact measurable_snd.comp_aemeasurable hUY

private lemma toReal_mutualInfoRV_comp_le_average_klDiv (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} {κ : α → Measure β} [∀ x, IsProbabilityMeasure (κ x)]
    (hjoint : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ)
    (hD_fin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞)
    {gHat : β → α} (hg : Measurable gHat) :
    AEMeasurable U P ∧ AEMeasurable (gHat ∘ Y) P ∧
      (mutualInfoRV U (gHat ∘ Y) P).toReal ≤
        (∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) := by
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hU : AEMeasurable U P := aemeasurable_of_uniform_singleton hcard hunif
  have hY : AEMeasurable Y P := aemeasurable_obs_of_joint_eq_compProd hcard hunif hjoint
  have hUhat : AEMeasurable (gHat ∘ Y) P := hg.comp_aemeasurable hY
  let κK : Kernel α β := Kernel.ofFunOfCountable κ
  let _ : IsMarkovKernel κK := isMarkovKernel_ofFunOfCountable κ
  have hI_eq : mutualInfoRV U Y P = channelMutualInfo (P.map U) κK := by
    rw [mutualInfoRV_def, hjoint, ← channelMutualInfo_def]
  have hI_ne_top : mutualInfoRV U Y P ≠ ∞ := by
    rw [hI_eq, eq_uniformOfFinset_univ_of_forall_singleton hunif]
    exact channelMutualInfo_uniformOfFinset_ne_top κK hD_fin
  have hcomp : mutualInfoRV U (gHat ∘ Y) P ≤ mutualInfoRV U Y P := by
    simpa only [Function.id_comp] using mutualInfoRV_comp_le hU hY measurable_id hg
  refine ⟨hU, hUhat, (ENNReal.toReal_mono hI_ne_top hcomp).trans ?_⟩
  rw [hI_eq]
  exact channelMutualInfo_le_average_klDiv_of_uniform hunif κK hD_fin

/-- **Generalized $q$-ary Fano inequality via average pairwise KL divergence** (Han–Verdú 1994):
for a uniform signal `U : Ω → α` (`2 ≤ |α|`), observation `Y : Ω → β` into an arbitrary measurable
space `β` with conditional laws `κ : α → Measure β` (`P.map (U, Y) = (P.map U) ⊗ₘ κ`), and any
measurable estimator `gHat : β → α`,
`log |α| - (∑ x, ∑ x', D(κ x ‖ κ x')) / |α| ^ 2 ≤ qaryEntropy |α| (P(gHat(Y) ≠ U))`. -/
theorem log_card_sub_average_klDiv_le_qaryEntropy (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} {κ : α → Measure β} [∀ x, IsProbabilityMeasure (κ x)]
    (hjoint : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ)
    (hD_fin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞)
    {gHat : β → α} (hg : Measurable gHat) :
    Real.log (Fintype.card α) -
        (∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) ≤
      Real.qaryEntropy (Fintype.card α) (P.real {ω | gHat (Y ω) ≠ U ω}) := by
  obtain ⟨hU, hUhat, hdpi⟩ :=
    toReal_mutualInfoRV_comp_le_average_klDiv hcard hunif hjoint hD_fin hg
  have hfano := log_card_sub_toReal_mutualInfoRV_le_qaryEntropy hcard hU hUhat hunif measurable_id
  simp only [id_eq, Function.comp_apply] at hfano
  linarith

/-- **Average-KL generalized Fano error lower bound** (Han–Verdú 1994): for uniform `U : Ω → α`
(`2 ≤ |α|`), conditional channel laws `κ : α → Measure β`, and any measurable estimator
`gHat : β → α`,
`1 - ((∑ x, ∑ x', D(κ x ‖ κ x')) / |α|^2 + log 2) / log |α| ≤ P.real {ω | gHat (Y ω) ≠ U ω}`. -/
theorem verdu_average_fano_error_ge (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} {κ : α → Measure β} [∀ x, IsProbabilityMeasure (κ x)]
    (hjoint : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ)
    (hD_fin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞)
    {gHat : β → α} (hg : Measurable gHat) :
    1 - ((∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) +
          Real.log 2) / Real.log (Fintype.card α) ≤
      P.real {ω | gHat (Y ω) ≠ U ω} := by
  obtain ⟨hU, hUhat, hdpi⟩ :=
    toReal_mutualInfoRV_comp_le_average_klDiv hcard hunif hjoint hD_fin hg
  have hent_U : shannonEntropyRVReal U P = Real.log (Fintype.card α) := by
    rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (P.map U)).2 hunif]
  have hmi_id := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hUhat
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error hcard hU hUhat measurable_id
  simp only [id_eq, Function.comp_apply] at hfano
  set pe : ℝ := P.real {ω | gHat (Y ω) ≠ U ω}
  have hq_ge : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (Fintype.card α) := Real.log_pos (by linarith)
  have hlog_mono : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul_le : pe * Real.log ((Fintype.card α : ℝ) - 1) ≤ pe * Real.log (Fintype.card α) :=
    mul_le_mul_of_nonneg_left hlog_mono measureReal_nonneg
  have hlin : Real.log (Fintype.card α) -
      ((∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) +
        Real.log 2) ≤ pe * Real.log (Fintype.card α) := by
    linarith
  rw [one_sub_div hlog_pos.ne', div_le_iff₀ hlog_pos]
  exact hlin

/-- **Verdú's Generalized Fano Inequality** (Han–Verdú 1994): if `U : Ω → α` is uniformly
distributed on a finite alphabet `α` with `2 ≤ |α|`, `Y : Ω → β` has conditional channel laws
`κ : α → Measure β` (`P.map (U, Y) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ`) whose pairwise KL
divergences satisfy `(klDiv (κ x) (κ x')).toReal ≤ D_max` and `klDiv (κ x) (κ x') ≠ ∞`, then every
measurable estimator `gHat : β → α` incurs error probability
`1 - (D_max + log 2) / log |α| ≤ P.real {ω | gHat (Y ω) ≠ U ω}`. -/
theorem verdu_generalized_fano_error_ge (hcard : 2 ≤ Fintype.card α)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hunif : ∀ x : α, (P.map U) {x} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {Y : Ω → β} {κ : α → Measure β} [∀ x, IsProbabilityMeasure (κ x)]
    (hjoint : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U) ⊗ₘ Kernel.ofFunOfCountable κ)
    {D_max : ℝ} (hD_le : ∀ x x' : α, (klDiv (κ x) (κ x')).toReal ≤ D_max)
    (hD_fin : ∀ x x' : α, klDiv (κ x) (κ x') ≠ ∞)
    {gHat : β → α} (hg : Measurable gHat) :
    1 - (D_max + Real.log 2) / Real.log (Fintype.card α) ≤
      P.real {ω | gHat (Y ω) ≠ U ω} := by
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hq_ge : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (Fintype.card α) := Real.log_pos (by linarith)
  have havg_le := average_klDiv_le_of_forall_le κ hD_le
  have hstep : 1 - (D_max + Real.log 2) / Real.log (Fintype.card α) ≤
      1 - ((∑ x : α, ∑ x' : α, (klDiv (κ x) (κ x')).toReal) / ((Fintype.card α : ℝ) ^ 2) +
        Real.log 2) / Real.log (Fintype.card α) := by
    gcongr
  exact hstep.trans (verdu_average_fano_error_ge hcard hunif hjoint hD_fin hg)

end GeneralizedFano

/-! ### 3. Non-Vacuity Witness on `Fin 4` with Continuous Real Observations -/

/-- **Non-vacuity witness for `verdu_generalized_fano_error_ge`**: on `α = Fin 4` (`|α| = 4`) with
any probability measure `ν` on `ℝ` (e.g. standard Gaussian) and uninformative constant channel
`κ _ = ν` (`D_max = 0`), every measurable estimator `gHat : ℝ → Fin 4` incurs error probability at
least `1 / 2 > 0`. -/
theorem verdu_generalized_fano_fin_four_const_witness (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {gHat : ℝ → Fin 4} (hg : Measurable gHat) :
    (1 / 2 : ℝ) ≤
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))).prod ν).real
        {ω : Fin 4 × ℝ | gHat ω.2 ≠ ω.1} := by
  let μ₄ : Measure (Fin 4) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))
  let _ : IsProbabilityMeasure μ₄ := isProbabilityMeasure_uniformOfFinset_univ
  let P : Measure (Fin 4 × ℝ) := μ₄.prod ν
  have hunif : ∀ x : Fin 4, (P.map Prod.fst) {x} = (Fintype.card (Fin 4) : ℝ≥0∞)⁻¹ := by
    intro x
    rw [Measure.map_fst_prod, measure_univ, one_smul,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hjoint : P.map (fun ω : Fin 4 × ℝ ↦ (ω.1, ω.2)) =
      (P.map Prod.fst) ⊗ₘ Kernel.ofFunOfCountable (fun _ : Fin 4 ↦ ν) := by
    have hmap_id : P.map (fun ω : Fin 4 × ℝ ↦ (ω.1, ω.2)) = P := Measure.map_id
    have hfst : P.map Prod.fst = μ₄ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hkern : Kernel.ofFunOfCountable (fun _ : Fin 4 ↦ ν) = Kernel.const (Fin 4) ν := by
      ext x s _; rfl
    rw [hmap_id, hfst, hkern, Measure.compProd_const]
  have hbound := verdu_generalized_fano_error_ge (α := Fin 4) (β := ℝ)
    (by decide : 2 ≤ Fintype.card (Fin 4)) (P := P) hunif
    (κ := fun _ : Fin 4 ↦ ν) hjoint
    (D_max := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hg
  have hhalf : (1 / 2 : ℝ) = 1 - (0 + Real.log 2) / Real.log (Fintype.card (Fin 4)) := by
    have h4 : (Fintype.card (Fin 4) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [h4, Real.log_pow, zero_add]
    push_cast
    field_simp [hlog2]
    ring
  rwa [← hhalf] at hbound

end InformationTheory
