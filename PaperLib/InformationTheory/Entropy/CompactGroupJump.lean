/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy-Jump Lower Bound Function, Base Cases, and Explicit Haar Differential Entropies

This module defines the quintic rational entropy-jump lower bound function
`PaperLib.InformationTheory.gavalakisJumpBound` used in quantitative convolution entropy-jump
inequalities on compact abelian groups, proves its monotonicity and polynomial bounds, establishes
unconditional Haar-reference and subsingleton base cases, and computes explicit normalized Haar
measures, Kullback–Leibler divergences, and Haar differential entropies for Dirac measures on
finite discrete groups (including `ZMod 2`) and for Dirac and uniform closed-ball measures on
`AddCircle (1 : ℝ)` (under standard Lean axioms).

## Main definitions

- `PaperLib.InformationTheory.gavalakisJumpBound`: the quintic rational entropy-jump lower bound
  function `ψ : ℝ → ℝ`.

## Main results

- `PaperLib.InformationTheory.gavalakisJumpBound_nonneg`,
  `PaperLib.InformationTheory.gavalakisJumpBound_antitoneOn`,
  `PaperLib.InformationTheory.min_pow_five_div_le_gavalakisJumpBound`,
  `PaperLib.InformationTheory.gavalakisJumpBound_le_neg_div_two`,
  `PaperLib.InformationTheory.gavalakisJumpBound_pos_of_neg`: monotonicity, positivity, and
  quintic lower/upper bounds for `gavalakisJumpBound`.
- `PaperLib.InformationTheory.eq_addHaarProbMeasure_of_subsingleton`,
  `PaperLib.InformationTheory.haarDiffEntropy_of_subsingleton`,
  `PaperLib.InformationTheory.gavalakis_entropy_jump_haar_left`,
  `PaperLib.InformationTheory.gavalakis_entropy_jump_haar_right`,
  `PaperLib.InformationTheory.gavalakis_entropy_jump_subsingleton`: unconditional Haar-factor and
  subsingleton base cases under standard Lean axioms.
- `PaperLib.InformationTheory.addHaarProbMeasure_eq_inv_card_smul_count`,
  `PaperLib.InformationTheory.haarDiffEntropy_dirac_of_fintype`,
  `PaperLib.InformationTheory.klDiv_dirac_addHaarProbMeasure_of_fintype`,
  `PaperLib.InformationTheory.addHaarProbMeasure_zmod_two`,
  `PaperLib.InformationTheory.haarDiffEntropy_dirac_zmod_two`,
  `PaperLib.InformationTheory.klDiv_dirac_addHaarProbMeasure_zmod_two`: explicit normalized Haar
  measure, Kullback–Leibler divergence, and Haar differential entropy formulas for Dirac measures
  on finite discrete compact additive groups and `ZMod 2`.
- `PaperLib.InformationTheory.klDiv_dirac_eq_top_of_measure_singleton_zero`,
  `PaperLib.InformationTheory.haarDiffEntropy_dirac_eq_bot_of_addHaarProbMeasure_singleton_zero`,
  `PaperLib.InformationTheory.addHaarProbMeasure_addCircle_one_singleton`,
  `PaperLib.InformationTheory.klDiv_dirac_addHaarProbMeasure_addCircle_one`,
  `PaperLib.InformationTheory.haarDiffEntropy_dirac_addCircle_one`,
  `PaperLib.InformationTheory.isProbabilityMeasure_withDensity_closedBall_addCircle_one`,
  `PaperLib.InformationTheory.haarDiffEntropy_withDensity_closedBall_addCircle_one`,
  `PaperLib.InformationTheory.klDiv_withDensity_closedBall_addCircle_one`: explicit Dirac and
  uniform closed-ball entropy and relative-entropy formulas on `AddCircle (1 : ℝ)`.
- `PaperLib.InformationTheory.haarDiffEntropy_dirac_conv_lt_jumpBound_of_fintype`,
  `PaperLib.InformationTheory.haarDiffEntropy_dirac_conv_lt_jumpBound_zmod_two`,
  `PaperLib.InformationTheory.not_haarDiffEntropy_dirac_lt_conv_dirac`,
  `PaperLib.InformationTheory.not_haarDiffEntropy_dirac_lt_conv_dirac_addCircle_one`,
  `PaperLib.InformationTheory.haarDiffEntropy_conv_sub_avg_eq_top_of_klDiv_eq_top`,
  `PaperLib.InformationTheory.haarDiffEntropy_conv_dirac_sub_avg_eq_top`,
  `PaperLib.InformationTheory.haarDiffEntropy_conv_dirac_sub_max_lt_jumpBound`:
  unconditional sharpness results showing necessity of connectedness (on finite discrete groups),
  necessity of finite relative entropy for strict self-convolution entropy growth (via `δ_0 ∗ δ_0`
  when `μ_G {0} = 0`, including `AddCircle (1 : ℝ)`), the exact `EReal` `+∞` average-form jump
  when one factor has finite and the other infinite relative entropy, and failure of replacing the
  average `(h_G(P₁) + h_G(P₂)) / 2` by `max (h_G(P₁)) (h_G(P₂))`.

## References

- T. Tao, *Sumset and inverse sumset theory for Shannon entropy*, Combin. Probab. Comput. **19**
  (2010), 603–639, doi:10.1017/s0963548309990642.
- B. M. Kloss, *Probability distributions on bicompact topological groups*, Theory Probab. Appl.
  **4** (1959), 237–270, doi:10.1137/1104026.
- M. Madiman, *On the entropy of sums*, IEEE Information Theory Workshop (2008), 303–307,
  doi:10.1109/itw.2008.4578674.
- L. Wang and M. Madiman, *Beyond the entropy power inequality, via rearrangements*, IEEE Trans.
  Inform. Theory **60** (2014), no. 9, 5116–5137, doi:10.1109/TIT.2014.2338852.

## Tags

compact group, Haar measure, differential entropy, entropy jump, convolution
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section JumpBound

private noncomputable def gavalakisJumpAux (t : ℝ) : ℝ :=
  (t ^ 5 - 4 * t ^ 6) / (16 + 8 * t ^ 4)

private lemma gavalakisJumpAux_neg (x : ℝ) :
    gavalakisJumpAux (-x) = (-x ^ 5 - 4 * x ^ 6) / (16 + 8 * x ^ 4) := by
  unfold gavalakisJumpAux
  ring

private lemma gavalakisJumpAux_denom_pos (t : ℝ) : 0 < 16 + 8 * t ^ 4 := by
  positivity

private lemma gavalakisJumpAux_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8) :
    0 ≤ gavalakisJumpAux t := by
  unfold gavalakisJumpAux
  refine div_nonneg ?_ (gavalakisJumpAux_denom_pos t).le
  have h1 : t ^ 5 - 4 * t ^ 6 = t ^ 5 * (1 - 4 * t) := by ring
  rw [h1]
  have h2 : 0 ≤ 1 - 4 * t := by linarith
  positivity

private lemma gavalakisJumpAux_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ 1 / 8) :
    gavalakisJumpAux t₁ ≤ gavalakisJumpAux t₂ := by
  unfold gavalakisJumpAux
  rw [div_le_div_iff₀ (gavalakisJumpAux_denom_pos t₁) (gavalakisJumpAux_denom_pos t₂),
    ← sub_nonneg]
  have hdiff :
      (t₂ ^ 5 - 4 * t₂ ^ 6) * (16 + 8 * t₁ ^ 4) -
        (t₁ ^ 5 - 4 * t₁ ^ 6) * (16 + 8 * t₂ ^ 4) =
      (t₂ - t₁) * (16 * (1 - 4 * t₁) *
        (t₁ ^ 4 + t₁ ^ 3 * t₂ + t₁ ^ 2 * t₂ ^ 2 + t₁ * t₂ ^ 3) +
        t₂ ^ 4 * (16 + 8 * t₁ ^ 4) * (1 - 4 * t₁ - 4 * t₂)) := by
    ring
  rw [hdiff]
  have ht₂0 : 0 ≤ t₂ := le_trans ht₁ h12
  have ha : 0 ≤ 1 - 4 * t₁ := by linarith
  have hb : 0 ≤ 1 - 4 * t₁ - 4 * t₂ := by linarith
  exact mul_nonneg (sub_nonneg.mpr h12)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) (by positivity))
      (mul_nonneg (by positivity) hb))

private lemma gavalakisJumpAux_ge_pow_five_div {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8) :
    t ^ 5 / 33 ≤ gavalakisJumpAux t := by
  unfold gavalakisJumpAux
  rw [div_le_div_iff₀ (by norm_num) (gavalakisJumpAux_denom_pos t)]
  have ht4 : t ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht8 4
  have hden : 16 + 8 * t ^ 4 ≤ 33 / 2 := by linarith
  have hnum1 : t ^ 5 * (1 / 2) ≤ t ^ 5 - 4 * t ^ 6 := by
    have hrem : 0 ≤ t ^ 5 * (1 / 2 - 4 * t) := mul_nonneg (pow_nonneg ht0 5) (by linarith)
    linarith
  have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
  calc t ^ 5 * (16 + 8 * t ^ 4)
      ≤ t ^ 5 * (33 / 2) := mul_le_mul_of_nonneg_left hden ht5
    _ = (t ^ 5 * (1 / 2)) * 33 := by ring
    _ ≤ (t ^ 5 - 4 * t ^ 6) * 33 := mul_le_mul_of_nonneg_right hnum1 (by norm_num)

private lemma gavalakisJumpAux_le_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8) :
    gavalakisJumpAux t ≤ t / 2 := by
  unfold gavalakisJumpAux
  rw [div_le_div_iff₀ (gavalakisJumpAux_denom_pos t) (by norm_num)]
  have ht5_le : t ^ 5 ≤ t := by
    have hpow : t ^ 4 ≤ 1 := pow_le_one₀ ht0 (by linarith)
    calc t ^ 5 = t * t ^ 4 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hpow ht0
      _ = t := mul_one t
  have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
  have h1 : (t ^ 5 - 4 * t ^ 6) * 2 ≤ t * 16 := by linarith [ht5_le, ht6]
  have h2 : t * 16 ≤ t * (16 + 8 * t ^ 4) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ht0
  exact h1.trans h2

/-- The quintic rational entropy-jump lower bound function `ψ : ℝ → ℝ` on compact groups. -/
@[expose]
noncomputable def gavalakisJumpBound (x : ℝ) : ℝ :=
  if x > 0 then 0
  else if x ≥ -1 / 8 then (-x ^ 5 - 4 * x ^ 6) / (16 + 8 * x ^ 4)
  else 1 / 1048704

private lemma gavalakisJumpBound_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    gavalakisJumpBound x = gavalakisJumpAux (min (-x) (1 / 8)) := by
  unfold gavalakisJumpBound
  by_cases hge : x ≥ -1 / 8
  · have hmin : min (-x) (1 / 8) = -x := min_eq_left (by linarith)
    rw [hmin, gavalakisJumpAux_neg]
    split_ifs <;> linarith
  · have hmin : min (-x) (1 / 8) = 1 / 8 := min_eq_right (by linarith)
    have hval : gavalakisJumpAux (1 / 8) = 1 / 1048704 := by
      unfold gavalakisJumpAux; norm_num
    rw [hmin, hval]
    split_ifs <;> linarith

/-- Definitional unfolding of `PaperLib.InformationTheory.gavalakisJumpBound`. -/
theorem gavalakisJumpBound_def (x : ℝ) :
    gavalakisJumpBound x =
      if x > 0 then 0
      else if x ≥ -1 / 8 then (-x ^ 5 - 4 * x ^ 6) / (16 + 8 * x ^ 4)
      else (-(-1 / 8 : ℝ) ^ 5 - 4 * (-1 / 8 : ℝ) ^ 6) / (16 + 8 * (-1 / 8 : ℝ) ^ 4) := by
  unfold gavalakisJumpBound
  norm_num

/-- `gavalakisJumpBound` vanishes for positive arguments. -/
@[simp]
theorem gavalakisJumpBound_of_pos {x : ℝ} (hx : 0 < x) : gavalakisJumpBound x = 0 := by
  unfold gavalakisJumpBound
  split_ifs with h
  · rfl
  · linarith

/-- `gavalakisJumpBound` vanishes at zero. -/
@[simp]
theorem gavalakisJumpBound_zero : gavalakisJumpBound 0 = 0 := by
  unfold gavalakisJumpBound
  norm_num

/-- Exact value of `gavalakisJumpBound` at `-1 / 8`. -/
theorem gavalakisJumpBound_neg_one_div_eight :
    gavalakisJumpBound (-1 / 8) = 1 / 1048704 := by
  unfold gavalakisJumpBound
  norm_num

/-- `gavalakisJumpBound` is constant and equal to `1 / 1048704` on `(-∞, -1 / 8]`. -/
theorem gavalakisJumpBound_of_le_neg_one_div_eight {x : ℝ} (hx : x ≤ -1 / 8) :
    gavalakisJumpBound x = 1 / 1048704 := by
  unfold gavalakisJumpBound
  split_ifs with h1 h2
  · linarith
  · have hxeq : x = -1 / 8 := le_antisymm hx h2
    rw [hxeq]
    norm_num
  · rfl

/-- `gavalakisJumpBound` is everywhere nonnegative. -/
theorem gavalakisJumpBound_nonneg (x : ℝ) : 0 ≤ gavalakisJumpBound x := by
  by_cases hx : x ≤ 0
  · rw [gavalakisJumpBound_of_le_zero hx]
    exact gavalakisJumpAux_nonneg (le_min (by linarith) (by norm_num)) (min_le_right _ _)
  · rw [gavalakisJumpBound_of_pos (not_le.mp hx)]

/-- `gavalakisJumpBound` is antitone on `(-∞, 0]`. -/
theorem gavalakisJumpBound_antitoneOn : AntitoneOn gavalakisJumpBound (Set.Iic 0) := by
  intro x₁ hx₁ x₂ hx₂ h12
  rw [Set.mem_Iic] at hx₁ hx₂
  rw [gavalakisJumpBound_of_le_zero hx₁, gavalakisJumpBound_of_le_zero hx₂]
  exact gavalakisJumpAux_mono (le_min (by linarith) (by norm_num))
    (min_le_min_right _ (by linarith)) (min_le_right _ _)

/-- Quintic lower bound `gavalakisJumpBound x ≥ min (-x) (1 / 8) ^ 5 / 33` for all `x ≤ 0`. -/
theorem min_pow_five_div_le_gavalakisJumpBound {x : ℝ} (hx : x ≤ 0) :
    (min (-x) (1 / 8)) ^ 5 / 33 ≤ gavalakisJumpBound x := by
  rw [gavalakisJumpBound_of_le_zero hx]
  exact gavalakisJumpAux_ge_pow_five_div
    (le_min (by linarith) (by norm_num)) (min_le_right _ _)

/-- Upper bound `gavalakisJumpBound x ≤ -x / 2` for all `x ≤ 0`. -/
theorem gavalakisJumpBound_le_neg_div_two {x : ℝ} (hx : x ≤ 0) :
    gavalakisJumpBound x ≤ -x / 2 := by
  rw [gavalakisJumpBound_of_le_zero hx]
  have h1 := gavalakisJumpAux_le_div_two (t := min (-x) (1 / 8))
    (le_min (by linarith) (by norm_num)) (min_le_right _ _)
  have h2 : min (-x) (1 / 8) ≤ -x := min_le_left _ _
  linarith

/-- `gavalakisJumpBound` is strictly positive for all negative arguments. -/
theorem gavalakisJumpBound_pos_of_neg {x : ℝ} (hx : x < 0) : 0 < gavalakisJumpBound x := by
  have hmin_pos : 0 < min (-x) (1 / 8) :=
    lt_min (a := 0) (b := -x) (c := 1 / 8) (neg_pos.mpr hx) (by norm_num)
  exact lt_of_lt_of_le (div_pos (pow_pos hmin_pos 5) (by norm_num : (0 : ℝ) < 33))
    (min_pow_five_div_le_gavalakisJumpBound hx.le)

end JumpBound

section UnconditionalBaseCases

/-- On a subsingleton compact additive topological group, every Borel probability measure equals
normalized Haar probability measure. -/
theorem eq_addHaarProbMeasure_of_subsingleton
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Subsingleton G]
    (P : Measure G) [IsProbabilityMeasure P] :
    P = Measure.addHaarProbMeasure G := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [huniv]
    simp

/-- On a subsingleton compact additive topological group, every Borel probability measure has zero
normalized Haar differential entropy. -/
theorem haarDiffEntropy_of_subsingleton
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Subsingleton G]
    (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P = 0 := by
  rw [eq_addHaarProbMeasure_of_subsingleton P, haarDiffEntropy_addHaarProbMeasure]

/-- **Unconditional Haar-reference base case (left factor)**: when `P₁` is normalized Haar measure
on any compact second-countable additive topological group `G`, the entropy-jump inequality holds
unconditionally. -/
theorem gavalakis_entropy_jump_haar_left
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P₂ : Measure G) [IsProbabilityMeasure P₂] :
    max (gavalakisJumpBound (haarDiffEntropy G (Measure.addHaarProbMeasure G)).toReal)
        (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤
      (haarDiffEntropy G (Measure.addHaarProbMeasure G ∗ P₂)).toReal -
        ((haarDiffEntropy G (Measure.addHaarProbMeasure G)).toReal +
          (haarDiffEntropy G P₂).toReal) / 2 := by
  rw [addHaarProbMeasure_conv_left, haarDiffEntropy_addHaarProbMeasure,
    EReal.toReal_zero, gavalakisJumpBound_zero, zero_add]
  have hnonpos : (haarDiffEntropy G P₂).toReal ≤ 0 := by
    rw [toReal_haarDiffEntropy]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg
  have hle : gavalakisJumpBound (haarDiffEntropy G P₂).toReal ≤
      -(haarDiffEntropy G P₂).toReal / 2 :=
    gavalakisJumpBound_le_neg_div_two hnonpos
  have hnonneg : 0 ≤ gavalakisJumpBound (haarDiffEntropy G P₂).toReal :=
    gavalakisJumpBound_nonneg _
  rw [max_eq_right hnonneg]
  linarith

/-- **Unconditional Haar-reference base case (right factor)**: when `P₂` is normalized Haar measure
on any compact second-countable additive topological group `G`, the entropy-jump inequality holds
unconditionally. -/
theorem gavalakis_entropy_jump_haar_right
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P₁ : Measure G) [IsProbabilityMeasure P₁] :
    max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
        (gavalakisJumpBound (haarDiffEntropy G (Measure.addHaarProbMeasure G)).toReal) ≤
      (haarDiffEntropy G (P₁ ∗ Measure.addHaarProbMeasure G)).toReal -
        ((haarDiffEntropy G P₁).toReal +
          (haarDiffEntropy G (Measure.addHaarProbMeasure G)).toReal) / 2 := by
  rw [conv_addHaarProbMeasure_right, haarDiffEntropy_addHaarProbMeasure,
    EReal.toReal_zero, gavalakisJumpBound_zero, add_zero]
  have hnonpos : (haarDiffEntropy G P₁).toReal ≤ 0 := by
    rw [toReal_haarDiffEntropy]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg
  have hle : gavalakisJumpBound (haarDiffEntropy G P₁).toReal ≤
      -(haarDiffEntropy G P₁).toReal / 2 :=
    gavalakisJumpBound_le_neg_div_two hnonpos
  have hnonneg : 0 ≤ gavalakisJumpBound (haarDiffEntropy G P₁).toReal :=
    gavalakisJumpBound_nonneg _
  rw [max_eq_left hnonneg]
  linarith

/-- **Unconditional subsingleton base case**: when `G` is a subsingleton compact second-countable
additive topological group, every probability measure equals normalized Haar measure and both sides
of the entropy-jump inequality vanish. -/
theorem gavalakis_entropy_jump_subsingleton
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Subsingleton G]
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
        (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤
      (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 := by
  rw [eq_addHaarProbMeasure_of_subsingleton P₁, eq_addHaarProbMeasure_of_subsingleton P₂,
    addHaarProbMeasure_conv_left, haarDiffEntropy_addHaarProbMeasure, EReal.toReal_zero,
    gavalakisJumpBound_zero]
  simp

end UnconditionalBaseCases

section ExplicitHaarDiffEntropy

/-- On a nonempty finite compact additive topological group `G` with `BorelSpace G`, the
normalized Haar probability measure is `(Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count`. -/
theorem addHaarProbMeasure_eq_inv_card_smul_count
    (G : Type*) [AddGroup G] [Fintype G] [Nonempty G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] :
    Measure.addHaarProbMeasure G = ((Fintype.card G : ℝ≥0∞)⁻¹) • Measure.count := by
  have hcnt : (Measure.count : Measure G) Set.univ = (Fintype.card G : ℝ≥0∞) := by
    simp [Measure.count_univ]
  have hne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnetop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hprob :
      IsProbabilityMeasure (((Fintype.card G : ℝ≥0∞)⁻¹) • (Measure.count : Measure G)) :=
    ⟨by rw [smul_apply, smul_eq_mul, hcnt, ENNReal.inv_mul_cancel hne0 hnetop]⟩
  have hinv :
      (((Fintype.card G : ℝ≥0∞)⁻¹) • (Measure.count : Measure G)).IsAddLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_add g) hs, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    congr 1
    rw [← Measure.map_apply (measurable_const_add g) hs, map_add_left_eq_self]
  exact (Measure.eq_addHaarProbMeasure_of_isAddLeftInvariant _).symm

/-- Explicit normalized Haar differential entropy of a Dirac point mass on a nonempty finite
discrete additive topological group `G`: `h_G(δ_a) = -Real.log (Fintype.card G)`. -/
theorem haarDiffEntropy_dirac_of_fintype
    (G : Type*) [AddGroup G] [Fintype G] [Nonempty G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (a : G) :
    haarDiffEntropy G (Measure.dirac a) = ((-Real.log (Fintype.card G) : ℝ) : EReal) := by
  classical
  let f : G → ℝ≥0 := fun x ↦ if x = a then (Fintype.card G : ℝ≥0) else 0
  have hμ : Measure.addHaarProbMeasure G = ((Fintype.card G : ℝ≥0∞)⁻¹) • Measure.count :=
    addHaarProbMeasure_eq_inv_card_smul_count G
  have hP_eq : Measure.dirac a = (Measure.addHaarProbMeasure G).withDensity (fun x ↦ f x) := by
    ext s hs
    rw [hμ, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_smul_measure,
      lintegral_count, tsum_fintype, Finset.sum_eq_single a]
    · by_cases ha : a ∈ s
      · have hne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        simp [f, ha, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)]
      · simp [f, ha]
    · intro b _ hb
      simp [f, hb]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  have hint : Integrable (fun x : G ↦ (f x : ℝ) * Real.log (f x))
      (Measure.addHaarProbMeasure G) := Integrable.of_finite
  have hsum : ∫ x : G, (f x : ℝ) * Real.log (f x) ∂Measure.count =
      (Fintype.card G : ℝ) * Real.log (Fintype.card G) := by
    rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single a]
    · simp [f, Measure.real]
    · intro b _ hb
      simp [f, hb]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  have hint_μ : ∫ x : G, (f x : ℝ) * Real.log (f x) ∂Measure.addHaarProbMeasure G =
      Real.log (Fintype.card G) := by
    rw [hμ, integral_smul_measure, hsum]
    have hne0 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [smul_eq_mul, ENNReal.toReal_inv, hne0]
  rw [hP_eq, haarDiffEntropy_withDensity G (measurable_of_countable _).aemeasurable hint,
    hint_μ, EReal.coe_neg]

/-- Explicit Kullback–Leibler divergence of a Dirac point mass relative to normalized Haar
measure on a nonempty finite discrete additive topological group `G`. -/
theorem klDiv_dirac_addHaarProbMeasure_of_fintype
    (G : Type*) [AddGroup G] [Fintype G] [Nonempty G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (a : G) :
    klDiv (Measure.dirac a) (Measure.addHaarProbMeasure G) =
      ENNReal.ofReal (Real.log (Fintype.card G)) := by
  have hpos : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card G) := Real.log_nonneg hpos
  have hneg : -(klDiv (Measure.dirac a) (Measure.addHaarProbMeasure G) : EReal) =
      -((ENNReal.ofReal (Real.log (Fintype.card G)) : ℝ≥0∞) : EReal) := by
    rw [← haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_dirac_of_fintype,
      EReal.coe_ennreal_ofReal, max_eq_left hlog_nn, EReal.coe_neg]
  exact EReal.coe_ennreal_injective (neg_inj.mp hneg)

/-- Normalized Haar probability measure on `ZMod 2` equals `(1 / 2) • Measure.count`. -/
theorem addHaarProbMeasure_zmod_two :
    Measure.addHaarProbMeasure (ZMod 2) = (1 / 2 : ℝ≥0∞) • Measure.count := by
  simpa [ZMod.card, one_div] using addHaarProbMeasure_eq_inv_card_smul_count (ZMod 2)

/-- Explicit Haar differential entropy of any Dirac point mass on `ZMod 2`:
`haarDiffEntropy (ZMod 2) (Measure.dirac a) = -Real.log 2`. -/
theorem haarDiffEntropy_dirac_zmod_two (a : ZMod 2) :
    haarDiffEntropy (ZMod 2) (Measure.dirac a) = ((-Real.log 2 : ℝ) : EReal) := by
  simpa [ZMod.card] using haarDiffEntropy_dirac_of_fintype (ZMod 2) a

/-- Explicit Kullback–Leibler divergence of any Dirac point mass against normalized Haar
probability measure on `ZMod 2`. -/
theorem klDiv_dirac_addHaarProbMeasure_zmod_two (a : ZMod 2) :
    klDiv (Measure.dirac a) (Measure.addHaarProbMeasure (ZMod 2)) =
      ENNReal.ofReal (Real.log 2) := by
  simpa [ZMod.card] using klDiv_dirac_addHaarProbMeasure_of_fintype (ZMod 2) a

/-- A Dirac point mass has infinite Kullback–Leibler divergence against any measure assigning zero
mass to `{a}`. -/
theorem klDiv_dirac_eq_top_of_measure_singleton_zero
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : α} (hμ : μ {a} = 0) :
    klDiv (Measure.dirac a) μ = ⊤ := by
  rw [klDiv_of_not_ac]
  intro hac
  have h1 := hac hμ
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton a)] at h1
  exact one_ne_zero h1

/-- A Dirac point mass has Haar differential entropy `⊥` whenever normalized Haar measure assigns
zero mass to `{a}`. -/
theorem haarDiffEntropy_dirac_eq_bot_of_addHaarProbMeasure_singleton_zero
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {a : G} (hμ : Measure.addHaarProbMeasure G {a} = 0) :
    haarDiffEntropy G (Measure.dirac a) = ⊥ := by
  rw [haarDiffEntropy_eq_neg_klDiv, klDiv_dirac_eq_top_of_measure_singleton_zero hμ]
  simp

/-- Every singleton `{a}` has zero normalized Haar measure on `AddCircle (1 : ℝ)`. -/
theorem addHaarProbMeasure_addCircle_one_singleton (a : AddCircle (1 : ℝ)) :
    Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) {a} = 0 := by
  rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume, ← Metric.closedBall_zero,
    AddCircle.volume_closedBall]
  norm_num

/-- Every Dirac point mass on `AddCircle (1 : ℝ)` has infinite Kullback–Leibler divergence against
normalized Haar measure. -/
theorem klDiv_dirac_addHaarProbMeasure_addCircle_one (a : AddCircle (1 : ℝ)) :
    klDiv (Measure.dirac a) (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) = ⊤ :=
  klDiv_dirac_eq_top_of_measure_singleton_zero (addHaarProbMeasure_addCircle_one_singleton a)

/-- Every Dirac point mass on `AddCircle (1 : ℝ)` has normalized Haar differential entropy `⊥`. -/
theorem haarDiffEntropy_dirac_addCircle_one (a : AddCircle (1 : ℝ)) :
    haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac a) = ⊥ :=
  haarDiffEntropy_dirac_eq_bot_of_addHaarProbMeasure_singleton_zero
    (addHaarProbMeasure_addCircle_one_singleton a)

/-- For `0 < r` and `2 * r ≤ 1`, the uniform density `(2 * r)⁻¹` supported on
`Metric.closedBall x r ⊆ AddCircle (1 : ℝ)` defines a Borel probability measure. -/
theorem isProbabilityMeasure_withDensity_closedBall_addCircle_one
    (x : AddCircle (1 : ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r ≤ 1) :
    IsProbabilityMeasure
      ((Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
        ((Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹))) := by
  have hmeas : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  have h2r_pos : 0 < 2 * r := by positivity
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) (Metric.closedBall x r) =
      ENNReal.ofReal (2 * r) := by
    rw [AddCircle.volume_closedBall, min_eq_right hr1]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.addHaarProbMeasure_addCircle_one_eq_volume, lintegral_indicator hmeas,
    lintegral_const, Measure.restrict_apply_univ, hvol,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h2r_pos.le), inv_mul_cancel₀ h2r_pos.ne',
    ENNReal.ofReal_one]

/-- Explicit normalized Haar differential entropy of the uniform probability measure on a closed
ball `Metric.closedBall x r` of radius `r` (`0 < r`, `2 * r ≤ 1`) in `AddCircle (1 : ℝ)`:
`h_𝕋(Unif(B(x, r))) = Real.log (2 * r)`. -/
theorem haarDiffEntropy_withDensity_closedBall_addCircle_one
    (x : AddCircle (1 : ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r ≤ 1) :
    haarDiffEntropy (AddCircle (1 : ℝ))
        ((Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
          ((Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹))) =
      ((Real.log (2 * r) : ℝ) : EReal) := by
  have hmeas : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  have h2r_pos : 0 < 2 * r := by positivity
  let f : AddCircle (1 : ℝ) → ℝ≥0 :=
    (Metric.closedBall x r).indicator (fun _ ↦ Real.toNNReal (2 * r)⁻¹)
  have hf_meas : Measurable f := measurable_const.indicator hmeas
  have hf_coe :
      (Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹) =
        fun y ↦ (f y : ℝ≥0∞) := by
    ext y
    by_cases hy : y ∈ Metric.closedBall x r
    · simp only [f, Set.indicator_of_mem hy, ENNReal.ofReal]
    · simp only [f, Set.indicator_of_notMem hy, ENNReal.coe_zero]
  have hvol_real :
      (volume : Measure (AddCircle (1 : ℝ))).real (Metric.closedBall x r) = 2 * r := by
    rw [Measure.real, AddCircle.volume_closedBall, min_eq_right hr1,
      ENNReal.toReal_ofReal h2r_pos.le]
  have hfun_log :
      (fun y : AddCircle (1 : ℝ) ↦ (f y : ℝ) * Real.log (f y)) =
        (Metric.closedBall x r).indicator (fun _ ↦ (2 * r)⁻¹ * Real.log (2 * r)⁻¹) := by
    ext y
    by_cases hy : y ∈ Metric.closedBall x r
    · simp only [f, Set.indicator_of_mem hy, Real.coe_toNNReal',
        max_eq_left (inv_nonneg.mpr h2r_pos.le)]
    · simp only [f, Set.indicator_of_notMem hy, NNReal.coe_zero, zero_mul]
  have hint_log :
      Integrable (fun y : AddCircle (1 : ℝ) ↦ (f y : ℝ) * Real.log (f y))
        (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
    rw [hfun_log]
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hmeas
  have hint_eq :
      ∫ y : AddCircle (1 : ℝ), (f y : ℝ) * Real.log (f y)
        ∂Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) = -Real.log (2 * r) := by
    rw [hfun_log, integral_indicator hmeas, Measure.addHaarProbMeasure_addCircle_one_eq_volume,
      setIntegral_const, smul_eq_mul, hvol_real, Real.log_inv]
    field_simp [h2r_pos.ne']
  rw [hf_coe, haarDiffEntropy_withDensity (AddCircle (1 : ℝ)) hf_meas.aemeasurable hint_log,
    hint_eq, EReal.coe_neg, neg_neg]

/-- Explicit Kullback–Leibler divergence of the uniform probability measure on a closed ball
`Metric.closedBall x r` (`0 < r`, `2 * r ≤ 1`) relative to normalized Haar measure on
`AddCircle (1 : ℝ)`. -/
theorem klDiv_withDensity_closedBall_addCircle_one
    (x : AddCircle (1 : ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r ≤ 1) :
    klDiv
        ((Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
          ((Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹)))
        (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) =
      ENNReal.ofReal (-Real.log (2 * r)) := by
  have : IsProbabilityMeasure
      ((Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
        ((Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹))) :=
    isProbabilityMeasure_withDensity_closedBall_addCircle_one x hr0 hr1
  have h2r_pos : 0 < 2 * r := by positivity
  have hlog_nn : 0 ≤ -Real.log (2 * r) := neg_nonneg.mpr (Real.log_nonpos h2r_pos.le hr1)
  have hneg :
      -(klDiv
          ((Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
            ((Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal (2 * r)⁻¹)))
          (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) : EReal) =
        -((ENNReal.ofReal (-Real.log (2 * r)) : ℝ≥0∞) : EReal) := by
    rw [← haarDiffEntropy_eq_neg_klDiv,
      haarDiffEntropy_withDensity_closedBall_addCircle_one x hr0 hr1,
      EReal.coe_ennreal_ofReal, max_eq_left hlog_nn, EReal.coe_neg, neg_neg]
  exact EReal.coe_ennreal_injective (neg_inj.mp hneg)

end ExplicitHaarDiffEntropy

section NecessityCounterexamples

/-- **Necessity of connectedness (nontrivial finite groups)**: on any nontrivial finite discrete
compact additive group `G`, `Measure.dirac (0 : G)` has finite relative entropy
`Real.log (Nat.card G)` against Haar measure and satisfies `δ_0 ∗ δ_0 = δ_0`, so the
one-step entropy jump vanishes while `gavalakisJumpBound (-Real.log (Nat.card G)) > 0`. -/
theorem haarDiffEntropy_dirac_conv_lt_jumpBound_of_fintype
    (G : Type*) [AddGroup G] [Finite G] [Nontrivial G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] :
    (haarDiffEntropy G (Measure.dirac (0 : G) ∗ Measure.dirac 0)).toReal -
        ((haarDiffEntropy G (Measure.dirac (0 : G))).toReal +
          (haarDiffEntropy G (Measure.dirac (0 : G))).toReal) / 2 <
      gavalakisJumpBound (haarDiffEntropy G (Measure.dirac (0 : G))).toReal := by
  have : Fintype G := Fintype.ofFinite G
  have hconv : Measure.dirac (0 : G) ∗ Measure.dirac 0 = Measure.dirac 0 :=
    Measure.conv_dirac_zero _
  have hent : (haarDiffEntropy G (Measure.dirac (0 : G))).toReal = -Real.log (Fintype.card G) := by
    rw [haarDiffEntropy_dirac_of_fintype, EReal.toReal_coe]
  have hcard : (1 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  have hjump : 0 < gavalakisJumpBound (-Real.log (Fintype.card G)) :=
    gavalakisJumpBound_pos_of_neg (neg_lt_zero.mpr (Real.log_pos hcard))
  rw [hconv, hent]
  linarith

/-- **Necessity of connectedness (`ZMod 2`)**: on `ZMod 2`, `Measure.dirac (0 : ZMod 2)` has
differential entropy `-Real.log 2` and satisfies `δ_0 ∗ δ_0 = δ_0`, violating the connected-group
entropy-jump lower bound. -/
theorem haarDiffEntropy_dirac_conv_lt_jumpBound_zmod_two :
    (haarDiffEntropy (ZMod 2) (Measure.dirac (0 : ZMod 2) ∗ Measure.dirac 0)).toReal -
        ((haarDiffEntropy (ZMod 2) (Measure.dirac (0 : ZMod 2))).toReal +
          (haarDiffEntropy (ZMod 2) (Measure.dirac (0 : ZMod 2))).toReal) / 2 <
      gavalakisJumpBound (haarDiffEntropy (ZMod 2) (Measure.dirac (0 : ZMod 2))).toReal :=
  haarDiffEntropy_dirac_conv_lt_jumpBound_of_fintype (ZMod 2)

/-- **Necessity of finite relative entropy (self-convolution)**: on any compact second-countable
additive topological group `G` in which `{0}` has zero Haar measure, `Measure.dirac (0 : G)` is a
non-Haar Borel probability measure with `haarDiffEntropy G (Measure.dirac 0) = ⊥` whose
self-convolution `δ_0 ∗ δ_0 = δ_0` exhibits no strict entropy increase
(`¬ haarDiffEntropy G (Measure.dirac 0) < haarDiffEntropy G (Measure.dirac 0 ∗ Measure.dirac 0)`).
Thus the finite-relative-entropy hypothesis cannot be omitted from strict self-convolution entropy
growth, even on connected compact abelian groups. -/
theorem not_haarDiffEntropy_dirac_lt_conv_dirac
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (h0 : Measure.addHaarProbMeasure G {0} = 0) :
    Measure.dirac (0 : G) ≠ Measure.addHaarProbMeasure G ∧
      haarDiffEntropy G (Measure.dirac (0 : G)) = ⊥ ∧
      ¬ haarDiffEntropy G (Measure.dirac (0 : G)) <
          haarDiffEntropy G (Measure.dirac (0 : G) ∗ Measure.dirac 0) := by
  have hne : Measure.dirac (0 : G) ≠ Measure.addHaarProbMeasure G := by
    intro heq
    have h1 : (Measure.dirac (0 : G)) {0} = Measure.addHaarProbMeasure G {0} :=
      congrArg (fun μ : Measure G ↦ μ {0}) heq
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton (0 : G)), h0] at h1
    exact one_ne_zero h1
  have hbot : haarDiffEntropy G (Measure.dirac (0 : G)) = ⊥ :=
    haarDiffEntropy_dirac_eq_bot_of_addHaarProbMeasure_singleton_zero h0
  have hconv : Measure.dirac (0 : G) ∗ Measure.dirac 0 = Measure.dirac 0 :=
    Measure.conv_dirac_zero _
  exact ⟨hne, hbot, by rw [hconv]; exact lt_irrefl _⟩

/-- **Necessity of finite relative entropy (`AddCircle (1 : ℝ)`)**: on the connected compact
abelian group `AddCircle (1 : ℝ)`, `Measure.dirac 0` is non-Haar with infinite relative entropy
(`haarDiffEntropy = ⊥`) and satisfies `δ_0 ∗ δ_0 = δ_0`, so strict self-convolution entropy growth
fails without finite relative entropy. -/
theorem not_haarDiffEntropy_dirac_lt_conv_dirac_addCircle_one :
    Measure.dirac (0 : AddCircle (1 : ℝ)) ≠ Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) ∧
      haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac 0) = ⊥ ∧
      ¬ haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac 0) <
          haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac 0 ∗ Measure.dirac 0) :=
  not_haarDiffEntropy_dirac_lt_conv_dirac (addHaarProbMeasure_addCircle_one_singleton 0)

/-- **Mixed finite/infinite relative entropy in `EReal`**: on any compact second-countable additive
topological group `G`, if `P₁` has finite relative entropy against normalized Haar measure and `P₂`
has infinite relative entropy, then `P₁ ∗ P₂` has finite Haar differential entropy while
`(h_G(P₁) + h_G(P₂)) / 2 = ⊥`, so the true extended-real average-form entropy jump equals `⊤`. -/
theorem haarDiffEntropy_conv_sub_avg_eq_top_of_klDiv_eq_top
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {P₁ P₂ : Measure G} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) = ⊤) :
    haarDiffEntropy G (P₁ ∗ P₂) -
        (haarDiffEntropy G P₁ + haarDiffEntropy G P₂) / 2 = ⊤ := by
  have hconv_fin : klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G) ≠ ⊤ :=
    ne_top_of_le_ne_top h₁ (klDiv_conv_le_left P₁ P₂)
  have hconv_ne_bot : haarDiffEntropy G (P₁ ∗ P₂) ≠ ⊥ :=
    (haarDiffEntropy_ne_bot_iff (P₁ ∗ P₂)).mpr hconv_fin
  have hP₂_bot : haarDiffEntropy G P₂ = ⊥ := by
    rw [haarDiffEntropy_eq_neg_klDiv, h₂]
    simp
  have hsum_bot : haarDiffEntropy G P₁ + haarDiffEntropy G P₂ = ⊥ := by
    rw [hP₂_bot, EReal.add_bot]
  have havg_bot : (haarDiffEntropy G P₁ + haarDiffEntropy G P₂) / 2 = ⊥ := by
    rw [hsum_bot]
    exact EReal.bot_div_of_pos_ne_top (by norm_num) (EReal.coe_ne_top 2)
  rw [havg_bot]
  exact EReal.sub_bot hconv_ne_bot

/-- Convolving a finite-relative-entropy Borel probability measure `P` with `Measure.dirac 0` on a
compact second-countable additive topological group `G` with `μ_G {0} = 0` yields an extended-real
average-form entropy jump equal to `⊤` (`+∞`). -/
theorem haarDiffEntropy_conv_dirac_sub_avg_eq_top
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (h0 : Measure.addHaarProbMeasure G {0} = 0)
    (P : Measure G) [IsProbabilityMeasure P]
    (hP_fin : klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤) :
    haarDiffEntropy G (P ∗ Measure.dirac 0) -
        (haarDiffEntropy G P + haarDiffEntropy G (Measure.dirac 0)) / 2 = ⊤ :=
  haarDiffEntropy_conv_sub_avg_eq_top_of_klDiv_eq_top hP_fin
    (klDiv_dirac_eq_top_of_measure_singleton_zero h0)

/-- **Failure of the maximum-factor entropy-jump bound**: on any compact second-countable additive
topological group `G` with `μ_G {0} = 0`, convolving a non-Haar finite-entropy Borel probability
measure `P` with `Measure.dirac 0` gives `h_G(P ∗ δ_0) = h_G(P) = max (h_G(P)) (h_G(δ_0))` (both
finite), strictly below `max (h_G(P)) (h_G(δ_0)) + gavalakisJumpBound (h_G(P).toReal)`. Thus the
average `(h_G(P₁) + h_G(P₂)) / 2` in the entropy-jump inequality cannot be replaced by
`max (h_G(P₁)) (h_G(P₂))`. -/
theorem haarDiffEntropy_conv_dirac_sub_max_lt_jumpBound
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (h0 : Measure.addHaarProbMeasure G {0} = 0)
    (P : Measure G) [IsProbabilityMeasure P]
    (hP_fin : klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤)
    (hP_ne : P ≠ Measure.addHaarProbMeasure G) :
    haarDiffEntropy G (P ∗ Measure.dirac 0) <
      max (haarDiffEntropy G P) (haarDiffEntropy G (Measure.dirac 0)) +
        (gavalakisJumpBound (haarDiffEntropy G P).toReal : EReal) := by
  have hconv : P ∗ Measure.dirac (0 : G) = P := Measure.conv_dirac_zero P
  have hdirac_bot : haarDiffEntropy G (Measure.dirac (0 : G)) = ⊥ :=
    haarDiffEntropy_dirac_eq_bot_of_addHaarProbMeasure_singleton_zero h0
  have hP_ne_bot : haarDiffEntropy G P ≠ ⊥ := (haarDiffEntropy_ne_bot_iff P).mpr hP_fin
  have hP_eq : haarDiffEntropy G P = ((haarDiffEntropy G P).toReal : EReal) :=
    (EReal.coe_toReal (haarDiffEntropy_ne_top P) hP_ne_bot).symm
  have hkl_ne_zero : klDiv P (Measure.addHaarProbMeasure G) ≠ 0 := by
    rwa [ne_eq, klDiv_eq_zero_iff]
  have hP_toReal_neg : (haarDiffEntropy G P).toReal < 0 := by
    rw [toReal_haarDiffEntropy, neg_lt_zero]
    exact ENNReal.toReal_pos hkl_ne_zero hP_fin
  have hjump : 0 < gavalakisJumpBound (haarDiffEntropy G P).toReal :=
    gavalakisJumpBound_pos_of_neg hP_toReal_neg
  rw [hconv, hdirac_bot, max_eq_left bot_le, hP_eq, EReal.toReal_coe, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  linarith

private example :
    let P₁ : Measure (AddCircle (1 : ℝ)) :=
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity
        ((Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)).indicator
          (fun _ ↦ ENNReal.ofReal (2 * (1 / 4 : ℝ))⁻¹))
    haarDiffEntropy (AddCircle (1 : ℝ)) (P₁ ∗ Measure.dirac 0) -
        (haarDiffEntropy (AddCircle (1 : ℝ)) P₁ +
          haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac 0)) / 2 = ⊤ ∧
      haarDiffEntropy (AddCircle (1 : ℝ)) (P₁ ∗ Measure.dirac 0) <
        max (haarDiffEntropy (AddCircle (1 : ℝ)) P₁)
            (haarDiffEntropy (AddCircle (1 : ℝ)) (Measure.dirac 0)) +
          (gavalakisJumpBound (haarDiffEntropy (AddCircle (1 : ℝ)) P₁).toReal : EReal) := by
  intro P₁
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_withDensity_closedBall_addCircle_one 0 (by norm_num) (by norm_num)
  have hP₁_kl : klDiv P₁ (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤ := by
    rw [klDiv_withDensity_closedBall_addCircle_one 0 (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_ne_top
  have hP₁_ne : P₁ ≠ Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) := by
    intro heq
    have hent := congrArg (haarDiffEntropy (AddCircle (1 : ℝ))) heq
    rw [haarDiffEntropy_withDensity_closedBall_addCircle_one 0 (by norm_num) (by norm_num),
      haarDiffEntropy_addHaarProbMeasure] at hent
    have hlog : Real.log (2 * (1 / 4 : ℝ)) = 0 := by
      exact_mod_cast hent
    exact (Real.log_neg (by norm_num) (by norm_num)).ne hlog
  exact ⟨haarDiffEntropy_conv_dirac_sub_avg_eq_top
      (addHaarProbMeasure_addCircle_one_singleton 0) P₁ hP₁_kl,
    haarDiffEntropy_conv_dirac_sub_max_lt_jumpBound
      (addHaarProbMeasure_addCircle_one_singleton 0) P₁ hP₁_kl hP₁_ne⟩

end NecessityCounterexamples

end PaperLib.InformationTheory
