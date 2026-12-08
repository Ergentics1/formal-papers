/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import PaperLib.Probability.Martingale.ConvexComposition

/-!
# Weighted `ℓ²`-Valued Doob Maximal Inequality

This module establishes the discrete-time weighted `ℓ²`-valued Doob maximal inequality on finite
measure spaces `(Ω, μ)` equipped with a filtration `𝒢 : Filtration ℕ mΩ`, following the
Fefferman–Stein weighted duality method.

## Main results

* `ProbabilityTheory.partialSups_norm_condExp_eq_sup'_Iic`,
  `ProbabilityTheory.partialSups_norm_condExp_eq_sup'_range`: pointwise identifications of
  `partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N` with finite suprema over `Finset.Iic N` and
  `Finset.range (N + 1)`.
* `ProbabilityTheory.integral_mul_sq_partialSups_condExp_le`: weighted Fefferman–Stein maximal
  inequality for a Banach-space-valued random variable `X : Ω → E`.
* `ProbabilityTheory.integral_rpow_sum_mul_sq_partialSups_condExp_le`,
  `ProbabilityTheory.eLpNorm_sqrt_sum_mul_sq_partialSups_condExp_le`: moment `(4 * r) ^ r` and
  `L^{2r}` seminorm `2 * √r` forms of the weighted `ℓ²`-valued Doob maximal inequality.

## References

* C. Fefferman and E. M. Stein, *Some Maximal Inequalities*, Amer. J. Math. **93** (1971),
  no. 1, 107–115, DOI: `10.2307/2373450`.
* D. L. Burkholder, *Distribution Function Inequalities for Martingales*, Ann. Probab. **1**
  (1973), no. 1, 19–42, DOI: `10.1214/aop/1176997023`.
* E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood-Paley Theory*, Annals of
  Mathematics Studies **63**, Princeton University Press, 1970, DOI: `10.1515/9781400881871`.
* G. Pisier, *Martingales in Banach Spaces*, Cambridge Studies in Advanced Mathematics **155**,
  Cambridge University Press, 2016, DOI: `10.1017/cbo9781316480588`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces, Vol. I:
  Martingales and Littlewood-Paley Theory*, Springer, 2016, Theorems 3.2.3 and 3.2.7,
  DOI: `10.1007/978-3-319-48520-1`.

## Tags

martingale, Doob inequality, Fefferman-Stein, vector-valued, conditional expectation
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-- Pointwise identification of `partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω` with the finite
supremum over `Finset.Iic N`. -/
lemma partialSups_norm_condExp_eq_sup'_Iic {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (𝒢 : Filtration ℕ mΩ) (X : Ω → E) (N : ℕ) (ω : Ω) :
    partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω =
      (Finset.Iic N).sup' Finset.nonempty_Iic (fun k ↦ ‖μ[X | 𝒢 k] ω‖) := by
  rw [Pi.partialSups_apply, partialSups_apply]

/-- Pointwise identification of `partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω` with the finite
supremum over `Finset.range (N + 1)`. -/
lemma partialSups_norm_condExp_eq_sup'_range {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (𝒢 : Filtration ℕ mΩ) (X : Ω → E) (N : ℕ) (ω : Ω) :
    partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ ‖μ[X | 𝒢 k] ω‖) := by
  rw [Pi.partialSups_apply, partialSups_eq_sup'_range]

private def stepPrev (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => f k

private lemma sq_eq_sum_range_sub_stepPrev_sq (f : ℕ → ℝ) (n : ℕ) :
    f n ^ 2 = ∑ k ∈ Finset.range (n + 1), (f k ^ 2 - stepPrev f k ^ 2) := by
  induction n with
  | zero => simp [stepPrev]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [stepPrev]

private lemma stronglyMeasurable_sup {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (f ⊔ g) := by
  let _ : MeasurableSpace Ω := m
  exact hf.sup hg

private lemma sq_sum_mul_sub_stepPrev_le {m w : ℕ → ℝ} {W : ℝ} {N : ℕ}
    (hm0 : 0 ≤ m 0) (hmono : ∀ k < N, m k ≤ m (k + 1))
    (hw : ∀ k ≤ N, 0 ≤ w k ∧ w k ≤ W) :
    (∑ k ∈ Finset.range (N + 1), w k * (m k - stepPrev m k)) ^ 2 ≤
      W * ∑ k ∈ Finset.range (N + 1), w k * (m k ^ 2 - stepPrev m k ^ 2) := by
  have hlin : ∀ n ≤ N,
      ∑ k ∈ Finset.range (n + 1), w k * (m k - stepPrev m k) ≤ W * m n := by
    intro n hn; induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, stepPrev, sub_zero]
      exact mul_le_mul_of_nonneg_right (hw 0 (Nat.zero_le N)).2 hm0
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      rw [Finset.sum_range_succ, stepPrev]
      linarith [ih hkN.le, mul_le_mul_of_nonneg_right (hw (k + 1) hn).2
        (sub_nonneg.mpr (hmono k hkN))]
  have hquad : ∀ n ≤ N,
      (∑ k ∈ Finset.range (n + 1), w k * (m k - stepPrev m k)) ^ 2 ≤
        W * ∑ k ∈ Finset.range (n + 1), w k * (m k ^ 2 - stepPrev m k ^ 2) := by
    intro n hn; induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, stepPrev, sub_zero,
        zero_pow two_ne_zero]
      have hw0 := hw 0 (Nat.zero_le N)
      linarith [mul_le_mul_of_nonneg_right hw0.2 (mul_nonneg hw0.1 (sq_nonneg (m 0)))]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      set Ak := ∑ j ∈ Finset.range (k + 1), w j * (m j - stepPrev m j)
      set Bk := ∑ j ∈ Finset.range (k + 1), w j * (m j ^ 2 - stepPrev m j ^ 2)
      have hA_succ : ∑ j ∈ Finset.range (k + 1 + 1), w j * (m j - stepPrev m j) =
          Ak + w (k + 1) * (m (k + 1) - m k) := by rw [Finset.sum_range_succ]; rfl
      have hB_succ : ∑ j ∈ Finset.range (k + 1 + 1), w j * (m j ^ 2 - stepPrev m j ^ 2) =
          Bk + w (k + 1) * (m (k + 1) ^ 2 - m k ^ 2) := by rw [Finset.sum_range_succ]; rfl
      rw [hA_succ, hB_succ]
      have hwk := hw (k + 1) hn
      have hdm : 0 ≤ m (k + 1) - m k := sub_nonneg.mpr (hmono k hkN)
      have hcross : 2 * Ak * (w (k + 1) * (m (k + 1) - m k)) ≤
          2 * (W * m k) * (w (k + 1) * (m (k + 1) - m k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlin k hkN.le) zero_le_two)
          (mul_nonneg hwk.1 hdm)
      have hsq_term : (w (k + 1) * (m (k + 1) - m k)) ^ 2 ≤
          W * w (k + 1) * (m (k + 1) - m k) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hwk.2 hwk.1) (sq_nonneg (m (k + 1) - m k))]
      linarith [ih hkN.le]
  exact hquad N le_rfl

private lemma partialSups_sq_sub_le_two_mul (Y : ℕ → ℝ) (k : ℕ) :
    partialSups Y k ^ 2 - stepPrev (partialSups Y) k ^ 2 ≤
      2 * Y k * (partialSups Y k - stepPrev (partialSups Y) k) := by
  cases k with
  | zero =>
    simp only [partialSups_zero, stepPrev, sub_zero, zero_pow two_ne_zero]
    nlinarith [sq_nonneg (Y 0)]
  | succ j =>
    have hsucc : partialSups Y (j + 1) = partialSups Y j ⊔ Y (j + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ Y j
    simp only [stepPrev, hsucc]
    rcases le_total (Y (j + 1)) (partialSups Y j) with hle | hlt
    · rw [sup_of_le_left hle]; ring_nf; rfl
    · rw [sup_of_le_right hlt]; nlinarith [sq_nonneg (Y (j + 1) - partialSups Y j)]

private lemma memLp_sq_of_memLp_two_mul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {r : ℝ} {f : Ω → E}
    (hf : MemLp f (ENNReal.ofReal (2 * r)) μ) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) (ENNReal.ofReal r) μ := by
  have hdiv := hf.norm.norm_rpow_div (ENNReal.ofReal 2)
  have hquot : ENNReal.ofReal (2 * r) / ENNReal.ofReal 2 = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_div_of_pos zero_lt_two]; congr 1; ring
  rw [ENNReal.toReal_ofReal zero_le_two, hquot] at hdiv
  exact hdiv.ae_eq (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two])

private lemma memLp_sq_partialSups_norm_condExp {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r)
    (k : ℕ) {X : Ω → E} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hX : MemLp X (ENNReal.ofReal (2 * r)) μ) :
    MemLp (fun ω ↦ partialSups (fun j ω' ↦ ‖μ[X | 𝒢 j] ω'‖) k ω ^ 2)
      (ENNReal.ofReal r) μ := by
  have h2r_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2 * r)
  have hLp := (martingale_condExp X 𝒢 μ).memLp_partialSups_norm h2r_ge
    (MemLp.condExp (m := 𝒢 k) h2r_ge hX)
  have hnn : ∀ ω, 0 ≤ partialSups (fun j ω' ↦ ‖μ[X | 𝒢 j] ω'‖) k ω := fun ω ↦
    (norm_nonneg _).trans
      (le_partialSups_of_le (fun j ω' ↦ ‖μ[X | 𝒢 j] ω'‖) (Nat.zero_le k) ω)
  exact (memLp_sq_of_memLp_two_mul hLp).ae_eq
    (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hnn ω)])

private lemma holderConjugate_ennreal_ofReal {r : ℝ} (hr : 1 < r) :
    ENNReal.HolderConjugate (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r) := by
  have hrq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  exact ⟨by rw [← ENNReal.ofReal_inv_of_pos hrq.symm.pos, ← ENNReal.ofReal_inv_of_pos hrq.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hrq.symm.pos.le) (inv_nonneg.mpr hrq.pos.le),
    hrq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩

private lemma integrable_mul_sub_mul_norm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω}
    {r : ℝ} (hr : 1 < r) {w M ΔM : Ω → ℝ} {X : Ω → E}
    (hw_Lp : MemLp w (ENNReal.ofReal (r / (r - 1))) μ)
    (hMsq_Lp : MemLp (fun ω ↦ M ω ^ 2) (ENNReal.ofReal r) μ)
    (hXsq_Lp : MemLp (fun ω ↦ ‖X ω‖ ^ 2) (ENNReal.ofReal r) μ)
    (hwΔ_aem : AEStronglyMeasurable (fun ω ↦ w ω * ΔM ω) μ)
    (hX_aem : AEStronglyMeasurable X μ)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hΔ_nn : ∀ ω, 0 ≤ ΔM ω) (hΔ_le : ∀ ω, ΔM ω ≤ M ω) :
    Integrable (fun ω ↦ w ω * ΔM ω * ‖X ω‖) μ := by
  have hconj := holderConjugate_ennreal_ofReal hr
  have hdom : Integrable (fun ω ↦ (w ω * M ω ^ 2 + w ω * ‖X ω‖ ^ 2) / 2) μ :=
    ((hw_Lp.integrable_mul hMsq_Lp).add (hw_Lp.integrable_mul hXsq_Lp)).div_const 2
  refine hdom.mono' (hwΔ_aem.mul hX_aem.norm) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw_nn ω) (hΔ_nn ω)) (norm_nonneg _))]
  have h1 : w ω * ΔM ω * ‖X ω‖ ≤ w ω * M ω * ‖X ω‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΔ_le ω) (hw_nn ω)) (norm_nonneg _)
  linarith [mul_nonneg (hw_nn ω) (sq_nonneg (M ω - ‖X ω‖))]

/-- **Weighted Fefferman–Stein maximal inequality.** For any finite measure `μ`, discrete
filtration `𝒢`, real Banach space `E`, real exponent `r > 1`, horizon `N : ℕ`, `X : Ω → E` in
`L^{2r}(μ)`, and nonnegative weight `h : Ω → ℝ` in `L^{r / (r - 1)}(μ)`,
`∫ ω, h ω * (partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω) ^ 2 ∂μ`
`≤ 4 * ∫ ω, partialSups (fun k ω' ↦ max (μ[h | 𝒢 k] ω') 0) N ω * ‖X ω‖ ^ 2 ∂μ`. -/
theorem integral_mul_sq_partialSups_condExp_le {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r) (N : ℕ)
    {X : Ω → E} (hX : MemLp X (ENNReal.ofReal (2 * r)) μ)
    {h : Ω → ℝ} (hh_nn : ∀ ω, 0 ≤ h ω)
    (hh_Lp : MemLp h (ENNReal.ofReal (r / (r - 1))) μ) :
    ∫ ω, h ω * (partialSups (fun k ω' ↦ ‖μ[X | 𝒢 k] ω'‖) N ω) ^ 2 ∂μ ≤
      4 * ∫ ω, partialSups (fun k ω' ↦ max (μ[h | 𝒢 k] ω') 0) N ω * ‖X ω‖ ^ 2 ∂μ := by
  -- Step 1: Set up `Y`, `M`, `w`, `hStar` and their measurability, nonnegativity, and `L^p` bounds.
  let r' : ℝ := r / (r - 1)
  have hrq : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr
  have hconj := holderConjugate_ennreal_ofReal hr
  have h2r_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2 * r)
  have hr'_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r' :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hrq.symm.lt.le
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖μ[X | 𝒢 k] ω‖
  let M : ℕ → Ω → ℝ := fun k ω ↦ partialSups Y k ω
  let w : ℕ → Ω → ℝ := fun k ω ↦ max (μ[h | 𝒢 k] ω) 0
  let hStar : Ω → ℝ := fun ω ↦ partialSups w N ω
  have hM_sm : ∀ k, StronglyMeasurable[𝒢 k] (M k) := by
    intro k; induction k with
    | zero => exact (stronglyMeasurable_condExp (μ := μ) (m := 𝒢 0) (f := X)).norm
    | succ j ih =>
      have hsucc : M (j + 1) = M j ⊔ Y (j + 1) := by
        ext ω; simpa only [M, Pi.partialSups_apply, Order.succ_eq_add_one, Pi.sup_apply] using
          partialSups_succ (fun n ↦ Y n ω) j
      rw [hsucc]
      exact stronglyMeasurable_sup (ih.mono (𝒢.mono (Nat.le_succ j)))
        (stronglyMeasurable_condExp (μ := μ) (m := 𝒢 (j + 1)) (f := X)).norm
  have hM_nn : ∀ k ω, 0 ≤ M k ω := fun k ω ↦
    (norm_nonneg (μ[X | 𝒢 0] ω)).trans (le_partialSups_of_le Y (Nat.zero_le k) ω)
  have hM_mono : ∀ {i j}, i ≤ j → ∀ ω, M i ω ≤ M j ω := fun hij ω ↦ by
    dsimp only [M]; simpa only [Pi.partialSups_apply] using (partialSups (fun n ↦ Y n ω)).mono hij
  have hMsq_Lp : ∀ k, MemLp (fun ω ↦ M k ω ^ 2) (ENNReal.ofReal r) μ := fun k ↦
    memLp_sq_partialSups_norm_condExp hr k hX
  have hXsq_Lp : MemLp (fun ω ↦ ‖X ω‖ ^ 2) (ENNReal.ofReal r) μ := memLp_sq_of_memLp_two_mul hX
  have hw_ae : ∀ k, w k =ᵐ[μ] μ[h | 𝒢 k] := fun k ↦
    (condExp_nonneg (m := 𝒢 k) (.of_forall hh_nn)).mono fun _ hω ↦ max_eq_left hω
  have hw_sm : ∀ k, StronglyMeasurable[𝒢 k] (w k) := fun k ↦
    stronglyMeasurable_sup (stronglyMeasurable_condExp (μ := μ) (m := 𝒢 k) (f := h))
      stronglyMeasurable_const
  have hw_Lp : ∀ k, MemLp (w k) (ENNReal.ofReal r') μ := fun k ↦
    (MemLp.condExp (m := 𝒢 k) hr'_ge hh_Lp).ae_eq (hw_ae k).symm
  have hhStar_Lp : MemLp hStar (ENNReal.ofReal r') μ :=
    (martingale_condExp h 𝒢 μ).submartingale.posPart.memLp_partialSups
      (fun _ ↦ .of_forall fun _ ↦ le_max_right _ 0) hr'_ge (hw_Lp N)
  have hhStar_nn : ∀ ω, 0 ≤ hStar ω := fun ω ↦
    (le_max_right (μ[h | 𝒢 0] ω) 0).trans (le_partialSups_of_le w (Nat.zero_le N) ω)
  let MP : ℕ → Ω → ℝ := fun k ω ↦ stepPrev (fun j ↦ M j ω) k
  have hMP_sm : ∀ k, StronglyMeasurable[𝒢 k] (MP k) := fun
    | 0 => stronglyMeasurable_const
    | j + 1 => (hM_sm j).mono (𝒢.mono j.le_succ)
  have hMP_le : ∀ k ω, 0 ≤ MP k ω ∧ MP k ω ≤ M k ω := fun
    | 0, ω => ⟨le_rfl, hM_nn 0 ω⟩
    | j + 1, ω => ⟨hM_nn j ω, hM_mono j.le_succ ω⟩
  have hMPsq_Lp : ∀ k, MemLp (fun ω ↦ MP k ω ^ 2) (ENNReal.ofReal r) μ := fun
    | 0 => by simp [MP, stepPrev]
    | j + 1 => hMsq_Lp j
  let Δsq : ℕ → Ω → ℝ := fun k ω ↦ M k ω ^ 2 - MP k ω ^ 2
  let ΔM : ℕ → Ω → ℝ := fun k ω ↦ M k ω - MP k ω
  have hΔsq_Lp : ∀ k, MemLp (Δsq k) (ENNReal.ofReal r) μ := fun k ↦ (hMsq_Lp k).sub (hMPsq_Lp k)
  let Q : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), w k ω * Δsq k ω
  let A : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), w k ω * ΔM k ω
  have hwΔsq_int : ∀ k, Integrable (fun ω ↦ w k ω * Δsq k ω) μ :=
    fun k ↦ (hw_Lp k).integrable_mul (hΔsq_Lp k)
  have hQ_int : Integrable Q μ := integrable_finsetSum _ fun k _ ↦ hwΔsq_int k
  have hhStarX_int : Integrable (fun ω ↦ hStar ω * ‖X ω‖ ^ 2) μ := hhStar_Lp.integrable_mul hXsq_Lp
  -- Step 2: Express `∫ h * M_N^2 = ∫ Q` by telescoping `M_N^2` and pulling out `Δsq k` from
  -- `μ[h | 𝒢 k]`.
  have hlhs_eq_Q : ∫ ω, h ω * M N ω ^ 2 ∂μ = ∫ ω, Q ω ∂μ := by
    have hhΔ_int : ∀ k, Integrable (fun ω ↦ Δsq k ω * h ω) μ :=
      fun k ↦ (hΔsq_Lp k).integrable_mul hh_Lp
    have hsplit : (fun ω ↦ h ω * M N ω ^ 2) =
        fun ω ↦ ∑ k ∈ Finset.range (N + 1), Δsq k ω * h ω := funext fun ω ↦ by
      rw [sq_eq_sum_range_sub_stepPrev_sq (fun j ↦ M j ω) N, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsplit, integral_finsetSum _ fun k _ ↦ hhΔ_int k,
      integral_finsetSum _ fun k _ ↦ hwΔsq_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left (((hM_sm k).pow 2).sub ((hMP_sm k).pow 2))
      (hhΔ_int k) (hh_Lp.integrable hr'_ge)
    rw [← integral_condExp (𝒢.le k)]
    refine (integral_congr_ae hpull).trans (integral_congr_ae ?_)
    filter_upwards [hw_ae k] with ω hwω
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Δsq]; rw [← hwω, mul_comm]
  -- Step 3: Bound each summand `∫ w_k * Δsq_k ≤ 2 * ∫ w_k * ΔM_k * ‖X‖` via conditional Jensen.
  have hwΔMX_int : ∀ k, Integrable (fun ω ↦ w k ω * ΔM k ω * ‖X ω‖) μ := fun k ↦
    integrable_mul_sub_mul_norm hr (hw_Lp k) (hMsq_Lp k) hXsq_Lp
      (((hw_sm k).mul ((hM_sm k).sub (hMP_sm k))).mono (𝒢.le k)).aestronglyMeasurable
      hX.aestronglyMeasurable (fun _ ↦ le_max_right _ 0)
      (fun ω ↦ sub_nonneg.mpr (hMP_le k ω).2) (fun ω ↦ sub_le_self _ (hMP_le k ω).1)
  have hstep_k : ∀ k, ∫ ω, w k ω * Δsq k ω ∂μ ≤ 2 * ∫ ω, w k ω * ΔM k ω * ‖X ω‖ ∂μ := fun k ↦ by
    have hwΔMY_int : Integrable (fun ω ↦ w k ω * ΔM k ω * Y k ω) μ := by
      refine ((hw_Lp k).integrable_mul (hMsq_Lp k)).mono'
        ((((hw_sm k).mul ((hM_sm k).sub (hMP_sm k))).mul
          (stronglyMeasurable_condExp (μ := μ) (m := 𝒢 k) (f := X)).norm).mono
          (𝒢.le k)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hw_nn : 0 ≤ w k ω := le_max_right _ 0
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_nn (sub_nonneg.mpr (hMP_le k ω).2))
        (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (hMP_le k ω).1) hw_nn) (norm_nonneg _)).trans (by
          change w k ω * M k ω * Y k ω ≤ w k ω * M k ω ^ 2
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_partialSups_of_le Y le_rfl ω)
            (mul_nonneg hw_nn (hM_nn k ω)))
    have hpt1 : ∀ ω, w k ω * Δsq k ω ≤ 2 * (w k ω * ΔM k ω * Y k ω) := fun ω ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (partialSups_sq_sub_le_two_mul (fun j ↦ Y j ω) k) (le_max_right (μ[h | 𝒢 k] ω) 0)
      simp only [Δsq, ΔM, M, MP, Pi.partialSups_apply, w]; linarith
    have hpull := condExp_mul_of_stronglyMeasurable_left ((hw_sm k).mul ((hM_sm k).sub (hMP_sm k)))
      (hwΔMX_int k) (hX.integrable h2r_ge).norm
    have hint1 := integral_mono (hwΔsq_int k) (hwΔMY_int.const_mul 2) hpt1
    rw [integral_const_mul] at hint1
    have hint2 : ∫ ω, w k ω * ΔM k ω * Y k ω ∂μ ≤
        ∫ ω, w k ω * ΔM k ω * μ[fun ω' ↦ ‖X ω'‖ | 𝒢 k] ω ∂μ :=
      integral_mono_ae hwΔMY_int ((integrable_condExp (m := 𝒢 k)
        (f := (fun ω ↦ w k ω * ΔM k ω) * fun ω ↦ ‖X ω‖)).congr hpull)
        ((norm_condExp_le X).mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω
          (mul_nonneg (le_max_right _ 0) (sub_nonneg.mpr (hMP_le k ω).2)))
    have hint_eq : ∫ ω, w k ω * ΔM k ω * μ[fun ω' ↦ ‖X ω'‖ | 𝒢 k] ω ∂μ =
        ∫ ω, w k ω * ΔM k ω * ‖X ω‖ ∂μ :=
      (integral_congr_ae hpull.symm).trans (integral_condExp (𝒢.le k))
    linarith
  -- Step 4: Sum over `0 ≤ k ≤ N` to obtain `∫ Q ≤ 2 * ∫ A * ‖X‖`.
  have hQ_le_2AX : ∫ ω, Q ω ∂μ ≤ 2 * ∫ ω, A ω * ‖X ω‖ ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ hwΔsq_int k]
    refine (Finset.sum_le_sum fun k _ ↦ hstep_k k).trans_eq ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ ↦ hwΔMX_int k]
    congr 2 with ω; rw [Finset.sum_mul]
  -- Step 5: Combine the deterministic quadratic bound `A^2 ≤ hStar * Q` with Young's inequality.
  have hAX_int : Integrable (fun ω ↦ A ω * ‖X ω‖) μ :=
    (integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ hwΔMX_int k).congr
      (.of_forall fun ω ↦ by simp only [A, Finset.sum_mul])
  have h2AX_pt : ∀ ω, 2 * (A ω * ‖X ω‖) ≤ (1 / 2) * Q ω + 2 * (hStar ω * ‖X ω‖ ^ 2) := fun ω ↦ by
    have hdet : A ω ^ 2 ≤ hStar ω * Q ω :=
      sq_sum_mul_sub_stepPrev_le (m := fun k ↦ M k ω) (w := fun k ↦ w k ω) (W := hStar ω)
        (N := N) (hM_nn 0 ω) (fun _ _ ↦ hM_mono (Nat.le_succ _) ω)
        (fun k hk ↦ ⟨le_max_right _ 0, le_partialSups_of_le w hk ω⟩)
    have hQ_nn : 0 ≤ Q ω := Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_max_right _ 0)
      (sub_nonneg.mpr (pow_le_pow_left₀ (hMP_le k ω).1 (hMP_le k ω).2 2))
    rcases (hhStar_nn ω).eq_or_lt with hH0 | hH_pos
    · rw [← hH0, zero_mul] at hdet
      have hA0 : A ω = 0 := sq_eq_zero_iff.mp (le_antisymm hdet (sq_nonneg _))
      rw [hA0, ← hH0]; linarith
    · exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (A ω - 2 * hStar ω * ‖X ω‖)] :
        hStar ω * (2 * (A ω * ‖X ω‖)) ≤ hStar ω * ((1 / 2) * Q ω + 2 * (hStar ω * ‖X ω‖ ^ 2)))
        hH_pos
  have h2AX_int := integral_mono (hAX_int.const_mul 2)
    ((hQ_int.const_mul (1 / 2)).add (hhStarX_int.const_mul 2)) h2AX_pt
  dsimp only [Pi.add_apply] at h2AX_int
  rw [integral_const_mul, integral_add (hQ_int.const_mul (1 / 2)) (hhStarX_int.const_mul 2),
    integral_const_mul, integral_const_mul] at h2AX_int
  rw [hlhs_eq_Q]; linarith

private lemma memLp_sum_mul_sq_partialSups {Ω ι E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r)
    (s : Finset ι) (w : ι → ℝ) (N : ℕ) {X : ι → Ω → E}
    (hX : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) μ) :
    MemLp (fun ω ↦ ∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2)
      (ENNReal.ofReal r) μ :=
  memLp_finsetSum s fun m hm ↦ (memLp_sq_partialSups_norm_condExp hr N (hX m hm)).const_mul (w m)

/-- **Weighted `ℓ²`-valued Doob maximal inequality (`r`-th power moment form).** For any finite
measure `μ`, discrete filtration `𝒢`, real Banach space `E`, real exponent `r > 1`, finite family
`X : ι → Ω → E` in `L^{2r}(μ)` on `s : Finset ι`, nonnegative weights `w m ≥ 0` (`m ∈ s`), and
horizon `N : ℕ`,
`∫ ω, (∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2) ^ r ∂μ`
`≤ (4 * r) ^ r * ∫ ω, (∑ m ∈ s, w m * ‖X m ω‖ ^ 2) ^ r ∂μ`. -/
theorem integral_rpow_sum_mul_sq_partialSups_condExp_le {Ω ι E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r)
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (N : ℕ)
    {X : ι → Ω → E} (hX : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) μ) :
    ∫ ω, (∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2) ^ r ∂μ ≤
      (4 * r) ^ r * ∫ ω, (∑ m ∈ s, w m * ‖X m ω‖ ^ 2) ^ r ∂μ := by
  -- Step 1: Set up dual exponent `r'`, maximal sums `G` and `F`, and dual weight `h = G ^ (r - 1)`.
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let r' : ℝ := r / (r - 1)
  have hrq : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr
  have hr'1 : 1 < r' := hrq.symm.lt
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hr'_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r' :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr'1.le
  have hconj := holderConjugate_ennreal_ofReal hr
  let Mm : ι → Ω → ℝ := fun m ω ↦ partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω
  let G : Ω → ℝ := fun ω ↦ ∑ m ∈ s, w m * Mm m ω ^ 2
  let F : Ω → ℝ := fun ω ↦ ∑ m ∈ s, w m * ‖X m ω‖ ^ 2
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw m hm) (sq_nonneg _)
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw m hm) (sq_nonneg _)
  have hMm_sq_Lp : ∀ m ∈ s, MemLp (fun ω ↦ Mm m ω ^ 2) (ENNReal.ofReal r) μ :=
    fun m hm ↦ memLp_sq_partialSups_norm_condExp hr N (hX m hm)
  have hX_sq_Lp : ∀ m ∈ s, MemLp (fun ω ↦ ‖X m ω‖ ^ 2) (ENNReal.ofReal r) μ :=
    fun m hm ↦ memLp_sq_of_memLp_two_mul (hX m hm)
  have hG_Lp : MemLp G (ENNReal.ofReal r) μ := memLp_sum_mul_sq_partialSups hr s w N hX
  have hF_Lp : MemLp F (ENNReal.ofReal r) μ :=
    memLp_finsetSum s fun m hm ↦ (hX_sq_Lp m hm).const_mul (w m)
  let h : Ω → ℝ := fun ω ↦ G ω ^ (r - 1)
  have hh_nn : ∀ ω, 0 ≤ h ω := fun ω ↦ Real.rpow_nonneg (hG_nn ω) (r - 1)
  have hh_Lp : MemLp h (ENNReal.ofReal r') μ := by
    have hdiv := hG_Lp.norm_rpow_div (ENNReal.ofReal (r - 1))
    rw [ENNReal.toReal_ofReal hr1.le, ← ENNReal.ofReal_div_of_pos hr1] at hdiv
    exact hdiv.ae_eq (.of_forall fun ω ↦ by dsimp only [h]; rw [Real.norm_of_nonneg (hG_nn ω)])
  let wProc : ℕ → Ω → ℝ := fun k ω ↦ max (μ[h | 𝒢 k] ω) 0
  let hStar : Ω → ℝ := fun ω ↦ partialSups wProc N ω
  have hwProc_submg : Submartingale wProc 𝒢 μ :=
    (martingale_condExp h 𝒢 μ).submartingale.posPart
  have hwProc_ae : wProc N =ᵐ[μ] μ[h | 𝒢 N] :=
    (condExp_nonneg (m := 𝒢 N) (.of_forall hh_nn)).mono fun _ hω ↦ max_eq_left hω
  have hwProc_Lp : MemLp (wProc N) (ENNReal.ofReal r') μ :=
    (MemLp.condExp (m := 𝒢 N) hr'_ge hh_Lp).ae_eq hwProc_ae.symm
  have hhStar_Lp : MemLp hStar (ENNReal.ofReal r') μ :=
    hwProc_submg.memLp_partialSups (fun _ ↦ .of_forall fun _ ↦ le_max_right _ 0) hr'_ge hwProc_Lp
  have hhStar_nn : ∀ ω, 0 ≤ hStar ω := fun ω ↦
    (le_max_right (μ[h | 𝒢 0] ω) 0).trans (le_partialSups_of_le wProc (Nat.zero_le N) ω)
  -- Step 2: Apply the weighted Fefferman–Stein inequality to each `X m` and sum over `m ∈ s`.
  have hsum_fs : ∫ ω, G ω ^ r ∂μ ≤ 4 * ∫ ω, hStar ω * F ω ∂μ := by
    have hhG : ∀ ω, G ω ^ r = ∑ m ∈ s, w m * (h ω * Mm m ω ^ 2) := fun ω ↦ by
      have hrpow : h ω * G ω = G ω ^ r := by
        dsimp only [h]; rcases (hG_nn ω).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hr1.ne', zero_mul, Real.zero_rpow hr0.ne']
        · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      rw [← hrpow]; dsimp only [G]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hhMm_int : ∀ m ∈ s, Integrable (fun ω ↦ w m * (h ω * Mm m ω ^ 2)) μ :=
      fun m hm ↦ (hh_Lp.integrable_mul (hMm_sq_Lp m hm)).const_mul (w m)
    have hhStarX_int : ∀ m ∈ s, Integrable (fun ω ↦ w m * (hStar ω * ‖X m ω‖ ^ 2)) μ :=
      fun m hm ↦ (hhStar_Lp.integrable_mul (hX_sq_Lp m hm)).const_mul (w m)
    rw [show (fun ω ↦ G ω ^ r) = fun ω ↦ ∑ m ∈ s, w m * (h ω * Mm m ω ^ 2) from funext hhG,
      integral_finsetSum s hhMm_int]
    have hle : ∑ m ∈ s, ∫ ω, w m * (h ω * Mm m ω ^ 2) ∂μ ≤
        ∑ m ∈ s, w m * (4 * ∫ ω, hStar ω * ‖X m ω‖ ^ 2 ∂μ) :=
      Finset.sum_le_sum fun m hm ↦ by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_mul_sq_partialSups_condExp_le hr N (hX m hm) hh_nn hh_Lp) (hw m hm)
    refine hle.trans_eq ?_
    have hpull4 : ∑ m ∈ s, w m * (4 * ∫ ω, hStar ω * ‖X m ω‖ ^ 2 ∂μ) =
        4 * ∑ m ∈ s, ∫ ω, w m * (hStar ω * ‖X m ω‖ ^ 2) ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul]; ring
    rw [hpull4, ← integral_finsetSum s hhStarX_int]
    congr 2 with ω; dsimp only [F]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 3: Combine Hölder's inequality for `(hStar, F)` with Doob's `L^{r'}` maximal inequality.
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hrq.symm
    (.of_forall hhStar_nn) (.of_forall hF_nn) hhStar_Lp hF_Lp
  have hdoob := hwProc_submg.integral_rpow_partialSups_le
    (.of_forall fun _ ↦ le_max_right _ 0) hr'1 hwProc_Lp
  rw [show r' / (r' - 1) = r by dsimp only [r']; field_simp [hr1.ne']; ring] at hdoob
  have hwN_le_G : ∫ ω, wProc N ω ^ r' ∂μ ≤ ∫ ω, G ω ^ r ∂μ := by
    have hh_rpow_int : Integrable (fun ω ↦ ‖h ω‖ ^ r') μ := by
      have h1 := (integrable_norm_rpow_iff hh_Lp.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hr'0) ENNReal.ofReal_ne_top).mpr hh_Lp
      rwa [ENNReal.toReal_ofReal hr'0.le] at h1
    have hlhs : ∫ ω, wProc N ω ^ r' ∂μ = ∫ ω, ‖μ[h | 𝒢 N] ω‖ ^ r' ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hwProc_ae, condExp_nonneg (m := 𝒢 N) (.of_forall hh_nn)] with ω hwω hnn
      have hnn' : 0 ≤ μ[h | 𝒢 N] ω := hnn
      change wProc N ω ^ r' = ‖μ[h | 𝒢 N] ω‖ ^ r'
      rw [hwω, Real.norm_of_nonneg hnn']
    have hrhs : ∫ ω, ‖h ω‖ ^ r' ∂μ = ∫ ω, G ω ^ r ∂μ := integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [h]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG_nn ω) _), ← Real.rpow_mul (hG_nn ω),
        show (r - 1) * r' = r by dsimp only [r']; exact mul_div_cancel₀ _ hr1.ne'])
    rw [hlhs, ← hrhs]
    exact integral_norm_condExp_rpow_le (m := 𝒢 N) hr'1.le hh_rpow_int
  -- Step 4: Cancel `IG ^ (1 - 1 / r)` when `IG > 0` and raise to power `r`.
  set IG := ∫ ω, G ω ^ r ∂μ
  set IF := ∫ ω, F ω ^ r ∂μ
  have hIG_nn : 0 ≤ IG := integral_nonneg fun ω ↦ Real.rpow_nonneg (hG_nn ω) r
  have hIF_nn : 0 ≤ IF := integral_nonneg fun ω ↦ Real.rpow_nonneg (hF_nn ω) r
  rcases eq_or_lt_of_le hIG_nn with hIG0 | hIG_pos
  · rw [← hIG0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) r) hIF_nn
  have hhStar_rpow_le : (∫ ω, hStar ω ^ r' ∂μ) ^ (1 / r') ≤ r * IG ^ (1 / r') := by
    have h2 := Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hhStar_nn ω) r')
      (hdoob.trans (mul_le_mul_of_nonneg_left hwN_le_G (Real.rpow_nonneg hr0.le r')))
      (one_div_nonneg.mpr hr'0.le)
    rwa [Real.mul_rpow (Real.rpow_nonneg hr0.le r') hIG_nn, ← Real.rpow_mul hr0.le,
      mul_one_div_cancel hr'0.ne', Real.rpow_one] at h2
  have hcomb : IG ≤ (4 * r) * IG ^ (1 - 1 / r) * IF ^ (1 / r) := by
    have h1 := hsum_fs.trans (mul_le_mul_of_nonneg_left hholder (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right hhStar_rpow_le (Real.rpow_nonneg hIF_nn (1 / r))
    rw [show 1 / r' = 1 - 1 / r by dsimp only [r']; field_simp [hr0.ne']] at h1 h2
    linarith
  have hsplit : IG = IG ^ (1 - 1 / r) * IG ^ (1 / r) := by
    rw [← Real.rpow_add hIG_pos]; ring_nf; exact (Real.rpow_one IG).symm
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hIG_nn _)
    (by nlinarith [hsplit, Real.rpow_pos_of_pos hIG_pos (1 - 1 / r)] :
      IG ^ (1 / r) ≤ (4 * r) * IF ^ (1 / r)) hr0.le
  rwa [← Real.rpow_mul hIG_nn, one_div_mul_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hIF_nn _), ← Real.rpow_mul hIF_nn,
    one_div_mul_cancel hr0.ne', Real.rpow_one] at hrpow

/-- **Weighted `ℓ²`-valued Doob maximal inequality (`L^{2r}` seminorm form).** For any finite
measure `μ`, discrete filtration `𝒢`, real Banach space `E`, real exponent `r > 1`, finite family
`X : ι → Ω → E` in `L^{2r}(μ)` on `s : Finset ι`, nonnegative weights `w m ≥ 0` (`m ∈ s`), and
horizon `N : ℕ`,
`eLpNorm (fun ω ↦ √(∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2))`
`(ENNReal.ofReal (2 * r)) μ`
`≤ ENNReal.ofReal (2 * √r) * eLpNorm (fun ω ↦ √(∑ m ∈ s, w m * ‖X m ω‖ ^ 2))`
`(ENNReal.ofReal (2 * r)) μ`. -/
theorem eLpNorm_sqrt_sum_mul_sq_partialSups_condExp_le {Ω ι E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r)
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (N : ℕ)
    {X : ι → Ω → E} (hX : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) μ) :
    eLpNorm (fun ω ↦
        √(∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2))
      (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (2 * √r) *
        eLpNorm (fun ω ↦ √(∑ m ∈ s, w m * ‖X m ω‖ ^ 2)) (ENNReal.ofReal (2 * r)) μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h2r0 : 0 < 2 * r := by positivity
  let G : Ω → ℝ := fun ω ↦ ∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2
  let F : Ω → ℝ := fun ω ↦ ∑ m ∈ s, w m * ‖X m ω‖ ^ 2
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw m hm) (sq_nonneg _)
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw m hm) (sq_nonneg _)
  have hG_Lp : MemLp G (ENNReal.ofReal r) μ := memLp_sum_mul_sq_partialSups hr s w N hX
  have hF_Lp : MemLp F (ENNReal.ofReal r) μ :=
    memLp_finsetSum s fun m hm ↦ (memLp_sq_of_memLp_two_mul (hX m hm)).const_mul (w m)
  have hnorm_sqrt : ∀ {H : Ω → ℝ}, (∀ ω, 0 ≤ H ω) → MemLp H (ENNReal.ofReal r) μ →
      eLpNorm (fun ω ↦ √(H ω)) (ENNReal.ofReal (2 * r)) μ =
        ENNReal.ofReal (∫ ω, H ω ^ r ∂μ) ^ (1 / (2 * r)) := by
    intro H hH_nn hH_Lp
    have hHr_int : Integrable (fun ω ↦ H ω ^ r) μ := by
      have h1 := (integrable_norm_rpow_iff hH_Lp.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top).mpr hH_Lp
      rw [ENNReal.toReal_ofReal hr0.le] at h1
      exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hH_nn ω)])
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr h2r0)
      ENNReal.ofReal_ne_top (Real.continuous_sqrt.comp_aestronglyMeasurable
        hH_Lp.aestronglyMeasurable),
      ENNReal.toReal_ofReal h2r0.le,
      ofReal_integral_eq_lintegral_ofReal hHr_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (hH_nn ω) r)]
    congr 1; refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg (H ω)),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg (H ω)) h2r0.le,
      Real.rpow_mul (Real.sqrt_nonneg (H ω)), Real.rpow_two, Real.sq_sqrt (hH_nn ω)]
  rw [hnorm_sqrt hG_nn hG_Lp, hnorm_sqrt hF_nn hF_Lp]
  have hmom := integral_rpow_sum_mul_sq_partialSups_condExp_le (𝒢 := 𝒢) hr s hw N hX
  have hrpow := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmom)
    (one_div_nonneg.mpr h2r0.le)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) r),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr h2r0.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) r)
      (one_div_nonneg.mpr h2r0.le),
    ← Real.rpow_mul (by positivity),
    show r * (1 / (2 * r)) = (1 / 2 : ℝ) by field_simp [hr0.ne'],
    show (4 * r) ^ (1 / 2 : ℝ) = 2 * √r by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hrpow
  exact hrpow

/-! ### Concrete non-vacuity benchmark -/

private def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp only [fairCoin, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private def boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> simp_all
  le' | 0 => bot_le | _ + 1 => le_rfl

private lemma one_ne_neg_one_complex : (1 : ℂ) ≠ -1 := by
  intro h; have := congrArg Complex.re h; norm_num at this

private lemma stronglyMeasurable_bool {E : Type*} [AddZeroClass E] [TopologicalSpace E]
    [ContinuousAdd E] (f : Bool → E) : StronglyMeasurable f := by
  have heq : f = ({true} : Set Bool).indicator (fun _ ↦ f true) +
      ({false} : Set Bool).indicator (fun _ ↦ f false) := by
    ext b; cases b <;> simp
  rw [heq]
  exact (stronglyMeasurable_const.indicator (.singleton true)).add
    (stronglyMeasurable_const.indicator (.singleton false))

/-- **Non-vacuity benchmark (weighted `ℓ²`-valued Doob maximal inequality).** For every `r > 1`,
on `(Bool, fairCoin)` with index set `s = {0, 1}`, positive weights `w 0 = 1`, `w 1 = 2`, and a
genuinely non-constant 2-component complex terminal family `X`, the terminal `r`-th moment is
strictly positive and both the `(4 * r) ^ r` moment inequality and the `2 * √r` `L^{2r}` seminorm
inequality hold. -/
theorem exists_weighted_vector_doob_witness {r : ℝ} (hr : 1 < r) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → Bool → ℂ),
      (∀ m ∈ s, 0 < w m) ∧
      X 0 true ≠ X 0 false ∧ X 1 true ≠ X 1 false ∧
      0 < ∫ b, (∑ m ∈ s, w m * ‖X m b‖ ^ 2) ^ r ∂μ ∧
      ∫ b, (∑ m ∈ s, w m * (partialSups (fun k b' ↦ ‖μ[X m | 𝒢 k] b'‖) 1 b) ^ 2) ^ r ∂μ ≤
        (4 * r) ^ r * ∫ b, (∑ m ∈ s, w m * ‖X m b‖ ^ 2) ^ r ∂μ ∧
      eLpNorm (fun b ↦
          √(∑ m ∈ s, w m * (partialSups (fun k b' ↦ ‖μ[X m | 𝒢 k] b'‖) 1 b) ^ 2))
        (ENNReal.ofReal (2 * r)) μ ≤
        ENNReal.ofReal (2 * √r) *
          eLpNorm (fun b ↦ √(∑ m ∈ s, w m * ‖X m b‖ ^ 2)) (ENNReal.ofReal (2 * r)) μ := by
  let s : Finset ℕ := {0, 1}
  let w : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 2
  let X : ℕ → Bool → ℂ := fun m b ↦
    if m = 0 then (if b then 1 else -1) else (if b then 1 + Complex.I else 1 - Complex.I)
  have hw_pos : ∀ m ∈ s, 0 < w m := by
    intro m hm; rcases Finset.mem_insert.mp hm with rfl | hm1 <;> simp_all [w]
  have hw_nn : ∀ m ∈ s, 0 ≤ w m := fun m hm ↦ (hw_pos m hm).le
  have hX_Lp : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) fairCoin := fun m _ ↦
    MemLp.of_bound (stronglyMeasurable_bool (X m)).aestronglyMeasurable 2 (.of_forall fun b ↦ by
      dsimp only [X]; split_ifs
      · simp
      · simp
      · exact (norm_add_le (1 : ℂ) Complex.I).trans (by norm_num)
      · exact (norm_sub_le (1 : ℂ) Complex.I).trans (by norm_num))
  have hneq1 : X 1 true ≠ X 1 false := by
    intro h; have := congrArg Complex.im h; simp [X] at this; norm_num at this
  refine ⟨fairCoin, inferInstance, boolStepFiltration, s, w, X, hw_pos,
    one_ne_neg_one_complex, hneq1, ?_,
    integral_rpow_sum_mul_sq_partialSups_condExp_le hr s hw_nn 1 hX_Lp,
    eLpNorm_sqrt_sum_mul_sq_partialSups_condExp_le hr s hw_nn 1 hX_Lp⟩
  have hpt : ∀ b : Bool, 1 ≤ (∑ m ∈ s, w m * ‖X m b‖ ^ 2) ^ r := fun b ↦ by
    have h0 : w 0 * ‖X 0 b‖ ^ 2 ≤ ∑ m ∈ s, w m * ‖X m b‖ ^ 2 :=
      Finset.single_le_sum (f := fun m ↦ w m * ‖X m b‖ ^ 2)
        (fun m hm ↦ mul_nonneg (hw_nn m hm) (sq_nonneg _)) (Finset.mem_insert_self 0 {1})
    have h0_eq : w 0 * ‖X 0 b‖ ^ 2 = 1 := by cases b <;> simp [w, X]
    exact Real.one_le_rpow (by linarith) (zero_lt_one.trans hr).le
  have hint : Integrable (fun b ↦ (∑ m ∈ s, w m * ‖X m b‖ ^ 2) ^ r) fairCoin :=
    Integrable.of_bound (stronglyMeasurable_bool _).aestronglyMeasurable
      (max ((∑ m ∈ s, w m * ‖X m true‖ ^ 2) ^ r) ((∑ m ∈ s, w m * ‖X m false‖ ^ 2) ^ r))
      (.of_forall fun b ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg
          (Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw_nn m hm) (sq_nonneg _)) r)]
        cases b
        · exact le_max_right _ _
        · exact le_max_left _ _)
  have hle := integral_mono (integrable_const (1 : ℝ)) hint hpt
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
  exact zero_lt_one.trans_le hle

end ProbabilityTheory
