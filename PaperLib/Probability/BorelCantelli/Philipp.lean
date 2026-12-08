module

public import PaperLib.Probability.BorelCantelli.KochenStone
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Moments.Chebyshev

/-!
# Philipp's Quantitative Borel–Cantelli Law via Gál–Koksma Dyadic Chaining

This module develops window event counting `ProbabilityTheory.windowEventCount`, Philipp's
window second-moment bound under summable one-sided mixing coefficients, the Gál–Koksma dyadic
chaining decomposition `ProbabilityTheory.dyadicBlocks`, and Philipp's (1967) quantitative
Borel–Cantelli asymptotic discrepancy theorem (in `IsBigO`, explicit constant, simultaneous
all-`ε > 0`, and 1-indexed `Finset.Icc 1 N` forms), together with positive witnesses on `Bool`
and `ℕ → Bool` and a divergence-hypothesis sharpness counterexample on `[0, 1]`.

## Main declarations

- `ProbabilityTheory.windowEventCount`, `ProbabilityTheory.integral_sq_windowEventCount_sub_le`.
- `ProbabilityTheory.dyadicBlocks`, `ProbabilityTheory.dyadicBlocks_nodup`,
  `ProbabilityTheory.length_dyadicBlocks_le`, `ProbabilityTheory.mem_dyadicBlocks_bound`,
  `ProbabilityTheory.mem_dyadicBlocks_fst_lt`, `ProbabilityTheory.sum_map_dyadicBlocks`.
- `ProbabilityTheory.ae_exists_forall_abs_prefixEventCount_sub_le_of_philipp`,
  `ProbabilityTheory.ae_isBigO_prefixEventCount_sub_of_philipp`,
  `ProbabilityTheory.ae_forall_pos_exists_forall_abs_prefixEventCount_sub_le_of_philipp`,
  `ProbabilityTheory.ae_forall_pos_isBigO_prefixEventCount_sub_of_philipp`.
- `ProbabilityTheory.ae_exists_forall_abs_sum_Icc_sub_le_of_philipp`,
  `ProbabilityTheory.ae_isBigO_sum_Icc_sub_of_philipp`,
  `ProbabilityTheory.ae_forall_pos_exists_forall_abs_sum_Icc_sub_le_of_philipp`,
  `ProbabilityTheory.ae_forall_pos_isBigO_sum_Icc_sub_of_philipp`.
- `ProbabilityTheory.philipp_bernoulli_one_const_true_witness`,
  `ProbabilityTheory.philipp_fair_bernoulli_const_univ_witness`,
  `ProbabilityTheory.philipp_fair_bernoulli_const_true_mixing_counterexample`,
  `ProbabilityTheory.philipp_infinitePi_fair_bernoulli_witness`,
  `ProbabilityTheory.philipp_divergent_sum_sharpness`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section WindowEventCount

variable {Ω : Type*}

/-- Window occupation count `ω ↦ ∑ k ∈ Finset.Ico a b, (E k).indicator 1 ω` of
`E : ℕ → Set Ω` over the half-open index interval `[a, b)`. -/
noncomputable def windowEventCount (E : ℕ → Set Ω) (a b : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ k ∈ Finset.Ico a b, (E k).indicator (1 : Ω → ℝ) ω

/-- Definitional equality unfolding `ProbabilityTheory.windowEventCount` as a function `Ω → ℝ`. -/
lemma windowEventCount_def (E : ℕ → Set Ω) (a b : ℕ) :
    windowEventCount E a b = fun ω ↦ ∑ k ∈ Finset.Ico a b, (E k).indicator (1 : Ω → ℝ) ω := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.windowEventCount`. -/
@[simp, grind =]
lemma windowEventCount_apply (E : ℕ → Set Ω) (a b : ℕ) (ω : Ω) :
    windowEventCount E a b ω = ∑ k ∈ Finset.Ico a b, (E k).indicator (1 : Ω → ℝ) ω := by rfl

/-- On `[0, b)`, `ProbabilityTheory.windowEventCount` coincides with `prefixEventCount`. -/
@[simp, grind =]
lemma windowEventCount_zero_left (E : ℕ → Set Ω) (b : ℕ) :
    windowEventCount E 0 b = prefixEventCount E b := by
  ext ω; simp [Nat.Ico_zero_eq_range]

/-- On an empty diagonal window `[a, a)`, `ProbabilityTheory.windowEventCount` is `0`. -/
@[simp, grind =]
lemma windowEventCount_self (E : ℕ → Set Ω) (a : ℕ) : windowEventCount E a a = 0 := by
  ext ω; simp

/-- When `b ≤ a`, `ProbabilityTheory.windowEventCount E a b` is identically `0`. -/
lemma windowEventCount_of_le (E : ℕ → Set Ω) {a b : ℕ} (h : b ≤ a) :
    windowEventCount E a b = 0 := by
  ext ω; simp [Finset.Ico_eq_empty_of_le h]

/-- Difference representation
`windowEventCount E a b ω = prefixEventCount E b ω - prefixEventCount E a ω` for `a ≤ b`. -/
theorem windowEventCount_eq_prefixEventCount_sub (E : ℕ → Set Ω) {a b : ℕ} (hab : a ≤ b) (ω : Ω) :
    windowEventCount E a b ω = prefixEventCount E b ω - prefixEventCount E a ω := by
  have h := Finset.sum_range_add_sum_Ico (fun k ↦ (E k).indicator (1 : Ω → ℝ) ω) hab
  simp only [prefixEventCount_apply, windowEventCount_apply]
  linarith

/-- Interval additivity of `ProbabilityTheory.windowEventCount` across `a ≤ b ≤ c`. -/
theorem windowEventCount_add_windowEventCount (E : ℕ → Set Ω) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (ω : Ω) :
    windowEventCount E a b ω + windowEventCount E b c ω = windowEventCount E a c ω := by
  rw [windowEventCount_eq_prefixEventCount_sub E hab ω,
    windowEventCount_eq_prefixEventCount_sub E hbc ω,
    windowEventCount_eq_prefixEventCount_sub E (hab.trans hbc) ω]
  ring

/-- Nonnegativity `0 ≤ windowEventCount E a b ω` for all `a b : ℕ` and `ω : Ω`. -/
theorem windowEventCount_nonneg (E : ℕ → Set Ω) (a b : ℕ) (ω : Ω) :
    0 ≤ windowEventCount E a b ω :=
  Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω

variable [MeasurableSpace Ω]

/-- Bochner integrability of `windowEventCount E a b` on a finite measure space. -/
theorem integrable_windowEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {a b : ℕ}
    (hE : ∀ k ∈ Finset.Ico a b, MeasurableSet (E k)) :
    Integrable (windowEventCount E a b) μ := by
  rw [windowEventCount_def]
  exact integrable_sum_indicator_one μ (Finset.Ico a b) E hE

/-- First moment `∫ ω, windowEventCount E a b ω ∂μ = ∑ k ∈ Finset.Ico a b, μ.real (E k)`. -/
theorem integral_windowEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {a b : ℕ}
    (hE : ∀ k ∈ Finset.Ico a b, MeasurableSet (E k)) :
    ∫ ω, windowEventCount E a b ω ∂μ = ∑ k ∈ Finset.Ico a b, μ.real (E k) := by
  simp only [windowEventCount_apply]
  exact PaperLib.ProbabilityTheory.integral_sum_indicator_one μ (Finset.Ico a b) E hE

/-- Bochner integrability of `(windowEventCount E a b ·) ^ 2` on a finite measure space. -/
theorem integrable_sq_windowEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    {a b : ℕ} (hE : ∀ k ∈ Finset.Ico a b, MeasurableSet (E k)) :
    Integrable (fun ω ↦ (windowEventCount E a b ω) ^ 2) μ := by
  simp only [windowEventCount_apply]
  exact integrable_sq_sum_indicator_one μ (Finset.Ico a b) E hE

/-- Second moment of `windowEventCount E a b` as the window pair-correlation sum. -/
theorem integral_sq_windowEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {a b : ℕ}
    (hE : ∀ k ∈ Finset.Ico a b, MeasurableSet (E k)) :
    ∫ ω, (windowEventCount E a b ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico a b, μ.real (E i ∩ E j) := by
  simp only [windowEventCount_apply]
  exact integral_sq_sum_indicator_one μ (Finset.Ico a b) E hE

/-- Bochner integrability of
`(windowEventCount E a b ω - ∑ k ∈ Finset.Ico a b, μ.real (E k)) ^ 2`. -/
theorem integrable_sq_windowEventCount_sub (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    {a b : ℕ} (hE : ∀ k ∈ Finset.Ico a b, MeasurableSet (E k)) :
    Integrable
      (fun ω ↦ (windowEventCount E a b ω - ∑ k ∈ Finset.Ico a b, μ.real (E k)) ^ 2) μ := by
  set Φ : ℝ := ∑ k ∈ Finset.Ico a b, μ.real (E k)
  have h : (fun ω ↦ (windowEventCount E a b ω - Φ) ^ 2) =
      fun ω ↦ (windowEventCount E a b ω ^ 2 - 2 * Φ * windowEventCount E a b ω) + Φ ^ 2 := by
    ext; ring
  exact h ▸ (((integrable_sq_windowEventCount μ hE).sub
    ((integrable_windowEventCount μ hE).const_mul (2 * Φ))).add (integrable_const _))

private lemma sum_filter_lt_sub_le_tsum {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s with j < i, c (i - j) ≤ ∑' k : ℕ, c k := by
  classical
  have himg : ((s.filter (· < i)).image (fun j ↦ i - j)).sum c =
      ∑ j ∈ s with j < i, c (i - j) := by
    refine Finset.sum_image fun a ha b hb hab ↦ ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    omega
  rw [← himg]
  exact hc_sum.sum_le_tsum _ fun k _ ↦ hc_nn k

private lemma integral_sq_sum_indicator_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} {s : Finset ℕ} (hE : ∀ k ∈ s, MeasurableSet (E k))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l ∈ s → n ∈ s → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) :
    ∫ ω, ((∑ k ∈ s, (E k).indicator (1 : Ω → ℝ) ω) - ∑ k ∈ s, μ.real (E k)) ^ 2 ∂μ ≤
      (1 + 2 * ∑' k : ℕ, c k) * ∑ k ∈ s, μ.real (E k) := by
  classical
  set W : Ω → ℝ := fun ω ↦ ∑ k ∈ s, (E k).indicator (1 : Ω → ℝ) ω
  set Φ : ℝ := ∑ k ∈ s, μ.real (E k)
  have hexpand : (fun ω ↦ (W ω - Φ) ^ 2) = fun ω ↦ (W ω ^ 2 - 2 * Φ * W ω) + Φ ^ 2 := by
    ext; ring
  have hint_sq : Integrable (fun ω ↦ W ω ^ 2) μ := integrable_sq_sum_indicator_one μ s E hE
  have hint_lin : Integrable (fun ω ↦ 2 * Φ * W ω) μ :=
    (integrable_sum_indicator_one μ s E hE).const_mul (2 * Φ)
  have hint_diff : Integrable (fun ω ↦ W ω ^ 2 - 2 * Φ * W ω) μ := hint_sq.sub hint_lin
  rw [hexpand, integral_add hint_diff (integrable_const (Φ ^ 2)),
    integral_sub hint_sq hint_lin, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sq_sum_indicator_one μ s E hE,
    PaperLib.ProbabilityTheory.integral_sum_indicator_one μ s E hE]
  have hΦ_sq : Φ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i) * μ.real (E j) := by
    simp only [Φ, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hvar_eq :
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - 2 * Φ * Φ + Φ ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) := by
    rw [show (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - 2 * Φ * Φ + Φ ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - Φ ^ 2 by ring, hΦ_sq]
    simp only [← Finset.sum_sub_distrib]
  rw [hvar_eq]
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
        (if i = j then μ.real (E i) else 0) +
          (if j < i then μ.real (E i) * c (i - j) else 0) +
          (if i < j then μ.real (E j) * c (j - i) else 0) := by
    intro i hi j hj
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij.ne, ↓reduceIte, not_lt.mpr hij.le, hij, zero_add]
      rw [Set.inter_comm]
      linarith [hmix hi hj hij, mul_comm (μ.real (E j)) (μ.real (E i))]
    · simp only [↓reduceIte, lt_self_iff_false, add_zero, Set.inter_self]
      have hsq_nn : 0 ≤ μ.real (E i) * μ.real (E i) := mul_self_nonneg _
      linarith
    · simp only [hij.ne', ↓reduceIte, hij, not_lt.mpr hij.le, zero_add, add_zero]
      linarith [hmix hj hi hij]
  have hsum_le :
      ∑ i ∈ s, ∑ j ∈ s, (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) ≤
        ∑ i ∈ s, μ.real (E i) +
          (∑ i ∈ s, ∑ j ∈ s, if j < i then μ.real (E i) * c (i - j) else 0) +
          (∑ i ∈ s, ∑ j ∈ s, if i < j then μ.real (E j) * c (j - i) else 0) := by
    refine (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have htri : ∀ t : Finset ℕ,
      (∑ i ∈ t, ∑ j ∈ t, if j < i then μ.real (E i) * c (i - j) else 0) ≤
        (∑' k : ℕ, c k) * ∑ i ∈ t, μ.real (E i) := fun t ↦ by
    calc (∑ i ∈ t, ∑ j ∈ t, if j < i then μ.real (E i) * c (i - j) else 0)
        = ∑ i ∈ t, μ.real (E i) * ∑ j ∈ t with j < i, c (i - j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ ∑ i ∈ t, μ.real (E i) * ∑' k : ℕ, c k :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (sum_filter_lt_sub_le_tsum hc_nn hc_sum t i)
                measureReal_nonneg
      _ = (∑' k : ℕ, c k) * ∑ i ∈ t, μ.real (E i) := by rw [← Finset.sum_mul, mul_comm]
  have hhi :
      (∑ i ∈ s, ∑ j ∈ s, if i < j then μ.real (E j) * c (j - i) else 0) ≤
        (∑' k : ℕ, c k) * Φ := by
    rw [Finset.sum_comm]
    exact htri s
  linarith [htri s]

/-- **Philipp window variance bound**: under one-sided summable mixing `c ≥ 0`, the centered
second moment of `windowEventCount E a b` is at most
`(1 + 2 * ∑' k, c k) * ∑ k ∈ Ico a b, μ.real (E k)`. -/
theorem integral_sq_windowEventCount_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (a b : ℕ) :
    ∫ ω, (windowEventCount E a b ω - ∑ k ∈ Finset.Ico a b, μ.real (E k)) ^ 2 ∂μ ≤
      (1 + 2 * ∑' k : ℕ, c k) * ∑ k ∈ Finset.Ico a b, μ.real (E k) := by
  simp only [windowEventCount_apply]
  exact integral_sq_sum_indicator_sub_le (fun k _ ↦ hE k) hc_nn hc_sum fun _ _ _ _ h ↦ hmix h

end WindowEventCount

section DyadicBlocks

/-- Recursive dyadic block decomposition of `[0, k)` into pairs `(j, m)` representing
`[m * 2 ^ j, (m + 1) * 2 ^ j)`. -/
def dyadicBlocks : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let half := (dyadicBlocks ((k + 1) / 2)).map fun p ↦ (p.1 + 1, p.2)
    if (k + 1) % 2 = 1 then half ++ [(0, k)] else half

/-- At `0`, `ProbabilityTheory.dyadicBlocks 0` is the empty list. -/
@[simp, grind =]
lemma dyadicBlocks_zero : dyadicBlocks 0 = [] := by rw [dyadicBlocks]

/-- One-step recurrence for `ProbabilityTheory.dyadicBlocks (k + 1)`. -/
lemma dyadicBlocks_succ (k : ℕ) :
    dyadicBlocks (k + 1) =
      if (k + 1) % 2 = 1 then
        (dyadicBlocks ((k + 1) / 2)).map (fun p ↦ (p.1 + 1, p.2)) ++ [(0, k)]
      else (dyadicBlocks ((k + 1) / 2)).map (fun p ↦ (p.1 + 1, p.2)) := by
  rw [dyadicBlocks]

/-- Positive-index recurrence for `ProbabilityTheory.dyadicBlocks k` (`0 < k`). -/
lemma dyadicBlocks_pos {k : ℕ} (hk : 0 < k) :
    dyadicBlocks k =
      if k % 2 = 1 then
        (dyadicBlocks (k / 2)).map (fun p ↦ (p.1 + 1, p.2)) ++ [(0, k - 1)]
      else (dyadicBlocks (k / 2)).map (fun p ↦ (p.1 + 1, p.2)) := by
  cases k with
  | zero => contradiction
  | succ k => simp [dyadicBlocks_succ]

/-- All dyadic blocks produced by `ProbabilityTheory.dyadicBlocks k` are pairwise distinct. -/
theorem dyadicBlocks_nodup : ∀ k : ℕ, (dyadicBlocks k).Nodup := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ih_half : (dyadicBlocks ((k + 1) / 2)).Nodup := ih _ (by omega)
      have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
        intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
        simp only [Prod.mk.injEq, add_left_inj] at hab
        exact Prod.ext hab.1 hab.2
      have hmap : ((dyadicBlocks ((k + 1) / 2)).map (fun p ↦ (p.1 + 1, p.2))).Nodup :=
        ih_half.map hinj
      rw [dyadicBlocks_succ]
      split_ifs with hmod
      · rw [List.nodup_append]
        refine ⟨hmap, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
        simp only [List.mem_map, List.mem_singleton] at hx hy
        rcases hx with ⟨p, _, rfl⟩
        rw [hy]
        intro h
        exact absurd (congrArg Prod.fst h) (by simp)
      · exact hmap

/-- Length bound `(dyadicBlocks k).length ≤ n` whenever `k < 2 ^ n`. -/
theorem length_dyadicBlocks_le : ∀ {n k : ℕ}, k < 2 ^ n → (dyadicBlocks k).length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have hhalf : (k + 1) / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hlen := ih hhalf
      rw [dyadicBlocks_succ]
      split_ifs <;> simp only [List.length_append, List.length_map, List.length_singleton] <;>
        omega

/-- Endpoint bound `(m + 1) * 2 ^ j ≤ k` for every `(j, m) ∈ dyadicBlocks k`. -/
theorem mem_dyadicBlocks_bound :
    ∀ {k j m : ℕ}, (j, m) ∈ dyadicBlocks k → (m + 1) * 2 ^ j ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j m hmem
    cases k with
    | zero => simp at hmem
    | succ k =>
      rw [dyadicBlocks_succ] at hmem
      split_ifs at hmem with hmod
      · simp only [List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨j', m'⟩, hmem', rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hb := ih ((k + 1) / 2) (by omega) hmem'
          calc (m' + 1) * 2 ^ (j' + 1) = 2 * ((m' + 1) * 2 ^ j') := by rw [pow_succ]; ring
            _ ≤ 2 * ((k + 1) / 2) := Nat.mul_le_mul_left 2 hb
            _ ≤ k + 1 := by omega
        · simp
      · simp only [List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨j', m'⟩, hmem', rfl, rfl⟩
        have hb := ih ((k + 1) / 2) (by omega) hmem'
        calc (m' + 1) * 2 ^ (j' + 1) = 2 * ((m' + 1) * 2 ^ j') := by rw [pow_succ]; ring
          _ ≤ 2 * ((k + 1) / 2) := Nat.mul_le_mul_left 2 hb
          _ ≤ k + 1 := by omega

/-- Scale bound `j < n` for every `(j, m) ∈ dyadicBlocks k` when `k < 2 ^ n`. -/
theorem mem_dyadicBlocks_fst_lt :
    ∀ {n k j m : ℕ}, k < 2 ^ n → (j, m) ∈ dyadicBlocks k → j < n := by
  intro n
  induction n with
  | zero =>
    intro k j m hk hmem
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp at hmem
  | succ n ih =>
    intro k j m hk hmem
    cases k with
    | zero => simp at hmem
    | succ k =>
      have hhalf : (k + 1) / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
      rw [dyadicBlocks_succ] at hmem
      split_ifs at hmem with hmod
      · simp only [List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨j', m'⟩, hmem', rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Nat.succ_lt_succ (ih hhalf hmem')
        · exact Nat.succ_pos n
      · simp only [List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨j', m'⟩, hmem', rfl, rfl⟩
        exact Nat.succ_lt_succ (ih hhalf hmem')

/-- Block-index bound `m < 2 ^ (n - j)` for every `(j, m) ∈ dyadicBlocks k` when `k < 2 ^ n`. -/
theorem mem_dyadicBlocks_snd_lt {n k j m : ℕ} (hk : k < 2 ^ n)
    (hmem : (j, m) ∈ dyadicBlocks k) : m < 2 ^ (n - j) := by
  have hj : j < n := mem_dyadicBlocks_fst_lt hk hmem
  have hb : (m + 1) * 2 ^ j ≤ k := mem_dyadicBlocks_bound hmem
  have hlt : (m + 1) * 2 ^ j < 2 ^ (n - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj.le]
    exact hb.trans_lt hk
  have hm1 : m + 1 < 2 ^ (n - j) := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- Additive interval sum identity over `ProbabilityTheory.dyadicBlocks k` for any interval
function `F : ℕ → ℕ → ℝ` satisfying `F a c = F a b + F b c` whenever `a ≤ b ≤ c`. -/
theorem sum_map_dyadicBlocks {F : ℕ → ℕ → ℝ}
    (hF : ∀ ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → F a c = F a b + F b c) :
    ∀ k : ℕ,
      ((dyadicBlocks k).map (fun p ↦ F (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1))).sum = F 0 k := by
  intro k
  induction k using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    cases k with
    | zero =>
      have h0 : F 0 0 = F 0 0 + F 0 0 := hF le_rfl le_rfl
      simp only [dyadicBlocks_zero, List.map_nil, List.sum_nil]
      linarith
    | succ k =>
      let G : ℕ → ℕ → ℝ := fun a b ↦ F (a * 2) (b * 2)
      have hG : ∀ ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → G a c = G a b + G b c :=
        fun a b c hab hbc ↦ hF (by omega) (by omega)
      have hrec :
          ((dyadicBlocks ((k + 1) / 2)).map
            (fun p ↦ G (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1))).sum = G 0 ((k + 1) / 2) :=
        ih ((k + 1) / 2) (by omega) hG
      have hmap_eq :
          (((dyadicBlocks ((k + 1) / 2)).map (fun p ↦ (p.1 + 1, p.2))).map
            (fun p ↦ F (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1))).sum =
            F 0 (((k + 1) / 2) * 2) := by
        rw [List.map_map]
        have heq :
            ((dyadicBlocks ((k + 1) / 2)).map
              ((fun p ↦ F (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1)) ∘ fun p ↦ (p.1 + 1, p.2))) =
            (dyadicBlocks ((k + 1) / 2)).map
              (fun p ↦ G (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1)) := by
          refine List.map_congr_left fun p _ ↦ ?_
          simp only [Function.comp_apply, G, pow_succ, mul_assoc]
        rw [heq, hrec]
      rw [dyadicBlocks_succ]
      split_ifs with hmod
      · rw [List.map_append, List.sum_append, hmap_eq]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero,
          mul_one]
        have hmul : ((k + 1) / 2) * 2 = k := by omega
        rw [hmul]
        exact (hF (Nat.zero_le k) (Nat.le_succ k)).symm
      · have hmul : ((k + 1) / 2) * 2 = k + 1 := by omega
        rw [hmap_eq, hmul]

end DyadicBlocks

section PhilippQuantitative

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sq_sum_list_le_length_mul_sum_sq {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum ^ 2 ≤ (L.length : ℝ) * (L.map (fun x ↦ (f x) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    set S : ℝ := (L.map f).sum
    set Q : ℝ := (L.map (fun x ↦ (f x) ^ 2)).sum
    set n : ℝ := (L.length : ℝ)
    by_cases hn : n = 0
    · have hL : L = [] := List.length_eq_zero_iff.mp (Nat.cast_eq_zero.mp hn)
      subst hL; simp [S, Q, n]
    · have hn_pos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
      have hid : n * ((n + 1) * ((f a) ^ 2 + Q) - (f a + S) ^ 2) =
          (n * f a - S) ^ 2 + (n + 1) * (n * Q - S ^ 2) := by ring
      have hpos : 0 ≤ (n * f a - S) ^ 2 + (n + 1) * (n * Q - S ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      nlinarith

private lemma sum_map_dyadicBlocks_le {n k : ℕ} (hk : k < 2 ^ n) (g : ℕ → ℕ → ℝ)
    (hg : ∀ j m, 0 ≤ g j m) :
    ((dyadicBlocks k).map (fun p ↦ g p.1 p.2)).sum ≤
      ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (2 ^ (n - j)), g j m := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range n).biUnion fun j ↦ (Finset.range (2 ^ (n - j))).image fun m ↦ (j, m)
  have hsub : (dyadicBlocks k).toFinset ⊆ S := by
    intro ⟨j, m⟩ hmem
    rw [List.mem_toFinset] at hmem
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (mem_dyadicBlocks_fst_lt hk hmem),
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (mem_dyadicBlocks_snd_lt hk hmem), rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range n)
      (fun j ↦ (Finset.range (2 ^ (n - j))).image fun m ↦ (j, m)) := by
    intro j₁ _ j₂ _ hj
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, _⟩
    rcases h₂ with ⟨_, _, h2, _⟩
    exact hj h2.symm
  have hsum_S : ∑ p ∈ S, g p.1 p.2 =
      ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (2 ^ (n - j)), g j m := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_image fun a _ b _ hab ↦ (Prod.mk.injEq .. |>.mp hab).2]
  rw [← hsum_S, ← List.sum_toFinset (fun p : ℕ × ℕ ↦ g p.1 p.2) (dyadicBlocks_nodup k)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg p.1 p.2

private lemma exists_philipp_index {φ : ℕ → ℝ} (hφ0 : φ 0 = 0) (hφ_mono : Monotone φ)
    (hφ_step : ∀ n, φ (n + 1) - φ n ≤ 1) (hφ_top : Tendsto φ atTop atTop) :
    ∃ ν : ℕ → ℕ, ν 0 = 0 ∧ Monotone ν ∧
      (∀ k : ℕ, (k : ℝ) ≤ φ (ν k) ∧ φ (ν k) < (k : ℝ) + 1) ∧
      (∀ N : ℕ, ν ⌊φ N⌋₊ ≤ N ∧ N < ν (⌊φ N⌋₊ + 1)) := by
  classical
  have hex : ∀ k : ℕ, ∃ N, (k : ℝ) ≤ φ N := fun k ↦ (hφ_top.eventually_ge_atTop (k : ℝ)).exists
  let ν : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hν0 : ν 0 = 0 := Nat.le_zero.mp (Nat.find_min' (hex 0) (by rw [Nat.cast_zero, hφ0]))
  refine ⟨ν, hν0, fun a b hab ↦
    Nat.find_min' (hex a) ((Nat.cast_le.mpr hab).trans (Nat.find_spec (hex b))), ?_, ?_⟩
  · intro k
    have hle : (k : ℝ) ≤ φ (ν k) := Nat.find_spec (hex k)
    refine ⟨hle, ?_⟩
    cases k with
    | zero => rw [hν0, hφ0, Nat.cast_zero, zero_add]; exact zero_lt_one
    | succ k =>
      have hν_pos : 1 ≤ ν (k + 1) := by
        by_contra! hlt
        have h0 : ν (k + 1) = 0 := Nat.lt_one_iff.mp hlt
        rw [h0, hφ0] at hle
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        linarith
      have hprev : φ (ν (k + 1) - 1) < ((k + 1 : ℕ) : ℝ) :=
        lt_of_not_ge (Nat.find_min (hex (k + 1)) (Nat.sub_one_lt_of_le hν_pos le_rfl))
      have hstep := hφ_step (ν (k + 1) - 1)
      rw [Nat.sub_add_cancel hν_pos] at hstep
      linarith
  · intro N
    have hφN_nn : 0 ≤ φ N := hφ0 ▸ hφ_mono (Nat.zero_le N)
    refine ⟨Nat.find_min' (hex ⌊φ N⌋₊) (Nat.floor_le hφN_nn), ?_⟩
    by_contra! hge
    have h1 : ((⌊φ N⌋₊ + 1 : ℕ) : ℝ) ≤ φ (ν (⌊φ N⌋₊ + 1)) := Nat.find_spec (hex (⌊φ N⌋₊ + 1))
    have h2 : φ (ν (⌊φ N⌋₊ + 1)) ≤ φ N := hφ_mono hge
    have h3 : φ N < ((⌊φ N⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (φ N)
    linarith

private noncomputable def philippGrid {Ω : Type*} (E : ℕ → Set Ω) (φ : ℕ → ℝ) (ν : ℕ → ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (2 ^ (n - j)),
    (windowEventCount E (ν (m * 2 ^ j)) (ν ((m + 1) * 2 ^ j)) ω -
      (φ (ν ((m + 1) * 2 ^ j)) - φ (ν (m * 2 ^ j)))) ^ 2

private lemma integral_philippGrid_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    {ν : ℕ → ℕ} (hν_mono : Monotone ν)
    (hν_bds : ∀ k : ℕ, (k : ℝ) ≤ (∑ i ∈ Finset.range (ν k), μ.real (E i)) ∧
      (∑ i ∈ Finset.range (ν k), μ.real (E i)) < (k : ℝ) + 1)
    (n : ℕ) :
    let φ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)
    Integrable (philippGrid E φ ν n) μ ∧ (∀ ω, 0 ≤ philippGrid E φ ν n ω) ∧
      ∫ ω, philippGrid E φ ν n ω ∂μ ≤ 2 * (1 + 2 * ∑' k : ℕ, c k) * (n : ℝ) * (2 : ℝ) ^ n := by
  dsimp only
  set φ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)
  set C₀ : ℝ := 1 + 2 * ∑' k : ℕ, c k
  let D : ℕ → ℕ → Ω → ℝ := fun j m ω ↦
    windowEventCount E (ν (m * 2 ^ j)) (ν ((m + 1) * 2 ^ j)) ω -
      (φ (ν ((m + 1) * 2 ^ j)) - φ (ν (m * 2 ^ j)))
  have hts : 0 ≤ ∑' k : ℕ, c k := tsum_nonneg hc_nn
  have hC₀_nn : 0 ≤ C₀ := by linarith
  have hΦ_eq : ∀ j m : ℕ,
      ∑ i ∈ Finset.Ico (ν (m * 2 ^ j)) (ν ((m + 1) * 2 ^ j)), μ.real (E i) =
        φ (ν ((m + 1) * 2 ^ j)) - φ (ν (m * 2 ^ j)) := fun j m ↦ by
    have hle : ν (m * 2 ^ j) ≤ ν ((m + 1) * 2 ^ j) :=
      hν_mono (Nat.mul_le_mul_right _ (Nat.le_succ m))
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ μ.real (E i)) hle
    simp only [φ]; linarith
  have hint_term : ∀ j m : ℕ, Integrable (fun ω ↦ (D j m ω) ^ 2) μ := fun j m ↦ by
    have h := integrable_sq_windowEventCount_sub μ (a := ν (m * 2 ^ j))
      (b := ν ((m + 1) * 2 ^ j)) (fun k _ ↦ hE k)
    simpa only [D, hΦ_eq j m] using h
  have hint_G : Integrable (philippGrid E φ ν n) μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦ hint_term j m
  have hnn_G : ∀ ω, 0 ≤ philippGrid E φ ν n ω :=
    fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hint_G, hnn_G, ?_⟩
  have hterm_le : ∀ j m : ℕ, ∫ ω, (D j m ω) ^ 2 ∂μ ≤ 2 * C₀ * (2 : ℝ) ^ j := fun j m ↦ by
    have hvar := integral_sq_windowEventCount_sub_le hE hc_nn hc_sum hmix
      (ν (m * 2 ^ j)) (ν ((m + 1) * 2 ^ j))
    simp only [hΦ_eq j m] at hvar
    have hup := (hν_bds ((m + 1) * 2 ^ j)).2
    have hlo := (hν_bds (m * 2 ^ j)).1
    have hdiff : φ (ν ((m + 1) * 2 ^ j)) - φ (ν (m * 2 ^ j)) ≤ 2 * (2 : ℝ) ^ j := by
      push_cast at hup hlo
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      linarith
    exact hvar.trans ((mul_le_mul_of_nonneg_left hdiff hC₀_nn).trans_eq (by ring))
  calc ∫ ω, philippGrid E φ ν n ω ∂μ
      = ∑ j ∈ Finset.range n, ∫ ω, ∑ m ∈ Finset.range (2 ^ (n - j)), (D j m ω) ^ 2 ∂μ :=
          integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦ hint_term j m
    _ = ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (2 ^ (n - j)), ∫ ω, (D j m ω) ^ 2 ∂μ :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun m _ ↦ hint_term j m
    _ ≤ ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (2 ^ (n - j)), (2 * C₀ * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ hterm_le j m
    _ = ∑ j ∈ Finset.range n, (2 * C₀ * (2 : ℝ) ^ n) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]
          have hj_le : j ≤ n := (Finset.mem_range.mp hj).le
          calc (2 : ℝ) ^ (n - j) * (2 * C₀ * (2 : ℝ) ^ j)
              = 2 * C₀ * ((2 : ℝ) ^ (n - j) * (2 : ℝ) ^ j) := by ring
            _ = 2 * C₀ * (2 : ℝ) ^ n := by rw [← pow_add, Nat.sub_add_cancel hj_le]
    _ = 2 * C₀ * (n : ℝ) * (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma ae_eventually_philippGrid_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    {ν : ℕ → ℕ} (hν_mono : Monotone ν)
    (hν_bds : ∀ k : ℕ, (k : ℝ) ≤ (∑ i ∈ Finset.range (ν k), μ.real (E i)) ∧
      (∑ i ∈ Finset.range (ν k), μ.real (E i)) < (k : ℝ) + 1)
    {ε : ℝ} (hε : 0 < ε) :
    let φ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * philippGrid E φ ν n ω ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε) := by
  dsimp only
  set φ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)
  set C₀ : ℝ := 1 + 2 * ∑' k : ℕ, c k
  let B : ℕ → Set Ω := fun n ↦
    {ω | (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε) < (n : ℝ) * philippGrid E φ ν n ω}
  let g : ℕ → ℝ := fun n ↦ 2 * C₀ * (1 / (n : ℝ) ^ (1 + 2 * ε))
  have hB_le : ∀ n : ℕ, μ (B n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    cases n with
    | zero =>
      have h0 : B 0 = ∅ := by
        ext ω
        simp [B, Real.zero_rpow (by linarith : (3 + 2 * ε : ℝ) ≠ 0)]
      rw [h0, measure_empty]; exact bot_le
    | succ n =>
      set m : ℕ := n + 1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
      have ⟨hint_G, hnn_G, hint_le⟩ := integral_philippGrid_le hE hc_nn hc_sum hmix hν_mono hν_bds m
      set a : ℝ := (2 : ℝ) ^ m * (m : ℝ) ^ (2 + 2 * ε)
      have ha_pos : 0 < a := by positivity
      have hη_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hint_sq : Integrable (fun ω ↦ (Real.sqrt (philippGrid E φ ν m ω)) ^ 2) μ := by
        simpa only [Real.sq_sqrt (hnn_G _), φ] using hint_G
      have hint_sq_le :
          ∫ ω, (Real.sqrt (philippGrid E φ ν m ω)) ^ 2 ∂μ ≤ 2 * C₀ * (m : ℝ) * (2 : ℝ) ^ m := by
        simpa only [Real.sq_sqrt (hnn_G _), φ, C₀] using hint_le
      have hB_eq : B m = {ω | Real.sqrt a < Real.sqrt (philippGrid E φ ν m ω)} := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, a]
        have hpow : (m : ℝ) ^ (3 + 2 * ε) = (m : ℝ) * (m : ℝ) ^ (2 + 2 * ε) := by
          rw [show (3 + 2 * ε : ℝ) = 1 + (2 + 2 * ε) by ring, Real.rpow_add hm_pos, Real.rpow_one]
        rw [hpow, show (2 : ℝ) ^ m * ((m : ℝ) * (m : ℝ) ^ (2 + 2 * ε)) =
          (m : ℝ) * ((2 : ℝ) ^ m * (m : ℝ) ^ (2 + 2 * ε)) by ring, mul_lt_mul_iff_right₀ hm_pos,
          Real.sqrt_lt_sqrt_iff ha_pos.le]
      rw [hB_eq]
      refine (TauCeti.meas_gt_le_div_sq_of_integral_sq_le hint_sq hint_sq_le hη_pos).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sq_sqrt ha_pos.le]
      have hpow2 : (m : ℝ) ^ (2 + 2 * ε) = (m : ℝ) * (m : ℝ) ^ (1 + 2 * ε) := by
        rw [show (2 + 2 * ε : ℝ) = 1 + (1 + 2 * ε) by ring, Real.rpow_add hm_pos, Real.rpow_one]
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hrp : (m : ℝ) ^ (1 + 2 * ε) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      simp only [a, g]
      rw [hpow2]
      field_simp [hm_pos.ne', h2m, hrp]
      rfl
  have hg_sum : Summable g :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left (2 * C₀)
  have htsum_ne_top : (∑' n, μ (B n)) ≠ ∞ :=
    ne_top_of_le_ne_top hg_sum.tsum_ofReal_ne_top (tsum_le_tsum hB_le)
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  exact hω.mono fun n hn ↦ by simpa only [B, Set.mem_ofPred_eq, not_lt] using hn

private lemma dyadic_log_step_bounds {x : ℝ} (hx : Real.exp 1 ≤ x) :
    let n : ℕ := Nat.log 2 (⌊x⌋₊ + 1) + 1
    (2 : ℝ) ^ n ≤ 4 * x ∧ (n : ℝ) ≤ (2 + (Real.log 2)⁻¹) * Real.log x ∧ 1 ≤ Real.log x := by
  dsimp only
  set k : ℕ := ⌊x⌋₊
  set n : ℕ := Nat.log 2 (k + 1) + 1
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hx_gt_two : (2 : ℝ) < x := hexp_gt_two.trans_le hx
  have hx_pos : 0 < x := (by norm_num : (0 : ℝ) < 2).trans hx_gt_two
  have hnat : 2 ^ (n - 1) ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  have hreal : (2 : ℝ) ^ (n - 1) ≤ (k : ℝ) + 1 := by exact_mod_cast hnat
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have h1_le_x : (1 : ℝ) ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx_gt_two.le
  have hn_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h2pow_le : (2 : ℝ) ^ n ≤ 4 * x := by linarith
  have hlog_ge_one : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pow : Real.log ((2 : ℝ) ^ (n - 1)) ≤ Real.log (2 * x) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow, Real.log_mul (by norm_num) hx_pos.ne'] at hlog_pow
  have hn_sub : ((n : ℝ) - 1) * Real.log 2 ≤ Real.log 2 + Real.log x := by
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hlog_pow
  have hdiv : (n : ℝ) - 1 ≤ 1 + Real.log x * (Real.log 2)⁻¹ := by
    have h := (le_div_iff₀ hlog2_pos).mpr
      (by linarith : ((n : ℝ) - 1) * Real.log 2 ≤ 1 * Real.log 2 + Real.log x)
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne', div_eq_mul_inv] at h
    exact h
  exact ⟨h2pow_le, by nlinarith, hlog_ge_one⟩

omit [MeasurableSpace Ω] in
private lemma dyadic_block_abs_le {E : ℕ → Set Ω} (φ : ℕ → ℝ) (hφ0 : φ 0 = 0)
    {ν : ℕ → ℕ} (hν0 : ν 0 = 0) (hν_mono : Monotone ν) {ε : ℝ} {ω : Ω} {n m : ℕ}
    (hm_lt : m < 2 ^ n)
    (hG_le : (n : ℝ) * philippGrid E φ ν n ω ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε)) :
    |prefixEventCount E (ν m) ω - φ (ν m)| ≤
      ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
  let F : ℕ → ℕ → ℝ := fun a b ↦ windowEventCount E (ν a) (ν b) ω - (φ (ν b) - φ (ν a))
  have hF_add : ∀ ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → F a c = F a b + F b c := fun a b c hab hbc ↦ by
    simp only [F]
    have hW := windowEventCount_add_windowEventCount E (hν_mono hab) (hν_mono hbc) ω
    linarith
  have hF0m : F 0 m = prefixEventCount E (ν m) ω - φ (ν m) := by
    simp only [F, hν0, hφ0, windowEventCount_zero_left, sub_zero]
  have hsum_F := sum_map_dyadicBlocks hF_add m
  rw [hF0m] at hsum_F
  let D : ℕ → ℕ → ℝ := fun j r ↦
    windowEventCount E (ν (r * 2 ^ j)) (ν ((r + 1) * 2 ^ j)) ω -
      (φ (ν ((r + 1) * 2 ^ j)) - φ (ν (r * 2 ^ j)))
  have hcs := sq_sum_list_le_length_mul_sum_sq (dyadicBlocks m) (fun p ↦ D p.1 p.2)
  have hmap_F : (dyadicBlocks m).map (fun p ↦ D p.1 p.2) =
      (dyadicBlocks m).map (fun p ↦ F (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1)) := rfl
  rw [hmap_F, hsum_F] at hcs
  have hlen : ((dyadicBlocks m).length : ℝ) ≤ n := Nat.cast_le.mpr (length_dyadicBlocks_le hm_lt)
  have hsq_sum : ((dyadicBlocks m).map (fun p ↦ (D p.1 p.2) ^ 2)).sum ≤ philippGrid E φ ν n ω :=
    sum_map_dyadicBlocks_le hm_lt (fun j r ↦ (D j r) ^ 2) fun _ _ ↦ sq_nonneg _
  have hsq_nn : 0 ≤ ((dyadicBlocks m).map (fun p ↦ (D p.1 p.2) ^ 2)).sum :=
    List.sum_nonneg fun x hx ↦ by
      simp only [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; exact sq_nonneg _
  have hsq_le : (prefixEventCount E (ν m) ω - φ (ν m)) ^ 2 ≤
      (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε) :=
    hcs.trans ((mul_le_mul hlen hsq_sum hsq_nn (Nat.cast_nonneg _)).trans hG_le)
  set R : ℝ := ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 / 2 : ℝ) + ε)
  have hR_nn : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε) := by
    have h1 : (((2 : ℝ) ^ n) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : ((n : ℝ) ^ ((3 / 2 : ℝ) + ε)) ^ 2 = (n : ℝ) ^ (3 + 2 * ε) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    rw [mul_pow, h1, h2]
  rw [← hR_sq] at hsq_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hR_nn)

private lemma abs_prefixEventCount_sub_le_of_dyadicGrid
    {E : ℕ → Set Ω} {μ : Measure Ω}
    {ν : ℕ → ℕ} (hν0 : ν 0 = 0) (hν_mono : Monotone ν)
    (hν_bds : ∀ k : ℕ, (k : ℝ) ≤ (∑ i ∈ Finset.range (ν k), μ.real (E i)) ∧
      (∑ i ∈ Finset.range (ν k), μ.real (E i)) < (k : ℝ) + 1)
    (hν_sand : ∀ N : ℕ, ν ⌊∑ i ∈ Finset.range N, μ.real (E i)⌋₊ ≤ N ∧
      N < ν (⌊∑ i ∈ Finset.range N, μ.real (E i)⌋₊ + 1))
    {ε : ℝ} (hε : 0 < ε) {ω : Ω} {N : ℕ}
    (hφ_ge : Real.exp 1 ≤ ∑ i ∈ Finset.range N, μ.real (E i))
    (hG_le :
      let φ : ℕ → ℝ := fun M ↦ ∑ i ∈ Finset.range M, μ.real (E i)
      let n : ℕ := Nat.log 2 (⌊φ N⌋₊ + 1) + 1
      (n : ℝ) * philippGrid E φ ν n ω ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (3 + 2 * ε)) :
    |prefixEventCount E N ω - ∑ i ∈ Finset.range N, μ.real (E i)| ≤
      (4 * (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) + 2) *
        (∑ i ∈ Finset.range N, μ.real (E i)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ i ∈ Finset.range N, μ.real (E i))) ^ ((3 / 2 : ℝ) + ε) := by
  set φ : ℕ → ℝ := fun M ↦ ∑ i ∈ Finset.range M, μ.real (E i)
  set k : ℕ := ⌊φ N⌋₊
  set n : ℕ := Nat.log 2 (k + 1) + 1
  have hφ0 : φ 0 = 0 := by simp [φ]
  have ⟨h2pow_le, hn_le, hlog_ge_one⟩ := dyadic_log_step_bounds hφ_ge
  have h1_le_φ : 1 ≤ φ N := by
    have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact this.le.trans hφ_ge
  have hk_lt : k < 2 ^ n := lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_succ_log_self one_lt_two _)
  have hk1_lt : k + 1 < 2 ^ n := Nat.lt_pow_succ_log_self one_lt_two (k + 1)
  have hR_le : ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) ≤
      2 * (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) *
        (φ N) ^ (1 / 2 : ℝ) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpart1 : ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ≤ 2 * (φ N) ^ (1 / 2 : ℝ) := by
      calc ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ)
          ≤ (4 * φ N) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2pow_le (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (φ N) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (zero_le_one.trans h1_le_φ)
        _ = 2 * (φ N) ^ (1 / 2 : ℝ) := by rw [h4]
    have hpart2 : (n : ℝ) ^ ((3 / 2 : ℝ) + ε) ≤
        (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) := by
      have hK_nn : 0 ≤ 2 + (Real.log 2)⁻¹ := by
        have := (Real.log_pos one_lt_two).le; positivity
      calc (n : ℝ) ^ ((3 / 2 : ℝ) + ε)
          ≤ ((2 + (Real.log 2)⁻¹) * Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)
        _ = (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) :=
            Real.mul_rpow hK_nn (zero_le_one.trans hlog_ge_one)
    calc ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 / 2 : ℝ) + ε)
        ≤ (2 * (φ N) ^ (1 / 2 : ℝ)) *
            ((2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε)) :=
          mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
      _ = 2 * (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) *
            (φ N) ^ (1 / 2 : ℝ) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) := by ring
  obtain ⟨hν_le_N, hN_lt_ν⟩ := hν_sand N
  have hS_lo := monotone_prefixEventCount E ω hν_le_N
  have hS_hi := monotone_prefixEventCount E ω hN_lt_ν.le
  have hφ_lo : φ (ν k) ≤ φ N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hν_le_N) fun _ _ _ ↦ measureReal_nonneg
  have hφ_hi : φ N ≤ φ (ν (k + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_lt_ν.le)
      fun _ _ _ ↦ measureReal_nonneg
  have hφ_gap : φ (ν (k + 1)) - φ (ν k) ≤ 2 := by
    have h1 := (hν_bds (k + 1)).2
    have h2 := (hν_bds k).1
    push_cast at h1; linarith
  have hk_abs := abs_le.mp (dyadic_block_abs_le φ hφ0 hν0 hν_mono hk_lt hG_le)
  have hk1_abs := abs_le.mp (dyadic_block_abs_le φ hφ0 hν0 hν_mono hk1_lt hG_le)
  have hdiff_abs : |prefixEventCount E N ω - φ N| ≤
      2 * (((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 / 2 : ℝ) + ε)) + 2 := by
    rw [abs_le]; constructor <;> linarith
  have hφ_rpow_ge : 1 ≤ (φ N) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1_le_φ (by norm_num)
  have hlog_rpow_ge : 1 ≤ (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) :=
    Real.one_le_rpow hlog_ge_one (by positivity)
  have h2_le : 2 ≤ 2 * (φ N) ^ (1 / 2 : ℝ) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) := by nlinarith
  linarith

private lemma isBigO_of_exists_pos_abs_le {f : ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∃ C > 0, ∀ᶠ N in atTop, |f N| ≤ C * g N) : f =O[atTop] g := by
  rcases h with ⟨C, hC_pos, hC⟩
  refine Asymptotics.IsBigO.of_bound C (hC.mono fun N hN ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hN.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC_pos.le)

/-- **Philipp's quantitative Borel–Cantelli lemma (explicit inequality form)**: under summable
one-sided mixing `c ≥ 0` and divergent probability sum `¬ Summable (fun n ↦ μ.real (E n))`, for
every `ε > 0`, `μ`-almost every `ω` admits `C > 0` such that eventually
`|prefixEventCount E N ω - φ N| ≤ C * (φ N) ^ (1 / 2) * (Real.log (φ N)) ^ (3 / 2 + ε)`. -/
theorem ae_exists_forall_abs_prefixEventCount_sub_le_of_philipp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C > 0, ∀ᶠ N in atTop,
      |prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)| ≤
        C * (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) := by
  let φ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_mono : Monotone φ := monotone_nat_of_le_succ fun N ↦ by
    simp only [φ, Finset.sum_range_succ, le_add_iff_nonneg_right, measureReal_nonneg]
  have hφ_step : ∀ N, φ (N + 1) - φ N ≤ 1 := fun N ↦ by
    simp only [φ, Finset.sum_range_succ, add_sub_cancel_left]; exact measureReal_le_one
  have hφ_top : Tendsto φ atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  rcases exists_philipp_index hφ0 hφ_mono hφ_step hφ_top with
    ⟨ν, hν0, hν_mono, hν_bds, hν_sand⟩
  have hlog_top : Tendsto (fun N ↦ Nat.log 2 (⌊φ N⌋₊ + 1) + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    rcases (hφ_top.eventually_ge_atTop ((2 : ℝ) ^ K)).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hpow : 2 ^ K ≤ ⌊φ N⌋₊ + 1 := by
      have h1 : (2 : ℝ) ^ K ≤ φ N := hN₀ N hN
      have h2 : φ N < (⌊φ N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (φ N)
      rw [← @Nat.cast_le ℝ]; push_cast; linarith
    have hle : K ≤ Nat.log 2 (⌊φ N⌋₊ + 1) := Nat.le_log_of_pow_le one_lt_two hpow
    omega
  have hev_φ : ∀ᶠ N in atTop, Real.exp 1 ≤ φ N := hφ_top.eventually_ge_atTop (Real.exp 1)
  have hC_pos : 0 < 4 * (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) + 2 := by
    have := (Real.log_pos one_lt_two).le; positivity
  filter_upwards [ae_eventually_philippGrid_le hE hc_nn hc_sum hmix hν_mono hν_bds hε] with ω hω
  refine ⟨4 * (2 + (Real.log 2)⁻¹) ^ ((3 / 2 : ℝ) + ε) + 2, hC_pos, ?_⟩
  filter_upwards [hev_φ, hlog_top.eventually hω] with N hφN hGN
  exact abs_prefixEventCount_sub_le_of_dyadicGrid hν0 hν_mono hν_bds hν_sand hε hφN hGN

/-- **Philipp's quantitative Borel–Cantelli lemma (`IsBigO` form)**: under summable one-sided
mixing `c ≥ 0` and divergent probability sum `¬ Summable (fun n ↦ μ.real (E n))`, for every
`ε > 0`, `μ`-almost surely
`prefixEventCount E N ω - φ N =O[atTop] (φ N) ^ (1 / 2) * (Real.log (φ N)) ^ (3 / 2 + ε)`. -/
theorem ae_isBigO_prefixEventCount_sub_of_philipp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, (fun N ↦ prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)) =O[atTop]
      fun N ↦ (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) := by
  filter_upwards [ae_exists_forall_abs_prefixEventCount_sub_le_of_philipp
    hE hc_nn hc_sum hmix hdiv hε] with ω ⟨C, hC_pos, hC⟩
  exact isBigO_of_exists_pos_abs_le ⟨C, hC_pos, by simpa only [mul_assoc] using hC⟩

/-- **Simultaneous Philipp quantitative Borel–Cantelli lemma (explicit inequality form)**: on a
single `μ`-full-measure set independent of `ε`, for every `ε > 0` there exists `C > 0` such that
eventually
`|prefixEventCount E N ω - φ N| ≤ C * (φ N) ^ (1 / 2) * (Real.log (φ N)) ^ (3 / 2 + ε)`. -/
theorem ae_forall_pos_exists_forall_abs_prefixEventCount_sub_le_of_philipp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ᶠ N in atTop,
      |prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)| ≤
        C * (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) := by
  let φ : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, μ.real (E k)
  have hφ_top : Tendsto φ atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hev_log : ∀ᶠ N in atTop, 1 ≤ Real.log (φ N) := by
    filter_upwards [hφ_top.eventually_ge_atTop (Real.exp 1)] with N hN
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hN
  have hall : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∃ C > 0, ∀ᶠ N in atTop,
      |prefixEventCount E N ω - φ N| ≤
        C * (φ N) ^ (1 / 2 : ℝ) * (Real.log (φ N)) ^ ((3 / 2 : ℝ) + 1 / ((r : ℝ) + 1)) :=
    fun r ↦ ae_exists_forall_abs_prefixEventCount_sub_le_of_philipp hE hc_nn hc_sum hmix hdiv
      (by positivity)
  filter_upwards [ae_all_iff.mpr hall] with ω hω ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC_pos, hC⟩ := hω r
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hC, hev_log] with N hN hlog1
  have hrpow : (Real.log (φ N)) ^ ((3 / 2 : ℝ) + 1 / ((r : ℝ) + 1)) ≤
      (Real.log (φ N)) ^ ((3 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hφ_nn : 0 ≤ (φ N) ^ (1 / 2 : ℝ) := Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) _
  exact hN.trans (mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC_pos.le hφ_nn))

/-- **Simultaneous Philipp quantitative Borel–Cantelli lemma (`IsBigO` form)**: on a single
`μ`-full-measure set independent of `ε`, for every `ε > 0`,
`prefixEventCount E N ω - φ N =O[atTop] (φ N) ^ (1 / 2) * (Real.log (φ N)) ^ (3 / 2 + ε)`. -/
theorem ae_forall_pos_isBigO_prefixEventCount_sub_of_philipp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      (fun N ↦ prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)) =O[atTop]
        fun N ↦ (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) := by
  filter_upwards [ae_forall_pos_exists_forall_abs_prefixEventCount_sub_le_of_philipp
    hE hc_nn hc_sum hmix hdiv] with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  exact isBigO_of_exists_pos_abs_le ⟨C, hC_pos, by simpa only [mul_assoc] using hC⟩

end PhilippQuantitative

section PhilippOneIndexed

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_range_succ, ih]

private lemma philipp_shift_one_hyp {μ : Measure Ω} {E : ℕ → Set Ω}
    (hE : ∀ n, 1 ≤ n → MeasurableSet (E n)) {c : ℕ → ℝ}
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    (∀ k, MeasurableSet (E (k + 1))) ∧
      (∀ ⦃l n : ℕ⦄, l < n →
        μ.real (E (n + 1) ∩ E (l + 1)) ≤
          μ.real (E (n + 1)) * μ.real (E (l + 1)) + μ.real (E (n + 1)) * c (n - l)) ∧
      ¬ Summable (fun k ↦ μ.real (E (k + 1))) :=
  ⟨fun k ↦ hE (k + 1) (Nat.le_add_left 1 k), by
    intro l n hln
    simpa only [Nat.add_sub_add_right] using
      hmix (Nat.le_add_left 1 l) (Nat.add_lt_add_right hln 1),
    fun hs ↦ hdiv ((summable_nat_add_iff 1).mp hs)⟩

/-- 1-indexed Philipp quantitative Borel–Cantelli lemma (explicit inequality form): sums over
`n ∈ Finset.Icc 1 N` for events satisfying Philipp mixing on `1 ≤ l < n`. -/
theorem ae_exists_forall_abs_sum_Icc_sub_le_of_philipp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C > 0, ∀ᶠ N in atTop,
      |(∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
          ∑ n ∈ Finset.Icc 1 N, μ.real (E n)| ≤
        C * (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) := by
  obtain ⟨hE', hmix', hdiv'⟩ := philipp_shift_one_hyp hE hmix hdiv
  filter_upwards [ae_exists_forall_abs_prefixEventCount_sub_le_of_philipp
    hE' hc_nn hc_sum hmix' hdiv' hε] with ω ⟨C, hC_pos, hC⟩
  exact ⟨C, hC_pos, hC.mono fun N hN ↦ by
    simpa only [sum_Icc_one_eq_sum_range, prefixEventCount_apply] using hN⟩

/-- 1-indexed Philipp quantitative Borel–Cantelli lemma (`IsBigO` form) over
`n ∈ Finset.Icc 1 N` for events satisfying Philipp mixing on `1 ≤ l < n`. -/
theorem ae_isBigO_sum_Icc_sub_of_philipp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ,
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) := by
  obtain ⟨hE', hmix', hdiv'⟩ := philipp_shift_one_hyp hE hmix hdiv
  filter_upwards [ae_isBigO_prefixEventCount_sub_of_philipp
    hE' hc_nn hc_sum hmix' hdiv' hε] with ω hω
  simpa only [sum_Icc_one_eq_sum_range, prefixEventCount_apply] using hω

/-- Simultaneous 1-indexed Philipp quantitative Borel–Cantelli lemma (explicit inequality form)
over `n ∈ Finset.Icc 1 N` for events satisfying Philipp mixing on `1 ≤ l < n`. -/
theorem ae_forall_pos_exists_forall_abs_sum_Icc_sub_le_of_philipp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ᶠ N in atTop,
      |(∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
          ∑ n ∈ Finset.Icc 1 N, μ.real (E n)| ≤
        C * (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) := by
  obtain ⟨hE', hmix', hdiv'⟩ := philipp_shift_one_hyp hE hmix hdiv
  filter_upwards [ae_forall_pos_exists_forall_abs_prefixEventCount_sub_le_of_philipp
    hE' hc_nn hc_sum hmix' hdiv'] with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  exact ⟨C, hC_pos, hC.mono fun N hN ↦ by
    simpa only [sum_Icc_one_eq_sum_range, prefixEventCount_apply] using hN⟩

/-- Simultaneous 1-indexed Philipp quantitative Borel–Cantelli lemma (`IsBigO` form) over
`n ∈ Finset.Icc 1 N` for events satisfying Philipp mixing on `1 ≤ l < n`. -/
theorem ae_forall_pos_isBigO_sum_Icc_sub_of_philipp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) := by
  obtain ⟨hE', hmix', hdiv'⟩ := philipp_shift_one_hyp hE hmix hdiv
  filter_upwards [ae_forall_pos_isBigO_prefixEventCount_sub_of_philipp
    hE' hc_nn hc_sum hmix' hdiv'] with ω hω ε hε
  simpa only [sum_Icc_one_eq_sum_range, prefixEventCount_apply] using hω ε hε

end PhilippOneIndexed

section Witnesses

/-- Positive witness on `Bool`: under `bernoulliMeasure true false 1` (`p = 1`), the constant
sequence `E n = {true}` with `c = 0` satisfies all hypotheses of Philipp's quantitative
Borel–Cantelli theorem, and its discrepancy vanishes everywhere on `{true}`. -/
theorem philipp_bernoulli_one_const_true_witness :
    let μ : Measure Bool := bernoulliMeasure true false 1
    let E : ℕ → Set Bool := fun _ ↦ {true}
    let c : ℕ → ℝ := fun _ ↦ 0
    IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet (E n)) ∧ (∀ k, 0 ≤ c k) ∧ Summable c ∧
      (∀ ⦃l n : ℕ⦄, l < n →
        μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) ∧
      ¬ Summable (fun n ↦ μ.real (E n)) ∧
      (∀ N, prefixEventCount E N true - ∑ k ∈ Finset.range N, μ.real (E k) = 0) := by
  dsimp only
  have hval : (bernoulliMeasure true false 1).real ({true} : Set Bool) = 1 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem 1 (measurableSet_singleton true)
      (mem_singleton true) (by decide)
  refine ⟨inferInstance, fun _ ↦ measurableSet_singleton true, fun _ ↦ le_rfl, summable_zero,
    ?_, ?_, fun N ↦ ?_⟩
  · intro _ _ _
    rw [Set.inter_self, hval]
    norm_num
  · simp only [hval, summable_const_iff]; norm_num
  · simp [prefixEventCount_apply]

/-- Positive witness on `Bool` under fair Bernoulli `bernoulliMeasure true false ⟨1 / 2, _⟩`:
the constant full-space sequence `E n = Set.univ` with `c = 0` satisfies all hypotheses of
Philipp's quantitative Borel–Cantelli theorem. -/
theorem philipp_fair_bernoulli_const_univ_witness :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let E : ℕ → Set Bool := fun _ ↦ Set.univ
    let c : ℕ → ℝ := fun _ ↦ 0
    IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet (E n)) ∧ (∀ k, 0 ≤ c k) ∧ Summable c ∧
      (∀ ⦃l n : ℕ⦄, l < n →
        μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) ∧
      ¬ Summable (fun n ↦ μ.real (E n)) ∧
      (∀ ω N, prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k) = 0) := by
  dsimp only
  refine ⟨inferInstance, fun _ ↦ MeasurableSet.univ, fun _ ↦ le_rfl, summable_zero,
    ?_, ?_, fun ω N ↦ ?_⟩
  · intro _ _ _; simp
  · simp [summable_const_iff]
  · simp [prefixEventCount_apply]

/-- Mixing-condition sharpness witness on `Bool`: under fair Bernoulli
`bernoulliMeasure true false ⟨1 / 2, _⟩`, the constant event sequence `E n = {true}` has
non-summable probabilities, yet no summable `c` satisfies Philipp's mixing inequality and every
`ω : Bool` has linear discrepancy `N / 2`. -/
theorem philipp_fair_bernoulli_const_true_mixing_counterexample :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let E : ℕ → Set Bool := fun _ ↦ {true}
    ¬ Summable (fun n ↦ μ.real (E n)) ∧
      (∀ c : ℕ → ℝ,
        (∀ ⦃l n : ℕ⦄, l < n →
          μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) →
        ¬ Summable c) ∧
      (∀ (ω : Bool) (N : ℕ),
        |prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)| = (N : ℝ) / 2) := by
  dsimp only
  have hval : (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool) =
      1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (mem_singleton true) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [hval, summable_const_iff]; norm_num
  · intro c hmix hsum
    have hge : ∀ k : ℕ, 1 / 2 ≤ c (k + 1) := fun k ↦ by
      have h := hmix (Nat.zero_lt_succ k)
      rw [Set.inter_self, Nat.sub_zero] at h
      have h' : (1 / 2 : ℝ) ≤ 1 / 2 * (1 / 2) + 1 / 2 * c (k + 1) := by
        simpa [hval] using h
      linarith
    have hlim : Tendsto (fun k ↦ c (k + 1)) atTop (𝓝 0) :=
      (hsum.comp_injective Nat.succ_injective).tendsto_atTop_zero
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge)
    norm_num at hle
  · intro ω N
    have hsum : ∑ k ∈ Finset.range N,
        (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool) =
        (N : ℝ) / 2 := by
      simp only [hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hsum]
    cases ω
    · have h0 : prefixEventCount (fun _ ↦ ({true} : Set Bool)) N false = 0 := by
        simp [prefixEventCount_apply, (by decide : false ∉ ({true} : Set Bool))]
      rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    · have h1 : prefixEventCount (fun _ ↦ ({true} : Set Bool)) N true = N := by
        simp [prefixEventCount_apply]
      rw [h1, show (N : ℝ) - (N : ℝ) / 2 = (N : ℝ) / 2 by ring, abs_of_nonneg (by positivity)]

/-- Genuinely stochastic positive witness on `ℕ → Bool`: under the infinite fair Bernoulli product
measure `Measure.infinitePi`, the coordinate events `E n = {ω | ω n = true}` have
`μ.real (E n) = 1 / 2`, satisfy Philipp's mixing condition with `c = 0` and divergent probability
sum, and satisfy Philipp's simultaneous all-`ε > 0` quantitative Borel–Cantelli law almost
surely. -/
theorem philipp_infinitePi_fair_bernoulli_witness :
    let μ : Measure (ℕ → Bool) :=
      Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let E : ℕ → Set (ℕ → Bool) := fun n ↦ {ω | ω n = true}
    IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet (E n)) ∧
      (∀ n, μ.real (E n) = 1 / 2) ∧
      (∀ ⦃l n : ℕ⦄, l < n → μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l)) ∧
      ¬ Summable (fun n ↦ μ.real (E n)) ∧
      (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
        (fun N ↦ prefixEventCount E N ω - ∑ k ∈ Finset.range N, μ.real (E k)) =O[atTop]
          fun N ↦ (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
            (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε)) := by
  dsimp only
  let μ : Measure (ℕ → Bool) :=
    Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let E : ℕ → Set (ℕ → Bool) := fun n ↦ {ω | ω n = true}
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hval : ∀ n, μ.real (E n) = 1 / 2 := fun n ↦ by
    have hmap : μ.map (fun ω : ℕ → Bool ↦ ω n) =
        bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := Measure.infinitePi_map_eval _ n
    have hpre : E n = (fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true} := rfl
    rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply n)
      (measurableSet_singleton true), hmap,
      bernoulliMeasure_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
        (measurableSet_singleton true) (mem_singleton true) (by decide)]
    simp
  have hind : iIndepFun (fun n (ω : ℕ → Bool) ↦ ω n) μ :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) := fun l n hln ↦ by
    have hind_set : IndepSet (E n) (E l) μ :=
      (indepFun_iff_indepSet_preimage (measurable_pi_apply n) (measurable_pi_apply l)).mp
        (hind.indepFun hln.ne') {true} {true} (measurableSet_singleton true)
        (measurableSet_singleton true)
    rw [measureReal_def, hind_set.measure_inter_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hdiv : ¬ Summable (fun n ↦ μ.real (E n)) := by
    simp only [hval, summable_const_iff]; norm_num
  have hae := ae_forall_pos_isBigO_prefixEventCount_sub_of_philipp (μ := μ) hE_meas
    (c := fun _ ↦ 0) (fun _ ↦ le_rfl) summable_zero
    (fun l n hln ↦ by simpa using hmix hln) hdiv
  exact ⟨hprob, hE_meas, hval, hmix, hdiv, hae⟩

private lemma unitIcc_restrict_apply_Icc {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub,
    Real.volume_Icc]

private lemma sharpness_unitIcc_event_props :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let E : ℕ → Set ℝ := fun n ↦
      if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
      else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4)
      else ∅
    IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet (E n)) ∧
      (∀ ⦃l n : ℕ⦄, l < n →
        μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * (0 : ℝ)) ∧
      (∀ N ≥ 2, (∑ k ∈ Finset.range N, μ.real (E k)) = 1) := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let E : ℕ → Set ℝ := fun n ↦
    if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
    else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4)
    else ∅
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    rcases n with _ | _ | n <;> simp [E, measurableSet_Icc]
  have hE0_real : μ.real (E 0) = 1 / 2 := by
    simp only [E, ↓reduceIte, measureReal_def]
    rw [unitIcc_restrict_apply_Icc fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hE1_real : μ.real (E 1) = 1 / 2 := by
    simp only [E, one_ne_zero, ↓reduceIte, measureReal_def]
    rw [unitIcc_restrict_apply_Icc
      fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx.1, hx.2.trans (by norm_num)⟩,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hE10_eq : E 1 ∩ E 0 = Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    ext x; simp only [E, one_ne_zero, ↓reduceIte, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (by norm_num)⟩, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans h1, h2⟩⟩
  have hE10_real : μ.real (E 1 ∩ E 0) = 1 / 4 := by
    rw [hE10_eq, measureReal_def, unitIcc_restrict_apply_Icc
      fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx.1, hx.2.trans (by norm_num)⟩,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hmix : ∀ ⦃l n : ℕ⦄, l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * (0 : ℝ) := by
    intro l n hln
    rcases n with _ | _ | n
    · omega
    · have hl0 : l = 0 := by omega
      subst hl0; rw [hE10_real, hE1_real, hE0_real]; norm_num
    · simp [E]
  have hφ_eq : ∀ N ≥ 2, (∑ k ∈ Finset.range N, μ.real (E k)) = 1 := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range m, μ.real (E (k + 2)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [E]
    rw [hrest, zero_add, hE0_real, hE1_real]
    norm_num
  exact ⟨hprob, hE_meas, hmix, hφ_eq⟩

private lemma sharpness_unitIcc_setA_props :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let A : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2) ∪ Set.Ioc (3 / 4 : ℝ) 1
    MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < μ A := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let A : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2) ∪ Set.Ioc (3 / 4 : ℝ) 1
  have hA1_meas : μ (Set.Icc (1 / 4 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
    rw [unitIcc_restrict_apply_Icc
      fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx.1, hx.2.trans (by norm_num)⟩]
    norm_num
  have hA2_sub : Set.Ioc (3 / 4 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hx.1.le, hx.2⟩
  have hA2_meas : μ (Set.Ioc (3 / 4 : ℝ) 1) = ENNReal.ofReal (1 / 4) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left hA2_sub,
      Real.volume_Ioc]
    norm_num
  have hA_disj : Disjoint (Set.Icc (1 / 4 : ℝ) (1 / 2)) (Set.Ioc (3 / 4 : ℝ) 1) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hA_mu : μ A = ENNReal.ofReal (1 / 2) := by
    rw [show A = Set.Icc (1 / 4 : ℝ) (1 / 2) ∪ Set.Ioc (3 / 4 : ℝ) 1 from rfl,
      measure_union hA_disj measurableSet_Ioc, hA1_meas, hA2_meas,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact ⟨measurableSet_Icc.union measurableSet_Ioc,
    by rw [measureReal_def, hA_mu, ENNReal.toReal_ofReal (by norm_num)],
    by rw [hA_mu]; exact ENNReal.ofReal_pos.mpr (by norm_num)⟩

private lemma sharpness_unitIcc_pointwise :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let E : ℕ → Set ℝ := fun n ↦
      if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
      else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4)
      else ∅
    let A : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2) ∪ Set.Ioc (3 / 4 : ℝ) 1
    ∀ x ∈ A, ∀ N ≥ 2, ∀ ε : ℝ, 0 < ε → ∀ C : ℝ,
      |prefixEventCount E N x - ∑ k ∈ Finset.range N, μ.real (E k)| = 1 ∧
      C * (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) = 0 := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let E : ℕ → Set ℝ := fun n ↦
    if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
    else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4)
    else ∅
  have hφ_eq := sharpness_unitIcc_event_props.2.2.2
  intro x hx N hN ε hε C
  rw [hφ_eq N hN]
  refine ⟨?_, by rw [Real.log_one, Real.zero_rpow (by positivity), mul_zero]⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [prefixEventCount_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m, (E (k + 2)).indicator (1 : ℝ → ℝ) x = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [E]
  rw [hrest, zero_add]
  rcases hx with hx1 | hx2
  · have hxE0 : x ∈ E 0 := by
      simpa [E] using And.intro ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx1.1) hx1.2
    have hxE1 : x ∈ E 1 := by
      simpa [E] using And.intro hx1.1 (hx1.2.trans (by norm_num))
    rw [Set.indicator_of_mem hxE0, Set.indicator_of_mem hxE1]; norm_num
  · have hxE0 : x ∉ E 0 := fun h ↦ by
      simp only [E, ↓reduceIte, Set.mem_Icc] at h; linarith [h.2, hx2.1]
    have hxE1 : x ∉ E 1 := fun h ↦ by
      simp only [E, one_ne_zero, ↓reduceIte, Set.mem_Icc] at h; linarith [h.2, hx2.1]
    rw [Set.indicator_of_notMem hxE0, Set.indicator_of_notMem hxE1]; norm_num

/-- **Divergence-hypothesis sharpness counterexample** for Philipp's quantitative Borel–Cantelli
lemma: on `(ℝ, volume.restrict (Set.Icc 0 1))`, `E 0 = Set.Icc 0 (1 / 2)`,
`E 1 = Set.Icc (1 / 4) (3 / 4)`, `E (n + 2) = ∅`, and `c ≡ 0` satisfy `[IsProbabilityMeasure μ]`,
measurability, `c ≥ 0`, `Summable c`, and Philipp's mixing inequality for all `l < n`, yet
`φ N = 1` for all `N ≥ 2` and `|prefixEventCount E N x - φ N| = 1 > C * 0` on the measurable
set `Set.Icc (1 / 4) (1 / 2) ∪ Set.Ioc (3 / 4) 1` of measure `1 / 2 > 0`. Consequently, the
Philipp conclusion fails almost surely for every `ε > 0`. -/
theorem philipp_divergent_sum_sharpness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let E : ℕ → Set ℝ := fun n ↦
      if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
      else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4)
      else ∅
    let c : ℕ → ℝ := fun _ ↦ 0
    let A : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2) ∪ Set.Ioc (3 / 4 : ℝ) 1
    IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet (E n)) ∧ (∀ k, 0 ≤ c k) ∧ Summable c ∧
      (∀ ⦃l n : ℕ⦄, l < n →
        μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) ∧
      (∀ N ≥ 2, (∑ k ∈ Finset.range N, μ.real (E k)) = 1) ∧
      MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < μ A ∧
      (∀ x ∈ A, ∀ N ≥ 2, ∀ ε : ℝ, 0 < ε → ∀ C : ℝ,
        |prefixEventCount E N x - ∑ k ∈ Finset.range N, μ.real (E k)| = 1 ∧
        C * (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ¬ ∀ᵐ x ∂μ, ∃ C > 0, ∀ᶠ N in atTop,
        |prefixEventCount E N x - ∑ k ∈ Finset.range N, μ.real (E k)| ≤
          C * (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
            (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε)) ∧
      (∀ ε : ℝ, 0 < ε → ¬ ∀ᵐ x ∂μ,
        (fun N ↦ prefixEventCount E N x - ∑ k ∈ Finset.range N, μ.real (E k)) =O[atTop]
          fun N ↦ (∑ k ∈ Finset.range N, μ.real (E k)) ^ (1 / 2 : ℝ) *
            (Real.log (∑ k ∈ Finset.range N, μ.real (E k))) ^ ((3 / 2 : ℝ) + ε)) := by
  dsimp only
  obtain ⟨hprob, hE_meas, hmix, hφ_eq⟩ := sharpness_unitIcc_event_props
  obtain ⟨hA_meas, hA_real, hA_pos⟩ := sharpness_unitIcc_setA_props
  have hA_point := sharpness_unitIcc_pointwise
  have hnot_ae : ∀ ε : ℝ, 0 < ε → ¬ ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∃ C > 0, ∀ᶠ N in atTop,
        |prefixEventCount (fun n ↦ if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
            else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅) N x -
          ∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
              else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅)| ≤
          C * (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
              else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅)) ^ (1 / 2 : ℝ) *
            (Real.log (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
                else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅))) ^
              ((3 / 2 : ℝ) + ε) := by
    intro ε hε hae
    refine hA_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq (ae_iff.mp hae)))
    intro x hx ⟨C, _, hC⟩
    rcases (hC.and (eventually_ge_atTop 2)).exists with ⟨N, hle, hN2⟩
    rcases hA_point x hx N hN2 ε hε C with ⟨hlhs, hrhs⟩
    linarith
  have hnot_bigO : ∀ ε : ℝ, 0 < ε → ¬ ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (fun N ↦ prefixEventCount (fun n ↦ if n = 0 then Set.Icc (0 : ℝ) (1 / 2)
            else if n = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅) N x -
          ∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
              else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅)) =O[atTop]
        fun N ↦ (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
              else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
              else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅))) ^
            ((3 / 2 : ℝ) + ε) := by
    intro ε hε hae
    refine hnot_ae ε hε (hae.mono fun x hx ↦ ?_)
    obtain ⟨C, hC_pos, hC⟩ := Asymptotics.isBigO_iff'.mp hx
    refine ⟨C, hC_pos, (hC.and (eventually_ge_atTop 2)).mono fun N ⟨hN, hN2⟩ ↦ ?_⟩
    have h0 : (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
        (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
          else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ k ∈ Finset.range N, (volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (if k = 0 then Set.Icc (0 : ℝ) (1 / 2)
            else if k = 1 then Set.Icc (1 / 4 : ℝ) (3 / 4) else ∅))) ^
          ((3 / 2 : ℝ) + ε) = 0 := by
      rw [hφ_eq N hN2, Real.log_one, Real.zero_rpow (by positivity), mul_zero]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, abs_zero] at hN
    simpa only [mul_assoc, h0, mul_zero] using hN
  exact ⟨hprob, hE_meas, fun _ ↦ le_rfl, summable_zero, hmix, hφ_eq, hA_meas, hA_real, hA_pos,
    hA_point, hnot_ae, hnot_bigO⟩

end Witnesses

end ProbabilityTheory
