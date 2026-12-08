module

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Menger Probabilistic Metric Spaces, Continuous $t$-Norms, and $\tau$-Convergence

This module develops the foundational theory of Schweizer–Sklar left-continuous distribution
functions, continuous triangular norms ($t$-norms), Hadžić $H$-type $t$-norms, and Menger
probabilistic metric spaces:

1. **Left-continuous distribution functions (`PaperLib.ProbabilisticMetric.IsDistFun`)**:
   monotone nondecreasing functions $F : \mathbb{R} \to \mathbb{R}$ that are left-continuous
   everywhere and satisfy $\lim_{t \to -\infty} F(t) = 0$ and $\lim_{t \to \infty} F(t) = 1$,
   their unit-interval bounds, the unit-step distribution
   `PaperLib.ProbabilisticMetric.unitStepDist`, probability-measure tail distributions
   `PaperLib.ProbabilisticMetric.probDistFun`, and the reflection equivalence with
   right-continuous `ProbabilityTheory.IsCdf`.
2. **Triangular norms (`PaperLib.ProbabilisticMetric.IsTNorm`, `IsContinuousTNorm`,
   `IsHTypeTNorm`)**: commutative, associative, coordinatewise monotone operations on $[0, 1]$
   with identity $1$, joint continuity on $[0, 1]^2$, iterated $t$-norms
   `PaperLib.ProbabilisticMetric.iterTNorm`, the Hadžić $H$-type equicontinuity class at $1$,
   the canonical `tNormMin`, `tNormProd`, and `tNormLukasiewicz` models, and a proof that
   `tNormProd` is continuous without being $H$-type.
3. **Menger spaces and sequential theory (`PaperLib.ProbabilisticMetric.IsMengerSpace`)**:
   Menger probabilistic metric axioms, $\tau$-convergence
   (`PaperLib.ProbabilisticMetric.TauConvergesTo`), Cauchy sequences
   (`PaperLib.ProbabilisticMetric.IsCauchySeq`), completeness
   (`PaperLib.ProbabilisticMetric.IsComplete`), uniqueness of $\tau$-limits, Cauchyness of
   $\tau$-convergent sequences, the canonical embedding of metric spaces via
   `PaperLib.ProbabilisticMetric.metricDistFun`, and the bridge from bundled
   `PaperLib.ProbabilisticMetricSpace` via `PaperLib.ProbabilisticMetric.toRealDist`.

## Main declarations

- `PaperLib.ProbabilisticMetric.IsDistFun`, `PaperLib.ProbabilisticMetric.unitStepDist`,
  `PaperLib.ProbabilisticMetric.probDistFun`,
  `PaperLib.ProbabilisticMetric.isDistFun_iff_isProbDistFun`,
  `PaperLib.ProbabilisticMetric.isDistFun_iff_isCdf_one_sub_neg`.
- `PaperLib.ProbabilisticMetric.IsTNorm`, `PaperLib.ProbabilisticMetric.IsTNorm.toTNorm`,
  `PaperLib.ProbabilisticMetric.ofTNorm`, `PaperLib.ProbabilisticMetric.IsContinuousTNorm`,
  `PaperLib.ProbabilisticMetric.isContinuousTNorm_ofTNorm_iff`,
  `PaperLib.ProbabilisticMetric.iterTNorm`, `PaperLib.ProbabilisticMetric.IsHTypeTNorm`,
  `PaperLib.ProbabilisticMetric.tNormMin`, `PaperLib.ProbabilisticMetric.tNormProd`,
  `PaperLib.ProbabilisticMetric.tNormLukasiewicz`,
  `PaperLib.ProbabilisticMetric.not_isHTypeTNorm_tNormProd`.
- `PaperLib.ProbabilisticMetric.IsMengerSpace`, `PaperLib.ProbabilisticMetric.TauConvergesTo`,
  `PaperLib.ProbabilisticMetric.IsCauchySeq`, `PaperLib.ProbabilisticMetric.IsComplete`,
  `PaperLib.ProbabilisticMetric.IsMengerSpace.tauConvergesTo_unique`,
  `PaperLib.ProbabilisticMetric.IsMengerSpace.isCauchySeq_of_tauConvergesTo`,
  `PaperLib.ProbabilisticMetric.metricDistFun`,
  `PaperLib.ProbabilisticMetric.isMengerSpace_metricDistFun`,
  `PaperLib.ProbabilisticMetric.isComplete_metricDistFun_iff`.
- `PaperLib.ProbabilisticMetric.toRealDist`,
  `PaperLib.ProbabilisticMetric.isDistFun_toRealDist`,
  `PaperLib.ProbabilisticMetric.isMengerSpace_of_probabilisticMetricSpace`,
  `PaperLib.ProbabilisticMetric.metricDistFun_eq_toRealDist_ofMetricSpace`.

## References

- K. Menger, *Statistical Metrics*, Proc. Natl. Acad. Sci. U.S.A. 28 (1942), no. 12, 535–537,
  DOI: 10.1073/pnas.28.12.535.
- B. Schweizer and A. Sklar, *Statistical metric spaces*, Pacific J. Math. 10 (1960), no. 1,
  313–334, DOI: 10.2140/pjm.1960.10.313.
- B. Schweizer and A. Sklar, *Probabilistic Metric Spaces*, North-Holland, New York, 1983,
  ISBN 978-0-486-44514-4.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Springer Netherlands, 2000,
  DOI: 10.1007/978-94-015-9540-7, ISBN 978-94-015-9540-7.
- O. Hadžić and E. Pap, *Fixed Point Theory in Probabilistic Metric Spaces*, Springer
  Netherlands, 2001, DOI: 10.1007/978-94-017-1560-7, ISBN 978-94-017-1560-7.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.ProbabilisticMetric

/-! ### Left-Continuous Distribution Functions -/

section DistributionFunctions

/-- Predicate asserting that $F : \mathbb{R} \to \mathbb{R}$ is a Schweizer–Sklar
left-continuous distribution function: monotone nondecreasing, left-continuous everywhere on
$\mathbb{R}$, with $\lim_{t \to -\infty} F(t) = 0$ and $\lim_{t \to \infty} F(t) = 1$. -/
@[expose] def IsDistFun (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ t : ℝ, ContinuousWithinAt F (Set.Iic t) t) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

lemma isDistFun_def (F : ℝ → ℝ) :
    IsDistFun F = (Monotone F ∧ (∀ t : ℝ, ContinuousWithinAt F (Set.Iic t) t) ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)) := rfl

@[grind =]
lemma isDistFun_iff {F : ℝ → ℝ} :
    IsDistFun F ↔ Monotone F ∧ (∀ t : ℝ, ContinuousWithinAt F (Set.Iic t) t) ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := Iff.rfl

lemma IsDistFun.monotone {F : ℝ → ℝ} (hF : IsDistFun F) : Monotone F := hF.1

lemma IsDistFun.continuousWithinAt_Iic {F : ℝ → ℝ} (hF : IsDistFun F) (t : ℝ) :
    ContinuousWithinAt F (Set.Iic t) t := hF.2.1 t

lemma IsDistFun.tendsto_atBot {F : ℝ → ℝ} (hF : IsDistFun F) :
    Tendsto F atBot (𝓝 0) := hF.2.2.1

lemma IsDistFun.tendsto_atTop {F : ℝ → ℝ} (hF : IsDistFun F) :
    Tendsto F atTop (𝓝 1) := hF.2.2.2

/-- Equivalence between `PaperLib.ProbabilisticMetric.IsDistFun` and the typeclass predicate
`PaperLib.ProbabilisticNorm.IsProbDistFun`. -/
theorem isDistFun_iff_isProbDistFun {F : ℝ → ℝ} :
    IsDistFun F ↔ PaperLib.ProbabilisticNorm.IsProbDistFun F :=
  PaperLib.ProbabilisticNorm.isProbDistFun_iff.symm

/-- Every left-continuous distribution function is nonnegative everywhere on $\mathbb{R}$. -/
theorem IsDistFun.nonneg {F : ℝ → ℝ} (hF : IsDistFun F) (t : ℝ) : 0 ≤ F t :=
  (isDistFun_iff_isProbDistFun.mp hF).nonneg t

/-- Every left-continuous distribution function is bounded above by $1$ on $\mathbb{R}$. -/
theorem IsDistFun.le_one {F : ℝ → ℝ} (hF : IsDistFun F) (t : ℝ) : F t ≤ 1 :=
  (isDistFun_iff_isProbDistFun.mp hF).le_one t

/-- Every left-continuous distribution function takes values in $[0, 1]$. -/
theorem IsDistFun.mem_Icc {F : ℝ → ℝ} (hF : IsDistFun F) (t : ℝ) : F t ∈ Set.Icc (0 : ℝ) 1 :=
  (isDistFun_iff_isProbDistFun.mp hF).mem_Icc t

/-- Reflection duality between left-continuous distribution functions and right-continuous
cumulative distribution functions (`ProbabilityTheory.IsCdf`): $F$ satisfies `IsDistFun` if and
only if $x \mapsto 1 - F(-x)$ satisfies `ProbabilityTheory.IsCdf`. -/
theorem isDistFun_iff_isCdf_one_sub_neg {F : ℝ → ℝ} :
    IsDistFun F ↔ ProbabilityTheory.IsCdf (fun x ↦ 1 - F (-x)) := by
  let G : ℝ → ℝ := fun x ↦ 1 - F (-x)
  have hF_eq : F = fun t ↦ 1 - G (-t) := by
    ext t
    simp [G]
  constructor
  · intro hF
    refine ProbabilityTheory.isCdf_iff.mpr ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
    · exact sub_le_sub_left (hF.monotone (neg_le_neg hxy)) 1
    · have hcont := (hF.continuousWithinAt_Iic (-x)).comp
        (continuous_neg.continuousWithinAt (s := Set.Ici x))
        (fun y (hy : x ≤ y) ↦ Set.mem_Iic.mpr (neg_le_neg hy))
      exact continuousWithinAt_const.sub hcont
    · have h1 : Tendsto (fun x ↦ 1 - F (-x)) atBot (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (hF.tendsto_atTop.comp tendsto_neg_atBot_atTop)
      simpa only [sub_self] using h1
    · have h0 : Tendsto (fun x ↦ 1 - F (-x)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (hF.tendsto_atBot.comp tendsto_neg_atTop_atBot)
      simpa only [sub_zero] using h0
  · intro hG
    rw [hF_eq]
    refine isDistFun_iff.mpr ⟨fun x y hxy ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · exact sub_le_sub_left (hG.monotone (neg_le_neg hxy)) 1
    · have hcont := (hG.continuousWithinAt_Ici (-t)).comp
        (continuous_neg.continuousWithinAt (s := Set.Iic t))
        (fun y (hy : y ≤ t) ↦ Set.mem_Ici.mpr (neg_le_neg hy))
      exact continuousWithinAt_const.sub hcont
    · have h1 : Tendsto (fun t ↦ 1 - G (-t)) atBot (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (hG.tendsto_atTop.comp tendsto_neg_atBot_atTop)
      simpa only [sub_self] using h1
    · have h0 : Tendsto (fun t ↦ 1 - G (-t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (hG.tendsto_atBot.comp tendsto_neg_atTop_atBot)
      simpa only [sub_zero] using h0

/-- The unit-step distribution function $H_a(t) = \mathbf{1}_{a < t}$ at threshold
$a \in \mathbb{R}$, which is left-continuous at $t = a$ (taking value $0$ at $a$ and $1$ for
$t > a$). -/
@[expose] noncomputable def unitStepDist (a t : ℝ) : ℝ := if a < t then 1 else 0

lemma unitStepDist_def (a t : ℝ) : unitStepDist a t = if a < t then 1 else 0 := rfl

@[simp, grind =]
lemma unitStepDist_apply (a t : ℝ) : unitStepDist a t = if a < t then 1 else 0 := rfl

/-- For every $a \in \mathbb{R}$, `unitStepDist a` is a left-continuous distribution function. -/
theorem isDistFun_unitStepDist (a : ℝ) : IsDistFun (unitStepDist a) := by
  refine isDistFun_iff.mpr ⟨fun x y hxy ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · simp only [unitStepDist_apply]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd (hx.trans_le hxy) hy
    · exact zero_le_one
    · exact le_rfl
  · rcases le_or_gt t a with hta | hat
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [unitStepDist_apply, (hy.trans hta).not_gt, ↓reduceIte]
      · simp only [unitStepDist_apply, hta.not_gt, ↓reduceIte]
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Ioi a ∈ 𝓝[Set.Iic t] t := nhdsWithin_le_nhds (Ioi_mem_nhds hat)
        filter_upwards [hmem] with y hy
        simp only [unitStepDist_apply, Set.mem_Ioi.mp hy, ↓reduceIte]
      · simp only [unitStepDist_apply, hat, ↓reduceIte]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot a] with y hy
    simp only [unitStepDist_apply, hy.not_gt, ↓reduceIte]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop a] with y hy
    simp only [unitStepDist_apply, hy, ↓reduceIte]

/-- Distribution function $F_Z(t) = \mu(\{ \omega : Z(\omega) < t \})$ of a real random
variable $Z : \Omega \to \mathbb{R}$ under a probability measure $\mu$. -/
@[expose] noncomputable def probDistFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | Z ω < t}

lemma probDistFun_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) (t : ℝ) :
    probDistFun μ Z t = μ.real {ω | Z ω < t} := rfl

@[simp, grind =]
lemma probDistFun_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) (t : ℝ) :
    probDistFun μ Z t = μ.real {ω | Z ω < t} := rfl

/-- For any probability measure $\mu$ and $\mu$-a.e.-measurable $Z : \Omega \to \mathbb{R}$,
`probDistFun μ Z` is a left-continuous distribution function. -/
theorem isDistFun_probDistFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) :
    IsDistFun (probDistFun μ Z) := by
  let Z' : Ω → ℝ := hZ.mk Z
  have hZ'_meas : Measurable Z' := hZ.measurable_mk
  have h_ae : Z =ᵐ[μ] Z' := hZ.ae_eq_mk
  have hcongr : ∀ t : ℝ, probDistFun μ Z t = μ.real {ω | Z' ω < t} := fun t ↦ by
    rw [probDistFun_apply]
    refine measureReal_congr (h_ae.mono fun ω hω ↦ by simp [hω])
  have htendsto_of_seq : ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ μ {ω | Z' ω < t - 1 / ((n : ℝ) + 1)})
        atTop (𝓝 (μ {ω | Z' ω < t})) := fun t ↦ by
    have hUnion : (⋃ n : ℕ, {ω | Z' ω < t - 1 / ((n : ℝ) + 1)}) = {ω | Z' ω < t} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        exact ⟨n, by linarith⟩
    have hmono_seq : Monotone (fun n : ℕ ↦ {ω | Z' ω < t - 1 / ((n : ℝ) + 1)}) :=
      fun m n hmn ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono_seq
    rw [← hUnion]
    exact hlim
  refine isDistFun_iff.mpr ⟨fun s t hst ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · simp only [probDistFun_apply]
    exact measureReal_mono (fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans_le hst)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht_real : Tendsto (fun n : ℕ ↦ μ.real {ω | Z' ω < t - 1 / ((n : ℝ) + 1)})
        atTop (𝓝 (μ.real {ω | Z' ω < t})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (htendsto_of_seq t)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht_real ε hε
    have hn' := hn n le_rfl
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    refine ⟨δ, hδ, fun s hs_le hs_dist ↦ ?_⟩
    have hs_lt_t : s ≤ t := Set.mem_Iic.mp hs_le
    have ht_sub : t - δ < s := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt_t), neg_sub] at hs_dist
      linarith
    have hle_left : μ.real {ω | Z' ω < t - δ} ≤ probDistFun μ Z s := by
      rw [hcongr s]
      exact measureReal_mono fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans ht_sub
    have hle_right : probDistFun μ Z s ≤ probDistFun μ Z t := by
      rw [hcongr s, hcongr t]
      exact measureReal_mono fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans_le hs_lt_t
    have hdiff : probDistFun μ Z t - μ.real {ω | Z' ω < t - δ} < ε := by
      rw [hcongr t]
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (measureReal_mono fun ω hω ↦
        (Set.mem_ofPred_eq.mp hω).trans (sub_lt_self t hδ))), neg_sub] at hn'
      exact hn'
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_right), neg_sub]
    linarith
  · have h_meas_atBot : Tendsto (fun n : ℕ ↦ μ {ω | Z' ω < -(n : ℝ)}) atTop (𝓝 0) := by
      have hInter : (⋂ n : ℕ, {ω | Z' ω < -(n : ℝ)}) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_lt]
        exact exists_nat_ge (-Z' ω) |>.imp fun n hn ↦ by linarith
      have hAnti : Antitone (fun n : ℕ ↦ {ω | Z' ω < -(n : ℝ)}) := fun m n hmn ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      have hMeas : ∀ n : ℕ, NullMeasurableSet {ω | Z' ω < -(n : ℝ)} μ := fun n ↦
        (hZ'_meas measurableSet_Iio).nullMeasurableSet
      have hlim := tendsto_measure_iInter_atTop (μ := μ) hMeas hAnti ⟨0, measure_ne_top μ _⟩
      rwa [hInter, measure_empty] at hlim
    have h_real_atBot : Tendsto (fun n : ℕ ↦ probDistFun μ Z (-(n : ℝ))) atTop (𝓝 0) := by
      simp_rw [hcongr, measureReal_def]
      have hlim : Tendsto (fun n : ℕ ↦ (μ {ω | Z' ω < -(n : ℝ)}).toReal) atTop
          (𝓝 (0 : ENNReal).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas_atBot
      simpa only [ENNReal.toReal_zero] using hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_real_atBot ε hε
    refine ⟨-(N : ℝ), fun t ht ↦ ?_⟩
    have hmono : probDistFun μ Z t ≤ probDistFun μ Z (-(N : ℝ)) := by
      simp only [probDistFun_apply]
      exact measureReal_mono fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans_le ht
    have hN0 := hN N le_rfl
    have h0N : 0 ≤ probDistFun μ Z (-(N : ℝ)) := measureReal_nonneg
    have h0t : 0 ≤ probDistFun μ Z t := measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0N] at hN0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0t]
    exact hmono.trans_lt hN0
  · have h_meas_atTop : Tendsto (fun n : ℕ ↦ μ {ω | Z' ω < (n : ℝ)}) atTop (𝓝 1) := by
      have hUnion : (⋃ n : ℕ, {ω | Z' ω < (n : ℝ)}) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact exists_nat_gt (Z' ω)
      have hMono : Monotone (fun n : ℕ ↦ {ω | Z' ω < (n : ℝ)}) := fun m n hmn ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      have hlim := tendsto_measure_iUnion_atTop (μ := μ) hMono
      rwa [hUnion, measure_univ] at hlim
    have h_real_atTop : Tendsto (fun n : ℕ ↦ probDistFun μ Z (n : ℝ)) atTop (𝓝 1) := by
      simp_rw [hcongr, measureReal_def]
      have hlim : Tendsto (fun n : ℕ ↦ (μ {ω | Z' ω < (n : ℝ)}).toReal) atTop
          (𝓝 (1 : ENNReal).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_meas_atTop
      simpa only [ENNReal.toReal_one] using hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_real_atTop ε hε
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    have hmono : probDistFun μ Z (N : ℝ) ≤ probDistFun μ Z t := by
      simp only [probDistFun_apply]
      exact measureReal_mono fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans_le ht
    have hleN : probDistFun μ Z (N : ℝ) ≤ 1 := measureReal_le_one
    have hle1 : probDistFun μ Z t ≤ 1 := measureReal_le_one
    have hN1 := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleN), neg_sub] at hN1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    linarith

/-- Positive witness: `unitStepDist 0` is a left-continuous distribution function. -/
theorem exists_isDistFun : ∃ F : ℝ → ℝ, IsDistFun F :=
  ⟨unitStepDist 0, isDistFun_unitStepDist 0⟩

/-- Negative witness: the constant zero function is not a distribution function. -/
theorem exists_not_isDistFun : ∃ F : ℝ → ℝ, ¬ IsDistFun F :=
  ⟨fun _ ↦ 0, fun h ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop)⟩

end DistributionFunctions

/-! ### Continuous Triangular Norms and Hadžić $H$-Type $t$-Norms -/

section TNorms

/-- Predicate asserting that $T : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a *triangular norm*
($t$-norm) on $[0, 1]$: closed on $[0, 1]^2$, commutative, associative, coordinatewise
nondecreasing on $[0, 1]$, and having $1$ as identity element on $[0, 1]$. -/
@[expose] def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b = T b a) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      T (T a b) c = T a (T b c)) ∧
    (∀ a₁ ∈ Set.Icc (0 : ℝ) 1, ∀ a₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ b₁ ∈ Set.Icc (0 : ℝ) 1, ∀ b₂ ∈ Set.Icc (0 : ℝ) 1,
      a₁ ≤ a₂ → b₁ ≤ b₂ → T a₁ b₁ ≤ T a₂ b₂) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) 1, T a 1 = a)

lemma isTNorm_def (T : ℝ → ℝ → ℝ) :
    IsTNorm T = ((∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b = T b a) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ Set.Icc (0 : ℝ) 1,
        T (T a b) c = T a (T b c)) ∧
      (∀ a₁ ∈ Set.Icc (0 : ℝ) 1, ∀ a₂ ∈ Set.Icc (0 : ℝ) 1,
        ∀ b₁ ∈ Set.Icc (0 : ℝ) 1, ∀ b₂ ∈ Set.Icc (0 : ℝ) 1,
        a₁ ≤ a₂ → b₁ ≤ b₂ → T a₁ b₁ ≤ T a₂ b₂) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, T a 1 = a)) := rfl

@[grind =]
lemma isTNorm_iff {T : ℝ → ℝ → ℝ} :
    IsTNorm T ↔ (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, T a b = T b a) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ Set.Icc (0 : ℝ) 1,
        T (T a b) c = T a (T b c)) ∧
      (∀ a₁ ∈ Set.Icc (0 : ℝ) 1, ∀ a₂ ∈ Set.Icc (0 : ℝ) 1,
        ∀ b₁ ∈ Set.Icc (0 : ℝ) 1, ∀ b₂ ∈ Set.Icc (0 : ℝ) 1,
        a₁ ≤ a₂ → b₁ ≤ b₂ → T a₁ b₁ ≤ T a₂ b₂) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, T a 1 = a) := Iff.rfl

lemma IsTNorm.mem_Icc {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    T a b ∈ Set.Icc (0 : ℝ) 1 := hT.1 a ha b hb

lemma IsTNorm.nonneg {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ T a b :=
  (hT.mem_Icc ha hb).1

lemma IsTNorm.le_one {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : T a b ≤ 1 :=
  (hT.mem_Icc ha hb).2

lemma IsTNorm.comm {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : T a b = T b a :=
  hT.2.1 a ha b hb

lemma IsTNorm.assoc {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b c : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    T (T a b) c = T a (T b c) := hT.2.2.1 a ha b hb c hc

lemma IsTNorm.mono {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : T a₁ b₁ ≤ T a₂ b₂ :=
  hT.2.2.2.1 a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ha hb

lemma IsTNorm.mono_left {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a₁ a₂ b : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) : T a₁ b ≤ T a₂ b :=
  hT.mono ha₁ ha₂ hb hb ha le_rfl

lemma IsTNorm.mono_right {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b₁ b₂ : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) : T a b₁ ≤ T a b₂ :=
  hT.mono ha ha hb₁ hb₂ le_rfl hb

lemma IsTNorm.one_right {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : T a 1 = a := hT.2.2.2.2 a ha

lemma IsTNorm.one_left {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : T 1 a = a := by
  rw [hT.comm ⟨zero_le_one, le_rfl⟩ ha, hT.one_right ha]

lemma IsTNorm.zero_right {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : T a 0 = 0 := by
  refine le_antisymm ?_ (hT.nonneg ha ⟨le_rfl, zero_le_one⟩)
  calc
    T a 0 ≤ T 1 0 := hT.mono_left ha ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ha.2
    _ = 0 := hT.one_left ⟨le_rfl, zero_le_one⟩

lemma IsTNorm.zero_left {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : T 0 a = 0 := by
  rw [hT.comm ⟨le_rfl, zero_le_one⟩ ha, hT.zero_right ha]

/-- Every $t$-norm is bounded above by the minimum $t$-norm on $[0, 1]^2$. -/
theorem IsTNorm.le_min {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : T a b ≤ min a b :=
  _root_.le_min
    ((hT.mono_right ha hb ⟨zero_le_one, le_rfl⟩ hb.2).trans_eq (hT.one_right ha))
    ((hT.mono_left ha ⟨zero_le_one, le_rfl⟩ hb ha.2).trans_eq (hT.one_left hb))

/-- Canonical bundled triangular norm `TNorm` on `unitInterval` restricted from an unbundled
real operation $T : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying `IsTNorm T`. -/
@[expose] def IsTNorm.toTNorm {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) : TNorm where
  toFun a b := ⟨T a b, hT.mem_Icc a.2 b.2⟩
  comm' a b := Subtype.ext (hT.comm a.2 b.2)
  assoc' a b c := Subtype.ext (hT.assoc a.2 b.2 c.2)
  mono' x₁ x₂ y₁ y₂ hab hcd := Subtype.coe_le_coe.mp (hT.mono x₁.2 x₂.2 y₁.2 y₂.2 hab hcd)
  one_left' a := Subtype.ext (hT.one_left a.2)

/-- Real coercion of `IsTNorm.toTNorm` agrees with evaluating $T$ on $[0, 1]^2$. -/
@[simp, grind =]
lemma IsTNorm.coe_toTNorm {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) (a b : unitInterval) :
    (hT.toTNorm a b : ℝ) = T a b := rfl

/-- Canonical continuity bridge: the bundled `hT.toTNorm` satisfies `PaperLib.TNorm.IsContinuous`
if and only if $T$ is jointly continuous on $[0, 1] \times [0, 1]$. -/
theorem IsTNorm.isContinuous_toTNorm_iff {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) :
    PaperLib.TNorm.IsContinuous hT.toTNorm ↔
      ContinuousOn (Function.uncurry T) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [PaperLib.TNorm.isContinuous_iff]
  constructor
  · intro hc
    let proj : ℝ × ℝ → unitInterval × unitInterval :=
      fun p ↦ (Set.projIcc 0 1 zero_le_one p.1, Set.projIcc 0 1 zero_le_one p.2)
    have hproj : Continuous proj :=
      (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
    have hg : Continuous (fun p : ℝ × ℝ ↦ (hT.toTNorm (proj p).1 (proj p).2 : ℝ)) :=
      continuous_subtype_val.comp (hc.comp hproj)
    refine hg.continuousOn.congr fun p hp ↦ ?_
    simp only [Function.uncurry, IsTNorm.coe_toTNorm, proj,
      Set.coe_projIcc, max_eq_right hp.1.1, min_eq_right hp.1.2,
      max_eq_right hp.2.1, min_eq_right hp.2.2]
  · intro hc
    have hval : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2) :=
      hc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun p ↦ ⟨p.1.2, p.2.2⟩)
    exact hval.subtype_mk fun p ↦ hT.mem_Icc p.1.2 p.2.2

/-- Predicate asserting that an unbundled real operation $T : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ is a continuous $t$-norm on $[0, 1]$, defined directly via `IsTNorm T` and canonical
`PaperLib.TNorm.IsContinuous` on its bundled restriction `hT.toTNorm`. -/
@[expose] def IsContinuousTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  ∃ hT : IsTNorm T, PaperLib.TNorm.IsContinuous hT.toTNorm

/-- Definitional unfolding of `PaperLib.ProbabilisticMetric.IsContinuousTNorm`. -/
lemma isContinuousTNorm_def (T : ℝ → ℝ → ℝ) :
    IsContinuousTNorm T = (∃ hT : IsTNorm T, PaperLib.TNorm.IsContinuous hT.toTNorm) := rfl

/-- Given `hT : IsTNorm T`, `IsContinuousTNorm T` is equivalent to canonical
`PaperLib.TNorm.IsContinuous hT.toTNorm`. -/
theorem IsTNorm.isContinuousTNorm_iff {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) :
    IsContinuousTNorm T ↔ PaperLib.TNorm.IsContinuous hT.toTNorm :=
  ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hT, hc⟩⟩

/-- Equivalent unbundled characterization of `IsContinuousTNorm T` as `IsTNorm T` together with
joint continuity on $[0, 1] \times [0, 1]$. -/
@[grind =]
theorem isContinuousTNorm_iff {T : ℝ → ℝ → ℝ} :
    IsContinuousTNorm T ↔
      IsTNorm T ∧ ContinuousOn (Function.uncurry T) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨fun ⟨hT, hc⟩ ↦ ⟨hT, (hT.isContinuous_toTNorm_iff).mp hc⟩,
   fun ⟨hT, hc⟩ ↦ ⟨hT, (hT.isContinuous_toTNorm_iff).mpr hc⟩⟩

/-- Extract the underlying `IsTNorm T` proof from `IsContinuousTNorm T`. -/
lemma IsContinuousTNorm.isTNorm {T : ℝ → ℝ → ℝ} (hT : IsContinuousTNorm T) : IsTNorm T := hT.1

/-- The bundled restriction `hT.isTNorm.toTNorm` satisfies canonical
`PaperLib.TNorm.IsContinuous`. -/
lemma IsContinuousTNorm.isContinuous_toTNorm {T : ℝ → ℝ → ℝ} (hT : IsContinuousTNorm T) :
    PaperLib.TNorm.IsContinuous hT.isTNorm.toTNorm := hT.2

/-- Joint continuity of `Function.uncurry T` on $[0, 1] \times [0, 1]$. -/
lemma IsContinuousTNorm.continuousOn {T : ℝ → ℝ → ℝ} (hT : IsContinuousTNorm T) :
    ContinuousOn (Function.uncurry T) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  (isContinuousTNorm_iff.mp hT).2

/-- Canonical extension of a bundled `TNorm` on `unitInterval` to an unbundled real operation
$\mathbb{R} \to \mathbb{R} \to \mathbb{R}$ via projection `Set.projIcc 0 1` onto $[0, 1]$. -/
@[expose] noncomputable def ofTNorm (τ : TNorm) (a b : ℝ) : ℝ :=
  (τ (Set.projIcc 0 1 zero_le_one a) (Set.projIcc 0 1 zero_le_one b) : ℝ)

/-- On elements of `unitInterval`, `ofTNorm τ` agrees with `τ`. -/
@[simp, grind =]
lemma ofTNorm_coe (τ : TNorm) (a b : unitInterval) : ofTNorm τ a b = τ a b := by
  simp only [ofTNorm, Set.projIcc_val]

/-- Every extended bundled `TNorm` satisfies `PaperLib.ProbabilisticMetric.IsTNorm`. -/
theorem isTNorm_ofTNorm (τ : TNorm) : IsTNorm (ofTNorm τ) := by
  refine isTNorm_iff.mpr ⟨fun a _ b _ ↦ (τ _ _).2,
    fun a _ b _ ↦ congrArg Subtype.val (τ.comm _ _),
    fun a _ b _ c _ ↦ ?_,
    fun a₁ _ a₂ _ b₁ _ b₂ _ ha hb ↦
      Subtype.coe_le_coe.mpr (τ.mono (Set.monotone_projIcc zero_le_one ha)
        (Set.monotone_projIcc zero_le_one hb)),
    fun a ha ↦ ?_⟩
  · dsimp only [ofTNorm]
    rw [Set.projIcc_val, Set.projIcc_val, τ.assoc]
  · have h1 : Set.projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
      Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    have ha' : (Set.projIcc 0 1 zero_le_one a : ℝ) = a :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ha)
    dsimp only [ofTNorm]
    rw [h1, τ.one_right, ha']

/-- Restricting `ofTNorm τ` back to `unitInterval` recovers `τ` identically. -/
@[simp, grind =]
lemma toTNorm_ofTNorm (τ : TNorm) : (isTNorm_ofTNorm τ).toTNorm = τ := by
  ext a b
  exact ofTNorm_coe τ a b

/-- `ofTNorm τ` satisfies `PaperLib.ProbabilisticMetric.IsContinuousTNorm` if and only if `τ`
satisfies canonical `PaperLib.TNorm.IsContinuous`. -/
@[simp, grind =]
theorem isContinuousTNorm_ofTNorm_iff {τ : TNorm} :
    IsContinuousTNorm (ofTNorm τ) ↔ PaperLib.TNorm.IsContinuous τ := by
  rw [(isTNorm_ofTNorm τ).isContinuousTNorm_iff, toTNorm_ofTNorm]

/-- Continuity at $(1, 1)$: for every continuous $t$-norm $T$ and sequences $a_n, b_n \in [0, 1]$
converging to $1$, $T(a_n, b_n) \to 1$. -/
theorem IsContinuousTNorm.tendsto_one_one {T : ℝ → ℝ → ℝ} (hT : IsContinuousTNorm T)
    {a b : ℕ → ℝ} (ha_mem : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    (hb_mem : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n ↦ T (a n) (b n)) atTop (𝓝 1) := by
  have hcont : ContinuousWithinAt (Function.uncurry T)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (1, 1) :=
    hT.continuousOn (1, 1) ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h11 : Function.uncurry T (1, 1) = 1 := hT.isTNorm.one_right ⟨zero_le_one, le_rfl⟩
  dsimp only [ContinuousWithinAt] at hcont
  rw [h11] at hcont
  exact hcont.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha.prodMk_nhds hb)
      (Eventually.of_forall fun n ↦ ⟨ha_mem n, hb_mem n⟩))

/-- Iterated $t$-norm $T^{[n]}(a)$ defined by $T^{[0]}(a) = 1$ and
$T^{[n+1]}(a) = T(T^{[n]}(a), a)$. -/
@[expose] def iterTNorm (T : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, a => T (iterTNorm T n a) a

lemma iterTNorm_def (T : ℝ → ℝ → ℝ) (n : ℕ) (a : ℝ) :
    iterTNorm T n a = Nat.rec (fun _ ↦ 1) (fun _ rec a ↦ T (rec a) a) n a := by
  induction n generalizing a <;> simp [iterTNorm, *]

@[simp, grind =]
lemma iterTNorm_zero (T : ℝ → ℝ → ℝ) (a : ℝ) : iterTNorm T 0 a = 1 := rfl

@[simp, grind =]
lemma iterTNorm_succ (T : ℝ → ℝ → ℝ) (n : ℕ) (a : ℝ) :
    iterTNorm T (n + 1) a = T (iterTNorm T n a) a := rfl

lemma IsTNorm.iterTNorm_mem_Icc {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) (n : ℕ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : iterTNorm T n a ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k ih => exact hT.mem_Icc ih ha

@[simp]
lemma IsTNorm.iterTNorm_one {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) (n : ℕ) :
    iterTNorm T n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih, hT.one_right ⟨zero_le_one, le_rfl⟩]

lemma IsTNorm.iterTNorm_mono {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) (n : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    iterTNorm T n a ≤ iterTNorm T n b := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact hT.mono (hT.iterTNorm_mem_Icc k ha) (hT.iterTNorm_mem_Icc k hb) ha hb ih hab

/-- On `unitInterval`, `PaperLib.ProbabilisticMetric.iterTNorm` agrees with the canonical bundled
power `PaperLib.TNorm.pow`. -/
@[simp, grind =]
lemma IsTNorm.iterTNorm_coe {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) (n : ℕ) (a : unitInterval) :
    iterTNorm T n a = (PaperLib.TNorm.pow hT.toTNorm a n : ℝ) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterTNorm_succ, PaperLib.TNorm.pow_succ, hT.toTNorm.comm, IsTNorm.coe_toTNorm, ih]

/-- A $t$-norm $T$ is of *Hadžić $H$-type* if the family $\{T^{[n]}\}_{n \in \mathbb{N}}$ of
iterates is equicontinuous at $1$: for every $\varepsilon > 0$ there exists $\delta > 0$ such
that $a > 1 - \delta$ and $a \le 1$ imply $T^{[n]}(a) > 1 - \varepsilon$ for all $n \in
\mathbb{N}$. -/
@[expose] def IsHTypeTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → 1 - δ < a → ∀ n : ℕ, 1 - ε < iterTNorm T n a

lemma isHTypeTNorm_def (T : ℝ → ℝ → ℝ) :
    IsHTypeTNorm T = (IsTNorm T ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → 1 - δ < a → ∀ n : ℕ, 1 - ε < iterTNorm T n a) := rfl

@[grind =]
lemma isHTypeTNorm_iff {T : ℝ → ℝ → ℝ} :
    IsHTypeTNorm T ↔ IsTNorm T ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → 1 - δ < a → ∀ n : ℕ, 1 - ε < iterTNorm T n a := Iff.rfl

/-- The minimum (Gödel) $t$-norm $T_{\min}(a, b) = \min(a, b)$. -/
@[expose] def tNormMin (a b : ℝ) : ℝ := min a b

lemma tNormMin_def (a b : ℝ) : tNormMin a b = min a b := rfl

@[simp, grind =]
lemma tNormMin_apply (a b : ℝ) : tNormMin a b = min a b := rfl

/-- `tNormMin` is a $t$-norm. -/
theorem isTNorm_tNormMin : IsTNorm tNormMin := by
  refine isTNorm_iff.mpr ⟨fun a ha b hb ↦ ?_, fun a _ b _ ↦ min_comm a b,
    fun a _ b _ c _ ↦ min_assoc a b c, fun _ _ _ _ _ _ _ _ ha hb ↦ min_le_min ha hb,
    fun a ha ↦ min_eq_left ha.2⟩
  exact ⟨le_min ha.1 hb.1, (min_le_left a b).trans ha.2⟩

/-- The bundled restriction of `tNormMin` is the canonical Gödel t-norm `TNorm.godel`. -/
@[simp, grind =]
lemma toTNorm_tNormMin : isTNorm_tNormMin.toTNorm = TNorm.godel := by
  ext a b; rfl

/-- `tNormMin` is a continuous $t$-norm (via `PaperLib.TNorm.isContinuous_godel`). -/
theorem isContinuousTNorm_tNormMin : IsContinuousTNorm tNormMin :=
  ⟨isTNorm_tNormMin, toTNorm_tNormMin.symm ▸ PaperLib.TNorm.isContinuous_godel⟩

@[simp]
lemma iterTNorm_tNormMin {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    iterTNorm tNormMin n a = min 1 a := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    induction k with
    | zero => simp [tNormMin_apply]
    | succ m ih =>
      rw [iterTNorm_succ, tNormMin_apply, ih (Nat.succ_ne_zero m)]
      rcases le_total 1 a with h | h
      · simp [min_eq_left h]
      · simp [min_eq_right h]

/-- `tNormMin` is of Hadžić $H$-type. -/
theorem isHTypeTNorm_tNormMin : IsHTypeTNorm tNormMin := by
  refine isHTypeTNorm_iff.mpr ⟨isTNorm_tNormMin, fun ε hε ↦ ⟨ε, hε, fun a ha hδ n ↦ ?_⟩⟩
  cases n with
  | zero => simpa using hε
  | succ k =>
    rw [iterTNorm_tNormMin (Nat.succ_ne_zero k), min_eq_right ha.2]
    exact hδ

/-- The product $t$-norm $T_{\mathrm{prod}}(a, b) = a b$. -/
@[expose] def tNormProd (a b : ℝ) : ℝ := a * b

lemma tNormProd_def (a b : ℝ) : tNormProd a b = a * b := rfl

@[simp, grind =]
lemma tNormProd_apply (a b : ℝ) : tNormProd a b = a * b := rfl

/-- `tNormProd` is a $t$-norm. -/
theorem isTNorm_tNormProd : IsTNorm tNormProd := by
  refine isTNorm_iff.mpr ⟨fun a ha b hb ↦ ?_, fun a _ b _ ↦ mul_comm a b,
    fun a _ b _ c _ ↦ mul_assoc a b c, fun _ ha₁ _ _ _ hb₁ _ _ ha hb ↦
      mul_le_mul ha hb hb₁.1 (ha₁.1.trans ha), fun a _ ↦ mul_one a⟩
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

/-- The bundled restriction of `tNormProd` is the canonical product t-norm `TNorm.product`. -/
@[simp, grind =]
lemma toTNorm_tNormProd : isTNorm_tNormProd.toTNorm = TNorm.product := by
  ext a b; rfl

/-- `tNormProd` is a continuous $t$-norm (via `PaperLib.TNorm.isContinuous_product`). -/
theorem isContinuousTNorm_tNormProd : IsContinuousTNorm tNormProd :=
  ⟨isTNorm_tNormProd, toTNorm_tNormProd.symm ▸ PaperLib.TNorm.isContinuous_product⟩

@[simp]
lemma iterTNorm_tNormProd (n : ℕ) (a : ℝ) : iterTNorm tNormProd n a = a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => simp [iterTNorm_succ, tNormProd_apply, ih, pow_succ]

/-- The product $t$-norm $T_{\mathrm{prod}}$ is **not** of Hadžić $H$-type: for any $\delta > 0$,
choosing $a \in (\max(0, 1 - \delta), 1)$ yields $a^n \to 0 < 1/2$. -/
theorem not_isHTypeTNorm_tNormProd : ¬ IsHTypeTNorm tNormProd := by
  intro ⟨_, hH⟩
  obtain ⟨δ, hδ, ha⟩ := hH (1 / 2) (by norm_num)
  let a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _), max_le (by norm_num) ?_⟩
    linarith
  have ha_lt : a < 1 := max_lt (by norm_num) (by linarith)
  have ha_gt : 1 - δ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have htend : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha_mem.1 ha_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (1 / 4) (by norm_num))
  have hbad := ha a ha_mem ha_gt N
  rw [iterTNorm_tNormProd] at hbad
  linarith [hN N le_rfl]

/-- The Łukasiewicz $t$-norm $T_L(a, b) = \max(a + b - 1, 0)$. -/
@[expose] def tNormLukasiewicz (a b : ℝ) : ℝ := max (a + b - 1) 0

lemma tNormLukasiewicz_def (a b : ℝ) : tNormLukasiewicz a b = max (a + b - 1) 0 := rfl

@[simp, grind =]
lemma tNormLukasiewicz_apply (a b : ℝ) : tNormLukasiewicz a b = max (a + b - 1) 0 := rfl

/-- `tNormLukasiewicz` is a $t$-norm. -/
theorem isTNorm_tNormLukasiewicz : IsTNorm tNormLukasiewicz := by
  refine isTNorm_iff.mpr ⟨fun a ha b hb ↦ ?_, fun a _ b _ ↦ ?_, fun a ha b hb c hc ↦ ?_,
    fun _ _ _ _ _ _ _ _ ha hb ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [tNormLukasiewicz_apply]
    exact ⟨le_max_right _ _, max_le (by linarith [ha.2, hb.2]) zero_le_one⟩
  · simp only [tNormLukasiewicz_apply, add_comm]
  · simp only [tNormLukasiewicz_apply, max_def]
    split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  · simp only [tNormLukasiewicz_apply]
    exact max_le_max (by linarith) le_rfl
  · simp only [tNormLukasiewicz_apply, add_sub_cancel_right, max_eq_left ha.1]

/-- The bundled restriction of `tNormLukasiewicz` is `TNorm.lukasiewicz`. -/
@[simp, grind =]
lemma toTNorm_tNormLukasiewicz : isTNorm_tNormLukasiewicz.toTNorm = TNorm.lukasiewicz := by
  ext a b; simp [tNormLukasiewicz_apply, TNorm.coe_lukasiewicz, max_comm]

/-- `tNormLukasiewicz` is a continuous $t$-norm
(via `PaperLib.TNorm.isContinuous_lukasiewicz`). -/
theorem isContinuousTNorm_tNormLukasiewicz : IsContinuousTNorm tNormLukasiewicz :=
  ⟨isTNorm_tNormLukasiewicz,
    toTNorm_tNormLukasiewicz.symm ▸ PaperLib.TNorm.isContinuous_lukasiewicz⟩

end TNorms

/-! ### Menger Probabilistic Metric Spaces, $\tau$-Convergence, and Completeness -/

section MengerSpaces

/-- Predicate asserting that $(X, F, T)$ is a *Menger probabilistic metric space*: $T$ is a
$t$-norm, each $F_{x,y}$ is a left-continuous distance distribution function (satisfying
`IsDistFun (F x y)` and $F_{x,y}(0) = 0$), $F_{x,y}(t) = 1$ for all $t > 0$ iff $x = y$,
$F_{x,y} = F_{y,x}$, and the Menger triangle inequality
$F_{x,z}(t + s) \ge T(F_{x,y}(t), F_{y,z}(s))$ holds for all $x, y, z \in X$ and $t, s > 0$. -/
@[expose] def IsMengerSpace {X : Type*} (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧ (∀ x y : X, IsDistFun (F x y)) ∧ (∀ x y : X, F x y 0 = 0) ∧
    (∀ x y : X, (∀ t : ℝ, 0 < t → F x y t = 1) ↔ x = y) ∧
    (∀ x y : X, F x y = F y x) ∧
    (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s → T (F x y t) (F y z s) ≤ F x z (t + s))

lemma isMengerSpace_def {X : Type*} (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) :
    IsMengerSpace F T =
      (IsTNorm T ∧ (∀ x y : X, IsDistFun (F x y)) ∧ (∀ x y : X, F x y 0 = 0) ∧
        (∀ x y : X, (∀ t : ℝ, 0 < t → F x y t = 1) ↔ x = y) ∧
        (∀ x y : X, F x y = F y x) ∧
        (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s → T (F x y t) (F y z s) ≤ F x z (t + s))) := rfl

@[grind =]
lemma isMengerSpace_iff {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} :
    IsMengerSpace F T ↔
      IsTNorm T ∧ (∀ x y : X, IsDistFun (F x y)) ∧ (∀ x y : X, F x y 0 = 0) ∧
        (∀ x y : X, (∀ t : ℝ, 0 < t → F x y t = 1) ↔ x = y) ∧
        (∀ x y : X, F x y = F y x) ∧
        (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s → T (F x y t) (F y z s) ≤ F x z (t + s)) :=
  Iff.rfl

lemma IsMengerSpace.isTNorm {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) : IsTNorm T := hF.1

lemma IsMengerSpace.isDistFun {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) : IsDistFun (F x y) := hF.2.1 x y

lemma IsMengerSpace.map_zero {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) : F x y 0 = 0 := hF.2.2.1 x y

/-- Every distance distribution in a Menger space vanishes on $(-\infty, 0]$. -/
lemma IsMengerSpace.eq_zero_of_nonpos {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) {t : ℝ} (ht : t ≤ 0) : F x y t = 0 :=
  le_antisymm (((hF.isDistFun x y).monotone ht).trans_eq (hF.map_zero x y))
    ((hF.isDistFun x y).nonneg t)

lemma IsMengerSpace.eq_iff {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) : (∀ t : ℝ, 0 < t → F x y t = 1) ↔ x = y := hF.2.2.2.1 x y

lemma IsMengerSpace.self {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x : X) {t : ℝ} (ht : 0 < t) : F x x t = 1 :=
  (hF.eq_iff x x).mpr rfl t ht

/-- On the diagonal, every Menger distance distribution equals the unit-step distribution $H_0$. -/
lemma IsMengerSpace.self_eq_unitStepDist {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x : X) : F x x = unitStepDist 0 := by
  ext t
  rw [unitStepDist_apply]
  split_ifs with ht
  · exact hF.self x ht
  · exact hF.eq_zero_of_nonpos x x (not_lt.mp ht)

/-- In a Menger space, $F_{x,y} = H_0$ holds if and only if $x = y$. -/
lemma IsMengerSpace.eq_unitStepDist_zero_iff {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) : F x y = unitStepDist 0 ↔ x = y := by
  refine ⟨fun h ↦ (hF.eq_iff x y).mp fun t ht ↦ ?_, fun h ↦ h ▸ hF.self_eq_unitStepDist x⟩
  simp [h, unitStepDist_apply, ht]

lemma IsMengerSpace.symm {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y : X) : F x y = F y x := hF.2.2.2.2.1 x y

lemma IsMengerSpace.triangle {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x y z : X) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    T (F x y t) (F y z s) ≤ F x z (t + s) := hF.2.2.2.2.2 x y z t s ht hs

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, F)$ *$\tau$-converges* to $x \in X$ if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $F_{x_n, x}(\varepsilon) >
1 - \varepsilon$ for all $n \ge N$. -/
@[expose] def TauConvergesTo {X : Type*} (F : X → X → ℝ → ℝ) (u : ℕ → X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 - ε < F (u n) x ε

lemma tauConvergesTo_def {X : Type*} (F : X → X → ℝ → ℝ) (u : ℕ → X) (x : X) :
    TauConvergesTo F u x = (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 - ε < F (u n) x ε) := rfl

@[grind =]
lemma tauConvergesTo_iff {X : Type*} {F : X → X → ℝ → ℝ} {u : ℕ → X} {x : X} :
    TauConvergesTo F u x ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 - ε < F (u n) x ε := Iff.rfl

/-- Equivalence between $\tau$-convergence and pointwise convergence $F_{u_n, x}(t) \to 1$ for
every $t > 0$. -/
theorem IsMengerSpace.tauConvergesTo_iff_tendsto {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {u : ℕ → X} {x : X} :
    TauConvergesTo F u x ↔ ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ F (u n) x t) atTop (𝓝 1) := by
  constructor
  · intro h t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min t ε
    have hδ : 0 < δ := lt_min ht hε
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : F (u n) x t ≤ 1 := (hF.isDistFun (u n) x).le_one t
    have hmono : F (u n) x δ ≤ F (u n) x t := (hF.isDistFun (u n) x).monotone (min_le_left t ε)
    have hgt := hN n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    linarith [min_le_right t ε]
  · intro h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h ε hε) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : F (u n) x ε ≤ 1 := (hF.isDistFun (u n) x).le_one ε
    have hdist := hN n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub] at hdist
    linarith

/-- Every constant sequence $\tau$-converges to its value in a Menger space. -/
theorem IsMengerSpace.tauConvergesTo_const {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x : X) : TauConvergesTo F (fun _ ↦ x) x :=
  fun ε hε ↦ ⟨0, fun _ _ ↦ by rw [hF.self x hε]; linarith⟩

/-- In a Menger space with a continuous $t$-norm, $\tau$-limits are unique. -/
theorem IsMengerSpace.tauConvergesTo_unique {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) {u : ℕ → X} {x y : X}
    (hx : TauConvergesTo F u x) (hy : TauConvergesTo F u y) : x = y := by
  refine (hF.eq_iff x y).mp fun t ht ↦ ?_
  have htx := (hF.tauConvergesTo_iff_tendsto.mp hx) (t / 2) (half_pos ht)
  have hty := (hF.tauConvergesTo_iff_tendsto.mp hy) (t / 2) (half_pos ht)
  have htlim : Tendsto (fun n ↦ T (F x (u n) (t / 2)) (F (u n) y (t / 2))) atTop (𝓝 1) := by
    have htx' : Tendsto (fun n ↦ F x (u n) (t / 2)) atTop (𝓝 1) := by
      simpa only [hF.symm x] using htx
    exact hTc.tendsto_one_one (fun n ↦ (hF.isDistFun x (u n)).mem_Icc _)
      (fun n ↦ (hF.isDistFun (u n) y).mem_Icc _) htx' hty
  have hle_t : ∀ n : ℕ, T (F x (u n) (t / 2)) (F (u n) y (t / 2)) ≤ F x y t := fun n ↦ by
    simpa only [add_halves] using hF.triangle x (u n) y (half_pos ht) (half_pos ht)
  have h1_le : 1 ≤ F x y t := le_of_tendsto htlim (Eventually.of_forall hle_t)
  exact le_antisymm ((hF.isDistFun x y).le_one t) h1_le

/-- A sequence $(u_n)$ in $(X, F)$ is *Cauchy* if for every $\varepsilon > 0$ there exists
$N \in \mathbb{N}$ such that $F_{u_m, u_n}(\varepsilon) > 1 - \varepsilon$ for all
$m, n \ge N$. -/
@[expose] def IsCauchySeq {X : Type*} (F : X → X → ℝ → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < F (u m) (u n) ε

lemma isCauchySeq_def {X : Type*} (F : X → X → ℝ → ℝ) (u : ℕ → X) :
    IsCauchySeq F u =
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < F (u m) (u n) ε) := rfl

@[grind =]
lemma isCauchySeq_iff {X : Type*} {F : X → X → ℝ → ℝ} {u : ℕ → X} :
    IsCauchySeq F u ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 - ε < F (u m) (u n) ε :=
  Iff.rfl

/-- Every constant sequence in a Menger space is Cauchy. -/
theorem IsMengerSpace.isCauchySeq_const {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (x : X) : IsCauchySeq F (fun _ ↦ x) :=
  fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by rw [hF.self x hε]; linarith⟩

/-- In a Menger space with a continuous $t$-norm, every $\tau$-convergent sequence is Cauchy. -/
theorem IsMengerSpace.isCauchySeq_of_tauConvergesTo {X : Type*} {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T)
    {u : ℕ → X} {x : X} (hu : TauConvergesTo F u x) : IsCauchySeq F u := by
  intro ε hε
  have hcont : ContinuousWithinAt (Function.uncurry T)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (1, 1) :=
    hTc.continuousOn (1, 1) ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h11 : Function.uncurry T (1, 1) = 1 := hTc.isTNorm.one_right ⟨zero_le_one, le_rfl⟩
  dsimp only [ContinuousWithinAt] at hcont
  rw [h11, Metric.tendsto_nhdsWithin_nhds] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont ε hε
  let η : ℝ := min (ε / 2) (δ / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hδ)
  obtain ⟨N, hN⟩ := hu η hη
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_mem : F (u m) x η ∈ Set.Icc (0 : ℝ) 1 := (hF.isDistFun (u m) x).mem_Icc η
  have hn_mem : F (u n) x η ∈ Set.Icc (0 : ℝ) 1 := (hF.isDistFun (u n) x).mem_Icc η
  have hdist : dist (F (u m) x η, F (u n) x η) (1, 1) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    have h1 : |F (u m) x η - 1| < δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hm_mem.2), neg_sub]
      linarith [hN m hm, min_le_right (ε / 2) (δ / 2), half_lt_self hδ]
    have h2 : |F (u n) x η - 1| < δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hn_mem.2), neg_sub]
      linarith [hN n hn, min_le_right (ε / 2) (δ / 2), half_lt_self hδ]
    exact ⟨h1, h2⟩
  have hT_dist : dist (T (F (u m) x η) (F (u n) x η)) 1 < ε :=
    hball ⟨hm_mem, hn_mem⟩ hdist
  have hT_le1 : T (F (u m) x η) (F (u n) x η) ≤ 1 := hF.isTNorm.le_one hm_mem hn_mem
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hT_le1), neg_sub] at hT_dist
  have htri : T (F (u m) x η) (F (u n) x η) ≤ F (u m) (u n) (η + η) := by
    simpa only [hF.symm x (u n)] using hF.triangle (u m) x (u n) hη hη
  have hmono : F (u m) (u n) (η + η) ≤ F (u m) (u n) ε :=
    (hF.isDistFun (u m) (u n)).monotone (by linarith [min_le_left (ε / 2) (δ / 2)])
  linarith

/-- Index shift preserves $\tau$-convergence. -/
theorem IsMengerSpace.tauConvergesTo_shift {X : Type*} {F : X → X → ℝ → ℝ}
    {u : ℕ → X} {x : X} (k : ℕ) (hu : TauConvergesTo F u x) :
    TauConvergesTo F (fun n ↦ u (n + k)) x := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun n hn ↦ hN (n + k) (hn.trans (Nat.le_add_right n k))⟩

/-- Completeness of a Menger space $(X, F)$: every Cauchy sequence $\tau$-converges to some
point in $X$. -/
@[expose] def IsComplete {X : Type*} (F : X → X → ℝ → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq F u → ∃ x : X, TauConvergesTo F u x

lemma isComplete_def {X : Type*} (F : X → X → ℝ → ℝ) :
    IsComplete F = (∀ u : ℕ → X, IsCauchySeq F u → ∃ x : X, TauConvergesTo F u x) := rfl

@[grind =]
lemma isComplete_iff {X : Type*} {F : X → X → ℝ → ℝ} :
    IsComplete F ↔ ∀ u : ℕ → X, IsCauchySeq F u → ∃ x : X, TauConvergesTo F u x := Iff.rfl

/-- Probabilistic distance function $F_{x,y}(t) = H_{d(x, y)}(t) = \mathbf{1}_{d(x, y) < t}$
induced by a classical metric space $(X, \mathrm{dist})$. -/
@[expose] noncomputable def metricDistFun {X : Type*} [MetricSpace X] (x y : X) (t : ℝ) : ℝ :=
  unitStepDist (dist x y) t

lemma metricDistFun_def {X : Type*} [MetricSpace X] (x y : X) (t : ℝ) :
    metricDistFun x y t = unitStepDist (dist x y) t := rfl

@[simp, grind =]
lemma metricDistFun_apply {X : Type*} [MetricSpace X] (x y : X) (t : ℝ) :
    metricDistFun x y t = unitStepDist (dist x y) t := rfl

/-- Every metric space $(X, \mathrm{dist})$ induces a Menger space with respect to `tNormMin`. -/
theorem isMengerSpace_metricDistFun {X : Type*} [MetricSpace X] :
    IsMengerSpace (metricDistFun : X → X → ℝ → ℝ) tNormMin := by
  refine isMengerSpace_iff.mpr ⟨isTNorm_tNormMin, fun x y ↦ isDistFun_unitStepDist (dist x y),
    fun x y ↦ by simp [metricDistFun_apply, unitStepDist_apply, not_lt.mpr dist_nonneg],
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y z t s _ _ ↦ ?_⟩
  · constructor
    · intro h
      refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have h1 : metricDistFun x y ε = 1 := h ε hε
      simp only [metricDistFun_apply, unitStepDist_apply] at h1
      split_ifs at h1 with hlt
      · linarith
      · norm_num at h1
    · rintro rfl t ht
      simp only [metricDistFun_apply, unitStepDist_apply, dist_self, ht, ↓reduceIte]
  · ext t
    simp only [metricDistFun_apply, dist_comm]
  · simp only [metricDistFun_apply, tNormMin_apply, unitStepDist_apply]
    by_cases hxy : dist x y < t <;> by_cases hyz : dist y z < s
    · have hxz : dist x z < t + s := (dist_triangle x y z).trans_lt (add_lt_add hxy hyz)
      simp [hxy, hyz, hxz]
    · simp only [hyz, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hxy, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hxy, hyz, ↓reduceIte, min_self]
      split_ifs <;> norm_num

/-- In a metric space, $\tau$-convergence for `metricDistFun` coincides with topological
convergence. -/
theorem tauConvergesTo_metricDistFun_iff {X : Type*} [MetricSpace X] {u : ℕ → X} {x : X} :
    TauConvergesTo metricDistFun u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [tauConvergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgt := hN n hn
    simp only [metricDistFun_apply, unitStepDist_apply] at hgt
    split_ifs at hgt with hlt
    · exact hlt.trans_le (min_le_left ε (1 / 2))
    · linarith [min_le_right ε (1 / 2)]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [metricDistFun_apply, unitStepDist_apply, hN n hn, ↓reduceIte]
    linarith

/-- In a metric space, probabilistic Cauchyness for `metricDistFun` coincides with `CauchySeq`. -/
theorem isCauchySeq_metricDistFun_iff {X : Type*} [MetricSpace X] {u : ℕ → X} :
    IsCauchySeq metricDistFun u ↔ CauchySeq u := by
  rw [isCauchySeq_iff, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hgt := hN m hm n hn
    simp only [metricDistFun_apply, unitStepDist_apply] at hgt
    split_ifs at hgt with hlt
    · exact hlt.trans_le (min_le_left ε (1 / 2))
    · linarith [min_le_right ε (1 / 2)]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp only [metricDistFun_apply, unitStepDist_apply, hN m hm n hn, ↓reduceIte]
    linarith

/-- A metric space $(X, \mathrm{dist})$ is `IsComplete metricDistFun` if and only if
`CompleteSpace X`. -/
theorem isComplete_metricDistFun_iff {X : Type*} [MetricSpace X] :
    IsComplete (metricDistFun : X → X → ℝ → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨x, hx⟩ := h u (isCauchySeq_metricDistFun_iff.mpr hu)
    exact ⟨x, tauConvergesTo_metricDistFun_iff.mp hx⟩
  · intro h u hu
    have : CompleteSpace X := h
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isCauchySeq_metricDistFun_iff.mp hu)
    exact ⟨x, tauConvergesTo_metricDistFun_iff.mpr hx⟩

end MengerSpaces

/-! ### Bridge to Bundled ProbabilisticMetricSpace -/

section BundledBridge

open scoped ENNReal NNReal

/-- Real-valued extension of a bundled `PaperLib.DistanceDistribution` to $\mathbb{R}$, vanishing
on $(-\infty, 0]$ and evaluating $\varphi(\mathrm{ENNReal.ofReal}\, t)$ on $(0, \infty)$. -/
@[expose] noncomputable def toRealDist (φ : PaperLib.DistanceDistribution) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (φ (ENNReal.ofReal t) : ℝ)

/-- On nonpositive arguments $t \le 0$, `toRealDist φ t` vanishes. -/
@[simp, grind =]
lemma toRealDist_of_nonpos (φ : PaperLib.DistanceDistribution) {t : ℝ} (ht : t ≤ 0) :
    toRealDist φ t = 0 := by
  simp only [toRealDist, ht, ↓reduceIte]

/-- On strictly positive arguments $t > 0$, `toRealDist φ t` equals the real value of
$\varphi(\mathrm{ENNReal.ofReal}\, t)$. -/
@[simp, grind =]
lemma toRealDist_of_pos (φ : PaperLib.DistanceDistribution) {t : ℝ} (ht : 0 < t) :
    toRealDist φ t = (φ (ENNReal.ofReal t) : ℝ) := by
  simp only [toRealDist, ht.not_ge, ↓reduceIte]

private lemma toRealDist_eq_coe (φ : PaperLib.DistanceDistribution) (t : ℝ) :
    toRealDist φ t = (φ (ENNReal.ofReal t) : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [toRealDist_of_nonpos φ ht, ENNReal.ofReal_of_nonpos ht, φ.map_zero]; rfl
  · exact toRealDist_of_pos φ ht

/-- A bundled `PaperLib.DistanceDistribution` satisfying the finite-limit condition at infinity
extends via `toRealDist` to a left-continuous distribution function (`IsDistFun`). -/
theorem isDistFun_toRealDist (φ : PaperLib.DistanceDistribution)
    (hlim : Tendsto (fun γ : ℝ≥0 ↦ (φ (γ : ℝ≥0∞) : ℝ)) atTop (𝓝 1)) :
    IsDistFun (toRealDist φ) := by
  have heq : toRealDist φ = fun t : ℝ ↦ (φ (ENNReal.ofReal t) : ℝ) :=
    funext (toRealDist_eq_coe φ)
  refine isDistFun_iff.mpr ⟨fun s t hst ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [toRealDist_eq_coe, toRealDist_eq_coe]
    exact Subtype.coe_le_coe.mpr (φ.monotone (ENNReal.ofReal_le_ofReal hst))
  · rcases le_or_gt t 0 with ht | ht
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (toRealDist_of_nonpos φ ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact toRealDist_of_nonpos φ (hs.trans ht)
    · rw [heq]
      let t₀ : ℝ≥0 := ⟨t, ht.le⟩
      have ht₀_pos : (0 : ℝ≥0) < t₀ := ht
      have ht₀_eq : ENNReal.ofReal t = (t₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal ht.le
      have hφ_cont : ContinuousWithinAt (fun r : ℝ≥0∞ ↦ (φ r : ℝ))
          (Set.Iio (t₀ : ℝ≥0∞)) (t₀ : ℝ≥0∞) :=
        continuous_subtype_val.continuousAt.comp_continuousWithinAt (φ.leftContinuous ht₀_pos)
      have hcomp : ContinuousWithinAt (fun s : ℝ ↦ (φ (ENNReal.ofReal s) : ℝ))
          (Set.Iio t) t := by
        refine (ht₀_eq ▸ hφ_cont).comp ENNReal.continuous_ofReal.continuousWithinAt ?_
        intro s hs
        exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr hs
      have hIic : insert t (Set.Iio t) = Set.Iic t := by
        ext s; simp [le_iff_eq_or_lt]
      rw [← hIic]
      exact continuousWithinAt_insert_self.mpr hcomp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (toRealDist_of_nonpos φ ht).symm
  · rw [heq]
    have hnn : Tendsto Real.toNNReal atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨(b : ℝ), fun a ha ↦ (Real.le_toNNReal_iff_coe_le (b.coe_nonneg.trans ha)).mpr ha⟩
    simpa only [Function.comp_def, ENNReal.ofReal] using hlim.comp hnn

/-- Every bundled `PaperLib.ProbabilisticMetricSpace T X` satisfying
`PaperLib.IsLimProbabilisticMetricSpace T X` induces an unbundled Menger space
`IsMengerSpace` over `ofTNorm T.toTNorm` via `toRealDist`. -/
theorem isMengerSpace_of_probabilisticMetricSpace (T : PaperLib.ContinuousTNorm) (X : Type*)
    [PaperLib.ProbabilisticMetricSpace T X] (hlim : PaperLib.IsLimProbabilisticMetricSpace T X) :
    IsMengerSpace (fun x y : X ↦ toRealDist (ProbabilisticMetricSpace.distProb x y))
      (ofTNorm T.toTNorm) := by
  refine isMengerSpace_iff.mpr ⟨isTNorm_ofTNorm T.toTNorm,
    fun x y ↦ isDistFun_toRealDist _ (hlim x y), fun x y ↦ toRealDist_of_nonpos _ le_rfl,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y z t s ht hs ↦ ?_⟩
  · constructor
    · intro h
      refine ProbabilisticMetricSpace.eq_of_distProb_eq_ε₀ ?_
      refine DistanceDistribution.ext fun r ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rcases eq_or_ne r ⊤ with rfl | hrtop
        · simp [DistanceDistribution.ε₀_apply_of_pos ENNReal.zero_lt_top]
        · have hrpos : (0 : ℝ) < r.toReal := ENNReal.toReal_pos hr0 hrtop
          have hval : toRealDist (ProbabilisticMetricSpace.distProb x y) r.toReal = 1 :=
            h r.toReal hrpos
          rw [toRealDist_of_pos _ hrpos, ENNReal.ofReal_toReal hrtop] at hval
          rw [DistanceDistribution.ε₀_apply_of_pos (pos_iff_ne_zero.mpr hr0)]
          exact Subtype.ext hval
    · rintro rfl t ht
      rw [toRealDist_of_pos _ ht,
        ProbabilisticMetricSpace.distProb_self_apply_of_pos x (ENNReal.ofReal_pos.mpr ht)]
      rfl
  · rw [ProbabilisticMetricSpace.distProb_symm]
  · rw [toRealDist_of_pos _ ht, toRealDist_of_pos _ hs,
      toRealDist_of_pos _ (add_pos ht hs), ofTNorm_coe, ENNReal.ofReal_add ht.le hs.le]
    have htri := ProbabilisticMetricSpace.triangle x y z (ENNReal.ofReal s) (ENNReal.ofReal t)
    rw [T.comm, add_comm] at htri
    exact Subtype.coe_le_coe.mpr htri

/-- On any `MetricSpace X`, the unbundled metric distribution `metricDistFun` agrees pointwise
with `toRealDist` applied to the bundled structure `ProbabilisticMetricSpace.ofMetricSpace`. -/
theorem metricDistFun_eq_toRealDist_ofMetricSpace (T : PaperLib.ContinuousTNorm) {X : Type*}
    [MetricSpace X] (x y : X) (t : ℝ) :
    metricDistFun x y t =
      toRealDist (@ProbabilisticMetricSpace.distProb T X
        (ProbabilisticMetricSpace.ofMetricSpace T X) x y) t := by
  classical
  rcases le_or_gt t 0 with ht | ht
  · rw [toRealDist_of_nonpos _ ht, metricDistFun_apply, unitStepDist_apply]
    have hnot : ¬ dist x y < t := not_lt_of_ge (ht.trans dist_nonneg)
    simp only [hnot, ↓reduceIte]
  · rw [toRealDist_of_pos _ ht, metricDistFun_apply, unitStepDist_apply,
      ProbabilisticMetricSpace.ofMetricSpace_distProb_apply T x y (ENNReal.ofReal t), edist_dist]
    simp only [ENNReal.ofReal_lt_ofReal_iff ht]
    split_ifs <;> rfl

end BundledBridge

end PaperLib.ProbabilisticMetric
