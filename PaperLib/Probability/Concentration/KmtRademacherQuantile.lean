/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.Concentration.KmtQuantileCoupling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Randomized CDF, Bilinear Permutation Concentration, and Rademacher Sum Law

This module provides three foundational building blocks for the bounded-core dyadic KMT
coupling (Stage 1 of `komlos_major_tusnady_strong_coupling`):

1. **Randomized CDF and Gaussian quantile coupling (`randCdf`, `randGaussianQuantile`)**: for any
   probability measure `μ` on `ℝ`, pushing `μ.prod (volume.restrict (Ioo 0 1))` forward by
   `(x, u) ↦ μ.real (Iio x) + u * μ.real {x}` produces `volume.restrict (Ioo 0 1)`, satisfies
   `μ.quantile (randCdf μ x u) = x` a.e., and induces a Gaussian quantile coupling to
   `gaussianReal 0 v`.
2. **Bilinear permutation concentration (`perm_bilinear_mgf_le`, `perm_bilinear_sq_exp_moment`)**:
   for bounded centered vectors `a, b : Fin k → ℝ`, the random bilinear form
   `∑ j, a j * b (τ j)` over a uniform permutation `τ : Equiv.Perm (Fin k)` has sub-Gaussian MGF
   bounded by `exp (2 * Da ^ 2 * Db ^ 2 * k * t ^ 2)` and a square exponential moment bound.
3. **Rademacher sum law (`radSumLaw`)**: the distribution of `∑ j : Fin k, ε_j * d j` for i.i.d.
   Rademacher signs `ε_j ∈ {-1, +1}`, together with joint measurability of
   `randCdf (radSumLaw k d) x u`, invariance under negation, coordinate permutations, and sign
   flips, exact MGF `∏ j, cosh (t * d j)`, and sub-Gaussian exponential moment bounds.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### Section 1: Randomized CDF and Gaussian Quantile Coupling -/

section RandCdf

/-- The randomized cumulative distribution function of a measure `μ` on `ℝ`:
`randCdf μ x u = μ.real (Iio x) + u * μ.real {x}`. -/
def randCdf (μ : Measure ℝ) (x u : ℝ) : ℝ :=
  μ.real (Iio x) + u * μ.real {x}

lemma randCdf_def (μ : Measure ℝ) (x u : ℝ) :
    randCdf μ x u = μ.real (Iio x) + u * μ.real {x} := rfl

lemma randCdf_nonneg (μ : Measure ℝ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ randCdf μ x u := by
  unfold randCdf
  positivity

lemma measureReal_Iic_eq_add_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    μ.real (Iic x) = μ.real (Iio x) + μ.real {x} := by
  rw [← Iio_union_right, measureReal_union (disjoint_singleton_right.mpr self_notMem_Iio)
    (measurableSet_singleton x)]

lemma randCdf_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) {u : ℝ} (hu : u ≤ 1) :
    randCdf μ x u ≤ cdf μ x := by
  unfold randCdf
  rw [cdf_eq_real, measureReal_Iic_eq_add_singleton]
  nlinarith [measureReal_nonneg (μ := μ) (s := {x})]

lemma measureReal_Iio_le_randCdf (μ : Measure ℝ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real (Iio x) ≤ randCdf μ x u := by
  unfold randCdf
  linarith [mul_nonneg hu (measureReal_nonneg (μ := μ) (s := {x}))]

lemma randCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) {u : ℝ} (hu : u ≤ 1) :
    randCdf μ x u ≤ 1 :=
  (randCdf_le_cdf μ x hu).trans (cdf_le_one μ x)

private lemma measurable_measureReal_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun x : ℝ ↦ μ.real (Iio x)) :=
  Monotone.measurable fun _ _ hab ↦ measureReal_mono (Iio_subset_Iio hab)

lemma measurable_measureReal_singleton (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun x : ℝ ↦ μ.real {x}) := by
  have heq : (fun x : ℝ ↦ μ.real {x}) = fun x ↦ cdf μ x - μ.real (Iio x) := by
    ext x
    rw [cdf_eq_real, measureReal_Iic_eq_add_singleton]
    ring
  rw [heq]
  exact (cdf μ).mono.measurable.sub (measurable_measureReal_Iio μ)

@[fun_prop]
lemma measurable_randCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) := by
  unfold randCdf
  exact ((measurable_measureReal_Iio μ).comp measurable_fst).add
    (measurable_snd.mul ((measurable_measureReal_singleton μ).comp measurable_fst))

private lemma ofReal_measureReal_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Set α) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma map_randCdf_Iio_of_mem_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2)) (Iio t) =
      (volume.restrict (Ioo (0 : ℝ) 1)) (Iio t) := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) := measurable_randCdf μ
  rw [Measure.map_apply hmeas measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  set q : ℝ := μ.quantile t
  have hright : Iio t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, h1.trans ht1⟩⟩
  rw [hright, Real.volume_Ioo, sub_zero, Measure.prod_apply (hmeas measurableSet_Iio)]
  have hIio_le : μ.real (Iio q) ≤ t := Measure.measureReal_Iio_quantile_le μ ht0
  have hcdf_ge : t ≤ cdf μ q := Measure.le_cdf_quantile μ ht1
  have hsplit := measureReal_Iic_eq_add_singleton μ q
  rw [cdf_eq_real, hsplit] at hcdf_ge
  have hslice : ∀ x : ℝ,
      U (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t)) =
        if x < q then 1
        else if x = q then
          if μ.real {q} = 0 then 0
          else ENNReal.ofReal ((t - μ.real (Iio q)) / μ.real {q})
        else 0 := by
    intro x
    by_cases hxq : x < q
    · simp only [hxq, ↓reduceIte]
      have hcdf_lt : cdf μ x < t := (Measure.lt_quantile_iff μ ht0 ht1).mp hxq
      have hsup : Ioo (0 : ℝ) 1 ⊆
          Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) := fun u hu ↦
        (randCdf_le_cdf μ x hu.2.le).trans_lt hcdf_lt
      rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_right.mpr hsup,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    · simp only [hxq, ↓reduceIte]
      by_cases hxe : x = q
      · subst hxe
        simp only [↓reduceIte]
        by_cases ha : μ.real {q} = 0
        · simp only [ha, ↓reduceIte]
          have hIio_ge : t ≤ μ.real (Iio q) := by linarith
          have hemp : Prod.mk q ⁻¹' ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) ∩
              Ioo (0 : ℝ) 1 = ∅ := by
            ext u
            simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_empty_iff_false,
              iff_false, not_and]
            intro hlt hu0 _
            have h1 : randCdf μ q u < t := hlt
            linarith [measureReal_Iio_le_randCdf μ q hu0.le]
          rw [Measure.restrict_apply' measurableSet_Ioo, hemp, measure_empty]
        · simp only [ha, ↓reduceIte]
          have hapos : 0 < μ.real {q} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
          set r : ℝ := (t - μ.real (Iio q)) / μ.real {q}
          have hr1 : r ≤ 1 := (div_le_one hapos).mpr (by linarith)
          have hset : Prod.mk q ⁻¹' ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) ∩
              Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) r := by
            ext u
            simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, randCdf]
            constructor
            · rintro ⟨hlt, hu0, _⟩
              have hlt' : μ.real (Iio q) + u * μ.real {q} < t := hlt
              exact ⟨hu0, (lt_div_iff₀ hapos).mpr (by linarith)⟩
            · rintro ⟨hu0, hur⟩
              have hmul := (lt_div_iff₀ hapos).mp hur
              exact ⟨show μ.real (Iio q) + u * μ.real {q} < t by linarith,
                hu0, hur.trans_le hr1⟩
          rw [Measure.restrict_apply' measurableSet_Ioo, hset, Real.volume_Ioo, sub_zero]
      · simp only [hxe, ↓reduceIte]
        have hqx : q < x := lt_of_le_of_ne (not_lt.mp hxq) (Ne.symm hxe)
        have hIio_ge : t ≤ μ.real (Iio x) := by
          have : μ.real (Iic q) ≤ μ.real (Iio x) := measureReal_mono (Iic_subset_Iio.mpr hqx)
          linarith
        have hemp : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) ∩
            Ioo (0 : ℝ) 1 = ∅ := by
          ext u
          simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_empty_iff_false,
            iff_false, not_and]
          intro hlt hu0 _
          have h1 : randCdf μ x u < t := hlt
          linarith [measureReal_Iio_le_randCdf μ x hu0.le]
        rw [Measure.restrict_apply' measurableSet_Ioo, hemp, measure_empty]
  simp_rw [hslice]
  have hfun_eq : (fun x : ℝ ↦
        if x < q then (1 : ℝ≥0∞)
        else if x = q then
          if μ.real {q} = 0 then 0
          else ENNReal.ofReal ((t - μ.real (Iio q)) / μ.real {q})
        else 0) =
      fun x : ℝ ↦
        (Iio q).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
        ({q} : Set ℝ).indicator (fun _ ↦
          if μ.real {q} = 0 then 0
          else ENNReal.ofReal ((t - μ.real (Iio q)) / μ.real {q})) x := by
    ext x
    simp only [indicator, mem_Iio, mem_singleton_iff]
    by_cases hxq : x < q
    · simp [hxq, hxq.ne]
    · by_cases hxe : x = q <;> simp [hxq, hxe]
  rw [hfun_eq, lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, one_mul,
    lintegral_indicator_const (measurableSet_singleton q)]
  by_cases ha : μ.real {q} = 0
  · simp only [ha, ↓reduceIte, zero_mul, add_zero]
    have hIio_eq : μ.real (Iio q) = t := le_antisymm hIio_le (by linarith)
    rw [← hIio_eq, ofReal_measureReal_eq]
  · simp only [ha, ↓reduceIte]
    have hapos : 0 < μ.real {q} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
    rw [← ofReal_measureReal_eq μ {q}, ← ofReal_measureReal_eq μ (Iio q),
      ← ENNReal.ofReal_mul (div_nonneg (by linarith) hapos.le),
      div_mul_cancel₀ _ ha, ← ENNReal.ofReal_add measureReal_nonneg (by linarith),
      add_sub_cancel]

private lemma map_randCdf_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ((μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2)) (Iio t) =
      (volume.restrict (Ioo (0 : ℝ) 1)) (Iio t) := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) := measurable_randCdf μ
  have hmap_prob : IsProbabilityMeasure ((μ.prod U).map (fun p ↦ randCdf μ p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [Measure.map_apply hmeas measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    have hnull : (μ.prod U) ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) = 0 := by
      refine measure_mono_null (t := univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) ?_ ?_
      · intro ⟨x, u⟩ hlt
        refine ⟨mem_univ x, fun hu ↦ ?_⟩
        exact not_le.mpr hlt ((randCdf_nonneg μ x hu.1.le).trans' ht0)
      · rw [Measure.prod_prod]
        have hU0 : U (Ioo (0 : ℝ) 1)ᶜ = 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
        rw [hU0, mul_zero]
    have hright : Iio t ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hnull, hright, measure_empty]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · exact map_randCdf_Iio_of_mem_Ioo μ ht0 ht1
    · let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hs_mono : Monotone fun n ↦ Iio (s n) := fun a b hab ↦
        Iio_subset_Iio (by
          dsimp only [s]
          have : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          linarith)
      have hU_eq : Iio (1 : ℝ) = ⋃ n : ℕ, Iio (s n) := by
        ext x
        simp only [mem_Iio, mem_iUnion, s]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
          refine ⟨n, ?_⟩
          have h1x : 0 < 1 - x := by linarith
          have hn2 : 1 / (1 - x) < (n : ℝ) + 2 := by linarith
          have hdiv : 1 / ((n : ℝ) + 2) < 1 - x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ h1x).mp hn2
            linarith
          linarith
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      rw [hU_eq, hs_mono.measure_iUnion, hs_mono.measure_iUnion]
      congr 1
      ext n
      refine map_randCdf_Iio_of_mem_Ioo μ ?_ ?_
      · dsimp only [s]
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      · dsimp only [s]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · rw [Measure.map_apply hmeas measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
      have hright : Iio t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
        inter_eq_right.mpr fun s hs ↦ hs.2.trans ht1
      rw [hright, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
      have hsub : univ ×ˢ Ioo (0 : ℝ) 1 ⊆ (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t := by
        rintro ⟨x, u⟩ ⟨_, _, hu1⟩
        exact (randCdf_le_one μ x hu1.le).trans_lt ht1
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = (μ.prod U) (univ ×ˢ Ioo (0 : ℝ) 1) := by
              rw [Measure.prod_prod, measure_univ, one_mul,
                Measure.restrict_apply measurableSet_Ioo, inter_self,
                Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
        _ ≤ (μ.prod U) ((fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) ⁻¹' Iio t) := measure_mono hsub

/-- For any probability measure `μ` on `ℝ`, the randomized CDF pushes
`μ.prod (volume.restrict (Ioo 0 1))` forward to `volume.restrict (Ioo 0 1)`. -/
theorem map_randCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) := measurable_randCdf μ
  have hmap_prob : IsProbabilityMeasure ((μ.prod U).map (fun p ↦ randCdf μ p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hIic : Iic t = ⋂ n : ℕ, Iio (t + 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Iic, mem_iInter, mem_Iio]
    constructor
    · intro hx n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - t))
      have hxt : 0 < x - t := by linarith
      have h1 : 1 / ((n : ℝ) + 1) < x - t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hxt).mp (lt_trans hn (by linarith : (n : ℝ) < (n : ℝ) + 1))
        linarith
      linarith [h n]
  have hanti : Antitone fun n : ℕ ↦ Iio (t + 1 / ((n : ℝ) + 1)) := fun a b hab ↦
    Iio_subset_Iio (by
      have : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith)
  rw [hIic,
    hanti.measure_iInter (fun n ↦ (measurableSet_Iio).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩,
    hanti.measure_iInter (fun n ↦ (measurableSet_Iio).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
  congr 1
  ext n
  exact map_randCdf_Iio μ (t + 1 / ((n : ℝ) + 1))

/-- Almost surely under `μ.prod (volume.restrict (Ioo 0 1))`, applying `μ.quantile` to
`randCdf μ x u` recovers `x`. -/
theorem quantile_randCdf_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      μ.quantile (randCdf μ p.1 p.2) = p.1 := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hq_ae : ∀ᵐ x ∂μ, μ.quantile (cdf μ x) = x := Measure.quantile_cdf_ae μ
  have hu_ae : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod U),
      μ.quantile (cdf μ p.1) = p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hq_ae).and (Measure.quasiMeasurePreserving_snd.ae hu_ae)
  filter_upwards [hprod_ae] with ⟨x, u⟩ ⟨hqx, hu0, hu1⟩
  by_cases ha : μ.real {x} = 0
  · have heq : randCdf μ x u = cdf μ x := by
      unfold randCdf
      rw [cdf_eq_real, measureReal_Iic_eq_add_singleton, ha, mul_zero, add_zero]
    rw [heq, hqx]
  · have hapos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
    have hsplit := measureReal_Iic_eq_add_singleton μ x
    have hr_pos : 0 < randCdf μ x u := by
      unfold randCdf
      have : 0 < u * μ.real {x} := mul_pos hu0 hapos
      linarith [measureReal_nonneg (μ := μ) (s := Iio x)]
    have hr_lt_cdf : randCdf μ x u < cdf μ x := by
      unfold randCdf
      rw [cdf_eq_real, hsplit]
      nlinarith
    have hr_lt_one : randCdf μ x u < 1 := hr_lt_cdf.trans_le (cdf_le_one μ x)
    have hIio_lt : μ.real (Iio x) < randCdf μ x u := by
      unfold randCdf
      linarith [mul_pos hu0 hapos]
    refine le_antisymm ?_ ?_
    · exact (Measure.quantile_le_iff μ hr_pos hr_lt_one).mpr hr_lt_cdf.le
    · refine le_of_forall_lt fun y hy ↦ ?_
      refine (Measure.lt_quantile_iff μ hr_pos hr_lt_one).mpr ?_
      have hcy : cdf μ y ≤ μ.real (Iio x) := by
        rw [cdf_eq_real]
        exact measureReal_mono (Iic_subset_Iio.mpr hy)
      exact hcy.trans_lt hIio_lt

/-- Randomized Gaussian quantile coupling map: sends `(x, u)` to
`(gaussianReal 0 v).quantile (randCdf μ x u)`. -/
noncomputable def randGaussianQuantile (μ : Measure ℝ) (v : ℝ≥0) (x u : ℝ) : ℝ :=
  (gaussianReal 0 v).quantile (randCdf μ x u)

lemma randGaussianQuantile_def (μ : Measure ℝ) (v : ℝ≥0) (x u : ℝ) :
    randGaussianQuantile μ v x u = (gaussianReal 0 v).quantile (randCdf μ x u) := rfl

@[fun_prop]
lemma measurable_randGaussianQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ randGaussianQuantile μ v p.1 p.2) :=
  (Measure.measurable_quantile _).comp (measurable_randCdf μ)

/-- Pushing `μ.prod (volume.restrict (Ioo 0 1))` forward by `randGaussianQuantile μ v` produces
the exact Gaussian measure `gaussianReal 0 v`. -/
theorem map_randGaussianQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ ↦ randGaussianQuantile μ v p.1 p.2) =
      gaussianReal 0 v := by
  have hcomp : (fun p : ℝ × ℝ ↦ randGaussianQuantile μ v p.1 p.2) =
      (gaussianReal 0 v).quantile ∘ (fun p : ℝ × ℝ ↦ randCdf μ p.1 p.2) := rfl
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile _) (measurable_randCdf μ),
    map_randCdf, Measure.map_quantile_volume_Ioo]

/-- Almost surely under `μ.prod (volume.restrict (Ioo 0 1))`, the monotone quantile coupling
`μ.quantile (cdf (gaussianReal 0 v) (randGaussianQuantile μ v x u))` recovers `x`. -/
theorem quantile_cdf_randGaussianQuantile_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      μ.quantile (cdf (gaussianReal 0 v) (randGaussianQuantile μ v p.1 p.2)) = p.1 := by
  have : NullSingletonClass (gaussianReal 0 v) :=
    ⟨fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_singleton]
      simp⟩
  have hU_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      cdf (gaussianReal 0 v) ((gaussianReal 0 v).quantile t) = t := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 v) ht.1 ht.2
  have hpull : ∀ᵐ p : ℝ × ℝ ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      cdf (gaussianReal 0 v) (randGaussianQuantile μ v p.1 p.2) = randCdf μ p.1 p.2 :=
    ae_of_ae_map (measurable_randCdf μ).aemeasurable ((map_randCdf μ).symm ▸ hU_ae)
  filter_upwards [hpull, quantile_randCdf_ae μ] with p hp1 hp2
  rw [hp1, hp2]

/-- Pushing any measurable function of `x - randGaussianQuantile μ v x u` forward under
`μ.prod (volume.restrict (Ioo 0 1))` equals the `gaussianReal 0 v` integral of
`f (μ.quantile (cdf (gaussianReal 0 v) y) - y)`. -/
theorem lintegral_sub_randGaussianQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f (p.1 - randGaussianQuantile μ v p.1 p.2)
        ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫⁻ y : ℝ, f (μ.quantile (cdf (gaussianReal 0 v) y) - y) ∂(gaussianReal 0 v) := by
  have hcongr : ∫⁻ p : ℝ × ℝ, f (p.1 - randGaussianQuantile μ v p.1 p.2)
      ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫⁻ p : ℝ × ℝ, f (μ.quantile (cdf (gaussianReal 0 v) (randGaussianQuantile μ v p.1 p.2)) -
        randGaussianQuantile μ v p.1 p.2) ∂(μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [quantile_cdf_randGaussianQuantile_ae μ hv] with p hp
    rw [hp]
  let g : ℝ → ℝ≥0∞ := fun y ↦ f (μ.quantile (cdf (gaussianReal 0 v) y) - y)
  have hg : Measurable g :=
    hf.comp (((Measure.measurable_quantile μ).comp (cdf (gaussianReal 0 v)).mono.measurable).sub
      measurable_id)
  have hmap := lintegral_map (μ := μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) hg
    (measurable_randGaussianQuantile μ v)
  rw [map_randGaussianQuantile μ v] at hmap
  exact hcongr.trans hmap.symm

end RandCdf

/-! ### Section 2: Elementary `cosh` Bound and Bilinear Permutation Hoeffding Concentration -/

section BilinearPerm

/-- Elementary hyperbolic inequality `cosh x ≤ exp (x ^ 2 / 2)` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← Real.cosh_neg, ← neg_sq]; exact hnonneg (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hhd_cosh : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := fun t ↦ by
    have heq : Real.cosh = fun s ↦ (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
    rw [heq]
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := ((Real.hasDerivAt_exp t).add hneg).div_const 2
    have hval : (Real.exp t + Real.exp (-t) * -1) / 2 = Real.sinh t := by
      rw [Real.sinh_eq]; ring
    exact hval ▸ h1
  have hhd_sinh : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := fun t ↦ by
    have heq : Real.sinh = fun s ↦ (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
    rw [heq]
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := ((Real.hasDerivAt_exp t).sub hneg).div_const 2
    have hval : (Real.exp t - Real.exp (-t) * -1) / 2 = Real.cosh t := by
      rw [Real.cosh_eq]; ring
    exact hval ▸ h1
  have hsinh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := fun t ht ↦ by
    rw [Real.sinh_eq]
    have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := by
    intro z hz
    let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
    have hgd : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t ↦ by
      have h1 := ((hasDerivAt_id' t).mul (hhd_cosh t)).sub (hhd_sinh t)
      have hval : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
      exact hval ▸ h1
    have hmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hgd t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hgd t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hgd t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          exact mul_nonneg ht0 (hsinh_nonneg t ht0))
    have h0 : g 0 ≤ g z := hmono Set.self_mem_Ici hz hz
    simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hfd : ∀ t : ℝ, HasDerivAt f (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ -(s ^ 2 / 2)) (-t) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).neg
        have hval : -(2 * t ^ (2 - 1) / 2) = -t := by ring
        exact hval ▸ this
      have h2 := h1.exp.mul (hhd_cosh t)
      have hval : Real.exp (-(t ^ 2 / 2)) * (-t) * Real.cosh t +
          Real.exp (-(t ^ 2 / 2)) * Real.sinh t =
          Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t) := by ring
      exact hval ▸ h2
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hfd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hfd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hfd t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hsinh t ht0)))
  have hle1 : f y ≤ f 0 := hanti Set.self_mem_Ici hy hy
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hle1
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (y ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Elementary Hoeffding lemma for a finite uniform average of mean-zero bounded reals:
if `∑ i, f i = 0` and `∀ i, |f i| ≤ R`, then
`(card ι : ℝ)⁻¹ * ∑ i, exp (t * f i) ≤ exp (t^2 * R^2 / 2)`. -/
lemma avg_exp_le_of_sum_eq_zero_abs_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsum : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ R) (t : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.exp (t * f i) ≤ Real.exp (t ^ 2 * R ^ 2 / 2) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hf0 : ∀ i, f i = 0 := fun i ↦ abs_nonpos_iff.mp (hb i)
    simp [hf0]
  · have hpt : ∀ i : ι,
        Real.exp (t * f i) ≤
          ((R + f i) / (2 * R)) * Real.exp (t * R) +
          ((R - f i) / (2 * R)) * Real.exp (t * (-R)) := by
      intro i
      have hfi := abs_le.mp (hb i)
      have ha : 0 ≤ (R + f i) / (2 * R) := div_nonneg (by linarith) (by positivity)
      have hb' : 0 ≤ (R - f i) / (2 * R) := div_nonneg (by linarith) (by positivity)
      have hab : (R + f i) / (2 * R) + (R - f i) / (2 * R) = 1 := by
        field_simp; ring
      have hcomb : ((R + f i) / (2 * R)) * (t * R) + ((R - f i) / (2 * R)) * (t * (-R)) =
          t * f i := by
        field_simp; ring
      simpa only [smul_eq_mul, hcomb] using
        (convexOn_exp.2 (mem_univ (t * R)) (mem_univ (t * (-R))) ha hb' hab)
    have hsum_le : ∑ i, Real.exp (t * f i) ≤
        (Fintype.card ι : ℝ) * ((Real.exp (t * R) + Real.exp (-(t * R))) / 2) := by
      calc ∑ i, Real.exp (t * f i)
          ≤ ∑ i, (((R + f i) / (2 * R)) * Real.exp (t * R) +
              ((R - f i) / (2 * R)) * Real.exp (t * (-R))) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = ((∑ i, (R + f i)) / (2 * R)) * Real.exp (t * R) +
            ((∑ i, (R - f i)) / (2 * R)) * Real.exp (-(t * R)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                ← Finset.sum_div, ← Finset.sum_div, mul_neg]
        _ = (Fintype.card ι : ℝ) * ((Real.exp (t * R) + Real.exp (-(t * R))) / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                Finset.card_univ, hsum, add_zero, sub_zero]
              field_simp [hRpos.ne']
    have hcosh : (Real.exp (t * R) + Real.exp (-(t * R))) / 2 ≤ Real.exp (t ^ 2 * R ^ 2 / 2) := by
      have h1 := cosh_le_exp_half_sq (t * R)
      rw [Real.cosh_eq] at h1
      have hsq : (t * R) ^ 2 / 2 = t ^ 2 * R ^ 2 / 2 := by ring
      simpa only [hsq] using h1
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.exp (t * f i)
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            ((Fintype.card ι : ℝ) * ((Real.exp (t * R) + Real.exp (-(t * R))) / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.exp (t * R) + Real.exp (-(t * R))) / 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
      _ ≤ Real.exp (t ^ 2 * R ^ 2 / 2) := hcosh

/-- Exact MGF concentration for the bilinear permutation sum `∑ j, a j * b (τ j)` over uniform
`τ ∈ Equiv.Perm (Fin k)`, when `∑ a = 0`, `∑ b = 0`, and `∀ i j, |a i - a j| ≤ D_a`,
`∀ i j, |b i - b j| ≤ D_b`. -/
theorem perm_bilinear_mgf_le : ∀ (k : ℕ) (a b : Fin k → ℝ) {Da Db : ℝ}
    (_hDa : 0 ≤ Da) (_hDb : 0 ≤ Db)
    (_hsa : ∑ i, a i = 0) (_hsb : ∑ i, b i = 0)
    (_hoa : ∀ i j, |a i - a j| ≤ Da) (_hob : ∀ i j, |b i - b j| ≤ Db) (t : ℝ),
    ((Nat.factorial k : ℝ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin k), Real.exp (t * ∑ j : Fin k, a j * b (τ j)) ≤
      Real.exp (2 * Da ^ 2 * Db ^ 2 * (k : ℝ) * t ^ 2)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | 1, a, b, Da, Db, hDa, hDb, hsa, _, _, _, t => by
    have ha0 : a 0 = 0 := by simpa using hsa
    have hcard : (∑ τ : Equiv.Perm (Fin 1), Real.exp (t * ∑ j : Fin 1, a j * b (τ j))) = 1 := by
      simp [ha0]
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hcard]
    exact Real.one_le_exp (by positivity)
  | k + 2, a, b, Da, Db, hDa, hDb, hsa, hsb, hoa, hob, t => by
    let n : ℕ := k + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsum_decomp :
        ∑ τ : Equiv.Perm (Fin (k + 2)), Real.exp (t * ∑ j : Fin (k + 2), a j * b (τ j)) =
          ∑ c : Fin (k + 2), ∑ σ : Equiv.Perm (Fin (k + 1)),
            Real.exp (t * (a 0 * b c +
              ∑ j : Fin (k + 1), a j.succ * b (Equiv.swap 0 c (σ j).succ))) := by
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 2
      rw [Fin.sum_univ_succ]
      have h0 : (Equiv.Perm.decomposeFin.symm (c, σ)) 0 = c := by
        simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      have hs : ∀ j : Fin (k + 1),
          (Equiv.Perm.decomposeFin.symm (c, σ)) j.succ = Equiv.swap 0 c (σ j).succ := fun j ↦ by
        simp [Equiv.Perm.decomposeFin_symm_apply_succ]
      simp_rw [h0, hs]
    let amean : ℝ := -a 0 / (n : ℝ)
    let a' : Fin (k + 1) → ℝ := fun j ↦ a j.succ - amean
    have hsa' : ∑ j : Fin (k + 1), a' j = 0 := by
      have htail : ∑ j : Fin (k + 1), a j.succ = -a 0 := by
        rw [Fin.sum_univ_succ] at hsa; linarith
      simp only [a', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, htail, amean, n]
      field_simp [hn_pos.ne']
      ring
    have hoa' : ∀ i j : Fin (k + 1), |a' i - a' j| ≤ Da := fun i j ↦ by
      simpa only [a', sub_sub_sub_cancel_right] using hoa i.succ j.succ
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha0_le : |a 0| ≤ Da := by
      have h1 : ((k + 2 : ℕ) : ℝ) * a 0 = ∑ j : Fin (k + 2), (a 0 - a j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsa, sub_zero]
      have h2 : ((k + 2 : ℕ) : ℝ) * |a 0| ≤ ((k + 2 : ℕ) : ℝ) * Da := by
        calc ((k + 2 : ℕ) : ℝ) * |a 0|
            = |((k + 2 : ℕ) : ℝ) * a 0| := by rw [abs_mul, abs_of_pos hk2_pos]
          _ = |∑ j : Fin (k + 2), (a 0 - a j)| := by rw [h1]
          _ ≤ ∑ j : Fin (k + 2), |a 0 - a j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (k + 2), Da := Finset.sum_le_sum fun j _ ↦ hoa 0 j
          _ = ((k + 2 : ℕ) : ℝ) * Da := by simp
      exact le_of_mul_le_mul_left h2 hk2_pos
    have hbc_le : ∀ c : Fin (k + 2), |b c| ≤ Db := fun c ↦ by
      have h1 : ((k + 2 : ℕ) : ℝ) * b c = ∑ j : Fin (k + 2), (b c - b j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsb, sub_zero]
      have h2 : ((k + 2 : ℕ) : ℝ) * |b c| ≤ ((k + 2 : ℕ) : ℝ) * Db := by
        calc ((k + 2 : ℕ) : ℝ) * |b c|
            = |((k + 2 : ℕ) : ℝ) * b c| := by rw [abs_mul, abs_of_pos hk2_pos]
          _ = |∑ j : Fin (k + 2), (b c - b j)| := by rw [h1]
          _ ≤ ∑ j : Fin (k + 2), |b c - b j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (k + 2), Db := Finset.sum_le_sum fun j _ ↦ hob c j
          _ = ((k + 2 : ℕ) : ℝ) * Db := by simp
      exact le_of_mul_le_mul_left h2 hk2_pos
    have hinner : ∀ c : Fin (k + 2),
        ((Nat.factorial (k + 1) : ℝ)⁻¹) *
            ∑ σ : Equiv.Perm (Fin (k + 1)),
              Real.exp (t * (a 0 * b c +
                ∑ j : Fin (k + 1), a j.succ * b (Equiv.swap 0 c (σ j).succ))) ≤
          Real.exp (t * (((k + 2 : ℝ) / (k + 1 : ℝ)) * (a 0 * b c))) *
            Real.exp (2 * Da ^ 2 * Db ^ 2 * ((k + 1 : ℕ) : ℝ) * t ^ 2) := by
      intro c
      let bmean : ℝ := -b c / (n : ℝ)
      let b' : Fin (k + 1) → ℝ := fun i ↦ b (Equiv.swap 0 c i.succ) - bmean
      have hbtail : ∑ i : Fin (k + 1), b (Equiv.swap 0 c i.succ) = -b c := by
        have htot : ∑ j : Fin (k + 2), b (Equiv.swap 0 c j) = 0 := by
          rw [Equiv.sum_comp (Equiv.swap 0 c) b]; exact hsb
        rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at htot
        linarith
      have hsb' : ∑ i : Fin (k + 1), b' i = 0 := by
        simp only [b', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hbtail, bmean, n]
        field_simp [hn_pos.ne']
        ring
      have hob' : ∀ i j : Fin (k + 1), |b' i - b' j| ≤ Db := fun i j ↦ by
        simpa only [b', sub_sub_sub_cancel_right] using
          hob (Equiv.swap 0 c i.succ) (Equiv.swap 0 c j.succ)
      have halg : ∀ σ : Equiv.Perm (Fin (k + 1)),
          a 0 * b c + ∑ j : Fin (k + 1), a j.succ * b (Equiv.swap 0 c (σ j).succ) =
            ((k + 2 : ℝ) / (k + 1 : ℝ)) * (a 0 * b c) +
              ∑ j : Fin (k + 1), a' j * b' (σ j) := by
        intro σ
        have hsum_bσ : ∑ j : Fin (k + 1), b' (σ j) = 0 := by
          rw [Equiv.sum_comp σ b']; exact hsb'
        have hexp : ∑ j : Fin (k + 1), a' j * b' (σ j) =
            (∑ j : Fin (k + 1), a j.succ * b (Equiv.swap 0 c (σ j).succ)) -
              (n : ℝ) * (amean * bmean) := by
          have h1 : ∀ j : Fin (k + 1),
              a' j * b' (σ j) =
                a j.succ * b (Equiv.swap 0 c (σ j).succ) - amean * b' (σ j) -
                  bmean * a' j - amean * bmean := fun j ↦ by
            dsimp only [a', b']; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_bσ, hsa', mul_zero,
            sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
          ring
        rw [hexp]
        dsimp only [amean, bmean, n]
        push_cast
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        ring
      simp_rw [halg, mul_add, Real.exp_add, ← Finset.mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (perm_bilinear_mgf_le (k + 1) a' b' hDa hDb hsa' hsb' hoa' hob' t)
        (Real.exp_pos _).le
    let f : Fin (k + 2) → ℝ := fun c ↦ ((k + 2 : ℝ) / (k + 1 : ℝ)) * (a 0 * b c)
    have hf_sum : ∑ c : Fin (k + 2), f c = 0 := by
      dsimp only [f]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsb, mul_zero, mul_zero]
    have hf_bd : ∀ c : Fin (k + 2), |f c| ≤ 2 * Da * Db := fun c ↦ by
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      have hrat : ((k + 2 : ℝ) / (k + 1 : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((k + 2 : ℝ) / (k + 1 : ℝ)) * (|a 0| * |b c|)
          ≤ 2 * (Da * Db) :=
            mul_le_mul hrat (mul_le_mul ha0_le (hbc_le c) (abs_nonneg _) hDa)
              (by positivity) (by positivity)
        _ = 2 * Da * Db := by ring
    have hhoeff := avg_exp_le_of_sum_eq_zero_abs_le (f := f) (R := 2 * Da * Db)
      (by positivity) hf_sum hf_bd t
    have hfact : (Nat.factorial (k + 2) : ℝ)⁻¹ =
        ((k + 2 : ℕ) : ℝ)⁻¹ * (Nat.factorial (k + 1) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    rw [hsum_decomp, hfact, mul_assoc, Finset.mul_sum]
    calc ((k + 2 : ℕ) : ℝ)⁻¹ *
            ∑ c : Fin (k + 2), ((Nat.factorial (k + 1) : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin (k + 1)),
                Real.exp (t * (a 0 * b c +
                  ∑ j : Fin (k + 1), a j.succ * b (Equiv.swap 0 c (σ j).succ))))
        ≤ ((k + 2 : ℕ) : ℝ)⁻¹ *
            ∑ c : Fin (k + 2), (Real.exp (t * f c) *
              Real.exp (2 * Da ^ 2 * Db ^ 2 * ((k + 1 : ℕ) : ℝ) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hinner c) (by positivity)
      _ = (((Fintype.card (Fin (k + 2)) : ℝ)⁻¹ * ∑ c : Fin (k + 2), Real.exp (t * f c)) *
            Real.exp (2 * Da ^ 2 * Db ^ 2 * ((k + 1 : ℕ) : ℝ) * t ^ 2)) := by
            rw [← Finset.sum_mul, Fintype.card_fin]; ring
      _ ≤ Real.exp (t ^ 2 * (2 * Da * Db) ^ 2 / 2) *
            Real.exp (2 * Da ^ 2 * Db ^ 2 * ((k + 1 : ℕ) : ℝ) * t ^ 2) :=
            mul_le_mul_of_nonneg_right hhoeff (Real.exp_pos _).le
      _ = Real.exp (2 * Da ^ 2 * Db ^ 2 * ((k + 2 : ℕ) : ℝ) * t ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- Sub-Gaussian square exponential moment for the centered bilinear permutation sum:
if `∑ a = 0`, `∑ b = 0`, `|a i - a j| ≤ Da`, `|b i - b j| ≤ Db`, and
`0 ≤ η ≤ (16 * Da^2 * Db^2)⁻¹`, then
`((k!)⁻¹) ∑ τ, exp (η * (∑ j, a j * b (τ j))^2 / k) ≤ 2`. -/
theorem perm_bilinear_sq_exp_moment {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → ℝ)
    {Da Db : ℝ} (hDa : 0 < Da) (hDb : 0 < Db)
    (hsa : ∑ i, a i = 0) (hsb : ∑ i, b i = 0)
    (hoa : ∀ i j, |a i - a j| ≤ Da) (hob : ∀ i j, |b i - b j| ≤ Db)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : 16 * Da ^ 2 * Db ^ 2 * η ≤ 1) :
    ((Nat.factorial k : ℝ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin k),
          Real.exp (η * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ)) ≤ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : ℝ := Real.sqrt (2 * η / (k : ℝ))
  have hc_sq : c ^ 2 = 2 * η / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hhs : ∀ x : ℝ,
      Real.exp (η * x ^ 2 / (k : ℝ)) = ∫ z, Real.exp ((c * z) * x) ∂(gaussianReal 0 1) := by
    intro x
    have hmgf := congr_fun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (c * x)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    have hmul : (fun z : ℝ ↦ Real.exp ((c * z) * x)) = fun z : ℝ ↦ Real.exp (c * x * z) := by
      ext z; congr 1; ring
    rw [hmul, hmgf]
    congr 1
    calc η * x ^ 2 / (k : ℝ) = (2 * η / (k : ℝ)) * x ^ 2 / 2 := by ring
      _ = c ^ 2 * x ^ 2 / 2 := by rw [hc_sq]
      _ = (c * x) ^ 2 / 2 := by ring
  have hint_z : ∀ τ : Equiv.Perm (Fin k),
      Integrable (fun z : ℝ ↦ Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)))
        (gaussianReal 0 1) := fun τ ↦ by
    have hmul : (fun z : ℝ ↦ Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j))) =
        fun z : ℝ ↦ Real.exp ((c * ∑ j : Fin k, a j * b (τ j)) * z) := by
      ext z; congr 1; ring
    rw [hmul]
    exact integrable_exp_mul_gaussianReal (c * ∑ j : Fin k, a j * b (τ j))
  have hsum_int :
      ∑ τ : Equiv.Perm (Fin k),
          ∫ z, Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) ∂(gaussianReal 0 1) =
        ∫ z, ∑ τ : Equiv.Perm (Fin k),
          Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) ∂(gaussianReal 0 1) := by
    have haux : ∀ S : Finset (Equiv.Perm (Fin k)),
        Integrable (fun z ↦ ∑ σ ∈ S, Real.exp ((c * z) * ∑ j : Fin k, a j * b (σ j)))
          (gaussianReal 0 1) ∧
        ∑ τ ∈ S, ∫ z, Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) ∂(gaussianReal 0 1) =
          ∫ z, ∑ τ ∈ S, Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) ∂(gaussianReal 0 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert τ S hτ ih =>
        have hadd : (fun z ↦ ∑ σ ∈ insert τ S, Real.exp ((c * z) * ∑ j : Fin k, a j * b (σ j))) =
            fun z ↦ Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) +
              ∑ σ ∈ S, Real.exp ((c * z) * ∑ j : Fin k, a j * b (σ j)) := by
          ext z; exact Finset.sum_insert hτ
        rw [hadd]
        refine ⟨(hint_z τ).add ih.1, ?_⟩
        rw [Finset.sum_insert hτ, ih.2, integral_add (hint_z τ) ih.1]
    exact (haux Finset.univ).2
  simp_rw [hhs]
  rw [hsum_int, ← integral_const_mul]
  have hpt : ∀ z : ℝ,
      ((Nat.factorial k : ℝ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin k), Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j)) ≤
        Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
    intro z
    have h1 := perm_bilinear_mgf_le k a b hDa.le hDb.le hsa hsb hoa hob (c * z)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have heq : 2 * Da ^ 2 * Db ^ 2 * (k : ℝ) * (c * z) ^ 2 =
        (4 * Da ^ 2 * Db ^ 2 * η) * z ^ 2 := by
      have hcz : (c * z) ^ 2 = (2 * η / (k : ℝ)) * z ^ 2 := by rw [mul_pow, hc_sq]
      rw [hcz]
      field_simp [hk_pos.ne']
      ring
    rw [heq]
    nlinarith [sq_nonneg z]
  have hgauss_int : Integrable (fun z : ℝ ↦ Real.exp ((1 / 4 : ℝ) * z ^ 2)) (gaussianReal 0 1) := by
    have hfin := lintegral_exp_sq_div_four_mul_gaussianReal (m := 1) le_rfl
    have heq : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * z ^ 2))) =
        fun z : ℝ ↦ ENNReal.ofReal (Real.exp (z ^ 2 / (4 * (1 : ℕ)))) := by
      ext z; congr 2; push_cast; ring
    refine ⟨(by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ (Real.exp_pos _).le)]
    simpa only [heq, Nat.cast_one] using hfin.trans_lt ENNReal.ofReal_lt_top
  calc ∫ z, ((Nat.factorial k : ℝ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin k), Real.exp ((c * z) * ∑ j : Fin k, a j * b (τ j))
        ∂(gaussianReal 0 1)
      ≤ ∫ z, Real.exp ((1 / 4 : ℝ) * z ^ 2) ∂(gaussianReal 0 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun z ↦ by positivity) hgauss_int (ae_of_all _ hpt)
    _ ≤ 2 := by
        have hlin := lintegral_exp_sq_div_four_mul_gaussianReal (m := 1) le_rfl
        have h1 : ENNReal.ofReal (∫ z, Real.exp ((1 / 4 : ℝ) * z ^ 2) ∂(gaussianReal 0 1)) =
            ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * z ^ 2)) ∂(gaussianReal 0 1) :=
          ofReal_integral_eq_lintegral_ofReal hgauss_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        have heq : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * z ^ 2))) =
            fun z : ℝ ↦ ENNReal.ofReal (Real.exp (z ^ 2 / (4 * (1 : ℕ)))) := by
          ext z; congr 2; push_cast; ring
        have hle : ENNReal.ofReal (∫ z, Real.exp ((1 / 4 : ℝ) * z ^ 2) ∂(gaussianReal 0 1)) ≤
            ENNReal.ofReal 2 := by
          rw [h1, heq]
          simpa only [Nat.cast_one] using hlin
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle

end BilinearPerm

/-! ### Section 3: Rademacher Sum Law, Symmetry, MGF, and Joint Measurability -/

section RadSumLaw

/-- Sign assignment `Bool → ℝ` (`true ↦ 1`, `false ↦ -1`). -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
lemma radSign_true : radSign true = 1 := rfl

@[simp]
lemma radSign_false : radSign false = -1 := rfl

@[simp]
lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

@[simp]
lemma abs_radSign (b : Bool) : |radSign b| = 1 := by
  cases b <;> norm_num [radSign]

/-- Uniform probability measure on `Fin k → Bool`. -/
noncomputable def radUnifMeasure (k : ℕ) : Measure (Fin k → Bool) :=
  ((2 : ℝ≥0∞) ^ k)⁻¹ • Measure.count

lemma radUnifMeasure_def (k : ℕ) :
    radUnifMeasure k = ((2 : ℝ≥0∞) ^ k)⁻¹ • Measure.count := rfl

private lemma radUnifMeasure_apply (k : ℕ) (s : Set (Fin k → Bool)) :
    radUnifMeasure k s = ((2 : ℝ≥0∞) ^ k)⁻¹ * Measure.count s := rfl

instance isProbabilityMeasure_radUnifMeasure (k : ℕ) :
    IsProbabilityMeasure (radUnifMeasure k) := by
  constructor
  rw [radUnifMeasure_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (pow_ne_zero k (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Rademacher linear combination `∑ j : Fin k, radSign (b j) * d j`. -/
def radSum (k : ℕ) (d : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∑ j : Fin k, radSign (b j) * d j

lemma radSum_def (k : ℕ) (d : Fin k → ℝ) (b : Fin k → Bool) :
    radSum k d b = ∑ j : Fin k, radSign (b j) * d j := rfl

/-- Exact distribution of `∑ j : Fin k, ε_j * d j` for i.i.d. Rademacher `ε_j ∈ {-1, +1}`. -/
noncomputable def radSumLaw (k : ℕ) (d : Fin k → ℝ) : Measure ℝ :=
  (radUnifMeasure k).map (radSum k d)

lemma radSumLaw_def (k : ℕ) (d : Fin k → ℝ) :
    radSumLaw k d = (radUnifMeasure k).map (radSum k d) := rfl

instance isProbabilityMeasure_radSumLaw (k : ℕ) (d : Fin k → ℝ) :
    IsProbabilityMeasure (radSumLaw k d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

lemma radSumLaw_real_apply (k : ℕ) (d : Fin k → ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    (radSumLaw k d).real s =
      ((2 : ℝ) ^ k)⁻¹ * ∑ b : Fin k → Bool, if radSum k d b ∈ s then (1 : ℝ) else 0 := by
  let F : Finset (Fin k → Bool) := Finset.univ.filter fun b ↦ radSum k d b ∈ s
  have hpre : radSum k d ⁻¹' s = (F : Set (Fin k → Bool)) := by
    ext b; simp [F]
  rw [Measure.real, radSumLaw, Measure.map_apply (measurable_of_finite _) hs,
    radUnifMeasure_apply, hpre, Measure.count_apply_finset' MeasurableSet.of_discrete]
  have hcard : (F.card : ℝ) = ∑ b : Fin k → Bool, if radSum k d b ∈ s then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, hcard]

/-- Joint measurability of `randCdf (radSumLaw k d) x u` in `(d, x, u)`. -/
@[fun_prop]
lemma measurable_randCdf_radSumLaw (k : ℕ) :
    Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ ↦ randCdf (radSumLaw k q.1) q.2.1 q.2.2) := by
  have heq : (fun q : (Fin k → ℝ) × ℝ × ℝ ↦ randCdf (radSumLaw k q.1) q.2.1 q.2.2) =
      fun q ↦
        ((2 : ℝ) ^ k)⁻¹ * (∑ b : Fin k → Bool, if radSum k q.1 b < q.2.1 then (1 : ℝ) else 0) +
        q.2.2 * (((2 : ℝ) ^ k)⁻¹ *
          (∑ b : Fin k → Bool, if radSum k q.1 b = q.2.1 then (1 : ℝ) else 0)) := by
    ext ⟨d, x, u⟩
    unfold randCdf
    rw [radSumLaw_real_apply k d measurableSet_Iio,
      radSumLaw_real_apply k d (measurableSet_singleton x)]
    rfl
  rw [heq]
  have hrad : ∀ b : Fin k → Bool,
      Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ ↦ radSum k q.1 b) := fun b ↦ by
    unfold radSum
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)
  have hx : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : (Fin k → ℝ) × ℝ × ℝ ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  refine (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦ ?_)).add
    (hu.mul (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦ ?_)))
  · exact measurable_const.ite (measurableSet_lt (hrad b) hx) measurable_const
  · exact measurable_const.ite (measurableSet_eq_fun (hrad b) hx) measurable_const

/-- `radSumLaw k d` is invariant under negation (`x ↦ -x`). -/
lemma map_neg_radSumLaw (k : ℕ) (d : Fin k → ℝ) :
    (radSumLaw k d).map Neg.neg = radSumLaw k d := by
  rw [radSumLaw, Measure.map_map measurable_neg (measurable_of_finite _)]
  let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun b j ↦ !(b j)
      invFun := fun b j ↦ !(b j)
      left_inv := fun b ↦ by ext j; simp
      right_inv := fun b ↦ by ext j; simp }
  have hneg : Neg.neg ∘ radSum k d = radSum k d ∘ flip := by
    ext b
    simp only [Function.comp_apply, radSum, flip, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases b j <;> simp [radSign]
  have hpres : (radUnifMeasure k).map flip = radUnifMeasure k := by
    ext s _
    rw [Measure.map_apply (measurable_of_finite _) (by trivial),
      radUnifMeasure_apply, radUnifMeasure_apply,
      Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
    congr 2
    refine Finset.card_bij (fun b _ ↦ flip b) ?_ ?_ ?_
    · intro b hb; simpa using hb
    · intro b₁ _ b₂ _ h; exact flip.injective h
    · intro b hb; exact ⟨flip.symm b, by simpa using hb, flip.apply_symm_apply b⟩
  rw [hneg, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hpres]

/-- Exact MGF of `radSumLaw k d`: `∫ x, exp (t * x) ∂(radSumLaw k d) = ∏ j, cosh (t * d j)`. -/
lemma mgf_radSumLaw (k : ℕ) (d : Fin k → ℝ) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(radSumLaw k d) = ∏ j : Fin k, Real.cosh (t * d j) := by
  rw [radSumLaw, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    radUnifMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, integral_fintype (Integrable.of_finite)]
  have hcnt : ∀ b : Fin k → Bool, (Measure.count : Measure (Fin k → Bool)).real {b} = 1 :=
    fun b ↦ by simp [Measure.real]
  simp_rw [hcnt, one_smul]
  have hprod : (∏ j : Fin k, (Real.exp (t * d j) + Real.exp (-(t * d j)))) =
      ∑ b : Fin k → Bool, Real.exp (t * radSum k d b) := by
    have h1 : (∏ j : Fin k, ∑ c : Bool, Real.exp (t * (radSign c * d j))) =
        ∑ b : Fin k → Bool, ∏ j : Fin k, Real.exp (t * (radSign (b j) * d j)) :=
      Fintype.prod_sum fun j c ↦ Real.exp (t * (radSign c * d j))
    have h2 : ∀ j : Fin k,
        (∑ c : Bool, Real.exp (t * (radSign c * d j))) =
          Real.exp (t * d j) + Real.exp (-(t * d j)) := fun j ↦ by
      rw [Fintype.sum_bool]
      simp [radSign]
    have h3 : ∀ b : Fin k → Bool,
        (∏ j : Fin k, Real.exp (t * (radSign (b j) * d j))) =
          Real.exp (t * radSum k d b) := fun b ↦ by
      rw [← Real.exp_sum, radSum, Finset.mul_sum]
    simp_rw [h2, h3] at h1
    exact h1
  rw [← hprod]
  have hcosh : ∀ j : Fin k,
      Real.cosh (t * d j) = (2 : ℝ)⁻¹ * (Real.exp (t * d j) + Real.exp (-(t * d j))) := fun j ↦ by
    rw [Real.cosh_eq, div_eq_inv_mul]
  simp_rw [hcosh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]

/-- Sub-Gaussian exponential bound for `radSumLaw k d`:
`∫ x, exp (t * x) ∂(radSumLaw k d) ≤ exp (t^2 * (∑ j, d j ^ 2) / 2)`. -/
lemma mgf_radSumLaw_le (k : ℕ) (d : Fin k → ℝ) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(radSumLaw k d) ≤
      Real.exp (t ^ 2 * (∑ j : Fin k, d j ^ 2) / 2) := by
  rw [mgf_radSumLaw]
  calc ∏ j : Fin k, Real.cosh (t * d j)
      ≤ ∏ j : Fin k, Real.exp ((t * d j) ^ 2 / 2) := by
        gcongr with j
        exact cosh_le_exp_half_sq (t * d j)
    _ = Real.exp (∑ j : Fin k, (t * d j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ j : Fin k, d j ^ 2) / 2) := by
        congr 1; simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

/-- `lintegral` bound on `exp (h * |x|)` under `radSumLaw k d`. -/
lemma lintegral_exp_abs_radSumLaw_le (k : ℕ) (d : Fin k → ℝ) (h : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (h * |x|)) ∂(radSumLaw k d) ≤
      ENNReal.ofReal (2 * Real.exp (h ^ 2 * (∑ j : Fin k, d j ^ 2) / 2)) := by
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ ↦ Real.exp (s * x)) (radSumLaw k d) := fun s ↦ by
    rw [radSumLaw, integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable]
    exact Integrable.of_finite
  have hle : ∀ x : ℝ, ENNReal.ofReal (Real.exp (h * |x|)) ≤
      ENNReal.ofReal (Real.exp (h * x)) + ENNReal.ofReal (Real.exp ((-h) * x)) := fun x ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-h) * x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (h * x)]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (h * |x|)) ∂(radSumLaw k d)
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (h * x)) +
          ENNReal.ofReal (Real.exp ((-h) * x))) ∂(radSumLaw k d) := lintegral_mono hle
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (h * x)) ∂(radSumLaw k d)) +
        (∫⁻ x, ENNReal.ofReal (Real.exp ((-h) * x)) ∂(radSumLaw k d)) :=
        lintegral_add_left (by fun_prop) _
    _ = ENNReal.ofReal (∫ x, Real.exp (h * x) ∂(radSumLaw k d)) +
        ENNReal.ofReal (∫ x, Real.exp ((-h) * x) ∂(radSumLaw k d)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint h) (ae_of_all _ fun _ ↦ by positivity),
          ofReal_integral_eq_lintegral_ofReal (hint (-h)) (ae_of_all _ fun _ ↦ by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (h ^ 2 * (∑ j : Fin k, d j ^ 2) / 2)) +
        ENNReal.ofReal (Real.exp ((-h) ^ 2 * (∑ j : Fin k, d j ^ 2) / 2)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mgf_radSumLaw_le k d h))
          (ENNReal.ofReal_le_ofReal (mgf_radSumLaw_le k d (-h)))
    _ = ENNReal.ofReal (2 * Real.exp (h ^ 2 * (∑ j : Fin k, d j ^ 2) / 2)) := by
        rw [neg_sq, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-- Permuting the vector `d` preserves `radSumLaw k d`. -/
lemma radSumLaw_comp_perm (k : ℕ) (d : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    radSumLaw k (d ∘ σ) = radSumLaw k d := by
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun b j ↦ b (σ.symm j)
      invFun := fun b j ↦ b (σ j)
      left_inv := fun b ↦ by ext j; simp
      right_inv := fun b ↦ by ext j; simp }
  have hcomp : radSum k (d ∘ σ) = radSum k d ∘ e := by
    ext b
    simp only [Function.comp_apply, radSum, e, Equiv.coe_fn_mk]
    calc ∑ j : Fin k, radSign (b j) * d (σ j)
        = ∑ j : Fin k, radSign (b (σ.symm (σ j))) * d (σ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ j : Fin k, radSign (b (σ.symm j)) * d j :=
          Equiv.sum_comp σ (fun j ↦ radSign (b (σ.symm j)) * d j)
  have hpres : (radUnifMeasure k).map e = radUnifMeasure k := by
    ext s _
    rw [Measure.map_apply (measurable_of_finite _) (by trivial),
      radUnifMeasure_apply, radUnifMeasure_apply,
      Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
    congr 2
    refine Finset.card_bij (fun b _ ↦ e b) ?_ ?_ ?_
    · intro b hb; simpa using hb
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro b hb; exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
  rw [radSumLaw, hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    hpres, radSumLaw]

/-- Flipping coordinate signs of `d` preserves `radSumLaw k d`. -/
lemma radSumLaw_sign_flip (k : ℕ) (d : Fin k → ℝ) (c : Fin k → Bool) :
    radSumLaw k (fun j ↦ radSign (c j) * d j) = radSumLaw k d := by
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun b j ↦ (b j == c j)
      invFun := fun b j ↦ (b j == c j)
      left_inv := fun b ↦ by ext j; dsimp; cases b j <;> cases c j <;> rfl
      right_inv := fun b ↦ by ext j; dsimp; cases b j <;> cases c j <;> rfl }
  have hcomp : radSum k (fun j ↦ radSign (c j) * d j) = radSum k d ∘ e := by
    ext b
    simp only [Function.comp_apply, radSum, e, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases b j <;> cases c j <;> simp [radSign]
  have hpres : (radUnifMeasure k).map e = radUnifMeasure k := by
    ext s _
    rw [Measure.map_apply (measurable_of_finite _) (by trivial),
      radUnifMeasure_apply, radUnifMeasure_apply,
      Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
    congr 2
    refine Finset.card_bij (fun b _ ↦ e b) ?_ ?_ ?_
    · intro b hb; simpa using hb
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro b hb; exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
  rw [radSumLaw, hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    hpres, radSumLaw]

end RadSumLaw

end ProbabilityTheory
