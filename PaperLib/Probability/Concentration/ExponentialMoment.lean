module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import PaperLib.Probability.Concentration.PenroseChernoff

import PaperLib.Probability.LargeDeviations.Cramer
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential-Moment Chernoff Concentration, Unit Exponential Sums, and Infinite Products

Non-asymptotic Cramér–Chernoff concentration under local exponential moments, explicit tail,
maximum, open-box, and block-concentration bounds for unit-exponential (`expMeasure 1`) sums, and
infinite-product positivity criteria for summable error sequences (re-exporting
stretched-exponential summability `summable_exp_neg_mul_rpow` from
`PaperLib.Probability.Concentration.PenroseChernoff`).

## Main declarations

- `exists_pos_chernoff_of_integrable_exp_abs`, `exists_pos_chernoff_of_ge_integrable_exp`,
  `exists_pos_chernoff_of_nonneg_integrable_exp`.
- `expSumRate`, `expSumLowerRate`, `expSumRate_pos`, `expSumLowerRate_pos`,
  `measureReal_Ioo_expMeasure`, `iIndepFun.measureReal_sum_expMeasure_ge_le`,
  `iIndepFun.measureReal_sum_expMeasure_le_le`, `measureReal_exists_expMeasure_gt_le`,
  `iIndepFun.measureReal_forall_expMeasure_mem_Ioo`,
  `iIndepFun.measureReal_forall_expMeasure_mem_Ioo_pos`,
  `exists_pos_measureReal_expMeasure_block_ge`.
- `multipliable_of_pos_le_one_of_summable_one_sub`, `tprod_le_prod_of_pos_le_one`,
  `tprod_le_prod_range_of_pos_le_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Nat ProbabilityTheory

namespace ProbabilityTheory

/-! ### Two-sided Chernoff concentration under local exponential moments -/

section LocalExpChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_le_exp_of_le_ereal_exp {E : Set Ω} {n : ℕ} {c : ℝ} {r : ℝ≥0∞}
    (hc : ENNReal.ofReal c ≤ r) (hc0 : 0 ≤ c)
    (hbound : P E ≤ EReal.exp (-(((n : ℝ) : EReal) * (r : EReal)))) :
    P.real E ≤ Real.exp (-c * (n : ℝ)) := by
  have hcr : ((c : ℝ) : EReal) ≤ (r : EReal) := by
    have h1 : ((ENNReal.ofReal c : ℝ≥0∞) : EReal) ≤ (r : EReal) := by exact_mod_cast hc
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hc0] at h1
  have hmul := mul_le_mul_of_nonneg_left hcr (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
  have hexp : EReal.exp (-(((n : ℝ) : EReal) * (r : EReal))) ≤
      ENNReal.ofReal (Real.exp (-c * (n : ℝ))) := by
    refine (EReal.exp_monotone (EReal.neg_le_neg_iff.mpr hmul)).trans_eq ?_
    rw [← EReal.coe_mul, ← EReal.coe_neg, show -((n : ℝ) * c) = -c * (n : ℝ) by ring, EReal.exp_coe]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) (hbound.trans hexp)

/-- **Two-sided Chernoff concentration under a local exponential moment**: if
`exp (α * |X|) ∈ L¹(P)` for some `α > 0`, then for every `ε > 0` there exists `c > 0` such that
every i.i.d. sequence `Y` with the same law as `X` satisfies
`P.real {ω | ε * n ≤ |∑ k < n, (Y k ω - P[X])|} ≤ 2 * exp (-c * n)` for all `n : ℕ`. -/
theorem exists_pos_chernoff_of_integrable_exp_abs [IsProbabilityMeasure P]
    {X : Ω → ℝ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hX : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P) :
    ∃ c > 0, ∀ (Y : ℕ → Ω → ℝ), iIndepFun Y P → (∀ k, IdentDistrib (Y k) X P P) →
      ∀ n : ℕ, P.real {ω | ε * (n : ℝ) ≤ |∑ k ∈ Finset.range n, (Y k ω - P[X])|} ≤
        2 * Real.exp (-c * (n : ℝ)) := by
  by_cases hXm : AEMeasurable X P
  · have h0 : 0 ∈ interior (integrableExpSet X P) :=
      (mem_interior_integrableExpSet_zero_iff hXm).mpr ⟨α, hα, hX⟩
    have hX_int : Integrable X P := integrable_of_mem_interior_integrableExpSet h0
    let r : ℝ≥0∞ := min (min (cramerRate X P (P[X] + ε)) (cramerRate X P (P[X] - ε))) 1
    have hr_pos : 0 < r := lt_min (lt_min (cramerRate_pos_of_ne_integral h0 (by linarith))
      (cramerRate_pos_of_ne_integral h0 (by linarith))) one_pos
    have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let c : ℝ := r.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hr_pos.ne' hr_top
    have hc_hi : ENNReal.ofReal c ≤ cramerRate X P (P[X] + ε) :=
      (ENNReal.ofReal_toReal hr_top).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hc_lo : ENNReal.ofReal c ≤ cramerRate X P (P[X] - ε) :=
      (ENNReal.ofReal_toReal hr_top).le.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨c, hc_pos, fun Y hindep hident n ↦ ?_⟩
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ]; norm_num)
    | succ m =>
      have hident0 : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦ (hident k).trans (hident 0).symm
      have hY0_int : Integrable (Y 0) P := (hident 0).integrable_iff.mpr hX_int
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let Ehi : Set Ω := {ω | P[X] + ε ≤ ((m + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), Y k ω}
      let Elo : Set Ω := {ω | ((m + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), Y k ω ≤ P[X] - ε}
      have hsub : {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ |∑ k ∈ Finset.range (m + 1), (Y k ω - P[X])|} ⊆
          Ehi ∪ Elo := fun ω hω ↦ by
        simp only [mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hω
        simp only [Ehi, Elo, mem_union, mem_ofPred_eq, inv_mul_eq_div]
        exact (le_abs.mp hω).imp (fun h1 ↦ (le_div_iff₀' hm_pos).mpr (by linarith))
          (fun h2 ↦ (div_le_iff₀' hm_pos).mpr (by linarith))
      have hcr_hi := prob_empiricalMean_ge_le_exp_cramerRate hindep hident0 hY0_int m
        (a := P[X] + ε) (by linarith [(hident 0).integral_eq])
      have hhi : P.real Ehi ≤ Real.exp (-c * ((m + 1 : ℕ) : ℝ)) :=
        measureReal_le_exp_of_le_ereal_exp (n := m + 1) hc_hi hc_pos.le
          (by simpa only [Nat.cast_add, Nat.cast_one, (hident 0).cramerRate_eq] using hcr_hi)
      have hcr_lo := prob_empiricalMean_le_le_exp_cramerRate hindep hident0 hY0_int m
        (a := P[X] - ε) (by linarith [(hident 0).integral_eq])
      have hlo : P.real Elo ≤ Real.exp (-c * ((m + 1 : ℕ) : ℝ)) :=
        measureReal_le_exp_of_le_ereal_exp (n := m + 1) hc_lo hc_pos.le
          (by simpa only [Nat.cast_add, Nat.cast_one, (hident 0).cramerRate_eq] using hcr_lo)
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  · exact ⟨1, one_pos, fun _ _ hident ↦ (hXm (hident 0).aemeasurable_snd).elim⟩

/-- **Two-sided Chernoff concentration for lower-bounded variables with a positive exponential
moment**: if `b ≤ X` `P`-a.e. and `exp (α * X) ∈ L¹(P)` (`α > 0`), then for every `ε > 0` there
exists `c > 0` bounding `P.real {|∑_{k < n} (Y k - P[X])| ≥ ε n} ≤ 2 * exp (-c * n)`. -/
theorem exists_pos_chernoff_of_ge_integrable_exp [IsProbabilityMeasure P]
    {X : Ω → ℝ} {b α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hX_ge : ∀ᵐ ω ∂P, b ≤ X ω) (hX : Integrable (fun ω ↦ Real.exp (α * X ω)) P) :
    ∃ c > 0, ∀ (Y : ℕ → Ω → ℝ), iIndepFun Y P → (∀ k, IdentDistrib (Y k) X P P) →
      ∀ n : ℕ, P.real {ω | ε * (n : ℝ) ≤ |∑ k ∈ Finset.range n, (Y k ω - P[X])|} ≤
        2 * Real.exp (-c * (n : ℝ)) :=
  exists_pos_chernoff_of_integrable_exp_abs hα hε (integrable_exp_mul_abs hX
    (TauCeti.integrable_exp_mul_of_ge (-α) b (neg_nonpos.mpr hα.le)
      (Real.aemeasurable_of_aemeasurable_exp_mul hα.ne' hX.aemeasurable) hX_ge))

/-- **Two-sided Chernoff concentration for a.e.-nonnegative variables with a positive exponential
moment**. -/
theorem exists_pos_chernoff_of_nonneg_integrable_exp [IsProbabilityMeasure P]
    {X : Ω → ℝ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hX_nonneg : 0 ≤ᵐ[P] X) (hX : Integrable (fun ω ↦ Real.exp (α * X ω)) P) :
    ∃ c > 0, ∀ (Y : ℕ → Ω → ℝ), iIndepFun Y P → (∀ k, IdentDistrib (Y k) X P P) →
      ∀ n : ℕ, P.real {ω | ε * (n : ℝ) ≤ |∑ k ∈ Finset.range n, (Y k ω - P[X])|} ≤
        2 * Real.exp (-c * (n : ℝ)) :=
  exists_pos_chernoff_of_ge_integrable_exp hα hε hX_nonneg hX

end LocalExpChernoff
/-! ### Explicit unit-exponential sum, maximum, box, and block concentration -/
section UnitExponential

/-- Upper-tail Cramér rate `ε - log (1 + ε)` for sums of independent unit exponentials. -/
@[expose] def expSumRate (ε : ℝ) : ℝ := ε - Real.log (1 + ε)

/-- Lower-tail Cramér rate `-ε - log (1 - ε)` for sums of independent unit exponentials. -/
@[expose] def expSumLowerRate (ε : ℝ) : ℝ := -ε - Real.log (1 - ε)

/-- Definitional expansion of `expSumRate`. -/
theorem expSumRate_def (ε : ℝ) : expSumRate ε = ε - Real.log (1 + ε) := rfl

/-- Definitional expansion of `expSumLowerRate`. -/
theorem expSumLowerRate_def (ε : ℝ) : expSumLowerRate ε = -ε - Real.log (1 - ε) := rfl

/-- `expSumRate` vanishes at `0`. -/
@[simp, grind =] lemma expSumRate_zero : expSumRate 0 = 0 := by simp [expSumRate_def]

/-- `expSumLowerRate` vanishes at `0`. -/
@[simp, grind =] lemma expSumLowerRate_zero : expSumLowerRate 0 = 0 := by simp [expSumLowerRate_def]

/-- `expSumLowerRate ε` agrees with `expSumRate (-ε)`. -/
theorem expSumLowerRate_eq_expSumRate_neg (ε : ℝ) : expSumLowerRate ε = expSumRate (-ε) := by
  rw [expSumLowerRate_def, expSumRate_def, ← sub_eq_add_neg]

/-- The upper-tail exponential-sum rate is strictly positive for `ε > 0`. -/
theorem expSumRate_pos {ε : ℝ} (hε : 0 < ε) : 0 < expSumRate ε := by
  rw [expSumRate_def]; linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + ε) (by linarith)]

/-- The upper-tail exponential-sum rate is nonnegative for `ε ≥ 0`. -/
theorem expSumRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ expSumRate ε :=
  hε.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (expSumRate_pos h).le

/-- The lower-tail exponential-sum rate is strictly positive for `0 < ε < 1`. -/
theorem expSumLowerRate_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < expSumLowerRate ε := by
  rw [expSumLowerRate_def]
  linarith [Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - ε) (by linarith)]

/-- The lower-tail exponential-sum rate is nonnegative for `0 ≤ ε < 1`. -/
theorem expSumLowerRate_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 0 ≤ expSumLowerRate ε :=
  hε0.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (expSumLowerRate_pos h hε1).le

/-- Open-interval probability `(expMeasure r).real (Ioo a b) = exp (-(r * a)) - exp (-(r * b))`
for `r > 0` and `0 ≤ a ≤ b`. -/
theorem measureReal_Ioo_expMeasure {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure r).real (Ioo a b) = Real.exp (-(r * a)) - Real.exp (-(r * b)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hdisj : Disjoint (Ioo a b) (Ici b) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
    have hadd := measureReal_union hdisj measurableSet_Ici (μ := expMeasure r)
    rw [Ioo_union_Ici_eq_Ioi hlt, measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure
      hr a, measureReal_Ioi_expMeasure hr b, ite_eq_left ha, ite_eq_left (ha.trans hlt.le)] at hadd
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasLaw_identDistrib_id {μ : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X μ P) :
    IdentDistrib X id P μ :=
  ⟨hX.aemeasurable, measurable_id.aemeasurable, by rw [hX.map_eq, Measure.map_id]⟩

private lemma integrable_and_mgf_sum_expMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {s : ℝ} (hs : s < 1) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (s * (∑ k ∈ Finset.range n, X k) ω)) P ∧
      mgf (∑ k ∈ Finset.range n, X k) P s = Real.exp (-(n : ℝ) * Real.log (1 - s)) := by
  have hmeas : ∀ k, AEMeasurable (X k) P := fun k ↦ (hlaw k).aemeasurable
  have hint_k : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (s * X k ω)) P := fun k _ ↦
    ((hasLaw_identDistrib_id (hlaw k)).comp (measurable_const_mul s).exp).integrable_iff.mpr
      ((integrable_exp_mul_expMeasure_iff one_pos).mpr hs)
  have hmgf_k (k : ℕ) : mgf (X k) P s = (1 - s)⁻¹ := by
    rw [mgf_congr_of_identDistrib (X k) id (hasLaw_identDistrib_id (hlaw k)) s,
      mgf_id_expMeasure one_pos hs, one_div]
  refine ⟨?_, ?_⟩
  · rw [← mgf_pos_iff, hindep.mgf_sum₀ hmeas]
    exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
  · rw [hindep.mgf_sum₀ hmeas, Finset.prod_congr rfl fun k _ ↦ hmgf_k k, Finset.prod_const,
      Finset.card_range, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (inv_pos.mpr (sub_pos.mpr hs)), Real.log_inv]
    congr 1; ring

/-- **Upper-tail Chernoff bound for sums of independent unit exponentials**: for `ε > 0` and
`n : ℕ`, `P.real {(1 + ε) * n ≤ ∑ k < n, X k} ≤ exp (-expSumRate ε * n)`. -/
theorem iIndepFun.measureReal_sum_expMeasure_ge_le {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    P.real {ω | (1 + ε) * (n : ℝ) ≤ ∑ k ∈ Finset.range n, X k ω} ≤
      Real.exp (-expSumRate ε * (n : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let t : ℝ := ε / (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  obtain ⟨hsum_int, hmgf_sum⟩ := integrable_and_mgf_sum_expMeasure hindep hlaw
    (s := t) ((div_lt_one h1ε).mpr (by linarith)) n
  have hlog : Real.log (1 - t) = -Real.log (1 + ε) := by
    rw [show 1 - t = (1 + ε)⁻¹ by dsimp only [t]; field_simp [h1ε.ne']; ring, Real.log_inv]
  have hmarkov := measure_ge_le_exp_mul_mgf ((1 + ε) * (n : ℝ)) (div_pos hε h1ε).le hsum_int
  simpa only [Finset.sum_apply] using hmarkov.trans_eq (by
    rw [hmgf_sum, hlog, ← Real.exp_add, expSumRate_def]
    congr 1; field_simp [t, h1ε.ne']; ring)

/-- **Lower-tail Chernoff bound for sums of independent unit exponentials**: for `0 < ε < 1` and
`n : ℕ`, `P.real {∑ k < n, X k ≤ (1 - ε) * n} ≤ exp (-expSumLowerRate ε * n)`. -/
theorem iIndepFun.measureReal_sum_expMeasure_le_le {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    P.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (1 - ε) * (n : ℝ)} ≤
      Real.exp (-expSumLowerRate ε * (n : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let t : ℝ := ε / (1 - ε)
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨hsum_int, hmgf_sum⟩ := integrable_and_mgf_sum_expMeasure hindep hlaw
    (s := -t) (by linarith [div_pos hε0 h1ε]) n
  have hlog : Real.log (1 - -t) = -Real.log (1 - ε) := by
    rw [show 1 - -t = (1 - ε)⁻¹ by dsimp only [t]; field_simp [h1ε.ne']; ring, Real.log_inv]
  have hneg_int : Integrable (fun ω ↦ Real.exp (t * (-(∑ k ∈ Finset.range n, X k)) ω)) P := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hsum_int
  rw [show {ω | ∑ k ∈ Finset.range n, X k ω ≤ (1 - ε) * (n : ℝ)} =
      {ω | -((1 - ε) * (n : ℝ)) ≤ (-(∑ k ∈ Finset.range n, X k)) ω} by
    ext ω; simp only [mem_ofPred_eq, Pi.neg_apply, Finset.sum_apply, neg_le_neg_iff]]
  have hmarkov := measure_ge_le_exp_mul_mgf (-((1 - ε) * (n : ℝ))) (div_pos hε0 h1ε).le hneg_int
  refine hmarkov.trans_eq ?_
  rw [mgf_neg, hmgf_sum, hlog, ← Real.exp_add, expSumLowerRate_def]
  congr 1; field_simp [t, h1ε.ne']; ring

/-- **Dependence-free union bound for the maximum of unit exponentials**: for `t ≥ 0`,
`P.real {∃ k < n, t < X k} ≤ n * exp (-t)`. -/
theorem measureReal_exists_expMeasure_gt_le {X : ℕ → Ω → ℝ} {n : ℕ}
    (hlaw : ∀ k ∈ Finset.range n, HasLaw (X k) (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ k ∈ Finset.range n, t < X k ω} ≤ (n : ℝ) * Real.exp (-t) := by
  rw [show {ω | ∃ k ∈ Finset.range n, t < X k ω} = ⋃ k ∈ Finset.range n, {ω | t < X k ω} by
    ext ω; simp]
  refine (measureReal_biUnion_finset_le (Finset.range n) _).trans_eq ?_
  have hterm : ∀ k ∈ Finset.range n, P.real {ω | t < X k ω} = Real.exp (-t) := fun k hk ↦ by
    rw [(hlaw k hk).measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi]
    change (expMeasure 1).real (Ioi t) = Real.exp (-t)
    rw [measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Exact open-box probability for independent unit exponentials**: for `0 ≤ a < b` and `n : ℕ`,
`P.real {∀ k < n, a < X k ∧ X k < b} = (exp (-a) - exp (-b)) ^ n`. -/
theorem iIndepFun.measureReal_forall_expMeasure_mem_Ioo {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    P.real {ω | ∀ k ∈ Finset.range n, a < X k ω ∧ X k ω < b} =
      (Real.exp (-a) - Real.exp (-b)) ^ n := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  rw [show {ω | ∀ k ∈ Finset.range n, a < X k ω ∧ X k ω < b} =
    ⋂ k ∈ Finset.range n, X k ⁻¹' Ioo a b by ext ω; simp, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ ↦ measurableSet_Ioo),
    ENNReal.toReal_prod]
  have hterm (k : ℕ) : (P (X k ⁻¹' Ioo a b)).toReal = Real.exp (-a) - Real.exp (-b) := by
    rw [← measureReal_def]
    change P.real {ω | X k ω ∈ Ioo a b} = Real.exp (-a) - Real.exp (-b)
    rw [(hlaw k).measureReal_eq (p := fun x ↦ x ∈ Ioo a b) measurableSet_Ioo]
    exact measureReal_Ioo_expMeasure one_pos ha hab.le |>.trans (by simp only [one_mul])
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_const, Finset.card_range]

/-- **Strict positivity of open-box probabilities for independent unit exponentials**. -/
theorem iIndepFun.measureReal_forall_expMeasure_mem_Ioo_pos {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    0 < P.real {ω | ∀ k ∈ Finset.range n, a < X k ω ∧ X k ω < b} := by
  rw [hindep.measureReal_forall_expMeasure_mem_Ioo hlaw ha hab n]
  exact pow_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))) n

private lemma blockEvent_nullMeasurableSet {X : ℕ → Ω → ℝ}
    (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P) (ε κ : ℝ) (m : ℕ) :
    NullMeasurableSet
      {ω | (1 - ε) * ((m : ℝ) - 1) < (∑ k ∈ Finset.range (m - 1), X k ω) ∧
        (∑ k ∈ Finset.range m, X k ω) < (1 + ε) * (m : ℝ) ∧
        ∀ k ∈ Finset.range m, X k ω ≤ κ * (m : ℝ)} P := by
  rw [show {ω | (1 - ε) * ((m : ℝ) - 1) < (∑ k ∈ Finset.range (m - 1), X k ω) ∧
      (∑ k ∈ Finset.range m, X k ω) < (1 + ε) * (m : ℝ) ∧
      ∀ k ∈ Finset.range m, X k ω ≤ κ * (m : ℝ)} =
    {ω | (1 - ε) * ((m : ℝ) - 1) < ∑ k ∈ Finset.range (m - 1), X k ω} ∩
      ({ω | ∑ k ∈ Finset.range m, X k ω < (1 + ε) * (m : ℝ)} ∩
        ⋂ k ∈ Finset.range m, {ω | X k ω ≤ κ * (m : ℝ)}) by ext ω; simp]
  exact ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hlaw k).aemeasurable).nullMeasurable
    measurableSet_Ioi).inter (((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hlaw k).aemeasurable).nullMeasurable measurableSet_Iio).inter
      (NullMeasurableSet.biInter (Finset.range m).countable_toSet fun k _ ↦
        (hlaw k).aemeasurable.nullMeasurable measurableSet_Iic))

/-- **Uniform block-concentration lower bound for independent unit exponentials**: for any
`ε ∈ (0, 1)` and `κ > 0`, there exists a universal rate `C > 0` (independent of the probability
space, sequence, and block length) such that for every i.i.d. unit-exponential sequence `X` and
every `m ≥ 2` satisfying `1 ≤ κ * m`, the simultaneous event that
`∑_{k < m - 1} X k > (1 - ε)(m - 1)`, `∑_{k < m} X k < (1 + ε) m`, and `∀ k < m, X k ≤ κ m` has
probability at least `1 - exp (-C * m)`. -/
theorem exists_pos_measureReal_expMeasure_block_ge.{u} {ε κ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ0 : 0 < κ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (X : ℕ → Ω → ℝ), iIndepFun X P → (∀ k, HasLaw (X k) (expMeasure 1) P) →
      ∀ m : ℕ, 2 ≤ m → 1 ≤ κ * (m : ℝ) →
        1 - Real.exp (-C * (m : ℝ)) ≤
          P.real {ω | (1 - ε) * ((m : ℝ) - 1) < (∑ k ∈ Finset.range (m - 1), X k ω) ∧
            (∑ k ∈ Finset.range m, X k ω) < (1 + ε) * (m : ℝ) ∧
            ∀ k ∈ Finset.range m, X k ω ≤ κ * (m : ℝ)} := by
  let r : ℝ := min (expSumLowerRate ε / 2) (min (expSumRate ε) (κ / 2))
  have hr_pos : 0 < r := lt_min (half_pos (expSumLowerRate_pos hε0 hε1))
    (lt_min (expSumRate_pos hε0) (half_pos hκ0))
  let M : ℕ := max 2 (max ⌈4 / r⌉₊ ⌈6 / r ^ 2⌉₊)
  have hM_ge : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.two_pos hM_ge)
  let q : ℝ := Real.exp (-(1 - ε)) - Real.exp (-1)
  have hq_pos : 0 < q := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hq_lt : q < 1 := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(1 - ε) < 0), Real.exp_pos (-1 : ℝ)]
  have hqM_pos : 0 < q ^ M := pow_pos hq_pos M
  have hqM_lt : q ^ M < 1 := pow_lt_one₀ hq_pos.le hq_lt (by omega)
  let C₁ : ℝ := -Real.log (1 - q ^ M) / (M : ℝ)
  have hC₁_pos : 0 < C₁ :=
    div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) hM_pos
  let C : ℝ := min (r / 2) C₁
  refine ⟨C, lt_min (half_pos hr_pos) hC₁_pos, fun {Ω} _ P X hindep hlaw m hm hκm ↦ ?_⟩
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let E : Set Ω := {ω | (1 - ε) * ((m : ℝ) - 1) < (∑ k ∈ Finset.range (m - 1), X k ω) ∧
    (∑ k ∈ Finset.range m, X k ω) < (1 + ε) * (m : ℝ) ∧
    ∀ k ∈ Finset.range m, X k ω ≤ κ * (m : ℝ)}
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases le_or_gt M m with hMm | hmM
  · have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    let A₁ : Set Ω := {ω | ∑ k ∈ Finset.range (m - 1), X k ω ≤ (1 - ε) * ((m - 1 : ℕ) : ℝ)}
    let A₂ : Set Ω := {ω | (1 + ε) * (m : ℝ) ≤ ∑ k ∈ Finset.range m, X k ω}
    let A₃ : Set Ω := {ω | ∃ k ∈ Finset.range m, κ * (m : ℝ) < X k ω}
    have hcompl_sub : Eᶜ ⊆ A₁ ∪ (A₂ ∪ A₃) := fun ω hω ↦ by
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt, not_forall, not_le] at hω
      simp only [A₁, A₂, A₃, mem_union, mem_ofPred_eq, hm_cast]
      exact hω.imp id (·.imp id fun ⟨k, hk, hklt⟩ ↦ ⟨k, hk, hklt⟩)
    have h4r : 4 / r ≤ (m : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hMm)))
    have h6r : 6 / r ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hMm)))
    have hpre1 : Real.exp (-(r / 2) * (m : ℝ)) ≤ 1 / 3 := by
      have : 2 ≤ (r / 2) * (m : ℝ) := by linarith [(div_le_iff₀ hr_pos).mp h4r]
      rw [neg_mul, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp ((r / 2) * (m : ℝ))])
    have hpre2 : (m : ℝ) * Real.exp (-r * (m : ℝ)) ≤ 1 / 3 := by
      have h6 : 6 ≤ (m : ℝ) * r ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr_pos)).mp h6r
      have : 3 * (m : ℝ) ≤ (r * (m : ℝ)) ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg m)]
      have h2 := Real.pow_div_factorial_le_exp (r * (m : ℝ)) (by positivity) 2
      norm_num [Nat.factorial] at h2
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hsplit {x : ℝ} (hx : x ≤ -(r / 2) * (m : ℝ) + -(r / 2) * (m : ℝ)) :
        Real.exp x ≤ (1 / 3) * Real.exp (-(r / 2) * (m : ℝ)) :=
      (Real.exp_le_exp.mpr hx).trans
        (by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hpre1 (Real.exp_nonneg _))
    have hA₁ : P.real A₁ ≤ (1 / 3) * Real.exp (-(r / 2) * (m : ℝ)) :=
      (hindep.measureReal_sum_expMeasure_le_le hlaw hε0 hε1 (m - 1)).trans
        (hsplit (by rw [hm_cast]; nlinarith [expSumLowerRate_pos hε0 hε1,
          min_le_left (expSumLowerRate ε / 2) (min (expSumRate ε) (κ / 2)), hm_real]))
    have hA₂ : P.real A₂ ≤ (1 / 3) * Real.exp (-(r / 2) * (m : ℝ)) :=
      (hindep.measureReal_sum_expMeasure_ge_le hlaw hε0 m).trans
        (hsplit (by nlinarith [(min_le_right (expSumLowerRate ε / 2)
          (min (expSumRate ε) (κ / 2))).trans (min_le_left _ _), hm_real]))
    have hA₃ : P.real A₃ ≤ (1 / 3) * Real.exp (-(r / 2) * (m : ℝ)) := by
      refine (measureReal_exists_expMeasure_gt_le (fun k _ ↦ hlaw k) (by positivity)).trans ?_
      have hexp_le : -(κ * (m : ℝ)) ≤ -r * (m : ℝ) + -(r / 2) * (m : ℝ) := by
        nlinarith [(min_le_right (expSumLowerRate ε / 2)
          (min (expSumRate ε) (κ / 2))).trans (min_le_right _ _), hm_real]
      calc (m : ℝ) * Real.exp (-(κ * (m : ℝ)))
          ≤ ((m : ℝ) * Real.exp (-r * (m : ℝ))) * Real.exp (-(r / 2) * (m : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ ≤ (1 / 3) * Real.exp (-(r / 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hpre2 (Real.exp_nonneg _)
    have hcompl_le : P.real Eᶜ ≤ Real.exp (-(r / 2) * (m : ℝ)) :=
      (measureReal_mono hcompl_sub).trans ((measureReal_union_le _ _).trans
        ((add_le_add_right (measureReal_union_le _ _) _).trans (by linarith)))
    have hC_le : Real.exp (-(r / 2) * (m : ℝ)) ≤ Real.exp (-C * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (r / 2) C₁, hm_real])
    linarith [measureReal_compl₀ (blockEvent_nullMeasurableSet hlaw ε κ m), probReal_univ (μ := P)]
  · have hbox_sub : {ω | ∀ k ∈ Finset.range m, 1 - ε < X k ω ∧ X k ω < 1} ⊆ E := fun ω hω ↦ by
      simp only [E, mem_ofPred_eq]
      refine ⟨?_, ?_, fun k hk ↦ (hω k hk).2.le.trans hκm⟩
      · have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.nonempty_range_iff.mpr (by omega : m - 1 ≠ 0))
          (f := fun _ ↦ 1 - ε) (g := fun k ↦ X k ω) fun k hk ↦
            (hω k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))).1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlt; linarith
      · have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.nonempty_range_iff.mpr (by omega : m ≠ 0))
          (f := fun k ↦ X k ω) (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ (hω k hk).2
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hlt; nlinarith
    have hbox_eq : P.real {ω | ∀ k ∈ Finset.range m, 1 - ε < X k ω ∧ X k ω < 1} = q ^ m :=
      hindep.measureReal_forall_expMeasure_mem_Ioo hlaw (by linarith) (by linarith) m
    have hq_le : q ^ M ≤ q ^ m := pow_le_pow_of_le_one hq_pos.le hq_lt.le hmM.le
    have hCm : C * (m : ℝ) ≤ -Real.log (1 - q ^ M) :=
      (mul_le_mul (min_le_right _ _) (by exact_mod_cast hmM.le) (by positivity) hC₁_pos.le).trans_eq
        (div_mul_cancel₀ _ hM_pos.ne')
    have hexp_ge : 1 - q ^ M ≤ Real.exp (-C * (m : ℝ)) := by
      rw [← Real.exp_log (by linarith : 0 < 1 - q ^ M)]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [hbox_eq ▸ measureReal_mono hbox_sub]

end UnitExponential

/-! ### Infinite product positivity -/

section InfiniteProducts

private lemma summable_log_of_pos_le_one {ι : Type*} {p : ι → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1) (hsum : Summable (fun j ↦ 1 - p j)) :
    Summable (fun j ↦ Real.log (p j)) := by
  have hneg : Summable (fun j ↦ -Real.log (p j)) := by
    refine Summable.of_norm_bounded_eventually (hsum.mul_left 2) ?_
    filter_upwards [hsum.tendsto_cofinite_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with j hj
    rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (hp_pos j).le (hp_le j)))]
    refine (Real.log_inv (p j) ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr (hp_pos j))).trans ?_
    rw [show (p j)⁻¹ - 1 = (1 - p j) / p j by field_simp [(hp_pos j).ne'], div_le_iff₀ (hp_pos j)]
    nlinarith [hp_le j]
  simpa using hneg.neg

/-- **Infinite product convergence and strict positivity**: if `0 < p j ≤ 1` and
`Summable (fun j ↦ 1 - p j)`, then `Multipliable p` and `0 < ∏' j, p j`. -/
theorem multipliable_of_pos_le_one_of_summable_one_sub {ι : Type*} {p : ι → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1) (hsum : Summable (fun j ↦ 1 - p j)) :
    Multipliable p ∧ 0 < ∏' j, p j := by
  have hlog := summable_log_of_pos_le_one hp_pos hp_le hsum
  exact ⟨Real.multipliable_of_summable_log hp_pos hlog,
    Real.rexp_tsum_eq_tprod hp_pos hlog ▸ Real.exp_pos _⟩

/-- **Partial-product upper bound for infinite products in `(0, 1]`**: if `0 < p j ≤ 1` and
`Summable (fun j ↦ 1 - p j)`, then `∏' j, p j ≤ ∏ j ∈ s, p j` for every finite set `s`. -/
theorem tprod_le_prod_of_pos_le_one {ι : Type*} {p : ι → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (hsum : Summable (fun j ↦ 1 - p j)) (s : Finset ι) :
    ∏' j, p j ≤ ∏ j ∈ s, p j := by
  have hlog := summable_log_of_pos_le_one hp_pos hp_le hsum
  have hsum_le := hlog.neg.sum_le_tsum s
    fun j _ ↦ neg_nonneg.mpr (Real.log_nonpos (hp_pos j).le (hp_le j))
  rw [Finset.sum_neg_distrib, tsum_neg] at hsum_le
  rw [← Real.rexp_tsum_eq_tprod hp_pos hlog]
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq
    ((Real.exp_sum s _).trans (Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hp_pos j)))

/-- **Prefix-product upper bound for infinite products on `ℕ`**: if `0 < p j ≤ 1` and
`Summable (fun j ↦ 1 - p j)`, then `∏' j, p j ≤ ∏ j ∈ Finset.range n, p j` for every `n : ℕ`. -/
theorem tprod_le_prod_range_of_pos_le_one {p : ℕ → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (hsum : Summable (fun j ↦ 1 - p j)) (n : ℕ) :
    ∏' j, p j ≤ ∏ j ∈ Finset.range n, p j :=
  tprod_le_prod_of_pos_le_one hp_pos hp_le hsum (Finset.range n)

end InfiniteProducts

end ProbabilityTheory
