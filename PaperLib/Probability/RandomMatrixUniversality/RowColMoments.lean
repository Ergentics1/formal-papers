module

public import PaperLib.Probability.RandomMatrixUniversality.WignerProductSpace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Row/Column Schur Fluctuations, Conditional Moments, and Global Tail Bounds

Builds on `WignerProductSpace` and `MomentLargeDev` to derive the exact Schur fluctuation
identities for `Q_i ((G^{(T)}_{ii})⁻¹)` and `(G_{ii})⁻¹`, conditional `2p`-th moment bounds
for row-`i` linear forms and diagonal Schur fluctuations, uniform `L^{2p}` bounds on
`(G^{(T)}_{aa})⁻¹`, and global Markov tail bounds.

## Main declarations

* `rowColFluct_inv_minorResEntry_self_eq`, `inv_diag_eq_schur_fluct`.
* `rowColExp_norm_linear_pow_le`, `fluctMomentConst`, `rowColExp_norm_fluct_invDiag_pow_le`.
* `integral_norm_inv_minorResEntry_self_pow_le`, `measureReal_gt_diag_entry_le`,
  `measureReal_gt_rowCol_linear_le`, `measureReal_gt_rowCol_fluct_invDiag_le`.
-/

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Row/column coordinates, Schur `Q_i` identities, and conditional moments -/

section ConditionalMoments

variable {N : ℕ}

private def rowColIdxEquiv (N : ℕ) (i : Fin N) : Fin N ≃ {p : UpperIdx N // rowColPred i p} where
  toFun k :=
    if h : k ≤ i then ⟨⟨(k, i), h⟩, Or.inr rfl⟩ else ⟨⟨(i, k), le_of_not_ge h⟩, Or.inl rfl⟩
  invFun p := if p.1.1.1 = i then p.1.1.2 else p.1.1.1
  left_inv k := by
    by_cases h : k ≤ i
    · simp only [h, ↓reduceDIte]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki]
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, hab⟩, hpred⟩
    dsimp only at hab hpred ⊢
    by_cases hai : a = i
    · subst hai
      by_cases hba : b ≤ a
      · have hEq : b = a := le_antisymm hba hab
        subst hEq; simp
      · simp [hba]
    · have hbi : b = i := hpred.resolve_left hai
      subst hbi; simp [hai, hab]

private lemma rowColIdxEquiv_val (i k : Fin N) : (rowColIdxEquiv N i k).1 = upperPair k i := by
  by_cases h : k ≤ i
  · simp [rowColIdxEquiv, h]
  · simp [rowColIdxEquiv, h, not_le.mp h]

private lemma hermOfUpper_rowCol_col (i : Fin N)
    (w : {p : UpperIdx N // rowColPred i p} → ℂ)
    (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) (k : Fin N) :
    hermOfUpper ((rowColEquiv N i).symm (w, y)) k i =
      if k < i then w (rowColIdxEquiv N i k)
      else if k = i then ((w (rowColIdxEquiv N i k)).re : ℂ)
      else star (w (rowColIdxEquiv N i k)) := by
  rcases lt_trichotomy k i with h | rfl | h
  · rw [hermOfUpper_apply_lt _ h,
      rowColEquiv_symm_apply_of_pred i w y ⟨(k, i), h.le⟩ (Or.inr rfl)]
    simp [h, h.le, rowColIdxEquiv]
  · rw [hermOfUpper_apply_self,
      rowColEquiv_symm_apply_of_pred k w y ⟨(k, k), le_rfl⟩ (Or.inr rfl)]
    simp [rowColIdxEquiv]
  · rw [hermOfUpper_apply_gt _ h,
      rowColEquiv_symm_apply_of_pred i w y ⟨(i, k), h.le⟩ (Or.inl rfl)]
    simp only [rowColIdxEquiv, Equiv.coe_fn_mk, not_lt.mpr h.le, ne_of_gt h, not_le.mpr h,
      ↓reduceIte, ↓reduceDIte, Complex.star_def]

private lemma hermOfUpper_rowCol_row (i : Fin N)
    (w : {p : UpperIdx N // rowColPred i p} → ℂ)
    (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) (k : Fin N) :
    hermOfUpper ((rowColEquiv N i).symm (w, y)) i k =
      star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) := by
  simpa using ((isHermitian_hermOfUpper ((rowColEquiv N i).symm (w, y))).apply i k).symm

private lemma rowCol_col_indep {μ : UpperIdx N → Measure ℂ} [∀ p, IsProbabilityMeasure (μ p)]
    (i : Fin N) (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) :
    iIndepFun (fun k : Fin N ↦ fun w : {p : UpperIdx N // rowColPred i p} → ℂ ↦
      hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) (rowColInMeasure μ i) := by
  let _ : ∀ p : {p : UpperIdx N // rowColPred i p}, IsProbabilityMeasure (μ p.1) :=
    fun _ ↦ inferInstance
  have hbase : iIndepFun (fun p : {p : UpperIdx N // rowColPred i p} ↦
      fun w : {p : UpperIdx N // rowColPred i p} → ℂ ↦ w p) (rowColInMeasure μ i) := by
    rw [rowColInMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id
  have hpre := hbase.precomp (rowColIdxEquiv N i).injective
  let φ (k : Fin N) (z : ℂ) : ℂ :=
    if k < i then z else if k = i then (z.re : ℂ) else star z
  have hφ_meas (k : Fin N) : Measurable (φ k) := by
    by_cases h1 : k < i
    · have : φ k = id := funext fun z ↦ by simp [φ, h1]
      rw [this]; exact measurable_id
    · by_cases h2 : k = i
      · have : φ k = fun z ↦ (z.re : ℂ) := funext fun z ↦ by simp [φ, h2]
        rw [this]; exact Complex.continuous_ofReal.measurable.comp Complex.continuous_re.measurable
      · have : φ k = star := funext fun z ↦ by simp [φ, h1, h2]
        rw [this]; exact Complex.continuous_conj.measurable
  have hcomp := hpre.comp φ hφ_meas
  convert hcomp using 1
  funext k w
  exact hermOfUpper_rowCol_col i w y k

private lemma rowCol_col_eval_stats {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N)
    (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) (k : Fin N) :
    let X : ({p : UpperIdx N // rowColPred i p} → ℂ) → ℂ :=
      fun w ↦ hermOfUpper ((rowColEquiv N i).symm (w, y)) k i
    (∫ z : ℂ, z ∂μ (upperPair k i) = 0 →
      Integrable (id : ℂ → ℂ) (μ (upperPair k i)) →
      ∫ w, X w ∂rowColInMeasure μ i = 0) ∧
    (∀ m : ℕ, MemLp (id : ℂ → ℂ) m (μ (upperPair k i)) →
      MemLp X m (rowColInMeasure μ i)) ∧
    (∀ m : ℕ, Integrable (fun z : ℂ ↦ ‖z‖ ^ m) (μ (upperPair k i)) →
      ∫ w, ‖X w‖ ^ m ∂rowColInMeasure μ i ≤ ∫ z : ℂ, ‖z‖ ^ m ∂μ (upperPair k i)) ∧
    (k ≠ i → Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ (upperPair k i)) →
      ∫ w, ‖X w‖ ^ 2 ∂rowColInMeasure μ i = ∫ z : ℂ, ‖z‖ ^ 2 ∂μ (upperPair k i)) := by
  intro X
  let q := rowColIdxEquiv N i k
  have hq_val : q.1 = upperPair k i := rowColIdxEquiv_val i k
  have heval := measurePreserving_eval (fun p : {p : UpperIdx N // rowColPred i p} ↦ μ p.1) q
  have hmap : (rowColInMeasure μ i).map (fun w ↦ w q) = μ (upperPair k i) := by
    simpa [rowColInMeasure_def, hq_val] using heval.map_eq
  have hmeas_q : AEMeasurable (fun w : {p : UpperIdx N // rowColPred i p} → ℂ ↦ w q)
      (rowColInMeasure μ i) := (measurable_pi_apply q).aemeasurable
  have hX_eq : ∀ w, X w = if k < i then w q else if k = i then ((w q).re : ℂ) else star (w q) :=
    fun w ↦ hermOfUpper_rowCol_col i w y k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmean hint
    have hint_eval : ∫ w, w q ∂rowColInMeasure μ i = 0 := by
      have h := integral_map (f := fun z : ℂ ↦ z) hmeas_q
        (by rw [hmap]; exact aestronglyMeasurable_id)
      rw [hmap] at h
      exact h.symm.trans hmean
    have hint_wq : Integrable (fun w ↦ w q) (rowColInMeasure μ i) := by
      change Integrable (id ∘ fun w ↦ w q) (rowColInMeasure μ i)
      exact (integrable_map_measure (by rw [hmap]; exact aestronglyMeasurable_id) hmeas_q).mp
        (by rwa [hmap])
    rcases lt_trichotomy k i with h | rfl | h
    · simp only [hX_eq, h, ↓reduceIte]; exact hint_eval
    · simp only [hX_eq, lt_irrefl, ↓reduceIte]
      have hre : ∫ w, (w q).re ∂rowColInMeasure μ k = (∫ w, w q ∂rowColInMeasure μ k).re :=
        Complex.reCLM.integral_comp_comm hint_wq
      rw [integral_complex_ofReal, hre, hint_eval, Complex.zero_re, Complex.ofReal_zero]
    · simp only [hX_eq, not_lt.mpr h.le, ne_of_gt h, ↓reduceIte, Complex.star_def]
      rw [integral_conj, hint_eval, map_zero]
  · intro m hlp
    have hlp_wq : MemLp (fun w ↦ w q) m (rowColInMeasure μ i) := by
      change MemLp (id ∘ fun w ↦ w q) m (rowColInMeasure μ i)
      exact (memLp_map_measure_iff (by rw [hmap]; exact aestronglyMeasurable_id) hmeas_q).mp
        (by rwa [hmap])
    rcases lt_trichotomy k i with h | rfl | h
    · have hX_id : X = fun w ↦ w q := funext fun w ↦ by simp [hX_eq, h]
      rw [hX_id]; exact hlp_wq
    · have hX_re : X = fun w ↦ ((w q).re : ℂ) := funext fun w ↦ by simp [hX_eq]
      rw [hX_re]
      refine hlp_wq.norm.mono' (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp (measurable_pi_apply q))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      simp [Complex.abs_re_le_norm]
    · have hX_st : X = fun w ↦ star (w q) :=
        funext fun w ↦ by simp [hX_eq, not_lt.mpr h.le, ne_of_gt h]
      rw [hX_st]; exact hlp_wq.star
  · intro m hint
    have hpush : ∫ w, ‖w q‖ ^ m ∂rowColInMeasure μ i = ∫ z : ℂ, ‖z‖ ^ m ∂μ (upperPair k i) := by
      have h := integral_map (f := fun z : ℂ ↦ ‖z‖ ^ m) hmeas_q
        (by rw [hmap]; exact (continuous_norm.pow m).aestronglyMeasurable)
      rw [hmap] at h
      exact h.symm
    have hint_wq : Integrable (fun w ↦ ‖w q‖ ^ m) (rowColInMeasure μ i) := by
      change Integrable ((fun z : ℂ ↦ ‖z‖ ^ m) ∘ fun w ↦ w q) (rowColInMeasure μ i)
      exact (integrable_map_measure
        (by rw [hmap]; exact (continuous_norm.pow m).aestronglyMeasurable) hmeas_q).mp
        (by rwa [hmap])
    rw [← hpush]
    have hpt : ∀ w, ‖X w‖ ^ m ≤ ‖w q‖ ^ m := fun w ↦ by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
      rcases lt_trichotomy k i with h | rfl | h
      · simp [hX_eq, h]
      · simp [hX_eq, Complex.abs_re_le_norm]
      · simp [hX_eq, not_lt.mpr h.le, ne_of_gt h]
    have hX_sm : Measurable X := by
      rcases lt_trichotomy k i with h | rfl | h
      · have hX_id : X = fun w ↦ w q := funext fun w ↦ by simp [hX_eq, h]
        rw [hX_id]; exact measurable_pi_apply q
      · have hX_re : X = (fun r : ℝ ↦ (r : ℂ)) ∘ Complex.re ∘ (fun w ↦ w q) :=
          funext fun w ↦ by simp [hX_eq]
        rw [hX_re]
        exact Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp (measurable_pi_apply q))
      · have hX_st : X = (starRingEnd ℂ) ∘ (fun w ↦ w q) :=
          funext fun w ↦ by simp [hX_eq, not_lt.mpr h.le, ne_of_gt h]
        rw [hX_st]; exact Complex.continuous_conj.measurable.comp (measurable_pi_apply q)
    have hint_X : Integrable (fun w ↦ ‖X w‖ ^ m) (rowColInMeasure μ i) :=
      hint_wq.mono' (hX_sm.norm.pow_const m).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt w)
    exact integral_mono hint_X hint_wq hpt
  · intro hki _
    have hpush : ∫ w, ‖w q‖ ^ 2 ∂rowColInMeasure μ i = ∫ z : ℂ, ‖z‖ ^ 2 ∂μ (upperPair k i) := by
      have h := integral_map (f := fun z : ℂ ↦ ‖z‖ ^ 2) hmeas_q
        (by rw [hmap]; exact (continuous_norm.pow 2).aestronglyMeasurable)
      rw [hmap] at h
      exact h.symm
    rw [← hpush]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    rcases lt_or_gt_of_ne hki with h | h
    · simp [hX_eq, h]
    · simp [hX_eq, not_lt.mpr h.le, ne_of_gt h]

private lemma norm_sub_pow_le_two_pow {a b : ℂ} (k : ℕ) :
    ‖a - b‖ ^ k ≤ 2 ^ k * (‖a‖ ^ k + ‖b‖ ^ k) := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : (‖a‖ + ‖b‖) ^ k ≤ 2 ^ k * (‖a‖ ^ k + ‖b‖ ^ k) := by
    rcases le_total ‖a‖ ‖b‖ with hle | hle
    · calc (‖a‖ + ‖b‖) ^ k ≤ (2 * ‖b‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ k * ‖b‖ ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (‖a‖ ^ k + ‖b‖ ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg a) k]) (by positivity)
    · calc (‖a‖ + ‖b‖) ^ k ≤ (2 * ‖a‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ k * ‖a‖ ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (‖a‖ ^ k + ‖b‖ ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg b) k]) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans h2

private lemma integrable_norm_centeredQuadForm_pow {α m : Type*} [MeasurableSpace α] [Fintype m]
    {ν : Measure α} [IsFiniteMeasure ν] {p : ℕ} (hp : 1 ≤ p) (B : Matrix m m ℂ) {X : m → α → ℂ}
    (hX : ∀ k, MemLp (X k) ((4 * p : ℕ) : ℝ≥0∞) ν) :
    AEStronglyMeasurable (centeredQuadForm ν B X) ν ∧
      Integrable (fun w ↦ ‖centeredQuadForm ν B X w‖ ^ (2 * p)) ν := by
  have hrand_aesm : AEStronglyMeasurable (randomQuadForm B X) ν := by
    have heq : randomQuadForm B X = fun w ↦ ∑ k : m, ∑ l : m, star (X k w) * B k l * X l w :=
      funext fun w ↦ randomQuadForm_def B X w
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦ ?_
    exact (((hX k).aestronglyMeasurable.star.mul aestronglyMeasurable_const).mul
      (hX l).aestronglyMeasurable)
  have hcent_aesm : AEStronglyMeasurable (centeredQuadForm ν B X) ν := by
    have heq : centeredQuadForm ν B X = fun w ↦ randomQuadForm B X w -
        ∑ k : m, ((∫ w', ‖X k w'‖ ^ 2 ∂ν : ℝ) : ℂ) * B k k :=
      funext fun w ↦ centeredQuadForm_def ν B X w
    rw [heq]; exact hrand_aesm.sub aestronglyMeasurable_const
  set c0 : ℂ := ∑ k : m, ((∫ w', ‖X k w'‖ ^ 2 ∂ν : ℝ) : ℂ) * B k k
  have hterm_le (k l : m) (w : α) :
      ‖star (X k w) * B k l * X l w‖ ^ (2 * p) ≤
        ‖B k l‖ ^ (2 * p) * (‖X k w‖ ^ (4 * p) + ‖X l w‖ ^ (4 * p)) := by
    have hn : ‖star (X k w) * B k l * X l w‖ ^ (2 * p) =
        ‖B k l‖ ^ (2 * p) * (‖X k w‖ * ‖X l w‖) ^ (2 * p) := by
      rw [norm_mul, norm_mul, norm_star, mul_comm ‖X k w‖ ‖B k l‖, mul_assoc, mul_pow]
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total ‖X k w‖ ‖X l w‖ with hle | hle
    · have h1 : (‖X k w‖ * ‖X l w‖) ^ (2 * p) ≤ (‖X l w‖ * ‖X l w‖) ^ (2 * p) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) _
      have h2 : (‖X l w‖ * ‖X l w‖) ^ (2 * p) = ‖X l w‖ ^ (4 * p) := by
        rw [← sq, ← pow_mul, show 2 * (2 * p) = 4 * p by omega]
      linarith [pow_nonneg (norm_nonneg (X k w)) (4 * p)]
    · have h1 : (‖X k w‖ * ‖X l w‖) ^ (2 * p) ≤ (‖X k w‖ * ‖X k w‖) ^ (2 * p) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) _
      have h2 : (‖X k w‖ * ‖X k w‖) ^ (2 * p) = ‖X k w‖ ^ (4 * p) := by
        rw [← sq, ← pow_mul, show 2 * (2 * p) = 4 * p by omega]
      linarith [pow_nonneg (norm_nonneg (X l w)) (4 * p)]
  let D : ℝ := (Fintype.card (m × m) : ℝ) ^ (2 * p - 1)
  have hrand_pt (w : α) : ‖randomQuadForm B X w‖ ^ (2 * p) ≤
      D * ∑ kl : m × m, ‖B kl.1 kl.2‖ ^ (2 * p) *
        (‖X kl.1 w‖ ^ (4 * p) + ‖X kl.2 w‖ ^ (4 * p)) := by
    have htri : ‖randomQuadForm B X w‖ ≤
        ∑ kl : m × m, ‖star (X kl.1 w) * B kl.1 kl.2 * X kl.2 w‖ := by
      rw [randomQuadForm_def, ← Fintype.sum_prod_type']
      exact norm_sum_le _ _
    have hjens := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (m × m)))
      (f := fun kl ↦ ‖star (X kl.1 w) * B kl.1 kl.2 * X kl.2 w‖) (fun _ _ ↦ norm_nonneg _)
      (2 * p - 1)
    have hsucc : 2 * p - 1 + 1 = 2 * p := by omega
    rw [Finset.card_univ, hsucc] at hjens
    calc ‖randomQuadForm B X w‖ ^ (2 * p)
        ≤ (∑ kl : m × m, ‖star (X kl.1 w) * B kl.1 kl.2 * X kl.2 w‖) ^ (2 * p) :=
          pow_le_pow_left₀ (norm_nonneg _) htri _
      _ ≤ D * ∑ kl : m × m, ‖star (X kl.1 w) * B kl.1 kl.2 * X kl.2 w‖ ^ (2 * p) := hjens
      _ ≤ D * ∑ kl : m × m,
            ‖B kl.1 kl.2‖ ^ (2 * p) * (‖X kl.1 w‖ ^ (4 * p) + ‖X kl.2 w‖ ^ (4 * p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kl _ ↦ hterm_le kl.1 kl.2 w)
            (by positivity)
  have hdom_int : Integrable (fun w ↦ 2 ^ (2 * p) * (D * ∑ kl : m × m,
      ‖B kl.1 kl.2‖ ^ (2 * p) * (‖X kl.1 w‖ ^ (4 * p) + ‖X kl.2 w‖ ^ (4 * p)) +
      ‖c0‖ ^ (2 * p))) ν := by
    refine ((integrable_finsetSum _ fun kl _ ↦
      (((hX kl.1).integrable_norm_pow (by omega)).add
        ((hX kl.2).integrable_norm_pow (by omega))).const_mul _).const_mul D |>.add
      (integrable_const _)).const_mul _
  refine ⟨hcent_aesm, hdom_int.mono' (hcent_aesm.norm.pow (2 * p)) (ae_of_all _ fun w ↦ ?_)⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), centeredQuadForm_def]
  exact (norm_sub_pow_le_two_pow (2 * p)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hrand_pt w) le_rfl) (by positivity))

/-- **Exact Schur fluctuation identity for `Q_i ((G^{(T)}_{ii})⁻¹)`**:
for `i ∉ T`, `Q_i ((G^{(T)}_{ii})⁻¹) = H_{ii} - centeredQuadForm ...`. -/
theorem rowColFluct_inv_minorResEntry_self_eq {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] (hmean : ∀ p, ∫ z : ℂ, z ∂μ p = 0)
    (hlp2 : ∀ p, MemLp (id : ℂ → ℂ) 2 (μ p))
    {z : ℂ} (hz : 0 < z.im) {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) (x : UpperIdx N → ℂ) :
    let S (a b : Fin N) : ℝ := ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair a b)
    rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z T i i)⁻¹) x =
      hermOfUpper x i i -
        (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          ∑ l ∈ Finset.univ.filter (· ∉ insert i T),
            star (hermOfUpper x k i) * minorResEntry (hermOfUpper x) z (insert i T) k l *
              hermOfUpper x l i -
          ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
            (S i k : ℂ) * minorResEntry (hermOfUpper x) z (insert i T) k k) := by
  intro S
  let y := (rowColEquiv N i x).2
  let ξ (k : Fin N) (w : {p : UpperIdx N // rowColPred i p} → ℂ) : ℂ :=
    hermOfUpper ((rowColEquiv N i).symm (w, y)) k i
  let B (k l : Fin N) : ℂ := minorResEntry (hermOfUpper x) z (insert i T) k l
  have hB_eq (k l : Fin N) (w : {p : UpperIdx N // rowColPred i p} → ℂ) :
      minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z (insert i T) k l = B k l :=
    indepOfRowCol_eq_of_snd_eq
      (indepOfRowCol_minorResEntry z (Finset.mem_insert_self i T) k l) w
  have hinv_w (w : {p : UpperIdx N // rowColPred i p} → ℂ) :
      (minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z T i i)⁻¹ =
        ξ i w - z - ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          ∑ l ∈ Finset.univ.filter (· ∉ insert i T), star (ξ k w) * B k l * ξ l w := by
    rw [inv_minorResEntry_self (isHermitian_hermOfUpper _) hz.ne' hi]
    simp only [ξ, hB_eq]
  have hinv_x : (minorResEntry (hermOfUpper x) z T i i)⁻¹ =
      hermOfUpper x i i - z - ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
        ∑ l ∈ Finset.univ.filter (· ∉ insert i T),
          star (hermOfUpper x k i) * B k l * hermOfUpper x l i :=
    inv_minorResEntry_self (isHermitian_hermOfUpper x) hz.ne' hi
  have hind := rowCol_col_indep (μ := μ) i y
  have hξ_lp (k : Fin N) : MemLp (ξ k) 2 (rowColInMeasure μ i) :=
    (rowCol_col_eval_stats (μ := μ) i y k).2.1 2 (hlp2 (upperPair k i))
  have hξ_mean (k : Fin N) : ∫ w, ξ k w ∂rowColInMeasure μ i = 0 :=
    (rowCol_col_eval_stats (μ := μ) i y k).1 (hmean _)
      (memLp_one_iff_integrable.mp ((hlp2 _).mono_exponent one_le_two))
  have hξ_int_prod (k l : Fin N) :
      Integrable (fun w ↦ star (ξ k w) * B k l * ξ l w) (rowColInMeasure μ i) := by
    have h1 : MemLp (fun w ↦ star (ξ k w) * B k l) 2 (rowColInMeasure μ i) :=
      (hξ_lp k).star.mul_const (B k l)
    exact h1.integrable_mul (hξ_lp l)
  have hξ_prod_eval (k l : Fin N) (hk : k ∉ insert i T) :
      ∫ w, star (ξ k w) * B k l * ξ l w ∂rowColInMeasure μ i =
        if k = l then (S i k : ℂ) * B k k else 0 := by
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have hsq (w : {p : UpperIdx N // rowColPred i p} → ℂ) :
          star (ξ k w) * B k k * ξ k w = B k k * ((‖ξ k w‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : star (ξ k w) * ξ k w = ((‖ξ k w‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        linear_combination B k k * hmul
      simp_rw [hsq]
      rw [integral_const_mul, integral_complex_ofReal]
      have hki : k ≠ i := fun h ↦ hk (h ▸ Finset.mem_insert_self i T)
      have hvar := (rowCol_col_eval_stats (μ := μ) i y k).2.2.2 hki
        ((hlp2 (upperPair k i)).integrable_norm_pow two_ne_zero)
      rw [hvar, mul_comm]
      simp [S, upperPair_symm]
    · simp only [hkl, ↓reduceIte]
      have hcomm (w : {p : UpperIdx N // rowColPred i p} → ℂ) :
          star (ξ k w) * B k l * ξ l w = B k l * (star (ξ k w) * ξ l w) := by ring
      simp_rw [hcomm]
      rw [integral_const_mul]
      have hind_pair : IndepFun (fun w ↦ star (ξ k w)) (ξ l) (rowColInMeasure μ i) :=
        (hind.indepFun hkl).comp Complex.continuous_conj.measurable measurable_id
      rw [hind_pair.integral_fun_mul_eq_mul_integral (hξ_lp k).star.aestronglyMeasurable
        (hξ_lp l).aestronglyMeasurable, hξ_mean l, mul_zero, mul_zero]
  have hEi : rowColExp μ i (fun x' ↦ (minorResEntry (hermOfUpper x') z T i i)⁻¹) x =
      -z - ∑ k ∈ Finset.univ.filter (· ∉ insert i T), (S i k : ℂ) * B k k := by
    rw [rowColExp_def]
    change ∫ w, (minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z T i i)⁻¹
      ∂rowColInMeasure μ i = _
    simp_rw [hinv_w]
    have hint1 : Integrable (fun w ↦ ξ i w - z) (rowColInMeasure μ i) :=
      (memLp_one_iff_integrable.mp ((hξ_lp i).mono_exponent one_le_two)).sub (integrable_const z)
    have hint2 : Integrable (fun w ↦ ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
        ∑ l ∈ Finset.univ.filter (· ∉ insert i T), star (ξ k w) * B k l * ξ l w)
        (rowColInMeasure μ i) :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hξ_int_prod k l
    rw [integral_sub hint1 hint2,
      integral_sub (memLp_one_iff_integrable.mp ((hξ_lp i).mono_exponent one_le_two))
        (integrable_const z),
      hξ_mean i, integral_const, probReal_univ, one_smul, zero_sub,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hξ_int_prod k l]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hξ_int_prod k l]
    have hk_not : k ∉ insert i T := (Finset.mem_filter.mp hk).2
    simp_rw [hξ_prod_eval k _ hk_not]
    simp only [Finset.sum_ite_eq, hk, ↓reduceIte]
  rw [rowColFluct_def, hinv_x, hEi]
  ring

/-- **Exact Schur decomposition of `(G_{ii})⁻¹` in terms of `Q_i ((G_{ii})⁻¹)`**:
`(G_{ii})⁻¹ = -z - ∑ k, S i k * G_{kk} +
  (Q_i((G_{ii})⁻¹) + S i i * G_{ii} + ∑_{k ≠ i} S i k * G_{ki} G_{ik} / G_{ii})`. -/
theorem inv_diag_eq_schur_fluct {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] (hmean : ∀ p, ∫ z : ℂ, z ∂μ p = 0)
    (hlp2 : ∀ p, MemLp (id : ℂ → ℂ) 2 (μ p))
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) (x : UpperIdx N → ℂ) :
    let S (a b : Fin N) : ℝ := ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair a b)
    let G := (hermOfUpper x - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
    (G i i)⁻¹ = -z - ∑ k : Fin N, (S i k : ℂ) * G k k +
      (rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
        (S i i : ℂ) * G i i +
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)) := by
  intro S G
  have hQ := rowColFluct_inv_minorResEntry_self_eq hmean hlp2 hz (T := ∅) (Finset.notMem_empty i) x
  have hinv := inv_minorResEntry_self (isHermitian_hermOfUpper x) hz.ne' (T := ∅)
    (Finset.notMem_empty i)
  rw [minorResEntry_empty] at hinv
  have hEi : (G i i)⁻¹ = -z - ∑ k ∈ Finset.univ.filter (· ∉ ({i} : Finset (Fin N))),
      (S i k : ℂ) * minorResEntry (hermOfUpper x) z {i} k k +
      rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x := by
    have h1 : insert i (∅ : Finset (Fin N)) = {i} := rfl
    rw [h1] at hQ hinv
    linear_combination hinv - hQ
  have hfilt : Finset.univ.filter (· ∉ ({i} : Finset (Fin N))) = Finset.univ.erase i := by
    ext k; simp
  rw [hfilt] at hEi
  have hsum_split : ∑ k ∈ Finset.univ.erase i,
      (S i k : ℂ) * minorResEntry (hermOfUpper x) z {i} k k =
      ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * G k k -
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hins := minorResEntry_insert (isHermitian_hermOfUpper x) hz.ne' (T := ∅)
      (a := k) (b := k) (Finset.notMem_empty i) (by simp [hki]) (by simp [hki])
    rw [show insert i (∅ : Finset (Fin N)) = {i} from rfl, minorResEntry_empty,
      minorResEntry_empty, minorResEntry_empty, minorResEntry_empty] at hins
    have hminor : minorResEntry (hermOfUpper x) z {i} k k = G k k - G k i * G i k / G i i := by
      linear_combination -hins
    rw [hminor, mul_sub]
  have hfull : ∑ k : Fin N, (S i k : ℂ) * G k k =
      (S i i : ℂ) * G i i + ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * G k k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hEi, hsum_split, hfull]; ring

/-- Conditional `2p`-th moment bound for off-diagonal linear forms in row `i`. -/
theorem rowColExp_norm_linear_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ q, ∫ z : ℂ, z ∂μ q = 0)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((2 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (2 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ p)
    (i : Fin N) (S_idx : Finset (Fin N)) (v : Fin N → ℂ) (x : UpperIdx N → ℂ) :
    ∫ w, ‖∑ k ∈ S_idx, hermOfUpper ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2)) i k *
        v k‖ ^ (2 * p) ∂rowColInMeasure μ i ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) *
        ((N : ℝ)⁻¹ * ∑ k ∈ S_idx, ‖v k‖ ^ 2) ^ p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let y := (rowColEquiv N i x).2
  let X (k : Fin N) (w : {q : UpperIdx N // rowColPred i q} → ℂ) : ℂ :=
    ((Real.sqrt N : ℝ) : ℂ) * hermOfUpper ((rowColEquiv N i).symm (w, y)) i k
  let a (k : Fin N) : ℂ := if k ∈ S_idx then (((Real.sqrt N : ℝ) : ℂ)⁻¹) * v k else 0
  have hsum_eq (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
      ∑ k ∈ S_idx, hermOfUpper ((rowColEquiv N i).symm (w, y)) i k * v k =
        ∑ k : Fin N, a k * X k w := by
    have hsq_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hNpos)
    rw [← Finset.sum_subset (Finset.subset_univ S_idx)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [a, X, hk, ↓reduceIte]
      field_simp [hsq_ne]
    · intro k _ hk; simp [a, hk]
  have hX_ind : iIndepFun X (rowColInMeasure μ i) := by
    have hbase := (rowCol_col_indep (μ := μ) i y).comp
      (fun _ z ↦ ((Real.sqrt N : ℝ) : ℂ) * star z)
      (fun _ ↦ measurable_const.mul Complex.continuous_conj.measurable)
    convert hbase using 1
    funext k w
    simp [X, hermOfUpper_rowCol_row]
  have hX_mean (k : Fin N) : ∫ w, X k w ∂rowColInMeasure μ i = 0 := by
    have heq : X k = fun w ↦ ((Real.sqrt N : ℝ) : ℂ) *
        star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) :=
      funext fun w ↦ by simp [X, hermOfUpper_rowCol_row]
    rw [heq, integral_const_mul]
    simp only [Complex.star_def]
    rw [integral_conj,
      (rowCol_col_eval_stats (μ := μ) i y k).1 (hmean _)
        (memLp_one_iff_integrable.mp ((hlp _).mono_exponent (by norm_cast; omega))),
      map_zero, mul_zero]
  have hX_lp (k : Fin N) : MemLp (X k) ((2 * p : ℕ) : ℝ≥0∞) (rowColInMeasure μ i) := by
    have heq : X k = fun w ↦ ((Real.sqrt N : ℝ) : ℂ) *
        star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) :=
      funext fun w ↦ by simp [X, hermOfUpper_rowCol_row]
    rw [heq]
    exact ((rowCol_col_eval_stats (μ := μ) i y k).2.1 (2 * p) (hlp _)).star.const_mul _
  have hX_mom (k : Fin N) : ∫ w, ‖X k w‖ ^ (2 * p) ∂rowColInMeasure μ i ≤ M := by
    have hnorm (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        ‖X k w‖ ^ (2 * p) = (N : ℝ) ^ p *
          ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) k i‖ ^ (2 * p) := by
      simp only [X, hermOfUpper_rowCol_row, norm_mul, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_mul,
        Real.sq_sqrt hNpos.le]
    simp_rw [hnorm]
    rw [integral_const_mul]
    have hle := (rowCol_col_eval_stats (μ := μ) i y k).2.2.1 (2 * p)
      ((hlp _).integrable_norm_pow (by omega))
    calc (N : ℝ) ^ p * ∫ w, ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) k i‖ ^ (2 * p)
            ∂rowColInMeasure μ i
        ≤ (N : ℝ) ^ p * (M * (N : ℝ)⁻¹ ^ p) :=
          mul_le_mul_of_nonneg_left (hle.trans (hmom _)) (by positivity)
      _ = M := by
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow, mul_one]
  have ha_sq : ∑ k : Fin N, ‖a k‖ ^ 2 = (N : ℝ)⁻¹ * ∑ k ∈ S_idx, ‖v k‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_idx) (fun k _ hk ↦ by simp [a, hk]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [a, hk, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
  change ∫ w, ‖∑ k ∈ S_idx, hermOfUpper ((rowColEquiv N i).symm (w, y)) i k * v k‖ ^ (2 * p)
    ∂rowColInMeasure μ i ≤ _
  simp_rw [hsum_eq]
  simpa only [ha_sq] using
    integral_norm_linear_sum_pow_le hp hM hX_ind hX_mean hX_lp hX_mom a

/-- Constant for the conditional `2p`-th moment bound of `Q_i ((G^{(T)}_{ii})⁻¹)`. -/
def fluctMomentConst (p : ℕ) (M : ℝ) : ℝ :=
  2 ^ (2 * p) * (1 + M + centeredQuadFormMomentConst p M)

/-- Definitional expansion of `ProbabilityTheory.fluctMomentConst`. -/
theorem fluctMomentConst_def (p : ℕ) (M : ℝ) :
    fluctMomentConst p M = 2 ^ (2 * p) * (1 + M + centeredQuadFormMomentConst p M) := (rfl)

theorem fluctMomentConst_nonneg (p : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ fluctMomentConst p M := by
  rw [fluctMomentConst_def]
  have := centeredQuadFormMomentConst_nonneg p hM
  positivity

/-- Conditional `2p`-th moment bound for `Q_i ((G^{(T)}_{ii})⁻¹)`. -/
theorem rowColExp_norm_fluct_invDiag_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ q, ∫ z : ℂ, z ∂μ q = 0)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((4 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (4 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ (2 * p))
    {z : ℂ} (hz : 0 < z.im) {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) (x : UpperIdx N → ℂ) :
    ∫ w, ‖rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹)
        ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2))‖ ^ (2 * p) ∂rowColInMeasure μ i ≤
      fluctMomentConst p M *
        ((N : ℝ)⁻¹ +
          (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
            (minorResEntry (hermOfUpper x) z (insert i T) k k).im) /
            ((N : ℝ) ^ 2 * z.im)) ^ p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlp2 (q : UpperIdx N) : MemLp (id : ℂ → ℂ) 2 (μ q) :=
    (hlp q).mono_exponent (by norm_cast; omega)
  let y := (rowColEquiv N i x).2
  let X (k : Fin N) (w : {q : UpperIdx N // rowColPred i q} → ℂ) : ℂ :=
    ((Real.sqrt N : ℝ) : ℂ) * hermOfUpper ((rowColEquiv N i).symm (w, y)) k i
  let B : Matrix (Fin N) (Fin N) ℂ := fun k l ↦
    if k ∉ insert i T ∧ l ∉ insert i T then
      (N : ℂ)⁻¹ * minorResEntry (hermOfUpper x) z (insert i T) k l
    else 0
  have hX_ind : iIndepFun X (rowColInMeasure μ i) := by
    have hbase := (rowCol_col_indep (μ := μ) i y).comp
      (fun _ c ↦ ((Real.sqrt N : ℝ) : ℂ) * c)
      (fun _ ↦ measurable_const.mul measurable_id)
    convert hbase using 1
    funext k w
    rfl
  have hX_mean (k : Fin N) : ∫ w, X k w ∂rowColInMeasure μ i = 0 := by
    simp only [X]
    rw [integral_const_mul,
      (rowCol_col_eval_stats (μ := μ) i y k).1 (hmean _)
        (memLp_one_iff_integrable.mp ((hlp2 _).mono_exponent one_le_two)),
      mul_zero]
  have hX_lp (k : Fin N) : MemLp (X k) ((4 * p : ℕ) : ℝ≥0∞) (rowColInMeasure μ i) :=
    ((rowCol_col_eval_stats (μ := μ) i y k).2.1 (4 * p) (hlp _)).const_mul _
  have hX_mom4 (k : Fin N) : ∫ w, ‖X k w‖ ^ (4 * p) ∂rowColInMeasure μ i ≤ M := by
    have hnorm (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        ‖X k w‖ ^ (4 * p) = (N : ℝ) ^ (2 * p) *
          ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) k i‖ ^ (4 * p) := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      have h4 : (Real.sqrt N) ^ (4 * p) = (N : ℝ) ^ (2 * p) := by
        rw [show 4 * p = 2 * (2 * p) by omega, pow_mul, Real.sq_sqrt hNpos.le]
      rw [h4]
    simp_rw [hnorm]
    rw [integral_const_mul]
    have hle := (rowCol_col_eval_stats (μ := μ) i y k).2.2.1 (4 * p)
      ((hlp _).integrable_norm_pow (by omega))
    calc (N : ℝ) ^ (2 * p) * ∫ w, ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) k i‖ ^ (4 * p)
            ∂rowColInMeasure μ i
        ≤ (N : ℝ) ^ (2 * p) * (M * (N : ℝ)⁻¹ ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (hle.trans (hmom _)) (by positivity)
      _ = M := by
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow, mul_one]
  have hX_var (k : Fin N) (hk : k ∉ insert i T) :
      ∫ w, ‖X k w‖ ^ 2 ∂rowColInMeasure μ i =
        (N : ℝ) * ∫ c : ℂ, ‖c‖ ^ 2 ∂μ (upperPair i k) := by
    have hki : k ≠ i := fun h ↦ hk (h ▸ Finset.mem_insert_self i T)
    have hnorm (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        ‖X k w‖ ^ 2 = (N : ℝ) * ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) k i‖ ^ 2 := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hNpos.le]
    simp_rw [hnorm]
    rw [integral_const_mul,
      (rowCol_col_eval_stats (μ := μ) i y k).2.2.2 hki
        ((hlp2 _).integrable_norm_pow two_ne_zero),
      upperPair_symm]
  have hfluct_eq (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
      rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹)
          ((rowColEquiv N i).symm (w, y)) =
        hermOfUpper ((rowColEquiv N i).symm (w, y)) i i -
          centeredQuadForm (rowColInMeasure μ i) B X w := by
    rw [rowColFluct_inv_minorResEntry_self_eq hmean hlp2 hz hi]
    congr 1
    rw [centeredQuadForm_def, randomQuadForm_def]
    have hG_eq (k l : Fin N) :
        minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z (insert i T) k l =
          minorResEntry (hermOfUpper x) z (insert i T) k l :=
      indepOfRowCol_eq_of_snd_eq
        (indepOfRowCol_minorResEntry z (Finset.mem_insert_self i T) k l) w
    simp_rw [hG_eq]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ insert i T)))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ∉ insert i T := (Finset.mem_filter.mp hk).2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ insert i T)))]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl' : l ∉ insert i T := (Finset.mem_filter.mp hl).2
          have hBkl : B k l = (N : ℂ)⁻¹ * minorResEntry (hermOfUpper x) z (insert i T) k l := by
            dsimp only [B]; split_ifs <;> tauto
          rw [hBkl]
          dsimp only [X]
          rw [star_mul']
          have hsq : star ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
          have hinvN : (N : ℂ)⁻¹ * (N : ℂ) = 1 := inv_mul_cancel₀ hNne
          calc star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) *
                  minorResEntry (hermOfUpper x) z (insert i T) k l *
                  hermOfUpper ((rowColEquiv N i).symm (w, y)) l i
              = star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) *
                  (N : ℂ)⁻¹ * (N : ℂ) *
                  minorResEntry (hermOfUpper x) z (insert i T) k l *
                  hermOfUpper ((rowColEquiv N i).symm (w, y)) l i := by
                linear_combination -(star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) *
                  minorResEntry (hermOfUpper x) z (insert i T) k l *
                  hermOfUpper ((rowColEquiv N i).symm (w, y)) l i) * hinvN
            _ = _ := by
                linear_combination -(star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) *
                  (N : ℂ)⁻¹ * minorResEntry (hermOfUpper x) z (insert i T) k l *
                  hermOfUpper ((rowColEquiv N i).symm (w, y)) l i) * hsq
        · intro l _ hl
          have hl' : ¬ l ∉ insert i T := fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hBkl : B k l = 0 := by dsimp only [B]; split_ifs <;> tauto
          rw [hBkl, mul_zero, zero_mul]
      · intro k _ hk
        have hk' : ¬ k ∉ insert i T := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hBkl : B k l = 0 := by dsimp only [B]; split_ifs <;> tauto
        rw [hBkl, mul_zero, zero_mul]
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ insert i T)))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ∉ insert i T := (Finset.mem_filter.mp hk).2
        have hBkk : B k k = (N : ℂ)⁻¹ * minorResEntry (hermOfUpper x) z (insert i T) k k := by
          dsimp only [B]; split_ifs <;> tauto
        rw [hBkk, hX_var k hk', Complex.ofReal_mul, Complex.ofReal_natCast]
        field_simp [hNne]
      · intro k _ hk
        have hk' : ¬ k ∉ insert i T := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hBkk : B k k = 0 := by dsimp only [B]; split_ifs <;> tauto
        rw [hBkk, mul_zero]
  have hquad := integral_norm_centeredQuadForm_pow_le hp hM hX_ind hX_mean hX_lp hX_mom4 B
  have hB_sq : ∑ k : Fin N, ∑ l : Fin N, ‖B k l‖ ^ 2 =
      (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
        (minorResEntry (hermOfUpper x) z (insert i T) k k).im) / ((N : ℝ) ^ 2 * z.im) := by
    have hward := sum_sum_norm_minorResEntry_sq (isHermitian_hermOfUpper x) hz (insert i T)
    have hnorm_B (k l : Fin N) : ‖B k l‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ‖minorResEntry (hermOfUpper x) z (insert i T) k l‖ ^ 2 := by
      by_cases hkl : k ∉ insert i T ∧ l ∉ insert i T
      · have hBkl : B k l = (N : ℂ)⁻¹ * minorResEntry (hermOfUpper x) z (insert i T) k l := by
          dsimp only [B]; split_ifs; rfl
        rw [hBkl, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      · have hBkl : B k l = 0 := by dsimp only [B]; split_ifs; rfl
        rw [hBkl, norm_zero, zero_pow two_ne_zero]
        by_cases hk : k ∈ insert i T
        · simp [minorResEntry_of_mem_left _ _ hk]
        · have hl : l ∈ insert i T := by tauto
          simp [minorResEntry_of_mem_right _ _ _ hl]
    have hsum_im : ∑ b : Fin N, (minorResEntry (hermOfUpper x) z (insert i T) b b).im =
        ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          (minorResEntry (hermOfUpper x) z (insert i T) k k).im := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
      have hb' : b ∈ insert i T :=
        not_not.mp fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [minorResEntry_of_mem_left _ _ hb']
    simp_rw [hnorm_B, ← Finset.mul_sum]
    rw [hward, hsum_im]
    ring
  have hdiag_mom : ∫ w, ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p)
      ∂rowColInMeasure μ i ≤ (1 + M) * (N : ℝ)⁻¹ ^ p := by
    have hX2p : ∫ w, ‖X i w‖ ^ (2 * p) ∂rowColInMeasure μ i ≤ 1 + M := by
      have hle_pt (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
          ‖X i w‖ ^ (2 * p) ≤ 1 + ‖X i w‖ ^ (4 * p) := by
        by_cases h1 : ‖X i w‖ ≤ 1
        · have : ‖X i w‖ ^ (2 * p) ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
          linarith [pow_nonneg (norm_nonneg (X i w)) (4 * p)]
        · push Not at h1
          have : ‖X i w‖ ^ (2 * p) ≤ ‖X i w‖ ^ (4 * p) :=
            pow_le_pow_right₀ h1.le (by omega)
          linarith
      have hlp2p := (hX_lp i).mono_exponent
        (by norm_cast; omega : ((2 * p : ℕ) : ℝ≥0∞) ≤ (4 * p : ℕ))
      calc ∫ w, ‖X i w‖ ^ (2 * p) ∂rowColInMeasure μ i
          ≤ ∫ w, (1 + ‖X i w‖ ^ (4 * p)) ∂rowColInMeasure μ i :=
            integral_mono (hlp2p.integrable_norm_pow (by omega))
              ((integrable_const 1).add ((hX_lp i).integrable_norm_pow (by omega))) hle_pt
        _ = 1 + ∫ w, ‖X i w‖ ^ (4 * p) ∂rowColInMeasure μ i := by
            rw [integral_add (integrable_const 1) ((hX_lp i).integrable_norm_pow (by omega)),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ 1 + M := by linarith [hX_mom4 i]
    have hscale (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p) =
          (N : ℝ)⁻¹ ^ p * ‖X i w‖ ^ (2 * p) := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_mul, Real.sq_sqrt hNpos.le]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
    simp_rw [hscale]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hX2p (by positivity)
  have hdiag_int : Integrable (fun w ↦ ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p))
      (rowColInMeasure μ i) :=
    ((rowCol_col_eval_stats (μ := μ) i y i).2.1 (2 * p)
      ((hlp _).mono_exponent (by norm_cast; omega))).integrable_norm_pow (by omega)
  have hquad_meas_int := integrable_norm_centeredQuadForm_pow hp B hX_lp
  have hquad_int : Integrable (fun w ↦ ‖centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p))
      (rowColInMeasure μ i) := hquad_meas_int.2
  have hpt (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
      ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i -
          centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p) ≤
        2 ^ (2 * p) * (‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p) +
          ‖centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p)) :=
    norm_sub_pow_le_two_pow (2 * p)
  have hlhs_int : Integrable (fun w ↦
      ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i -
        centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p)) (rowColInMeasure μ i) := by
    have hdiag_aesm : AEStronglyMeasurable
        (fun w ↦ hermOfUpper ((rowColEquiv N i).symm (w, y)) i i) (rowColInMeasure μ i) :=
      ((measurable_hermOfUpper_apply i i).comp
        ((rowColEquiv N i).symm.measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    exact ((hdiag_int.add hquad_int).const_mul _).mono'
      ((hdiag_aesm.sub hquad_meas_int.1).norm.pow (2 * p))
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt w)
  set A_im : ℝ := (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
      (minorResEntry (hermOfUpper x) z (insert i T) k k).im) / ((N : ℝ) ^ 2 * z.im)
  have hA_nn : 0 ≤ A_im := by
    rw [← hB_sq]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle1 : (N : ℝ)⁻¹ ^ p ≤ ((N : ℝ)⁻¹ + A_im) ^ p :=
    pow_le_pow_left₀ (by positivity) (by linarith) p
  have hle2 : A_im ^ p ≤ ((N : ℝ)⁻¹ + A_im) ^ p :=
    pow_le_pow_left₀ hA_nn (by linarith [inv_nonneg.mpr hNpos.le]) p
  change ∫ w, ‖rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹)
    ((rowColEquiv N i).symm (w, y))‖ ^ (2 * p) ∂rowColInMeasure μ i ≤ _
  simp_rw [hfluct_eq]
  rw [hB_sq] at hquad
  calc ∫ w, ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i -
          centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p) ∂rowColInMeasure μ i
      ≤ ∫ w, 2 ^ (2 * p) * (‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p) +
          ‖centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p)) ∂rowColInMeasure μ i :=
        integral_mono hlhs_int ((hdiag_int.add hquad_int).const_mul _) hpt
    _ = 2 ^ (2 * p) * (∫ w, ‖hermOfUpper ((rowColEquiv N i).symm (w, y)) i i‖ ^ (2 * p)
          ∂rowColInMeasure μ i +
        ∫ w, ‖centeredQuadForm (rowColInMeasure μ i) B X w‖ ^ (2 * p) ∂rowColInMeasure μ i) := by
        rw [integral_const_mul, integral_add hdiag_int hquad_int]
    _ ≤ 2 ^ (2 * p) * ((1 + M) * (N : ℝ)⁻¹ ^ p + centeredQuadFormMomentConst p M * A_im ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiag_mom hquad) (by positivity)
    _ ≤ 2 ^ (2 * p) * ((1 + M) * ((N : ℝ)⁻¹ + A_im) ^ p +
          centeredQuadFormMomentConst p M * ((N : ℝ)⁻¹ + A_im) ^ p) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hle1 (by linarith))
            (mul_le_mul_of_nonneg_left hle2 (centeredQuadFormMomentConst_nonneg p hM)))
          (by positivity)
    _ = fluctMomentConst p M * ((N : ℝ)⁻¹ + A_im) ^ p := by rw [fluctMomentConst_def]; ring

end ConditionalMoments

/-! ### Worst-case `L^{2p}` bound on `(G^{(T)}_{aa})⁻¹` and global Markov tail bounds -/

section GlobalBounds

variable {N : ℕ}

private lemma measureReal_le_integral_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    {S : Set α} (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) (hbound : ∀ x ∈ S, c ≤ g x) :
    μ.real S ≤ (∫ x, g x ∂μ) / c := by
  rw [le_div_iff₀ hc]
  calc μ.real S * c = c * μ.real S := mul_comm _ _
    _ = ∫ _x in S, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in S, g x ∂μ :=
        setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn hS hbound
    _ ≤ ∫ x, g x ∂μ := setIntegral_le_integral hg_int (ae_of_all _ hg_nn)

private lemma coord_norm_pow_integrable_and_integral {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {m : ℕ} (hm : m ≠ 0)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) (m : ℝ≥0∞) (μ q)) (q : UpperIdx N) :
    Integrable (fun x : UpperIdx N → ℂ ↦ ‖x q‖ ^ m) (Measure.pi μ) ∧
      ∫ x : UpperIdx N → ℂ, ‖x q‖ ^ m ∂Measure.pi μ = ∫ c : ℂ, ‖c‖ ^ m ∂μ q := by
  have heval := measurePreserving_eval μ q
  have hint_m : Integrable (fun c : ℂ ↦ ‖c‖ ^ m) (μ q) := (hlp q).integrable_norm_pow hm
  have hint : Integrable (fun x : UpperIdx N → ℂ ↦ ‖x q‖ ^ m) (Measure.pi μ) :=
    (integrable_map_measure (by rw [heval.map_eq]; exact hint_m.aestronglyMeasurable)
      (measurable_pi_apply q).aemeasurable).mp (by rwa [heval.map_eq])
  have heq : ∫ x : UpperIdx N → ℂ, ‖x q‖ ^ m ∂Measure.pi μ = ∫ c : ℂ, ‖c‖ ^ m ∂μ q := by
    have h := integral_map (f := fun c : ℂ ↦ ‖c‖ ^ m) (measurable_pi_apply q).aemeasurable
      (by
        rw [heval.map_eq]
        exact ((continuous_norm : Continuous fun c : ℂ ↦ ‖c‖).pow m).aestronglyMeasurable)
    rw [heval.map_eq] at h
    exact h.symm
  exact ⟨hint, heq⟩

/-- **Uniform `L^{2p}` bound on `(G^{(T)}_{aa})⁻¹`** on the product space `Measure.pi μ`. -/
theorem integral_norm_inv_minorResEntry_self_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((4 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (4 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ (2 * p))
    {z : ℂ} (hz : 0 < z.im) {T : Finset (Fin N)} {a : Fin N} (ha : a ∉ T) :
    Integrable (fun x ↦ ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p)) (Measure.pi μ) ∧
      ∫ x, ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p) ∂Measure.pi μ ≤
        3 ^ (2 * p) * ((1 + M) + ‖z‖ ^ (2 * p) + z.im⁻¹ ^ (2 * p) * M) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmom_coord (k : Fin N) :
      Integrable (fun x : UpperIdx N → ℂ ↦ ‖x (upperPair k a)‖ ^ (4 * p)) (Measure.pi μ) ∧
        ∫ x : UpperIdx N → ℂ, ‖x (upperPair k a)‖ ^ (4 * p) ∂Measure.pi μ ≤
          M * (N : ℝ)⁻¹ ^ (2 * p) := by
    have hc := coord_norm_pow_integrable_and_integral (μ := μ) (m := 4 * p) (by omega) hlp
      (upperPair k a)
    exact ⟨hc.1, hc.2.trans_le (hmom _)⟩
  have hdom_pt (x : UpperIdx N → ℂ) :
      ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p) ≤
        3 ^ (2 * p) * ((1 + ‖x (upperPair a a)‖ ^ (4 * p)) + ‖z‖ ^ (2 * p) +
          z.im⁻¹ ^ (2 * p) *
            ((N : ℝ) ^ (2 * p - 1) * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p))) := by
    have hdet := norm_inv_minorResEntry_self_le (isHermitian_hermOfUpper x) hz ha
    have h1 : ‖hermOfUpper x a a‖ ≤ ‖x (upperPair a a)‖ := norm_hermOfUpper_apply_le x a a
    have h2 : ∑ k : Fin N, ‖hermOfUpper x k a‖ ^ 2 ≤ ∑ k : Fin N, ‖x (upperPair k a)‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_hermOfUpper_apply_le x k a) 2
    set u := ‖x (upperPair a a)‖
    set v := ‖z‖
    set w := z.im⁻¹ * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ 2
    have hle : ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ≤ u + v + w :=
      hdet.trans (by linarith [mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hz.le)])
    have hcube :
        (u + v + w) ^ (2 * p) ≤ 3 ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p) + w ^ (2 * p)) := by
      set m := max (max u v) w
      have hu : u ≤ m := le_trans (le_max_left u v) (le_max_left _ w)
      have hv : v ≤ m := le_trans (le_max_right u v) (le_max_left _ w)
      have hw : w ≤ m := le_max_right _ w
      have hle3 : (u + v + w) ^ (2 * p) ≤ (3 * m) ^ (2 * p) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hm_pow : m ^ (2 * p) ≤ u ^ (2 * p) + v ^ (2 * p) + w ^ (2 * p) := by
        rcases max_choice (max u v) w with hmax | hmax
        · rcases max_choice u v with hmax' | hmax'
          · rw [show m = u from hmax.trans hmax']
            linarith [pow_nonneg (norm_nonneg z) (2 * p),
              pow_nonneg (by positivity : 0 ≤ w) (2 * p)]
          · rw [show m = v from hmax.trans hmax']
            linarith [pow_nonneg (norm_nonneg (x (upperPair a a))) (2 * p),
              pow_nonneg (by positivity : 0 ≤ w) (2 * p)]
        · rw [show m = w from hmax]
          linarith [pow_nonneg (norm_nonneg (x (upperPair a a))) (2 * p),
            pow_nonneg (norm_nonneg z) (2 * p)]
      calc (u + v + w) ^ (2 * p) ≤ (3 * m) ^ (2 * p) := hle3
        _ = 3 ^ (2 * p) * m ^ (2 * p) := mul_pow _ _ _
        _ ≤ 3 ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p) + w ^ (2 * p)) :=
            mul_le_mul_of_nonneg_left hm_pow (by positivity)
    have hu_pow : u ^ (2 * p) ≤ 1 + u ^ (4 * p) := by
      by_cases h : u ≤ 1
      · linarith [pow_le_one₀ (n := 2 * p) (norm_nonneg (x (upperPair a a))) h,
          pow_nonneg (norm_nonneg (x (upperPair a a))) (4 * p)]
      · push Not at h
        linarith [pow_le_pow_right₀ h.le (by omega : 2 * p ≤ 4 * p)]
    have hw_pow : w ^ (2 * p) ≤ z.im⁻¹ ^ (2 * p) *
        ((N : ℝ) ^ (2 * p - 1) * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p)) := by
      rw [show w = z.im⁻¹ * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ 2 from rfl, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hjens := pow_sum_le_card_mul_sum_pow
        (s := (Finset.univ : Finset (Fin N))) (f := fun k ↦ ‖x (upperPair k a)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (2 * p - 1)
      have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
      have hsucc : 2 * p - 1 + 1 = 2 * p := by omega
      rw [hcard, hsucc] at hjens
      convert hjens using 2
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]; congr 1; omega
    exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans
      (hcube.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have hdom_int : Integrable (fun x : UpperIdx N → ℂ ↦
      3 ^ (2 * p) * ((1 + ‖x (upperPair a a)‖ ^ (4 * p)) + ‖z‖ ^ (2 * p) +
        z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p))))
      (Measure.pi μ) := by
    refine (((integrable_const 1).add (hmom_coord a).1).add (integrable_const _)).add
      (((integrable_finsetSum _ fun k _ ↦ (hmom_coord k).1).const_mul _).const_mul _)
        |>.const_mul _
  have hlhs_meas : Measurable (fun x : UpperIdx N → ℂ ↦
      ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p)) :=
    ((measurable_minorResEntry_hermOfUpper z T a a).inv).norm.pow_const (2 * p)
  have hlhs_int : Integrable (fun x ↦ ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p))
      (Measure.pi μ) :=
    hdom_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hdom_pt x)
  have hsum_int : ∫ x : UpperIdx N → ℂ, ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p)
      ∂Measure.pi μ ≤ (N : ℝ) * (M * (N : ℝ)⁻¹ ^ (2 * p)) := by
    rw [integral_finsetSum _ fun k _ ↦ (hmom_coord k).1]
    calc ∑ k : Fin N, ∫ x : UpperIdx N → ℂ, ‖x (upperPair k a)‖ ^ (4 * p) ∂Measure.pi μ
        ≤ ∑ _k : Fin N, (M * (N : ℝ)⁻¹ ^ (2 * p)) :=
          Finset.sum_le_sum fun k _ ↦ (hmom_coord k).2
      _ = (N : ℝ) * (M * (N : ℝ)⁻¹ ^ (2 * p)) := by simp
  have hN_cancel : (N : ℝ) ^ (2 * p - 1) * ((N : ℝ) * (M * (N : ℝ)⁻¹ ^ (2 * p))) = M := by
    have hpow : (N : ℝ) ^ (2 * p - 1) * (N : ℝ) = (N : ℝ) ^ (2 * p) := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * p), pow_succ]
    rw [← mul_assoc, hpow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow, mul_one]
  have hNinv_le1 : (N : ℝ)⁻¹ ^ (2 * p) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN))
  have hdom_eval : ∫ x : UpperIdx N → ℂ,
      ((1 + ‖x (upperPair a a)‖ ^ (4 * p)) + ‖z‖ ^ (2 * p) +
        z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p)))
      ∂Measure.pi μ =
      (1 + ∫ x, ‖x (upperPair a a)‖ ^ (4 * p) ∂Measure.pi μ) + ‖z‖ ^ (2 * p) +
        z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) *
          ∫ x, ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p) ∂Measure.pi μ) := by
    have h1 : Integrable (fun x : UpperIdx N → ℂ ↦ 1 + ‖x (upperPair a a)‖ ^ (4 * p))
        (Measure.pi μ) := (integrable_const 1).add (hmom_coord a).1
    have h2 : Integrable (fun x : UpperIdx N → ℂ ↦ (1 + ‖x (upperPair a a)‖ ^ (4 * p)) +
        ‖z‖ ^ (2 * p)) (Measure.pi μ) := h1.add (integrable_const _)
    have h3 : Integrable (fun x : UpperIdx N → ℂ ↦ z.im⁻¹ ^ (2 * p) *
        ((N : ℝ) ^ (2 * p - 1) * ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p))) (Measure.pi μ) :=
      ((integrable_finsetSum _ fun k _ ↦ (hmom_coord k).1).const_mul _).const_mul _
    rw [integral_add h2 h3, integral_add h1 (integrable_const _),
      integral_add (integrable_const 1) (hmom_coord a).1,
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, one_mul, integral_const_mul, integral_const_mul]
  have hle : ∫ x, ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p) ∂Measure.pi μ ≤
      3 ^ (2 * p) * ((1 + M) + ‖z‖ ^ (2 * p) + z.im⁻¹ ^ (2 * p) * M) := by
    calc ∫ x, ‖(minorResEntry (hermOfUpper x) z T a a)⁻¹‖ ^ (2 * p) ∂Measure.pi μ
        ≤ ∫ x, 3 ^ (2 * p) * ((1 + ‖x (upperPair a a)‖ ^ (4 * p)) + ‖z‖ ^ (2 * p) +
            z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) *
              ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p))) ∂Measure.pi μ :=
          integral_mono hlhs_int hdom_int hdom_pt
      _ = 3 ^ (2 * p) * ((1 + ∫ x, ‖x (upperPair a a)‖ ^ (4 * p) ∂Measure.pi μ) +
            ‖z‖ ^ (2 * p) + z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) *
              ∫ x, ∑ k : Fin N, ‖x (upperPair k a)‖ ^ (4 * p) ∂Measure.pi μ)) := by
          rw [integral_const_mul, hdom_eval]
      _ ≤ 3 ^ (2 * p) * ((1 + M * (N : ℝ)⁻¹ ^ (2 * p)) + ‖z‖ ^ (2 * p) +
            z.im⁻¹ ^ (2 * p) * ((N : ℝ) ^ (2 * p - 1) *
              ((N : ℝ) * (M * (N : ℝ)⁻¹ ^ (2 * p))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := (hmom_coord a).2
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_int (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 * p - 1)))
            (by positivity : (0 : ℝ) ≤ z.im⁻¹ ^ (2 * p))
          linarith
      _ ≤ 3 ^ (2 * p) * ((1 + M) + ‖z‖ ^ (2 * p) + z.im⁻¹ ^ (2 * p) * M) := by
          rw [hN_cancel]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  exact ⟨hlhs_int, hle⟩

/-- **Global Markov tail bound for diagonal matrix entries `H_{ii}`**. -/
theorem measureReal_gt_diag_entry_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (_hM : 0 ≤ M)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((2 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (2 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ p)
    (i : Fin N) {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ).real {x | t < ‖hermOfUpper x i i‖} ≤
      M * (N : ℝ)⁻¹ ^ p / t ^ (2 * p) := by
  have hc := coord_norm_pow_integrable_and_integral (μ := μ) (m := 2 * p) (by omega) hlp
    (upperPair i i)
  have hS : MeasurableSet {x : UpperIdx N → ℂ | t < ‖hermOfUpper x i i‖} :=
    measurableSet_lt measurable_const (measurable_hermOfUpper_apply i i).norm
  have hmk := measureReal_le_integral_div (μ := Measure.pi μ)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) hc.1 hS (pow_pos ht (2 * p))
    (fun x hx ↦ pow_le_pow_left₀ ht.le ((le_of_lt hx).trans (norm_hermOfUpper_apply_le x i i)) _)
  exact hmk.trans (div_le_div_of_nonneg_right (hc.2.trans_le (hmom _)) (by positivity))

/-- **Global Markov tail bound for row-`i` off-diagonal resolvent linear forms** restricted to the
event `{Im G^{(insert i T)}_{jj} ≤ A_bd}`. -/
theorem measureReal_gt_rowCol_linear_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ q, ∫ z : ℂ, z ∂μ q = 0)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((2 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (2 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ p)
    {z : ℂ} (hz : 0 < z.im) {T : Finset (Fin N)} {i j : Fin N}
    (hj : j ∉ insert i T) {A_bd t : ℝ} (hA : 0 ≤ A_bd) (ht : 0 < t) :
    (Measure.pi μ).real {x |
        (minorResEntry (hermOfUpper x) z (insert i T) j j).im ≤ A_bd ∧
        t < ‖∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          hermOfUpper x i k * minorResEntry (hermOfUpper x) z (insert i T) k j‖} ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) *
        (A_bd / ((N : ℝ) * z.im)) ^ p / t ^ (2 * p) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let S_idx := Finset.univ.filter (· ∉ insert i T)
  let E_good : Set (UpperIdx N → ℂ) :=
    {x | (minorResEntry (hermOfUpper x) z (insert i T) j j).im ≤ A_bd}
  let L (x : UpperIdx N → ℂ) : ℂ :=
    ∑ k ∈ S_idx, hermOfUpper x i k * minorResEntry (hermOfUpper x) z (insert i T) k j
  let g (x : UpperIdx N → ℂ) : ℝ := if x ∈ E_good then ‖L x‖ ^ (2 * p) else 0
  have hE_meas : MeasurableSet E_good :=
    measurableSet_le (Complex.continuous_im.measurable.comp
      (measurable_minorResEntry_hermOfUpper z (insert i T) j j)) measurable_const
  have hL_meas : Measurable L :=
    Finset.measurable_sum S_idx fun k _ ↦
      (measurable_hermOfUpper_apply i k).mul
        (measurable_minorResEntry_hermOfUpper z (insert i T) k j)
  have hg_meas : Measurable g :=
    Measurable.ite hE_meas (hL_meas.norm.pow_const (2 * p)) measurable_const
  have hmpe := measurePreserving_rowColEquiv μ i
  let G (u : ({q : UpperIdx N // rowColPred i q} → ℂ) ×
      ({q : UpperIdx N // ¬ rowColPred i q} → ℂ)) : ℝ := g ((rowColEquiv N i).symm u)
  have hinner (y : {q : UpperIdx N // ¬ rowColPred i q} → ℂ) :
      Integrable (fun w ↦ G (w, y)) (rowColInMeasure μ i) ∧
      ∫ w, G (w, y) ∂rowColInMeasure μ i ≤
        ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (A_bd / ((N : ℝ) * z.im)) ^ p := by
    let x0 : UpperIdx N → ℂ := (rowColEquiv N i).symm (0, y)
    have hG_eq_all (k : Fin N) (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z (insert i T) k j =
          minorResEntry (hermOfUpper x0) z (insert i T) k j :=
      indepOfRowCol_minorResEntry z (Finset.mem_insert_self i T) k j _ _ fun q hq ↦ by
        dsimp only [x0]
        rw [rowColEquiv_symm_apply_of_not_pred i w y q hq,
          rowColEquiv_symm_apply_of_not_pred i 0 y q hq]
    have hE_iff (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        (rowColEquiv N i).symm (w, y) ∈ E_good ↔ x0 ∈ E_good := by
      simp only [E_good, Set.mem_ofPred_eq, hG_eq_all j w]
    by_cases hx0 : x0 ∈ E_good
    · have hGw (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
          G (w, y) = ‖∑ k ∈ S_idx, hermOfUpper ((rowColEquiv N i).symm (w, y)) i k *
            minorResEntry (hermOfUpper x0) z (insert i T) k j‖ ^ (2 * p) := by
        simp only [G, g, hE_iff w, hx0, ↓reduceIte, L]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hG_eq_all k w]
      have hint_w : Integrable (fun w ↦ G (w, y)) (rowColInMeasure μ i) := by
        simp_rw [hGw]
        have hlp_sum : MemLp (fun w ↦ ∑ k ∈ S_idx,
            hermOfUpper ((rowColEquiv N i).symm (w, y)) i k *
              minorResEntry (hermOfUpper x0) z (insert i T) k j)
            ((2 * p : ℕ) : ℝ≥0∞) (rowColInMeasure μ i) :=
          memLp_finsetSum S_idx fun k _ ↦ by
            have hstar := ((rowCol_col_eval_stats (μ := μ) i y k).2.1 (2 * p) (hlp _)).star
            have hmul_eq : (fun w ↦ hermOfUpper ((rowColEquiv N i).symm (w, y)) i k *
                minorResEntry (hermOfUpper x0) z (insert i T) k j) =
                fun w ↦ star (hermOfUpper ((rowColEquiv N i).symm (w, y)) k i) *
                  minorResEntry (hermOfUpper x0) z (insert i T) k j :=
              funext fun w ↦ by rw [hermOfUpper_rowCol_row i w y k]
            rw [hmul_eq]; exact hstar.mul_const _
        exact hlp_sum.integrable_norm_pow (by omega)
      have hlin := rowColExp_norm_linear_pow_le hp hM hN hmean hlp hmom i S_idx
        (fun k ↦ minorResEntry (hermOfUpper x0) z (insert i T) k j) x0
      have hx0_snd : (rowColEquiv N i x0).2 = y := by simp [x0]
      rw [hx0_snd] at hlin
      have hward := sum_norm_minorResEntry_sq_col (isHermitian_hermOfUpper x0) hz (insert i T) hj
      have hsub_le : ∑ k ∈ S_idx, ‖minorResEntry (hermOfUpper x0) z (insert i T) k j‖ ^ 2 ≤
          ∑ k : Fin N, ‖minorResEntry (hermOfUpper x0) z (insert i T) k j‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hle_A : (N : ℝ)⁻¹ * ∑ k ∈ S_idx,
          ‖minorResEntry (hermOfUpper x0) z (insert i T) k j‖ ^ 2 ≤ A_bd / ((N : ℝ) * z.im) := by
        calc (N : ℝ)⁻¹ * ∑ k ∈ S_idx, ‖minorResEntry (hermOfUpper x0) z (insert i T) k j‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ((minorResEntry (hermOfUpper x0) z (insert i T) j j).im / z.im) := by
              rw [← hward]
              exact mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hNpos.le)
          _ = (minorResEntry (hermOfUpper x0) z (insert i T) j j).im / ((N : ℝ) * z.im) := by
              ring
          _ ≤ A_bd / ((N : ℝ) * z.im) := div_le_div_of_nonneg_right hx0 (by positivity)
      refine ⟨hint_w, ?_⟩
      simp_rw [hGw]
      exact hlin.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hle_A p) (by positivity))
    · have hG0 : (fun w ↦ G (w, y)) = fun _ ↦ 0 :=
        funext fun w ↦ by simp [G, g, hE_iff w, hx0]
      rw [hG0]
      exact ⟨integrable_const 0, by simp only [integral_zero]; positivity⟩
  have hG_int : Integrable G ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) := by
    have hG_aesm : AEStronglyMeasurable G ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
      (hg_meas.comp (rowColEquiv N i).symm.measurable).aestronglyMeasurable
    refine (integrable_prod_iff' hG_aesm).mpr ⟨ae_of_all _ fun y ↦ (hinner y).1, ?_⟩
    have hsm : StronglyMeasurable
        (Function.uncurry fun (w : {q : UpperIdx N // rowColPred i q} → ℂ)
          (y : {q : UpperIdx N // ¬ rowColPred i q} → ℂ) ↦ ‖G (w, y)‖) :=
      (hg_meas.norm.comp (rowColEquiv N i).symm.measurable).stronglyMeasurable
    set Cbd : ℝ := ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (A_bd / ((N : ℝ) * z.im)) ^ p
    refine (integrable_const Cbd).mono' hsm.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hnn (w : {q : UpperIdx N // rowColPred i q} → ℂ) : ‖G (w, y)‖ = G (w, y) :=
      Real.norm_of_nonneg (by dsimp only [G, g]; split_ifs <;> positivity)
    simp_rw [hnn]
    rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ by
      dsimp only [G, g]; split_ifs <;> positivity)]
    exact (hinner y).2
  have hg_int : Integrable g (Measure.pi μ) := by
    have hcomp : g = G ∘ (rowColEquiv N i) := funext fun x ↦ by simp [G]
    rw [hcomp]
    exact (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mpr hG_int
  have hg_le : ∫ x, g x ∂Measure.pi μ ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (A_bd / ((N : ℝ) * z.im)) ^ p := by
    have heq : g = fun x ↦ G (rowColEquiv N i x) := funext fun x ↦ by simp [G]
    rw [heq, hmpe.integral_comp' G, integral_prod_symm G hG_int]
    calc ∫ y, ∫ w, G (w, y) ∂rowColInMeasure μ i ∂rowColOutMeasure μ i
        ≤ ∫ _y, ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) *
            (A_bd / ((N : ℝ) * z.im)) ^ p ∂rowColOutMeasure μ i :=
          integral_mono hG_int.integral_prod_right (integrable_const _) fun y ↦ (hinner y).2
      _ = ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (A_bd / ((N : ℝ) * z.im)) ^ p := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hS : MeasurableSet {x : UpperIdx N → ℂ | x ∈ E_good ∧ t < ‖L x‖} :=
    hE_meas.inter (measurableSet_lt measurable_const hL_meas.norm)
  have hmk := measureReal_le_integral_div (μ := Measure.pi μ)
    (fun x ↦ by dsimp only [g]; split_ifs <;> positivity) hg_int hS (pow_pos ht (2 * p))
    (fun x hx ↦ by
      simp only [g, hx.1, ↓reduceIte]
      exact pow_le_pow_left₀ ht.le (le_of_lt hx.2) _)
  exact hmk.trans (div_le_div_of_nonneg_right hg_le (by positivity))

/-- **Global Markov tail bound for `Q_i ((G^{(T)}_{ii})⁻¹)`** restricted to the event
`{∑_{k ∉ insert i T} Im G^{(insert i T)}_{kk} ≤ N * A_bd}`. -/
theorem measureReal_gt_rowCol_fluct_invDiag_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ q, ∫ z : ℂ, z ∂μ q = 0)
    (hlp : ∀ q, MemLp (id : ℂ → ℂ) ((4 * p : ℕ) : ℝ≥0∞) (μ q))
    (hmom : ∀ q, ∫ z : ℂ, ‖z‖ ^ (4 * p) ∂μ q ≤ M * (N : ℝ)⁻¹ ^ (2 * p))
    {z : ℂ} (hz : 0 < z.im) {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T)
    {A_bd t : ℝ} (hA : 0 ≤ A_bd) (ht : 0 < t) :
    (Measure.pi μ).real {x |
        (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          (minorResEntry (hermOfUpper x) z (insert i T) k k).im) ≤ (N : ℝ) * A_bd ∧
        t < ‖rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹) x‖} ≤
      fluctMomentConst p M * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im)) ^ p / t ^ (2 * p) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let S_idx := Finset.univ.filter (· ∉ insert i T)
  let E_good : Set (UpperIdx N → ℂ) :=
    {x | (∑ k ∈ S_idx, (minorResEntry (hermOfUpper x) z (insert i T) k k).im) ≤ (N : ℝ) * A_bd}
  let Q (x : UpperIdx N → ℂ) : ℂ :=
    rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹) x
  let g (x : UpperIdx N → ℂ) : ℝ := if x ∈ E_good then ‖Q x‖ ^ (2 * p) else 0
  have hE_meas : MeasurableSet E_good :=
    measurableSet_le (Finset.measurable_sum S_idx fun k _ ↦
      Complex.continuous_im.measurable.comp
        (measurable_minorResEntry_hermOfUpper z (insert i T) k k)) measurable_const
  have hQ_sm : StronglyMeasurable Q :=
    stronglyMeasurable_rowColFluct μ i
      ((measurable_minorResEntry_hermOfUpper z T i i).inv).stronglyMeasurable
  have hg_sm : StronglyMeasurable g :=
    (hQ_sm.norm.pow (2 * p)).piecewise hE_meas stronglyMeasurable_const
  have hmpe := measurePreserving_rowColEquiv μ i
  let G (u : ({q : UpperIdx N // rowColPred i q} → ℂ) ×
      ({q : UpperIdx N // ¬ rowColPred i q} → ℂ)) : ℝ := g ((rowColEquiv N i).symm u)
  have hQ_int_all : Integrable (fun x ↦ ‖Q x‖ ^ (2 * p)) (Measure.pi μ) :=
    (integral_norm_rowColFluct_pow_le i (by omega : 1 ≤ 2 * p)
      ((measurable_minorResEntry_hermOfUpper z T i i).inv).stronglyMeasurable
      (integral_norm_inv_minorResEntry_self_pow_le hp hM hN hlp hmom hz hi).1).1
  have hg_int : Integrable g (Measure.pi μ) :=
    hQ_int_all.mono' hg_sm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      dsimp only [g]; split_ifs
      · rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      · simp [pow_nonneg (norm_nonneg _) _])
  have hG_int : Integrable G ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by simpa [G, Function.comp_def] using hg_int)
  have hinner_le (y : {q : UpperIdx N // ¬ rowColPred i q} → ℂ) :
      ∫ w, G (w, y) ∂rowColInMeasure μ i ≤
        fluctMomentConst p M * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im)) ^ p := by
    let x0 : UpperIdx N → ℂ := (rowColEquiv N i).symm (0, y)
    have hE_iff (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
        (rowColEquiv N i).symm (w, y) ∈ E_good ↔ x0 ∈ E_good := by
      simp only [E_good, Set.mem_ofPred_eq]
      have hsum_eq : ∑ k ∈ S_idx,
          (minorResEntry (hermOfUpper ((rowColEquiv N i).symm (w, y))) z (insert i T) k k).im =
          ∑ k ∈ S_idx, (minorResEntry (hermOfUpper x0) z (insert i T) k k).im :=
        Finset.sum_congr rfl fun k _ ↦ congrArg Complex.im <|
          indepOfRowCol_minorResEntry z (Finset.mem_insert_self i T) k k _ _ fun q hq ↦ by
            dsimp only [x0]
            rw [rowColEquiv_symm_apply_of_not_pred i w y q hq,
              rowColEquiv_symm_apply_of_not_pred i 0 y q hq]
      rw [hsum_eq]
    by_cases hx0 : x0 ∈ E_good
    · have hGw (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
          G (w, y) = ‖Q ((rowColEquiv N i).symm (w, y))‖ ^ (2 * p) := by
        simp [G, g, hE_iff w, hx0]
      simp_rw [hGw]
      have hbd := rowColExp_norm_fluct_invDiag_pow_le hp hM hN hmean hlp hmom hz hi x0
      have hx0_snd : (rowColEquiv N i x0).2 = y := by simp [x0]
      rw [hx0_snd] at hbd
      have hdiv : (∑ k ∈ S_idx, (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) /
            ((N : ℝ) ^ 2 * z.im) ≤ A_bd / ((N : ℝ) * z.im) := by
        have h1 : (∑ k ∈ S_idx, (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) /
            ((N : ℝ) ^ 2 * z.im) ≤ ((N : ℝ) * A_bd) / ((N : ℝ) ^ 2 * z.im) :=
          div_le_div_of_nonneg_right hx0 (by positivity)
        have h2 : ((N : ℝ) * A_bd) / ((N : ℝ) ^ 2 * z.im) = A_bd / ((N : ℝ) * z.im) := by
          field_simp [hNpos.ne', hz.ne']
        linarith
      have hsum_nn : 0 ≤ (∑ k ∈ S_idx,
          (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) / ((N : ℝ) ^ 2 * z.im) :=
        div_nonneg (Finset.sum_nonneg fun k hk ↦
          (im_minorResEntry_self_pos (isHermitian_hermOfUpper x0) hz
            (Finset.mem_filter.mp hk).2).le) (by positivity)
      exact hbd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) p)
        (fluctMomentConst_nonneg p hM))
    · have hG0 : (fun w ↦ G (w, y)) = fun _ ↦ 0 :=
        funext fun w ↦ by simp [G, g, hE_iff w, hx0]
      rw [hG0, integral_const, smul_zero]
      exact mul_nonneg (fluctMomentConst_nonneg p hM) (by positivity)
  have hg_le : ∫ x, g x ∂Measure.pi μ ≤
      fluctMomentConst p M * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im)) ^ p := by
    have heq : g = fun x ↦ G (rowColEquiv N i x) := funext fun x ↦ by simp [G]
    rw [heq, hmpe.integral_comp' G, integral_prod_symm G hG_int]
    calc ∫ y, ∫ w, G (w, y) ∂rowColInMeasure μ i ∂rowColOutMeasure μ i
        ≤ ∫ _y, fluctMomentConst p M * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im)) ^ p
            ∂rowColOutMeasure μ i :=
          integral_mono hG_int.integral_prod_right (integrable_const _) hinner_le
      _ = fluctMomentConst p M * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im)) ^ p := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hS : MeasurableSet {x : UpperIdx N → ℂ | x ∈ E_good ∧ t < ‖Q x‖} :=
    hE_meas.inter (measurableSet_lt measurable_const hQ_sm.measurable.norm)
  have hmk := measureReal_le_integral_div (μ := Measure.pi μ)
    (fun x ↦ by dsimp only [g]; split_ifs <;> positivity) hg_int hS (pow_pos ht (2 * p))
    (fun x hx ↦ by
      simp only [g, hx.1, ↓reduceIte]
      exact pow_le_pow_left₀ ht.le (le_of_lt hx.2) _)
  exact hmk.trans (div_le_div_of_nonneg_right hg_le (by positivity))

end GlobalBounds

end ProbabilityTheory
