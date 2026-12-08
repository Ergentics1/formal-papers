module

public import PaperLib.Probability.Independence.BorelCantelli
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Paley–Zygmund Inequalities, Indicator-Sum Variance, and Harris–FKG on `setBernoulli`

This module develops second-moment lower-tail bounds on arbitrary probability spaces together with
Harris–FKG correlation inequalities on Mathlib's set-Bernoulli measure `setBer(u, p)`:

1. **Paley–Zygmund inequality and the second-moment method**:
   second-moment positivity, strict and weak Paley–Zygmund lower-tail bounds, variance positivity
   and Cantelli / Chebyshev zero-tail bounds, and exact and upper-bound variance expansions for
   finite sums of event indicators.
2. **Harris–FKG correlation inequalities on `setBernoulli`**:
   monotone pushforward bridge from `ProbabilityTheory.bernoulliHomMeasure`, finite-volume
   functional Harris inequalities for monotone and antitone observables, countable event
   Harris–FKG inequalities in `ℝ` and `ℝ≥0∞`, and finite lower-set intersection bounds.

## Main declarations

- `ProbabilityTheory.integral_sq_pos_of_integral_pos`, `ProbabilityTheory.paley_zygmund_gt`,
  `ProbabilityTheory.paley_zygmund_ge`, `ProbabilityTheory.paley_zygmund_pos`,
  `ProbabilityTheory.paley_zygmund_pos_variance`,
  `ProbabilityTheory.measureReal_eq_zero_le_variance_div`,
  `ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq`,
  `ProbabilityTheory.variance_sum_indicator_one_eq`,
  `ProbabilityTheory.variance_sum_indicator_one_le`: Paley–Zygmund and indicator-sum variance
  bounds.
- `ProbabilityTheory.map_trueSetInter_bernoulliHomMeasure`,
  `ProbabilityTheory.integral_mul_ge_setBernoulli_of_monotone`,
  `ProbabilityTheory.integral_mul_ge_setBernoulli_of_antitone`,
  `ProbabilityTheory.integral_mul_le_setBernoulli_of_monotone_of_antitone`,
  `ProbabilityTheory.setBernoulli_real_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.setBernoulli_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.setBernoulli_real_mul_le_inter_of_isLowerSet`,
  `ProbabilityTheory.setBernoulli_mul_le_inter_of_isLowerSet`,
  `ProbabilityTheory.setBernoulli_real_inter_le_mul_of_isUpperSet_of_isLowerSet`,
  `ProbabilityTheory.setBernoulli_inter_le_mul_of_isUpperSet_of_isLowerSet`,
  `ProbabilityTheory.prod_le_setBernoulli_real_biInter_of_isLowerSet`: Harris–FKG correlation
  inequalities on `setBer(u, p)`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Paley–Zygmund inequality and the second-moment method -/

section PaleyZygmund

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma cauchy_schwarz_indicator {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {S : Set Ω} (hS : MeasurableSet S) :
    (∫ ω, S.indicator Y ω ∂P) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂P) * P.real S := by
  set b := P.real S
  by_cases hb : b = 0
  · have hS0 : P S = 0 := (measureReal_eq_zero_iff (measure_ne_top P S)).mp hb
    rw [integral_indicator hS, setIntegral_measure_zero Y hS0, hb]; norm_num
  · have hb_pos : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
    set a := ∫ ω, S.indicator Y ω ∂P
    let u : Ω → ℝ := S.indicator (1 : Ω → ℝ)
    have hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
    have hSY_sq : Integrable (fun ω ↦ S.indicator (fun x ↦ Y x ^ 2) ω) P := hY_sq.indicator hS
    have h1 : Integrable (fun ω ↦ b ^ 2 * S.indicator (fun x ↦ Y x ^ 2) ω) P :=
      hSY_sq.const_mul (b ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * a * b * S.indicator Y ω) P :=
      ((hY.integrable one_le_two).indicator hS).const_mul (2 * a * b)
    have h3 : Integrable (fun ω ↦ a ^ 2 * u ω) P :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul (a ^ 2)
    have h_ident : (fun ω ↦ u ω * (b * Y ω - a) ^ 2) =
        fun ω ↦ (b ^ 2 * S.indicator (fun x ↦ Y x ^ 2) ω - 2 * a * b * S.indicator Y ω) +
          a ^ 2 * u ω := by
      ext ω; by_cases hω : ω ∈ S
      · simp [u, hω]; ring
      · simp [u, hω]
    have h_nonneg : 0 ≤ ∫ ω, u ω * (b * Y ω - a) ^ 2 ∂P :=
      integral_nonneg fun ω ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (sq_nonneg _)
    have h_split : ∫ ω, ((b ^ 2 * S.indicator (fun x ↦ Y x ^ 2) ω - 2 * a * b * S.indicator Y ω) +
          a ^ 2 * u ω) ∂P =
        b ^ 2 * (∫ ω, S.indicator (fun x ↦ Y x ^ 2) ω ∂P) -
          (2 * a * b) * a + a ^ 2 * b := by
      have hsub_add := integral_add (μ := P) (h1.sub h2) h3
      have hsub := integral_sub (μ := P) h1 h2
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub_add hsub
      rw [hsub_add, hsub, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one hS]
    rw [h_ident, h_split] at h_nonneg
    have hle_sq : ∫ ω, S.indicator (fun x ↦ Y x ^ 2) ω ∂P ≤ ∫ ω, Y ω ^ 2 ∂P :=
      integral_mono hSY_sq hY_sq fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω, sq_nonneg (Y ω)]
    have hkey2 : a ^ 2 * b ≤ ((∫ ω, Y ω ^ 2 ∂P) * b) * b :=
      calc a ^ 2 * b ≤ b ^ 2 * ∫ ω, S.indicator (fun x ↦ Y x ^ 2) ω ∂P := by linarith
        _ ≤ b ^ 2 * ∫ ω, Y ω ^ 2 ∂P := mul_le_mul_of_nonneg_left hle_sq (sq_nonneg b)
        _ = ((∫ ω, Y ω ^ 2 ∂P) * b) * b := by ring
    exact le_of_mul_le_mul_right hkey2 hb_pos

/-- Any square-integrable random variable $Z$ on a probability space with $\int Z \, dP > 0$ has
strictly positive second moment $\int Z^2 \, dP > 0$. -/
theorem integral_sq_pos_of_integral_pos {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hpos : 0 < ∫ ω, Z ω ∂P) :
    0 < ∫ ω, Z ω ^ 2 ∂P := by
  have hvar : 0 ≤ Var[Z; P] := variance_nonneg Z P
  rw [variance_eq_sub hZ] at hvar
  change 0 ≤ (∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 at hvar
  linarith [sq_pos_of_pos hpos]

omit [IsProbabilityMeasure P] in
private lemma exists_measurable_nonneg_ae_eq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧ Z =ᵐ[P] Y := by
  refine ⟨fun ω ↦ max (hZ.aestronglyMeasurable.mk Z ω) 0,
    hZ.aestronglyMeasurable.measurable_mk.max measurable_const, fun _ ↦ le_max_right _ _, ?_⟩
  filter_upwards [hZ.aestronglyMeasurable.ae_eq_mk, hZ_nn] with ω hmk hnn
  have hnn' : 0 ≤ Z ω := hnn
  rw [← hmk, max_eq_left hnn']

/-- **Paley–Zygmund inequality** (strict exceedance form): for $Z \in L^2(P)$ with $0 \le Z$ almost
everywhere, $\int Z \, dP > 0$, and $0 \le \theta \le 1$,
$(1 - \theta)^2 (\mathbb{E} Z)^2 / \mathbb{E}[Z^2] \le P(\theta \, \mathbb{E} Z < Z)$. -/
theorem paley_zygmund_gt {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, Z ω ∂P) ^ 2 / (∫ ω, Z ω ^ 2 ∂P) ≤
      P.real {ω | θ * (∫ x, Z x ∂P) < Z ω} := by
  obtain ⟨Y, hY_meas, -, hZY⟩ := exists_measurable_nonneg_ae_eq hZ hZ_nn
  have hY_Lp : MemLp Y 2 P := hZ.ae_eq hZY
  have hintZ : ∫ ω, Z ω ∂P = ∫ ω, Y ω ∂P := integral_congr_ae hZY
  have hintZ2 : ∫ ω, Z ω ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P :=
    integral_congr_ae (hZY.mono fun ω hω ↦ by dsimp only; rw [hω])
  let S : Set Ω := {ω | θ * (∫ x, Z x ∂P) < Y ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hY_meas
  have hP_le : P.real S ≤ P.real {ω | θ * (∫ x, Z x ∂P) < Z ω} := by
    have hae_sub : S ≤ᵐ[P] {ω | θ * (∫ x, Z x ∂P) < Z ω} := by
      filter_upwards [hZY] with ω hω hSω; simpa [S, hω] using hSω
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have hlow : (1 - θ) * ∫ ω, Z ω ∂P ≤ ∫ ω, S.indicator Y ω ∂P := by
    have hY_int : Integrable Y P := hY_Lp.integrable one_le_two
    have h_int_le : ∫ ω, Y ω ∂P ≤ ∫ ω, S.indicator Y ω + θ * ∫ x, Z x ∂P ∂P :=
      integral_mono hY_int ((hY_int.indicator hS_meas).add (integrable_const _)) fun ω ↦ by
        by_cases hω : ω ∈ S
        · simp only [Set.indicator_of_mem hω, le_add_iff_nonneg_right]
          exact mul_nonneg hθ0 hpos.le
        · simpa [hω] using (le_of_not_gt hω : Y ω ≤ θ * ∫ x, Z x ∂P)
    rw [integral_add (hY_int.indicator hS_meas) (integrable_const _), integral_const,
      probReal_univ, one_smul, ← hintZ] at h_int_le
    linarith
  have h1θ : 0 ≤ (1 - θ) * ∫ ω, Z ω ∂P := mul_nonneg (sub_nonneg.mpr hθ1) hpos.le
  have hsq_le : (1 - θ) ^ 2 * (∫ ω, Z ω ∂P) ^ 2 ≤ (∫ ω, Z ω ^ 2 ∂P) * P.real S :=
    calc (1 - θ) ^ 2 * (∫ ω, Z ω ∂P) ^ 2
        = ((1 - θ) * ∫ ω, Z ω ∂P) ^ 2 := by ring
      _ ≤ (∫ ω, S.indicator Y ω ∂P) ^ 2 := pow_le_pow_left₀ h1θ hlow 2
      _ ≤ (∫ ω, Y ω ^ 2 ∂P) * P.real S := cauchy_schwarz_indicator hY_Lp hS_meas
      _ = (∫ ω, Z ω ^ 2 ∂P) * P.real S := by rw [← hintZ2]
  have hsq_pos : 0 < ∫ ω, Z ω ^ 2 ∂P := integral_sq_pos_of_integral_pos hZ hpos
  rw [div_le_iff₀ hsq_pos, mul_comm (P.real _)]
  exact hsq_le.trans (mul_le_mul_of_nonneg_left hP_le hsq_pos.le)

/-- **Paley–Zygmund inequality** (weak exceedance form). -/
theorem paley_zygmund_ge {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, Z ω ∂P) ^ 2 / (∫ ω, Z ω ^ 2 ∂P) ≤
      P.real {ω | θ * (∫ x, Z x ∂P) ≤ Z ω} := by
  have hsub : {ω | θ * (∫ x, Z x ∂P) < Z ω} ⊆ {ω | θ * (∫ x, Z x ∂P) ≤ Z ω} :=
    fun ω (h : θ * (∫ x, Z x ∂P) < Z ω) ↦ le_of_lt h
  exact (paley_zygmund_gt hZ hZ_nn hpos hθ0 hθ1).trans (measureReal_mono hsub (measure_ne_top P _))

/-- **Second-moment positivity bound** ($\theta = 0$). -/
theorem paley_zygmund_pos {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) :
    (∫ ω, Z ω ∂P) ^ 2 / (∫ ω, Z ω ^ 2 ∂P) ≤ P.real {ω | 0 < Z ω} := by
  simpa using paley_zygmund_gt hZ hZ_nn hpos le_rfl zero_le_one

/-- **Variance form of second-moment positivity**. -/
theorem paley_zygmund_pos_variance {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) :
    (∫ ω, Z ω ∂P) ^ 2 / (Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2) ≤ P.real {ω | 0 < Z ω} := by
  have hvar : Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
    rw [variance_eq_sub hZ]
    change (∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 + (∫ ω, Z ω ∂P) ^ 2 = ∫ ω, Z ω ^ 2 ∂P
    ring
  rw [hvar]
  exact paley_zygmund_pos hZ hZ_nn hpos

/-- **Cantelli / second-moment zero-tail bound**:
$P(Z = 0) \le \mathrm{Var}(Z) / (\mathrm{Var}(Z) + (\mathbb{E} Z)^2)$. -/
theorem measureReal_eq_zero_le_variance_div {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) :
    P.real {ω | Z ω = 0} ≤ Var[Z; P] / (Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2) := by
  have hpz := paley_zygmund_pos_variance hZ hZ_nn hpos
  obtain ⟨Y, hY_meas, hY_nn, hZY⟩ := exists_measurable_nonneg_ae_eq hZ hZ_nn
  have h0_le : P.real {ω | Z ω = 0} ≤ P.real {ω | Y ω = 0} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <| by
      filter_upwards [hZY] with ω hω h0; simpa [← hω] using h0)
  have hpos_le : P.real {ω | 0 < Z ω} ≤ P.real {ω | 0 < Y ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <| by
      filter_upwards [hZY] with ω hω hgt; simpa [← hω] using hgt)
  have hcompl : {ω | Y ω = 0} = {ω | 0 < Y ω}ᶜ := by
    ext ω; have hnn : 0 ≤ Y ω := hY_nn ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (le_of_not_gt h) hnn⟩
  have hY0 : P.real {ω | Y ω = 0} = 1 - P.real {ω | 0 < Y ω} := by
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hY_meas)]
  have hden : 0 < Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg Z P) (sq_pos_of_pos hpos)
  have h1sub : 1 - (∫ ω, Z ω ∂P) ^ 2 / (Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2) =
      Var[Z; P] / (Var[Z; P] + (∫ ω, Z ω ∂P) ^ 2) := by field_simp [hden.ne']; ring
  linarith

/-- **Chebyshev zero-tail bound**: $P(Z = 0) \le \mathrm{Var}(Z) / (\mathbb{E} Z)^2$. -/
theorem measureReal_eq_zero_le_variance_div_sq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_nn : 0 ≤ᵐ[P] Z)
    (hpos : 0 < ∫ ω, Z ω ∂P) :
    P.real {ω | Z ω = 0} ≤ Var[Z; P] / (∫ ω, Z ω ∂P) ^ 2 :=
  (measureReal_eq_zero_le_variance_div hZ hZ_nn hpos).trans <|
    div_le_div_of_nonneg_left (variance_nonneg Z P) (sq_pos_of_pos hpos)
      (le_add_of_nonneg_left (variance_nonneg Z P))

/-- Exact variance decomposition for a finite sum of event indicators
$X = \sum_{i \in s} \mathbf{1}_{A_i}$ on a probability space. -/
theorem variance_sum_indicator_one_eq (s : Finset α) {A : α → Set Ω}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    Var[fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω; P] =
      (∑ i ∈ s, P.real (A i) * (1 - P.real (A i))) +
        by classical exact ∑ i ∈ s, ∑ j ∈ s with j ≠ i,
          (P.real (A i ∩ A j) - P.real (A i) * P.real (A j)) := by
  classical
  let X : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω
  have hX_Lp : MemLp X 2 P :=
    memLp_finsetSum s fun i hi ↦
      (memLp_const (μ := P) (p := 2) (1 : ℝ)).indicator (hA i hi).nullMeasurableSet
  rw [variance_eq_sub hX_Lp]
  change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 = _
  rw [integral_sq_sum_indicator_one P s A hA,
    PaperLib.ProbabilityTheory.integral_sum_indicator_one P s A hA, sq, Finset.sum_mul]
  have hsplit : ∑ i ∈ s, ((∑ j ∈ s, P.real (A i ∩ A j)) - P.real (A i) * ∑ j ∈ s, P.real (A j)) =
      ∑ i ∈ s, (P.real (A i) * (1 - P.real (A i)) +
        ∑ j ∈ s with j ≠ i, (P.real (A i ∩ A j) - P.real (A i) * P.real (A j))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase s _ hi, Set.inter_self, Finset.filter_ne']
    ring
  rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]

/-- Upper bound on the variance of a finite indicator sum $X = \sum_{i \in s} \mathbf{1}_{A_i}$ in
terms of its mean plus off-diagonal pair covariances. -/
theorem variance_sum_indicator_one_le (s : Finset α) {A : α → Set Ω}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    Var[fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω; P] ≤
      (∑ i ∈ s, P.real (A i)) +
        by classical exact ∑ i ∈ s, ∑ j ∈ s with j ≠ i,
          (P.real (A i ∩ A j) - P.real (A i) * P.real (A j)) := by
  classical
  rw [variance_sum_indicator_one_eq s hA]
  refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  nlinarith [measureReal_nonneg (μ := P) (s := A i), measureReal_le_one (μ := P) (s := A i)]

end PaleyZygmund

/-! ### 2. Harris–FKG correlation inequalities on `setBernoulli` -/

section SetBernoulliHarrisFKG

private lemma measurable_trueSetInter {ι : Type*} (u : Set ι) :
    Measurable (fun ω : ι → Bool ↦ {i ∈ u | ω i = true}) := by
  refine Measurable.of_mem fun i ↦ ?_
  by_cases hiu : i ∈ u
  · have heq : (fun ω : ι → Bool ↦ i ∈ {j ∈ u | ω j = true}) = fun ω ↦ ω i = true := by
      ext ω; simp [hiu]
    rw [heq]; exact (measurable_of_countable (· = true)).comp (measurable_pi_apply i)
  · have heq : (fun ω : ι → Bool ↦ i ∈ {j ∈ u | ω j = true}) = fun _ ↦ False := by
      ext ω; simp [hiu]
    rw [heq]; exact measurable_const

private lemma monotone_trueSetInter {ι : Type*} (u : Set ι) :
    Monotone (fun ω : ι → Bool ↦ {i ∈ u | ω i = true}) :=
  fun _ _ hle i hi ↦ ⟨hi.1, Bool.le_iff_imp.mp (hle i) hi.2⟩

/-- Pushing `bernoulliHomMeasure ι p` forward along $\omega \mapsto \{i \in u \mid \omega_i\}$
yields `setBer(u, p)` over any index type $\iota$. -/
theorem map_trueSetInter_bernoulliHomMeasure {ι : Type*} (u : Set ι) (p : unitInterval) :
    (bernoulliHomMeasure ι p).map (fun ω : ι → Bool ↦ {i ∈ u | ω i = true}) = setBer(u, p) := by
  have hm1 : Measurable (fun S : Set ι ↦ S ∩ u) := measurable_inter_const u
  have hm2 : Measurable (fun ω : ι → Bool ↦ {i : ι | ω i = true}) :=
    (trueSetMeasurableEquiv ι).measurable
  have hcomp : (fun ω : ι → Bool ↦ {i ∈ u | ω i = true}) =
      (fun S : Set ι ↦ S ∩ u) ∘ (fun ω : ι → Bool ↦ {i : ι | ω i = true}) := by
    ext ω i; simp [And.comm]
  rw [hcomp, ← Measure.map_map hm1 hm2, map_trueSet_bernoulliHomMeasure_eq_setBernoulli,
    map_inter_setBernoulli (Set.univ : Set ι) u p, Set.univ_inter]

private lemma setBernoulli_real_eq_bernoulliHomMeasure_preimage {ι : Type*}
    (u : Set ι) (p : unitInterval) {E : Set (Set ι)} (hmE : MeasurableSet E) :
    (setBer(u, p)).real E =
      (bernoulliHomMeasure ι p).real ((fun ω : ι → Bool ↦ {i ∈ u | ω i = true}) ⁻¹' E) := by
  rw [← map_trueSetInter_bernoulliHomMeasure u p, measureReal_def,
    Measure.map_apply (measurable_trueSetInter u) hmE, ← measureReal_def]

/-- **Finite-volume functional Harris–FKG inequality** for monotone observables on
`setBer(u, p)`. -/
theorem integral_mul_ge_setBernoulli_of_monotone {ι : Type*} [Finite ι]
    (u : Set ι) (p : unitInterval) {f g : Set ι → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ S, f S ∂setBer(u, p)) * (∫ S, g S ∂setBer(u, p)) ≤
      ∫ S, f S * g S ∂setBer(u, p) := by
  let φ : (ι → Bool) → Set ι := fun ω ↦ {i ∈ u | ω i = true}
  have hmap := map_trueSetInter_bernoulliHomMeasure u p
  have hint : ∀ h : Set ι → ℝ, ∫ S, h S ∂setBer(u, p) =
      ∫ ω, h (φ ω) ∂bernoulliHomMeasure ι p := fun h ↦ by
    rw [← hmap, integral_map (measurable_trueSetInter u).aemeasurable
      (by rw [hmap]; exact Integrable.of_finite.aestronglyMeasurable)]
  rw [hint f, hint g, hint (fun S ↦ f S * g S), bernoulliHomMeasure_def]
  exact integral_mul_ge_bernoulliProdMeasure_of_monotone (fun _ ↦ p)
    (hf.comp (monotone_trueSetInter u)) (hg.comp (monotone_trueSetInter u))

/-- **Finite-volume functional Harris–FKG inequality** for antitone observables on
`setBer(u, p)`. -/
theorem integral_mul_ge_setBernoulli_of_antitone {ι : Type*} [Finite ι]
    (u : Set ι) (p : unitInterval) {f g : Set ι → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∫ S, f S ∂setBer(u, p)) * (∫ S, g S ∂setBer(u, p)) ≤
      ∫ S, f S * g S ∂setBer(u, p) := by
  simpa only [integral_neg, neg_mul_neg] using
    integral_mul_ge_setBernoulli_of_monotone u p hf.neg hg.neg

/-- **Finite-volume negative correlation inequality** on `setBer(u, p)`. -/
theorem integral_mul_le_setBernoulli_of_monotone_of_antitone {ι : Type*} [Finite ι]
    (u : Set ι) (p : unitInterval) {f g : Set ι → ℝ} (hf : Monotone f) (hg : Antitone g) :
    ∫ S, f S * g S ∂setBer(u, p) ≤
      (∫ S, f S ∂setBer(u, p)) * (∫ S, g S ∂setBer(u, p)) := by
  have h := integral_mul_ge_setBernoulli_of_monotone u p hf hg.neg
  simp only [mul_neg, integral_neg] at h
  linarith

/-- **Harris–FKG inequality for increasing events** (`ℝ`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_real_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (setBer(u, p)).real A * (setBer(u, p)).real B ≤ (setBer(u, p)).real (A ∩ B) := by
  rw [setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmA,
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmB,
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p (hmA.inter hmB),
    Set.preimage_inter, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ ↦ p)
    (hA.preimage (monotone_trueSetInter u)) (hB.preimage (monotone_trueSetInter u))
    (hmA.preimage (measurable_trueSetInter u)) (hmB.preimage (measurable_trueSetInter u))

/-- **Harris–FKG inequality for increasing events** (`ℝ≥0∞`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    setBer(u, p) A * setBer(u, p) B ≤ setBer(u, p) (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact setBernoulli_real_mul_le_inter_of_isUpperSet u p hA hB hmA hmB

/-- **Harris–FKG inequality for decreasing events** (`ℝ`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_real_mul_le_inter_of_isLowerSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (setBer(u, p)).real A * (setBer(u, p)).real B ≤ (setBer(u, p)).real (A ∩ B) := by
  rw [setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmA,
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmB,
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p (hmA.inter hmB),
    Set.preimage_inter, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet (fun _ ↦ p)
    (hA.preimage (monotone_trueSetInter u)) (hB.preimage (monotone_trueSetInter u))
    (hmA.preimage (measurable_trueSetInter u)) (hmB.preimage (measurable_trueSetInter u))

/-- **Harris–FKG inequality for decreasing events** (`ℝ≥0∞`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_mul_le_inter_of_isLowerSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    setBer(u, p) A * setBer(u, p) B ≤ setBer(u, p) (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact setBernoulli_real_mul_le_inter_of_isLowerSet u p hA hB hmA hmB

/-- **Harris–FKG negative correlation inequality** (`ℝ`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_real_inter_le_mul_of_isUpperSet_of_isLowerSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (setBer(u, p)).real (A ∩ B) ≤ (setBer(u, p)).real A * (setBer(u, p)).real B := by
  rw [setBernoulli_real_eq_bernoulliHomMeasure_preimage u p (hmA.inter hmB),
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmA,
    setBernoulli_real_eq_bernoulliHomMeasure_preimage u p hmB,
    Set.preimage_inter, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_inter_le_mul_of_isUpperSet_of_isLowerSet (fun _ ↦ p)
    (hA.preimage (monotone_trueSetInter u)) (hB.preimage (monotone_trueSetInter u))
    (hmA.preimage (measurable_trueSetInter u)) (hmB.preimage (measurable_trueSetInter u))

/-- **Harris–FKG negative correlation inequality** (`ℝ≥0∞`-valued) on `setBer(u, p)`. -/
theorem setBernoulli_inter_le_mul_of_isUpperSet_of_isLowerSet {ι : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    setBer(u, p) (A ∩ B) ≤ setBer(u, p) A * setBer(u, p) B := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact setBernoulli_real_inter_le_mul_of_isUpperSet_of_isLowerSet u p hA hB hmA hmB

/-- **Finite-intersection Harris–FKG inequality** for measurable lower-set events on
`setBer(u, p)` over a countable index set. -/
theorem prod_le_setBernoulli_real_biInter_of_isLowerSet {ι α : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) (s : Finset α) {B : α → Set (Set ι)}
    (hB : ∀ i ∈ s, IsLowerSet (B i)) (hmB : ∀ i ∈ s, MeasurableSet (B i)) :
    ∏ i ∈ s, (setBer(u, p)).real (B i) ≤ (setBer(u, p)).real (⋂ i ∈ s, B i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a t hat ih =>
    have hBa : IsLowerSet (B a) := hB a (Finset.mem_insert_self a t)
    have hmBa : MeasurableSet (B a) := hmB a (Finset.mem_insert_self a t)
    have hBt : ∀ i ∈ t, IsLowerSet (B i) := fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
    have hmBt : ∀ i ∈ t, MeasurableSet (B i) := fun i hi ↦ hmB i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hBt hmBt) measureReal_nonneg).trans
      (setBernoulli_real_mul_le_inter_of_isLowerSet u p hBa
        (isLowerSet_iInter₂ hBt) hmBa (t.measurableSet_biInter hmBt))

end SetBernoulliHarrisFKG

end ProbabilityTheory
