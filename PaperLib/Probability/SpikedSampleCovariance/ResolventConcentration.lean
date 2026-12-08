module

public import PaperLib.Probability.RandomMatrix.SpectralConcentration
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.MartingaleRosenthal
public import PaperLib.Probability.SpikedSampleCovariance.SecularReduction

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.McDiarmid.Basic

/-!
# Resolvent Identities and Column-Level Concentration

This module combines three concentration and resolvent tools used throughout the BBP bulk-law
and spectral-edge analysis:

1. **Leave-one-out even-order Burkholder–Rosenthal bounds**:
   `ProbabilityTheory.integral_sub_mean_pow_two_mul_le_of_leaveOneOut` and its complex-valued
   version `ProbabilityTheory.integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut`, converting
   leave-one-column-out resolvent approximations into `L^{2m}` moment bounds.
2. **Real-to-complex spectral measure identification and exact companion trace identity**:
   `Matrix.bbpSpecMeas_map_ofReal`, `Matrix.resolventTransform_spectralMeasure_real`,
   `Matrix.trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self`, and
   `Matrix.resolventTransform_spectralMeasure_companionSampleCovariance_eq`.
3. **Column-level McDiarmid exponential concentration**:
   changing one column of a sample matrix changes both `companionSampleCovariance` and
   `anisotropicSampleCovariance` by rank at most `2`, yielding sub-Gaussian MGF bounds and
   exponential tail inequalities for both the Stieltjes transform and empirical spectral CDF.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### Leave-one-out even-order Burkholder–Rosenthal bounds -/

section LeaveOneOutBurkholder

private theorem two_pow_add_le_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ}
    (hk : 1 ≤ k) :
    (a + b) ^ k ≤ (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by
  have hconv := (convexOn_pow k).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hrew : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hrew, div_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) = (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hdiv : (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) = (a + b) ^ k := by field_simp
  calc (a + b) ^ k = (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) := hdiv.symm
    _ ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k) := hmul
    _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ)) * (a ^ k + b ^ k) := by ring
    _ = (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by rw [h2]

/-- **Leave-one-out even-order Burkholder–Rosenthal bound** on `Measure.pi μ`:
given bounded measurable `f` and leave-one-out approximations `g j` not depending on coordinate
`j`, setting `Δ j = f - g j`,
`∫ (f - ∫ f)^(2m) ≤ burkholderEvenConst m * 2^(2m) *
  ((n : ℝ)^(m - 1) * ∑ j, ∫ (coordExpect μ j (Δ j ^ 2))^m + ∑ j, ∫ Δ j ^ (2m))`. -/
theorem integral_sub_mean_pow_two_mul_le_of_leaveOneOut {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    (g : Fin n → (Fin n → E) → ℝ) (hg_meas : ∀ j, Measurable (g j))
    {Cg : ℝ} (hg_bdd : ∀ j y, |g j y| ≤ Cg)
    (hg_indep : ∀ j y u, g j (Function.update y j u) = g j y)
    {m : ℕ} (hm : 1 ≤ m) :
    let Δ : Fin n → (Fin n → E) → ℝ := fun j y ↦ f y - g j y
    ∫ y, (f y - ∫ z, f z ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ ≤
      burkholderEvenConst m * (2 : ℝ) ^ (2 * m) *
        ((n : ℝ) ^ (m - 1) *
            ∑ j : Fin n,
              ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ +
          ∑ j : Fin n, ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ) := by
  intro Δ
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans
    (hf_bdd (fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some))
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : ∀ y, f y = ∫ z, f z ∂Measure.pi μ := fun y ↦ by
      rw [show f = fun _ ↦ f y from funext fun z ↦ congrArg f (funext fun i ↦ Fin.elim0 i)]
      simp
    have hzero : ∀ y, (f y - ∫ z, f z ∂Measure.pi μ) ^ (2 * m) = 0 := fun y ↦ by
      rw [hconst y, sub_self, zero_pow (by omega : 2 * m ≠ 0)]
    simp [hzero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hCg : 0 ≤ Cg := (abs_nonneg _).trans
    (hg_bdd ⟨0, hn_pos⟩ (fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some))
  have hΔ_meas (j : Fin n) : Measurable (Δ j) := hf.sub (hg_meas j)
  have hΔ_bdd (j : Fin n) (y : Fin n → E) : |Δ j y| ≤ Cf + Cg :=
    (abs_sub _ _).trans (add_le_add (hf_bdd y) (hg_bdd j y))
  let D : Fin n → (Fin n → E) → ℝ := fun j y ↦
    piCondExp μ (j.val + 1) f y - piCondExp μ j.val f y
  let V : Fin n → (Fin n → E) → ℝ := fun j y ↦
    piCondExp μ j.val (fun z ↦ (D j z) ^ 2) y
  have hD_eq (j : Fin n) (y : Fin n → E) :
      D j y = piCondExp μ (j.val + 1) (Δ j) y - piCondExp μ j.val (Δ j) y := by
    have hsub (k : ℕ) :
        piCondExp μ k (Δ j) y = piCondExp μ k f y - piCondExp μ k (g j) y := by
      simp only [piCondExp_def, Δ]
      have h1 : Integrable (fun y' ↦ f (splice k y y')) (Measure.pi μ) :=
        Integrable.of_bound (hf.comp ((measurable_splice k).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cf
          (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _))
      have h2 : Integrable (fun y' ↦ g j (splice k y y')) (Measure.pi μ) :=
        Integrable.of_bound ((hg_meas j).comp ((measurable_splice k).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cg
          (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hg_bdd j _))
      exact integral_sub h1 h2
    rw [hsub (j.val + 1), hsub j.val, piCondExp_succ_eq_of_indep_coord μ j (hg_indep j) y]
    ring
  have hD_meas (j : Fin n) : Measurable (D j) :=
    (measurable_piCondExp μ (j.val + 1) hf).sub (measurable_piCondExp μ j.val hf)
  have hD_bdd (j : Fin n) (y : Fin n → E) : |D j y| ≤ 2 * (Cf + Cg) := by
    rw [hD_eq]
    exact (abs_sub _ _).trans (by
      linarith [abs_piCondExp_le μ (j.val + 1) (by positivity) (hΔ_bdd j) y,
        abs_piCondExp_le μ j.val (by positivity) (hΔ_bdd j) y])
  have hV_le (j : Fin n) (y : Fin n → E) :
      V j y ≤ 4 * piCondExp μ j.val (coordExpect μ j (fun z ↦ (Δ j z) ^ 2)) y := by
    have h1 : ∀ z, (D j z) ^ 2 ≤
        2 * ((piCondExp μ (j.val + 1) (Δ j) z) ^ 2 +
          (piCondExp μ j.val (Δ j) z) ^ 2) := fun z ↦ by
      rw [hD_eq]
      nlinarith [sq_nonneg (piCondExp μ (j.val + 1) (Δ j) z + piCondExp μ j.val (Δ j) z)]
    have h2 : ∀ z, (piCondExp μ (j.val + 1) (Δ j) z) ^ 2 ≤
        piCondExp μ (j.val + 1) (fun w ↦ (Δ j w) ^ 2) z := fun z ↦
      sq_piCondExp_le μ (j.val + 1) (hΔ_meas j) (hΔ_bdd j) z
    have h3 : ∀ z, (piCondExp μ j.val (Δ j) z) ^ 2 ≤
        piCondExp μ j.val (fun w ↦ (Δ j w) ^ 2) z := fun z ↦
      sq_piCondExp_le μ j.val (hΔ_meas j) (hΔ_bdd j) z
    have hΔ2_bdd (w : Fin n → E) : |(Δ j w) ^ 2| ≤ (Cf + Cg) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd j w) 2
    have h4 : ∀ z, (D j z) ^ 2 ≤
        2 * (piCondExp μ (j.val + 1) (fun w ↦ (Δ j w) ^ 2) z +
          piCondExp μ j.val (fun w ↦ (Δ j w) ^ 2) z) := fun z ↦ by
      linarith [h1 z, h2 z, h3 z]
    have hint_D2 : Integrable (fun y' ↦ (D j (splice j.val y y')) ^ 2) (Measure.pi μ) :=
      Integrable.of_bound (((hD_meas j).pow_const 2).comp ((measurable_splice j.val).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable ((2 * (Cf + Cg)) ^ 2)
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j _) 2)
    have hint_p (k : ℕ) : Integrable (fun y' ↦ piCondExp μ k (fun w ↦ (Δ j w) ^ 2)
        (splice j.val y y')) (Measure.pi μ) :=
      Integrable.of_bound ((measurable_piCondExp μ k ((hΔ_meas j).pow_const 2)).comp
        ((measurable_splice j.val).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        ((Cf + Cg) ^ 2) (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le
          (abs_piCondExp_le μ k (sq_nonneg _) hΔ2_bdd _))
    calc V j y
        ≤ ∫ y', 2 * (piCondExp μ (j.val + 1) (fun w ↦ (Δ j w) ^ 2) (splice j.val y y') +
            piCondExp μ j.val (fun w ↦ (Δ j w) ^ 2) (splice j.val y y')) ∂Measure.pi μ := by
          rw [show V j y = ∫ y', (D j (splice j.val y y')) ^ 2 ∂Measure.pi μ from
            piCondExp_def μ j.val _ y]
          exact integral_mono hint_D2 (((hint_p (j.val + 1)).add (hint_p j.val)).const_mul 2)
            fun _ ↦ h4 _
      _ = 2 * (piCondExp μ j.val (piCondExp μ (j.val + 1) (fun w ↦ (Δ j w) ^ 2)) y +
            piCondExp μ j.val (piCondExp μ j.val (fun w ↦ (Δ j w) ^ 2)) y) := by
          rw [integral_const_mul, integral_add (hint_p (j.val + 1)) (hint_p j.val),
            ← piCondExp_def, ← piCondExp_def]
      _ = 4 * piCondExp μ j.val (fun w ↦ (Δ j w) ^ 2) y := by
          rw [piCondExp_piCondExp μ (Nat.le_succ j.val) ((hΔ_meas j).pow_const 2) hΔ2_bdd y,
            piCondExp_piCondExp μ le_rfl ((hΔ_meas j).pow_const 2) hΔ2_bdd y]
          ring
      _ = 4 * piCondExp μ j.val (coordExpect μ j (fun w ↦ (Δ j w) ^ 2)) y := by
          rw [← piCondExp_eq_piCondExp_coordExpect μ le_rfl ((hΔ_meas j).pow_const 2)
            hΔ2_bdd y]
  have hV_sum : ∫ y, (∑ j : Fin n, V j y) ^ m ∂Measure.pi μ ≤
      (2 : ℝ) ^ (2 * m) * ((n : ℝ) ^ (m - 1) *
        ∑ j : Fin n,
          ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ) := by
    have hV_nn (j : Fin n) (y : Fin n → E) : 0 ≤ V j y := by
      rw [show V j y = ∫ y', (D j (splice j.val y y')) ^ 2 ∂Measure.pi μ from
        piCondExp_def μ j.val _ y]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hV_bdd (j : Fin n) (y : Fin n → E) : |V j y| ≤ (2 * (Cf + Cg)) ^ 2 :=
      abs_piCondExp_le μ j.val (sq_nonneg _)
        (fun z ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j z) 2) y
    have hpt (y : Fin n → E) :
        (∑ j : Fin n, V j y) ^ m ≤ (n : ℝ) ^ (m - 1) * ∑ j : Fin n, (V j y) ^ m := by
      have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
      have hconv := (convexOn_pow m).map_sum_le (t := Finset.univ)
        (w := fun _ : Fin n ↦ ((n : ℝ)⁻¹)) (p := fun j ↦ V j y)
        (fun _ _ ↦ by positivity) (by simp [hn_r.ne']) (fun j _ ↦ hV_nn j y)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      rw [mul_pow, inv_pow] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hn_r.le m)
      have hleft : (n : ℝ) ^ m * (((n : ℝ) ^ m)⁻¹ * (∑ j : Fin n, V j y) ^ m) =
          (∑ j : Fin n, V j y) ^ m := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hn_r.ne'), one_mul]
      have hright : (n : ℝ) ^ m * ((n : ℝ)⁻¹ * ∑ j : Fin n, (V j y) ^ m) =
          (n : ℝ) ^ (m - 1) * ∑ j : Fin n, (V j y) ^ m := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        field_simp [hn_r.ne']
      linarith
    have hint_sumV : Integrable (fun y ↦ (∑ j : Fin n, V j y) ^ m) (Measure.pi μ) :=
      Integrable.of_bound
        ((Finset.measurable_sum _ fun j _ ↦
          measurable_piCondExp μ j.val ((hD_meas j).pow_const 2)).pow_const m).aestronglyMeasurable
        (((n : ℝ) * (2 * (Cf + Cg)) ^ 2) ^ m) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun j _ ↦ hV_nn j y) m)]
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hV_nn j y) ?_ m
          calc ∑ j : Fin n, V j y ≤ ∑ _j : Fin n, (2 * (Cf + Cg)) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hV_bdd j y)
            _ = (n : ℝ) * (2 * (Cf + Cg)) ^ 2 := by simp)
    have hint_Vm (j : Fin n) : Integrable (fun y ↦ (V j y) ^ m) (Measure.pi μ) :=
      Integrable.of_bound
        ((measurable_piCondExp μ j.val
          ((hD_meas j).pow_const 2)).pow_const m).aestronglyMeasurable
        (((2 * (Cf + Cg)) ^ 2) ^ m) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hV_bdd j y) m)
    have hterm_Vm (j : Fin n) :
        ∫ y, (V j y) ^ m ∂Measure.pi μ ≤
          (2 : ℝ) ^ (2 * m) *
            ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ := by
      let W := coordExpect μ j (fun z ↦ (Δ j z) ^ 2)
      have hW_meas : Measurable W := measurable_coordExpect μ j ((hΔ_meas j).pow_const 2)
      have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ by
        rw [show W z = ∫ u, (Δ j (Function.update z j u)) ^ 2 ∂(μ j) from
          coordExpect_def μ j _ z]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hW_bdd : ∀ z, |W z| ≤ (Cf + Cg) ^ 2 := fun z ↦ by
        rw [abs_of_nonneg (hW_nn z),
          show W z = ∫ u, (Δ j (Function.update z j u)) ^ 2 ∂(μ j) from
            coordExpect_def μ j _ z]
        have h1 : Integrable (fun u ↦ (Δ j (Function.update z j u)) ^ 2) (μ j) :=
          Integrable.of_bound (((hΔ_meas j).pow_const 2).comp
            ((measurePreserving_update μ j).measurable.comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable ((Cf + Cg) ^ 2)
            (ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd j _) 2)
        calc ∫ u, (Δ j (Function.update z j u)) ^ 2 ∂(μ j)
            ≤ ∫ _u, (Cf + Cg) ^ 2 ∂(μ j) :=
              integral_mono h1 (integrable_const _) fun _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd j _) 2
          _ = (Cf + Cg) ^ 2 := by simp
      have hW_m_bdd : ∀ z, |(W z) ^ m| ≤ ((Cf + Cg) ^ 2) ^ m := fun z ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd z) m
      have hint_piWm : Integrable (fun y ↦ piCondExp μ j.val (fun z ↦ (W z) ^ m) y)
          (Measure.pi μ) :=
        Integrable.of_bound
          (measurable_piCondExp μ j.val (hW_meas.pow_const m)).aestronglyMeasurable
          (((Cf + Cg) ^ 2) ^ m) (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
            (abs_piCondExp_le μ j.val (by positivity) hW_m_bdd y))
      calc ∫ y, (V j y) ^ m ∂Measure.pi μ
          ≤ ∫ y, (2 : ℝ) ^ (2 * m) *
              piCondExp μ j.val (fun z ↦ (W z) ^ m) y ∂Measure.pi μ := by
            refine integral_mono (hint_Vm j) (hint_piWm.const_mul _) fun y ↦ ?_
            calc (V j y) ^ m ≤ (4 * piCondExp μ j.val W y) ^ m :=
                  pow_le_pow_left₀ (hV_nn j y) (hV_le j y) m
              _ = (2 : ℝ) ^ (2 * m) * (piCondExp μ j.val W y) ^ m := by
                  rw [mul_pow, pow_mul]; norm_num
              _ ≤ (2 : ℝ) ^ (2 * m) * piCondExp μ j.val (fun z ↦ (W z) ^ m) y :=
                  mul_le_mul_of_nonneg_left
                    (pow_piCondExp_le μ j.val m hW_meas hW_nn hW_bdd y) (by positivity)
        _ = (2 : ℝ) ^ (2 * m) * ∫ y, (W y) ^ m ∂Measure.pi μ := by
            rw [integral_const_mul, integral_piCondExp μ j.val (hW_meas.pow_const m) hW_m_bdd]
    calc ∫ y, (∑ j : Fin n, V j y) ^ m ∂Measure.pi μ
        ≤ ∫ y, (n : ℝ) ^ (m - 1) * ∑ j : Fin n, (V j y) ^ m ∂Measure.pi μ :=
          integral_mono hint_sumV
            ((integrable_finsetSum _ fun j _ ↦ hint_Vm j).const_mul _) hpt
      _ = (n : ℝ) ^ (m - 1) * ∑ j : Fin n, ∫ y, (V j y) ^ m ∂Measure.pi μ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_Vm j]
      _ ≤ (n : ℝ) ^ (m - 1) * ∑ j : Fin n, ((2 : ℝ) ^ (2 * m) *
            ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ) := by
          gcongr with j; exact hterm_Vm j
      _ = (2 : ℝ) ^ (2 * m) * ((n : ℝ) ^ (m - 1) *
            ∑ j : Fin n,
              ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ) := by
          rw [← Finset.mul_sum]; ring
  have hD_2m (j : Fin n) :
      ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ ≤
        (2 : ℝ) ^ (2 * m) * ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ := by
    have hΔ2m_bdd (z : Fin n → E) : |(Δ j z) ^ (2 * m)| ≤ (Cf + Cg) ^ (2 * m) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd j z) _
    have hpt (y : Fin n → E) :
        (D j y) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m - 1) *
          (piCondExp μ (j.val + 1) (fun z ↦ (Δ j z) ^ (2 * m)) y +
            piCondExp μ j.val (fun z ↦ (Δ j z) ^ (2 * m)) y) := by
      have habs_sub :
          |D j y| ≤ |piCondExp μ (j.val + 1) (Δ j) y| + |piCondExp μ j.val (Δ j) y| := by
        rw [hD_eq]; exact abs_sub _ _
      have habs_ce (k : ℕ) :
          |piCondExp μ k (Δ j) y| ≤ piCondExp μ k (fun z ↦ |Δ j z|) y := by
        rw [piCondExp_def, piCondExp_def, ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
      have hce (k : ℕ) : |piCondExp μ k (Δ j) y| ^ (2 * m) ≤
          piCondExp μ k (fun z ↦ (Δ j z) ^ (2 * m)) y := by
        calc |piCondExp μ k (Δ j) y| ^ (2 * m)
            ≤ (piCondExp μ k (fun z ↦ |Δ j z|) y) ^ (2 * m) :=
              pow_le_pow_left₀ (abs_nonneg _) (habs_ce k) _
          _ ≤ piCondExp μ k (fun z ↦ |Δ j z| ^ (2 * m)) y :=
              pow_piCondExp_le μ k (2 * m) (continuous_abs.measurable.comp (hΔ_meas j))
                (fun _ ↦ abs_nonneg _) (fun z ↦ by simpa using hΔ_bdd j z) y
          _ = piCondExp μ k (fun z ↦ (Δ j z) ^ (2 * m)) y := by
              congr 1; funext z; exact (even_two_mul m).pow_abs (Δ j z)
      calc (D j y) ^ (2 * m) = |D j y| ^ (2 * m) := ((even_two_mul m).pow_abs _).symm
        _ ≤ (|piCondExp μ (j.val + 1) (Δ j) y| + |piCondExp μ j.val (Δ j) y|) ^ (2 * m) :=
            pow_le_pow_left₀ (abs_nonneg _) habs_sub _
        _ ≤ (2 : ℝ) ^ (2 * m - 1) *
              (|piCondExp μ (j.val + 1) (Δ j) y| ^ (2 * m) +
                |piCondExp μ j.val (Δ j) y| ^ (2 * m)) :=
            two_pow_add_le_pow_add (abs_nonneg _) (abs_nonneg _) (by omega)
        _ ≤ (2 : ℝ) ^ (2 * m - 1) *
              (piCondExp μ (j.val + 1) (fun z ↦ (Δ j z) ^ (2 * m)) y +
                piCondExp μ j.val (fun z ↦ (Δ j z) ^ (2 * m)) y) := by
            gcongr
            · exact hce (j.val + 1)
            · exact hce j.val
    have hint_D2m : Integrable (fun y ↦ (D j y) ^ (2 * m)) (Measure.pi μ) :=
      Integrable.of_bound ((hD_meas j).pow_const _).aestronglyMeasurable
        ((2 * (Cf + Cg)) ^ (2 * m)) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j y) _)
    have hint_ce (k : ℕ) :
        Integrable (piCondExp μ k (fun z ↦ (Δ j z) ^ (2 * m))) (Measure.pi μ) :=
      Integrable.of_bound
        (measurable_piCondExp μ k ((hΔ_meas j).pow_const _)).aestronglyMeasurable
        ((Cf + Cg) ^ (2 * m)) (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
          (abs_piCondExp_le μ k (by positivity) hΔ2m_bdd y))
    calc ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ
        ≤ ∫ y, (2 : ℝ) ^ (2 * m - 1) *
            (piCondExp μ (j.val + 1) (fun z ↦ (Δ j z) ^ (2 * m)) y +
              piCondExp μ j.val (fun z ↦ (Δ j z) ^ (2 * m)) y) ∂Measure.pi μ :=
          integral_mono hint_D2m (((hint_ce (j.val + 1)).add (hint_ce j.val)).const_mul _) hpt
      _ = (2 : ℝ) ^ (2 * m - 1) *
            (∫ y, piCondExp μ (j.val + 1) (fun z ↦ (Δ j z) ^ (2 * m)) y ∂Measure.pi μ +
              ∫ y, piCondExp μ j.val (fun z ↦ (Δ j z) ^ (2 * m)) y ∂Measure.pi μ) := by
          rw [integral_const_mul, integral_add (hint_ce (j.val + 1)) (hint_ce j.val)]
      _ = (2 : ℝ) ^ (2 * m) * ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ := by
          rw [integral_piCondExp μ (j.val + 1) ((hΔ_meas j).pow_const _) hΔ2m_bdd,
            integral_piCondExp μ j.val ((hΔ_meas j).pow_const _) hΔ2m_bdd]
          have h2 : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
            conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
          calc (2 : ℝ) ^ (2 * m - 1) *
                (∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ +
                  ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ)
              = ((2 : ℝ) ^ (2 * m - 1) * 2) *
                  ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ := by ring
            _ = (2 : ℝ) ^ (2 * m) * ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ := by rw [h2]
  have hbr := integral_sub_mean_pow_two_mul_le_pi μ hf hf_bdd hm
  have hD_sum : ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ ≤
      (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hD_2m j
  calc ∫ y, (f y - ∫ z, f z ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ
      ≤ burkholderEvenConst m *
          (∫ y, (∑ j : Fin n, V j y) ^ m ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := hbr
    _ ≤ burkholderEvenConst m *
          ((2 : ℝ) ^ (2 * m) * ((n : ℝ) ^ (m - 1) *
              ∑ j : Fin n,
                ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ) +
            (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ) :=
        mul_le_mul_of_nonneg_left (add_le_add hV_sum hD_sum) (burkholderEvenConst_pos m).le
    _ = burkholderEvenConst m * (2 : ℝ) ^ (2 * m) *
          ((n : ℝ) ^ (m - 1) *
              ∑ j : Fin n,
                ∫ y, (coordExpect μ j (fun z ↦ (Δ j z) ^ 2) y) ^ m ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, (Δ j y) ^ (2 * m) ∂Measure.pi μ) := by ring

/-- **Complex leave-one-out even-order Burkholder–Rosenthal bound** for independent random
variables `Y : Fin n → Ω → E` on a probability space `(Ω, P)`. -/
theorem integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Fin n → Ω → E} (hY_meas : ∀ j, AEMeasurable (Y j) P) (hY_indep : iIndepFun Y P)
    {F : (Fin n → E) → ℂ} (hF_meas : Measurable F)
    {CF : ℝ} (hF_bdd : ∀ y, ‖F y‖ ≤ CF)
    (G : Fin n → (Fin n → E) → ℂ) (hG_meas : ∀ j, Measurable (G j))
    {CG : ℝ} (hG_bdd : ∀ j y, ‖G j y‖ ≤ CG)
    (hG_indep : ∀ j y u, G j (Function.update y j u) = G j y)
    {m : ℕ} (hm : 1 ≤ m) :
    let μ : Fin n → Measure E := fun j ↦ P.map (Y j)
    let Δ : Fin n → (Fin n → E) → ℂ := fun j y ↦ F y - G j y
    ∫ ω, ‖F (fun j ↦ Y j ω) - ∫ ω', F (fun j ↦ Y j ω') ∂P‖ ^ (2 * m) ∂P ≤
      (2 : ℝ) ^ (3 * m) * burkholderEvenConst m *
        ((n : ℝ) ^ (m - 1) *
            ∑ j : Fin n,
              ∫ y, (coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y) ^ m ∂Measure.pi μ +
          ∑ j : Fin n, ∫ y, ‖Δ j y‖ ^ (2 * m) ∂Measure.pi μ) := by
  intro μ Δ
  have hY_tup : AEMeasurable (fun ω j ↦ Y j ω) P := aemeasurable_pi_iff.2 hY_meas
  have hmap : P.map (fun ω j ↦ Y j ω) = Measure.pi μ := hY_indep.map_fun_eq_pi_map hY_meas
  have hmean : ∫ ω', F (fun j ↦ Y j ω') ∂P = ∫ y, F y ∂Measure.pi μ := by
    rw [← hmap, integral_map hY_tup hF_meas.aestronglyMeasurable]
  have hLHS :
      ∫ ω, ‖F (fun j ↦ Y j ω) - ∫ ω', F (fun j ↦ Y j ω') ∂P‖ ^ (2 * m) ∂P =
        ∫ y, ‖F y - ∫ z, F z ∂Measure.pi μ‖ ^ (2 * m) ∂Measure.pi μ := by
    rw [hmean]
    have hm_fn : Measurable (fun y : Fin n → E ↦
        ‖F y - ∫ z, F z ∂Measure.pi μ‖ ^ (2 * m)) :=
      (hF_meas.sub measurable_const).norm.pow_const (2 * m)
    exact (integral_map hY_tup hm_fn.aestronglyMeasurable).symm.trans (by rw [hmap])
  rw [hLHS]
  let Fre : (Fin n → E) → ℝ := fun y ↦ (F y).re
  let Fim : (Fin n → E) → ℝ := fun y ↦ (F y).im
  have hF_int : Integrable F (Measure.pi μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable CF (ae_of_all _ hF_bdd)
  have hre_mean : (∫ z, F z ∂Measure.pi μ).re = ∫ z, Fre z ∂Measure.pi μ := by
    simpa [Fre] using (Complex.reCLM.integral_comp_comm hF_int).symm
  have him_mean : (∫ z, F z ∂Measure.pi μ).im = ∫ z, Fim z ∂Measure.pi μ := by
    simpa [Fim] using (Complex.imCLM.integral_comp_comm hF_int).symm
  have hpt : ∀ y,
      ‖F y - ∫ z, F z ∂Measure.pi μ‖ ^ (2 * m) ≤
        (2 : ℝ) ^ (m - 1) *
          ((Fre y - ∫ z, Fre z ∂Measure.pi μ) ^ (2 * m) +
            (Fim y - ∫ z, Fim z ∂Measure.pi μ) ^ (2 * m)) := fun y ↦ by
    set w := F y - ∫ z, F z ∂Measure.pi μ
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hwre : w.re = Fre y - ∫ z, Fre z ∂Measure.pi μ := by simp [w, Fre, hre_mean]
    have hwim : w.im = Fim y - ∫ z, Fim z ∂Measure.pi μ := by simp [w, Fim, him_mean]
    calc ‖w‖ ^ (2 * m) = (‖w‖ ^ 2) ^ m := by rw [pow_mul]
      _ = (w.re ^ 2 + w.im ^ 2) ^ m := by rw [hsq]
      _ ≤ (2 : ℝ) ^ (m - 1) * ((w.re ^ 2) ^ m + (w.im ^ 2) ^ m) :=
          two_pow_add_le_pow_add (sq_nonneg w.re) (sq_nonneg w.im) hm
      _ = (2 : ℝ) ^ (m - 1) * (w.re ^ (2 * m) + w.im ^ (2 * m)) := by simp_rw [← pow_mul]
      _ = _ := by rw [hwre, hwim]
  have hCF : 0 ≤ CF := (norm_nonneg _).trans
    (hF_bdd (fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some))
  have hmbF : ‖∫ z, F z ∂Measure.pi μ‖ ≤ CF :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hF_int.norm (integrable_const CF) hF_bdd).trans_eq (by simp))
  have hΔ_bdd_all : ∀ j y, ‖Δ j y‖ ≤ CF + CG := fun j y ↦
    (norm_sub_le _ _).trans (add_le_add (hF_bdd y) (hG_bdd j y))
  have hproj_br (proj : ℂ → ℝ) (hproj_meas : Measurable proj)
      (hproj_sub : ∀ a b, proj (a - b) = proj a - proj b)
      (hproj_le : ∀ z, |proj z| ≤ ‖z‖) :
      ∫ y, (proj (F y) - ∫ z, proj (F z) ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ ≤
        burkholderEvenConst m * (2 : ℝ) ^ (2 * m) *
          ((n : ℝ) ^ (m - 1) *
              ∑ j : Fin n,
                ∫ y, (coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y) ^ m ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, ‖Δ j y‖ ^ (2 * m) ∂Measure.pi μ) := by
    have hbr := integral_sub_mean_pow_two_mul_le_of_leaveOneOut μ
      (hproj_meas.comp hF_meas) (fun y ↦ (hproj_le _).trans (hF_bdd y))
      (fun j y ↦ proj (G j y)) (fun j ↦ hproj_meas.comp (hG_meas j))
      (fun j y ↦ (hproj_le _).trans (hG_bdd j y))
      (fun j y u ↦ by simp [hG_indep j y u]) hm
    have hpart (j : Fin n) :
        ∫ y, (coordExpect μ j (fun z ↦ (proj (F z) - proj (G j z)) ^ 2) y) ^ m
            ∂Measure.pi μ ≤
          ∫ y, (coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y) ^ m ∂Measure.pi μ ∧
        ∫ y, (proj (F y) - proj (G j y)) ^ (2 * m) ∂Measure.pi μ ≤
          ∫ y, ‖Δ j y‖ ^ (2 * m) ∂Measure.pi μ := by
      have hΔ_meas : Measurable (Δ j) := hF_meas.sub (hG_meas j)
      have hΔ_bdd : ∀ z, ‖Δ j z‖ ≤ CF + CG := hΔ_bdd_all j
      have hce_nn : ∀ y, 0 ≤ coordExpect μ j (fun z ↦ (proj (F z) - proj (G j z)) ^ 2) y :=
        fun y ↦ by rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hce_norm_nn : ∀ y, 0 ≤ coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y :=
        fun y ↦ by rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hupd_norm_int (y : Fin n → E) :
          Integrable (fun u ↦ ‖Δ j (Function.update y j u)‖ ^ 2) (μ j) :=
        Integrable.of_bound (((hΔ_meas.norm.pow_const 2)).comp
          ((measurePreserving_update μ j).measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          ((CF + CG) ^ 2) (ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_bdd _) 2)
      have hce_norm_le (y : Fin n → E) :
          coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y ≤ (CF + CG) ^ 2 := by
        rw [coordExpect_def]
        exact (integral_mono (hupd_norm_int y) (integrable_const _) fun _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hΔ_bdd _) 2).trans_eq (by simp)
      have h1 (y : Fin n → E) :
          coordExpect μ j (fun z ↦ (proj (F z) - proj (G j z)) ^ 2) y ≤
            coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y := by
        rw [coordExpect_def, coordExpect_def]
        have ha : Integrable (fun u ↦ (proj (F (Function.update y j u)) -
            proj (G j (Function.update y j u))) ^ 2) (μ j) :=
          Integrable.of_bound
            ((((hproj_meas.comp hF_meas).sub (hproj_meas.comp (hG_meas j))).pow_const 2).comp
              ((measurePreserving_update μ j).measurable.comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            ((CF + CG) ^ 2) (ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hproj_sub, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hproj_le _).trans (hΔ_bdd _)) 2)
        refine integral_mono ha (hupd_norm_int y) fun _ ↦ ?_
        rw [← hproj_sub, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hproj_le _) 2
      constructor
      · refine integral_mono
          (Integrable.of_bound
            ((measurable_coordExpect μ j (((hproj_meas.comp hF_meas).sub
              (hproj_meas.comp (hG_meas j))).pow_const 2)).pow_const m).aestronglyMeasurable
            (((CF + CG) ^ 2) ^ m) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hce_nn y) m)]
              exact pow_le_pow_left₀ (hce_nn y) ((h1 y).trans (hce_norm_le y)) m))
          (Integrable.of_bound
            ((measurable_coordExpect μ j
              (hΔ_meas.norm.pow_const 2)).pow_const m).aestronglyMeasurable
            (((CF + CG) ^ 2) ^ m) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hce_norm_nn y) m)]
              exact pow_le_pow_left₀ (hce_norm_nn y) (hce_norm_le y) m))
          fun y ↦ pow_le_pow_left₀ (hce_nn y) (h1 y) m
      · refine integral_mono
          (Integrable.of_bound
            (((hproj_meas.comp hF_meas).sub
              (hproj_meas.comp (hG_meas j))).pow_const (2 * m)).aestronglyMeasurable
            ((CF + CG) ^ (2 * m)) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_pow, ← hproj_sub]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hproj_le _).trans (hΔ_bdd y)) _))
          (Integrable.of_bound (hΔ_meas.norm.pow_const (2 * m)).aestronglyMeasurable
            ((CF + CG) ^ (2 * m)) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_bdd y) _))
          fun y ↦ by
            rw [← hproj_sub, ← (even_two_mul m).pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hproj_le _) _
    refine hbr.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hpart j).1) (by positivity))
      (Finset.sum_le_sum fun j _ ↦ (hpart j).2))
      (mul_nonneg (burkholderEvenConst_pos m).le (by positivity)))
  have hint_norm :
      Integrable (fun y ↦ ‖F y - ∫ z, F z ∂Measure.pi μ‖ ^ (2 * m)) (Measure.pi μ) :=
    Integrable.of_bound ((hF_meas.sub measurable_const).norm.pow_const _).aestronglyMeasurable
      ((2 * CF) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        linarith [norm_sub_le (F y) (∫ z, F z ∂Measure.pi μ), hF_bdd y, hmbF])
  have hint_proj (proj : ℂ → ℝ) (hproj_meas : Measurable proj)
      (hproj_le : ∀ z, |proj z| ≤ ‖z‖)
      (hproj_mean : ∫ z, proj (F z) ∂Measure.pi μ = proj (∫ z, F z ∂Measure.pi μ)) :
      Integrable (fun y ↦ (proj (F y) - ∫ z, proj (F z) ∂Measure.pi μ) ^ (2 * m))
        (Measure.pi μ) :=
    Integrable.of_bound
      (((hproj_meas.comp hF_meas).sub measurable_const).pow_const _).aestronglyMeasurable
      ((2 * CF) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow, hproj_mean]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
        linarith [abs_sub (proj (F y)) (proj (∫ z, F z ∂Measure.pi μ)),
          (hproj_le (F y)).trans (hF_bdd y), (hproj_le _).trans hmbF])
  have hint_re := hint_proj Complex.re Complex.continuous_re.measurable Complex.abs_re_le_norm
    hre_mean.symm
  have hint_im := hint_proj Complex.im Complex.continuous_im.measurable Complex.abs_im_le_norm
    him_mean.symm
  have hre_le := hproj_br Complex.re Complex.continuous_re.measurable (fun _ _ ↦ rfl)
    Complex.abs_re_le_norm
  have him_le := hproj_br Complex.im Complex.continuous_im.measurable (fun _ _ ↦ rfl)
    Complex.abs_im_le_norm
  have hpow2 : (2 : ℝ) ^ (m - 1) * (2 * (burkholderEvenConst m * (2 : ℝ) ^ (2 * m))) =
      (2 : ℝ) ^ (3 * m) * burkholderEvenConst m := by
    have h1 : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (3 * m) := by
      rw [← pow_add]; congr 1; omega
    calc (2 : ℝ) ^ (m - 1) * (2 * (burkholderEvenConst m * (2 : ℝ) ^ (2 * m)))
        = ((2 : ℝ) ^ (m - 1) * 2 * (2 : ℝ) ^ (2 * m)) * burkholderEvenConst m := by ring
      _ = (2 : ℝ) ^ (3 * m) * burkholderEvenConst m := by rw [h1, h2]
  calc ∫ y, ‖F y - ∫ z, F z ∂Measure.pi μ‖ ^ (2 * m) ∂Measure.pi μ
      ≤ ∫ y, (2 : ℝ) ^ (m - 1) *
          ((Fre y - ∫ z, Fre z ∂Measure.pi μ) ^ (2 * m) +
            (Fim y - ∫ z, Fim z ∂Measure.pi μ) ^ (2 * m)) ∂Measure.pi μ :=
        integral_mono hint_norm ((hint_re.add hint_im).const_mul _) hpt
    _ = (2 : ℝ) ^ (m - 1) *
          (∫ y, (Fre y - ∫ z, Fre z ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ +
            ∫ y, (Fim y - ∫ z, Fim z ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ) := by
        rw [integral_const_mul, integral_add hint_re hint_im]
    _ ≤ (2 : ℝ) ^ (m - 1) * (2 * (burkholderEvenConst m * (2 : ℝ) ^ (2 * m)) *
          ((n : ℝ) ^ (m - 1) *
              ∑ j : Fin n,
                ∫ y, (coordExpect μ j (fun z ↦ ‖Δ j z‖ ^ 2) y) ^ m ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, ‖Δ j y‖ ^ (2 * m) ∂Measure.pi μ)) := by
        gcongr; linarith
    _ = _ := by rw [← mul_assoc, hpow2]

end LeaveOneOutBurkholder

end ProbabilityTheory

/-! ### Real-to-complex spectral measures and exact companion resolvent trace identity -/

namespace Matrix

section CompanionResolvent

/-- Mapping a real symmetric (Hermitian) matrix into `ℂ` produces a complex Hermitian matrix. -/
theorem bbpHerm_map_ofReal {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have hij := congrFun (congrFun hM.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial] at hij
  exact congrArg Complex.ofReal hij

/-- Mapping a real symmetric matrix into `ℂ` preserves its empirical spectral measure. -/
theorem bbpSpecMeas_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).spectralMeasure (bbpHerm_map_ofReal hM) = M.spectralMeasure hM := by
  rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  apply Multiset.map_injective Complex.ofReal_injective
  have h1 := (bbpHerm_map_ofReal hM).roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  have hsplits : M.charpoly.Splits := by
    rw [hM.charpoly_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hroots :
      (M.charpoly.map Complex.ofRealHom).roots = M.charpoly.roots.map Complex.ofReal :=
    hsplits.roots_map Complex.ofRealHom
  have h1' : Multiset.map (fun i ↦ ((bbpHerm_map_ofReal hM).eigenvalues i : ℂ))
      Finset.univ.val = (M.map Complex.ofReal).charpoly.roots := by
    simpa [RCLike.ofReal_eq_complex_ofReal] using h1.symm
  calc Multiset.map Complex.ofReal
        (Multiset.map (bbpHerm_map_ofReal hM).eigenvalues Finset.univ.val)
      = Multiset.map (fun i ↦ ((bbpHerm_map_ofReal hM).eigenvalues i : ℂ))
          Finset.univ.val := by rw [Multiset.map_map]; rfl
    _ = (M.map Complex.ofReal).charpoly.roots := h1'
    _ = (M.charpoly.map Complex.ofRealHom).roots := by rw [hchar]
    _ = M.charpoly.roots.map Complex.ofReal := hroots
    _ = Multiset.map Complex.ofReal (Multiset.map hM.eigenvalues Finset.univ.val) := by
        rw [h2]; rfl

/-- For any real symmetric matrix `M` and nonreal `z`, the Stieltjes transform of `M`'s empirical
spectral measure equals `(card ι)⁻¹ * tr ((M.map Complex.ofReal - z • 1)⁻¹)`. -/
theorem resolventTransform_spectralMeasure_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (M.spectralMeasure hM : Measure ℝ) z =
      ((Fintype.card ι : ℕ) : ℂ)⁻¹ * (M.map Complex.ofReal - z • 1)⁻¹.trace := by
  rw [← bbpSpecMeas_map_ofReal hM]
  exact resolventTransform_spectralMeasure (M.map Complex.ofReal) (bbpHerm_map_ofReal hM)
    ((bbpHerm_map_ofReal hM).notMem_spectrum_of_im_ne_zero hz)

open scoped Matrix.Norms.L2Operator in
/-- For any real symmetric matrix `M` and nonreal `z`,
`‖resolventTransform (M.spectralMeasure hM) z‖ ≤ |z.im|⁻¹`. -/
theorem norm_resolventTransform_spectralMeasure_real_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform (M.spectralMeasure hM : Measure ℝ) z‖ ≤ |z.im|⁻¹ := by
  rw [resolventTransform_spectralMeasure_real hM hz]
  refine (Matrix.norm_normalized_trace_le_l2_opNorm _).trans ?_
  simpa only [RCLike.im_to_complex] using
    (bbpHerm_map_ofReal hM).l2_opNorm_inv_sub_smul_one_le hz

/-- **Exact companion resolvent trace identity**: for any rectangular complex matrix `Y` of shape
`p × n` and any nonreal `z : ℂ`,
`tr ((Yᴴ * Y - z • 1)⁻¹) - tr ((Y * Yᴴ - z • 1)⁻¹) = (p - n) / z`. -/
theorem trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self {p n : ℕ}
    (Y : Matrix (Fin p) (Fin n) ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ((Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).trace -
      ((Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹).trace =
        ((p : ℂ) - (n : ℂ)) / z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hM : (Y * Yᴴ).IsHermitian := isHermitian_mul_conjTranspose_self Y
  have hN : (Yᴴ * Y).IsHermitian := isHermitian_conjTranspose_mul_self Y
  have huM : IsUnit (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) :=
    hM.isUnit_sub_smul_one_of_im_ne_zero hz
  have huN : IsUnit (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    hN.isUnit_sub_smul_one_of_im_ne_zero hz
  set RM := (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹
  set RN := (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  have hRM : (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) * RM = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huM)
  have hRN : RN * (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huN)
  have hRM_l : RM * (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huM)
  have hcomm : Yᴴ * (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) =
      (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * Yᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hinter : RN * Yᴴ = Yᴴ * RM := by
    calc RN * Yᴴ = RN * (Yᴴ * ((Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) * RM)) := by
          rw [hRM, Matrix.mul_one]
      _ = RN * ((Yᴴ * (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))) * RM) := by
          simp only [Matrix.mul_assoc]
      _ = RN * (((Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * Yᴴ) * RM) := by
          rw [hcomm]
      _ = (RN * (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ))) * (Yᴴ * RM) := by
          simp only [Matrix.mul_assoc]
      _ = Yᴴ * RM := by rw [hRN, Matrix.one_mul]
  have htr1 : (RN * Yᴴ * Y).trace = (n : ℂ) + z * RN.trace := by
    have hmul : RN * (Yᴴ * Y) = 1 + z • RN := by
      have h1 : RN * (Yᴴ * Y) - z • RN = 1 := by
        simpa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hRN
      exact eq_add_of_sub_eq h1
    rw [Matrix.mul_assoc, hmul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_smul, smul_eq_mul]
  have htr2 : (RN * Yᴴ * Y).trace = (p : ℂ) + z * RM.trace := by
    have hmul : RM * (Y * Yᴴ) = 1 + z • RM := by
      have h1 : RM * (Y * Yᴴ) - z • RM = 1 := by
        simpa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hRM_l
      exact eq_add_of_sub_eq h1
    have hcyc : (RN * Yᴴ * Y).trace = (RM * (Y * Yᴴ)).trace := by
      rw [hinter, Matrix.mul_assoc, Matrix.trace_mul_comm Yᴴ (RM * Y), Matrix.mul_assoc]
    rw [hcyc, hmul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_smul, smul_eq_mul]
  have heq : z * (RN.trace - RM.trace) = (p : ℂ) - (n : ℂ) := by
    linear_combination htr2 - htr1
  exact (eq_div_iff hz0).2 (by simpa [mul_comm] using heq)

/-- Complexified square-root factorization of `companionSampleCovariance A Z` as `Yᴴ * Y`. -/
theorem companionSampleCovariance_map_ofReal_eq {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    let Y : Matrix (Fin p) (Fin n) ℂ :=
      (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)).map Complex.ofReal)
    (companionSampleCovariance A Z).map Complex.ofReal = Yᴴ * Y := by
  intro Y
  rw [companionSampleCovariance_eq_transpose_mul_self hA Z]
  ext i j
  simp only [Y, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- Complexified square-root factorization of `anisotropicSampleCovariance A Z` as `Y * Yᴴ`. -/
theorem anisotropicSampleCovariance_map_ofReal_eq {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    let Y : Matrix (Fin p) (Fin n) ℂ :=
      (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)).map Complex.ofReal)
    (anisotropicSampleCovariance A Z).map Complex.ofReal = Y * Yᴴ := by
  intro Y
  rw [anisotropicSampleCovariance_eq_self_mul_transpose A Z]
  ext i j
  simp only [Y, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- Exact companion Stieltjes identity between `companionSampleCovariance A Z` and
`anisotropicSampleCovariance A Z`. -/
theorem resolventTransform_spectralMeasure_companionSampleCovariance_eq {p n : ℕ}
    [Nonempty (Fin p)] [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((companionSampleCovariance A Z).spectralMeasure
      (isHermitian_companionSampleCovariance hA Z) : Measure ℝ) z =
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform ((anisotropicSampleCovariance A Z).spectralMeasure
          (isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z +
        ((p : ℂ) - (n : ℂ)) / ((n : ℂ) * z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [resolventTransform_spectralMeasure_real _ hz, resolventTransform_spectralMeasure_real _ hz,
    Fintype.card_fin, Fintype.card_fin]
  let Y : Matrix (Fin p) (Fin n) ℂ :=
    (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)).map Complex.ofReal)
  have htr := trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self Y hz
  rw [← companionSampleCovariance_map_ofReal_eq hA Z,
    ← anisotropicSampleCovariance_map_ofReal_eq A Z] at htr
  have htr' : ((companionSampleCovariance A Z).map Complex.ofReal - z • 1)⁻¹.trace =
      ((anisotropicSampleCovariance A Z).map Complex.ofReal - z • 1)⁻¹.trace +
        ((p : ℂ) - (n : ℂ)) / z := eq_add_of_sub_eq' htr
  rw [htr']
  field_simp [hp0, hn0, hz0]

end CompanionResolvent

end Matrix

/-! ### Column-level rank bounds and McDiarmid exponential concentration -/

namespace ProbabilityTheory

section ColumnConcentration

/-- Builds a `p × n` real matrix from its `n` column vectors `Y : Fin n → Fin p → ℝ`. -/
def matrixOfCols {p n : ℕ} (Y : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  fun i j ↦ Y j i

theorem matrixOfCols_def {p n : ℕ} (Y : Fin n → Fin p → ℝ) :
    matrixOfCols Y = fun i j ↦ Y j i := rfl

@[simp] theorem matrixOfCols_apply {p n : ℕ} (Y : Fin n → Fin p → ℝ)
    (i : Fin p) (j : Fin n) :
    matrixOfCols Y i j = Y j i := rfl

@[simp] theorem matrixOfCols_cols {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) :
    matrixOfCols (fun j i ↦ Z i j) = Z := rfl

theorem measurable_matrixOfCols (p n : ℕ) :
    Measurable (matrixOfCols : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ) :=
  Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)

/-- Changing a single column `k` perturbs `matrixOfCols Y` by rank at most `1`. -/
theorem rank_matrixOfCols_sub_le_one {p n : ℕ} (k : Fin n) (Y Y' : Fin n → Fin p → ℝ)
    (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
    (matrixOfCols Y - matrixOfCols Y').rank ≤ 1 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  let L : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ ↦ Y k i - Y' k i
  let R : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ if j = k then 1 else 0
  refine ⟨L, R, ?_⟩
  ext i j
  simp only [L, R, Matrix.sub_apply, matrixOfCols_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · subst hj; rfl
  · rw [hYY' j hj, sub_self]

/-- Changing a single column `k` perturbs `companionSampleCovariance A (matrixOfCols Y)`
(complexified) by rank at most `2`. -/
theorem rank_companionSampleCovariance_map_ofReal_sub_le_two {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (k : Fin n)
    (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
    ((Matrix.companionSampleCovariance A (matrixOfCols Y)).map Complex.ofReal -
      (Matrix.companionSampleCovariance A (matrixOfCols Y')).map Complex.ofReal).rank ≤ 2 := by
  let M : Matrix (Fin p) (Fin p) ℝ := (Real.sqrt (n : ℝ))⁻¹ • CFC.sqrt A
  let X : Matrix (Fin p) (Fin n) ℂ :=
    (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * matrixOfCols Y)).map Complex.ofReal)
  let X' : Matrix (Fin p) (Fin n) ℂ :=
    (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * matrixOfCols Y')).map Complex.ofReal)
  have h1 :
      (Matrix.companionSampleCovariance A (matrixOfCols Y)).map Complex.ofReal = Xᴴ * X :=
    Matrix.companionSampleCovariance_map_ofReal_eq hA (matrixOfCols Y)
  have h2 :
      (Matrix.companionSampleCovariance A (matrixOfCols Y')).map Complex.ofReal = X'ᴴ * X' :=
    Matrix.companionSampleCovariance_map_ofReal_eq hA (matrixOfCols Y')
  rw [h1, h2]
  have hdiff : X - X' = (M * (matrixOfCols Y - matrixOfCols Y')).map Complex.ofRealHom := by
    have hcoe (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl
    ext i j
    simp only [X, X', M, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, hcoe, ← Complex.ofReal_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro l _; ring
  have hXrank : (X - X').rank ≤ 1 := by
    rw [hdiff, Matrix.rank_map]
    exact (Matrix.rank_mul_le_right M _).trans (rank_matrixOfCols_sub_le_one k Y Y' hYY')
  have hgram : (Xᴴ * X - X'ᴴ * X').rank ≤ 2 * (Xᴴ - X'ᴴ).rank := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le Xᴴ X'ᴴ
  rw [← Matrix.conjTranspose_sub, Matrix.rank_conjTranspose_of_field] at hgram
  omega

/-- Changing a single column `k` perturbs `companionSampleCovariance A (matrixOfCols Y)`
(over `ℝ`) by rank at most `2`. -/
theorem rank_companionSampleCovariance_sub_le_two {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (k : Fin n)
    (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
    (Matrix.companionSampleCovariance A (matrixOfCols Y) -
      Matrix.companionSampleCovariance A (matrixOfCols Y')).rank ≤ 2 := by
  have hmap : ((Matrix.companionSampleCovariance A (matrixOfCols Y) -
      Matrix.companionSampleCovariance A (matrixOfCols Y')).map Complex.ofRealHom).rank =
      (Matrix.companionSampleCovariance A (matrixOfCols Y) -
      Matrix.companionSampleCovariance A (matrixOfCols Y')).rank :=
    Matrix.rank_map _ Complex.ofRealHom
  rw [← hmap]
  have hsub : (Matrix.companionSampleCovariance A (matrixOfCols Y) -
      Matrix.companionSampleCovariance A (matrixOfCols Y')).map Complex.ofRealHom =
      (Matrix.companionSampleCovariance A (matrixOfCols Y)).map Complex.ofReal -
      (Matrix.companionSampleCovariance A (matrixOfCols Y')).map Complex.ofReal := by
    ext i j; simp
  rw [hsub]
  exact rank_companionSampleCovariance_map_ofReal_sub_le_two hA k Y Y' hYY'

/-- Changing a single column `k` changes the companion Stieltjes transform at `z` (`z.im ≠ 0`)
by at most `2 / (n * |z.im|)`. -/
theorem norm_resolventTransform_companionSampleCovariance_sub_le {p n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (k : Fin n)
    (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ) z -
        resolventTransform ((Matrix.companionSampleCovariance A (matrixOfCols Y')).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hA
            (matrixOfCols Y')) : Measure ℝ) z‖ ≤
      2 / ((n : ℝ) * |z.im|) := by
  rw [← Matrix.bbpSpecMeas_map_ofReal (Matrix.isHermitian_companionSampleCovariance hA _),
    ← Matrix.bbpSpecMeas_map_ofReal (Matrix.isHermitian_companionSampleCovariance hA _)]
  have h1 := Matrix.bbpHerm_map_ofReal
    (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y))
  have h2 := Matrix.bbpHerm_map_ofReal
    (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y'))
  refine (h1.norm_resolventTransform_spectralMeasure_sub_le_rank h2 hz).trans ?_
  rw [Fintype.card_fin]
  gcongr
  exact_mod_cast rank_companionSampleCovariance_map_ofReal_sub_le_two hA k Y Y' hYY'

/-- Changing a single column `k` changes the companion empirical spectral CDF at `t` by at most
`2 / n`. -/
theorem abs_spectralMeasure_companionSampleCovariance_Iic_sub_le {p n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (k : Fin n)
    (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) (t : ℝ) :
    |((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ).real
          (Set.Iic t) -
        ((Matrix.companionSampleCovariance A (matrixOfCols Y')).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y')) : Measure ℝ).real
          (Set.Iic t)| ≤
      2 / (n : ℝ) := by
  refine ((Matrix.isHermitian_companionSampleCovariance hA
    (matrixOfCols Y)).abs_spectralMeasure_Iic_sub_le_rank_div_card
    (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y')) t).trans ?_
  rw [Fintype.card_fin]
  gcongr
  exact_mod_cast rank_companionSampleCovariance_sub_le_two hA k Y Y' hYY'

/-- The map `Y ↦ companionSampleCovariance A (matrixOfCols Y)` is measurable. -/
theorem measurable_companionSampleCovariance_matrixOfCols {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      Matrix.companionSampleCovariance A (matrixOfCols Y)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hdef : (fun Y : Fin n → Fin p → ℝ ↦
      Matrix.companionSampleCovariance A (matrixOfCols Y) i j) =
      fun Y ↦ (n : ℝ)⁻¹ * ∑ l : Fin p, (∑ m : Fin p, Y i m * A m l) * Y j l := by
    funext Y
    simp only [Matrix.companionSampleCovariance_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, matrixOfCols_apply, smul_eq_mul]
  rw [hdef]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    (Finset.measurable_sum _ fun m _ ↦
      ((measurable_pi_apply m).comp (measurable_pi_apply i)).mul measurable_const).mul
      ((measurable_pi_apply l).comp (measurable_pi_apply j)))

/-- The companion Stieltjes transform as a function of the column tuple `Y` is measurable. -/
theorem measurable_resolventTransform_companionSampleCovariance_matrixOfCols {p n : ℕ}
    [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      resolventTransform ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ) z) := by
  have hfun : (fun Y : Fin n → Fin p → ℝ ↦
      resolventTransform ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ) z) =
      fun Y ↦ ((n : ℂ)⁻¹ *
        ((Matrix.companionSampleCovariance A (matrixOfCols Y)).map Complex.ofReal -
          z • 1)⁻¹.trace) := by
    funext Y
    rw [Matrix.resolventTransform_spectralMeasure_real _ hz, Fintype.card_fin]
  rw [hfun]
  have hm_sub : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (Matrix.companionSampleCovariance A (matrixOfCols Y)).map Complex.ofReal - z • 1) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.map_apply]
      exact (Complex.measurable_ofReal.comp
        (Matrix.measurable_apply.comp
          (measurable_companionSampleCovariance_matrixOfCols A))).sub measurable_const
  have hm_tr : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply
  exact measurable_const.mul (hm_tr.comp (measurable_inv.comp hm_sub))

/-- The companion empirical spectral CDF at `t` as a function of the column tuple `Y` is
measurable. -/
theorem measurable_spectralMeasure_companionSampleCovariance_Iic_matrixOfCols {p n : ℕ}
    [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (t : ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ).real
        (Set.Iic t)) := by
  have hm_eval : Measurable (fun μ : Measure ℝ ↦ μ.real (Set.Iic t)) := by
    simp only [Measure.real]
    exact (Measure.measurable_coe measurableSet_Iic).ennreal_toReal
  let H : (Fin n → Fin p → ℝ) → {M : Matrix (Fin n) (Fin n) ℝ // M.IsHermitian} :=
    fun Y ↦ ⟨Matrix.companionSampleCovariance A (matrixOfCols Y),
      Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)⟩
  exact hm_eval.comp (Matrix.measurable_spectralMeasure.subtype_val.comp
    ((measurable_companionSampleCovariance_matrixOfCols A).subtype_mk : Measurable H))

/-- Grouping mutually independent matrix entries by columns yields mutually independent columns. -/
theorem iIndepFun_cols_of_iIndepFun_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P) :
    iIndepFun (fun (j : Fin n) ω (i : Fin p) ↦ Z ω i j) P := by
  let emb (j : Fin n) : Fin p ↪ Fin p × Fin n :=
    ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let S : Fin n → Finset (Fin p × Fin n) := fun j ↦ Finset.univ.map (emb j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S, emb, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨_, rfl⟩
    rcases hx₂ with ⟨_, h⟩
    exact hne (Prod.mk.inj h).2.symm
  have hblocks := hZ_indep.finsets_comp (fun ij ↦ hZ_meas ij.1 ij.2) S hdisj
  let g : (j : Fin n) → ((k : S j) → ℝ) → (Fin p → ℝ) :=
    fun j u i ↦ u ⟨(i, j), Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg_meas (j : Fin n) : Measurable (g j) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  simpa [g, Function.comp_def] using hblocks.comp g hg_meas

/-- Each column of an entrywise a.e.-measurable random matrix is a.e.-measurable. -/
theorem aemeasurable_cols_of_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P) (j : Fin n) :
    AEMeasurable (fun ω (i : Fin p) ↦ Z ω i j) P :=
  aemeasurable_pi_iff.2 fun i ↦ hZ_meas i j

private theorem sum_companion_stieltjes_proxy_eq (n : ℕ) [Nonempty (Fin n)] {z : ℂ}
    (hz : z.im ≠ 0) :
    (∑ _ : Fin n, (2 / ((n : ℝ) * |z.im|)).toNNReal ^ 2 / 4) =
      ((n : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ := by
  ext
  rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (fun _ ↦ by positivity),
    NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (sq_nonneg z.im)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hz' : |z.im| ≠ 0 := abs_ne_zero.2 hz
  field_simp [hn, hz']
  rw [sq_abs]

private theorem two_sided_measureReal_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {σ : ℝ≥0} (hsub : HasSubgaussianMGF Y σ P) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (σ : ℝ))) :=
  TauCeti.measureReal_le_abs_le_add.trans
    ((add_le_add (hsub.measure_ge_le hε) (hsub.neg.measure_ge_le hε)).trans_eq (by ring))

/-- **Sub-Gaussian concentration for any 1-Lipschitz real functional of the companion Stieltjes
transform** under independent columns. -/
theorem hasSubgaussianMGF_linear_resolventTransform_companionSampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {z : ℂ} (hz : z.im ≠ 0) (L : ℂ → ℝ) (hL_meas : Measurable L)
    (hL_lip : ∀ u v : ℂ, |L u - L v| ≤ ‖u - v‖) :
    HasSubgaussianMGF
      (fun ω ↦ L (resolventTransform ((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ) z) -
        ∫ ω', L (resolventTransform ((Matrix.companionSampleCovariance A (Z ω')).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω')) : Measure ℝ) z) ∂P)
      ((n : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ P := by
  let f : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦
    L (resolventTransform ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ) z)
  have hf_meas : Measurable f :=
    hL_meas.comp (measurable_resolventTransform_companionSampleCovariance_matrixOfCols hA hz)
  have hf_bd (k : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
      |f Y - f Y'| ≤ 2 / ((n : ℝ) * |z.im|) :=
    (hL_lip _ _).trans
      (norm_resolventTransform_companionSampleCovariance_sub_le hA k Y Y' hYY' hz)
  have hcols_indep := iIndepFun_cols_of_iIndepFun_entries hZ_meas hZ_indep
  have hcols_meas := aemeasurable_cols_of_entries hZ_meas
  have hsub := hcols_indep.hasSubgaussianMGF_of_bounded_differences hcols_meas f hf_meas
    (fun _ ↦ (2 / ((n : ℝ) * |z.im|)).toNNReal)
    (fun k Y Y' hYY' ↦ (hf_bd k Y Y' hYY').trans_eq (Real.coe_toNNReal _ (by positivity)).symm)
  rw [sum_companion_stieltjes_proxy_eq n hz] at hsub
  simpa [f] using hsub

/-- **Integrability of the companion Stieltjes transform** under independent entries. -/
theorem integrable_resolventTransform_companionSampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ) z) P := by
  have hm : AEMeasurable (fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ) z) P :=
    (measurable_resolventTransform_companionSampleCovariance_matrixOfCols hA hz).comp_aemeasurable
      (aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ_meas))
  refine Integrable.of_bound hm.aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun ω ↦ ?_)
  exact Matrix.norm_resolventTransform_spectralMeasure_real_le
    (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) hz

/-- **Two-sided column-level McDiarmid exponential tail bound for the companion Stieltjes
transform**: for `z.im ≠ 0` and `0 ≤ ε`,
`P.real {ω | ε ≤ ‖m_n(ω) - ∫ m_n‖} ≤ 4 * exp (-n * z.im ^ 2 * ε ^ 2 / 4)`. -/
theorem measureReal_norm_resolventTransform_companionSampleCovariance_sub_mean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖resolventTransform
          ((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ) z -
        ∫ ω', resolventTransform
          ((Matrix.companionSampleCovariance A (Z ω')).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω')) : Measure ℝ) z ∂P‖} ≤
      4 * Real.exp (-(n : ℝ) * z.im ^ 2 * ε ^ 2 / 4) := by
  let m : Ω → ℂ := fun ω ↦ resolventTransform
    ((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ) z
  have hm_int := integrable_resolventTransform_companionSampleCovariance hA hZ_meas hz
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hsq_decomp (ω : Ω) :
      ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 =
        ((m ω).re - ∫ ω', (m ω').re ∂P) ^ 2 +
          ((m ω).im - ∫ ω', (m ω').im ∂P) ^ 2 := by
    rw [show (∫ ω', (m ω').re ∂P) = (∫ ω', m ω' ∂P).re by
        simpa using Complex.reCLM.integral_comp_comm hm_int,
      show (∫ ω', (m ω').im ∂P) = (∫ ω', m ω' ∂P).im by
        simpa using Complex.imCLM.integral_comp_comm hm_int,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hincl : {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ⊆
      {ω | δ ≤ |(m ω).re - ∫ ω', (m ω').re ∂P|} ∪
        {ω | δ ≤ |(m ω).im - ∫ ω', (m ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [hsq _ hlt.1, hsq _ hlt.2, hsq_decomp ω, sq_le_sq' (by linarith) hω]
  let σ : ℝ≥0 := ((n : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹
  have hexp : -δ ^ 2 / (2 * (σ : ℝ)) = -(n : ℝ) * z.im ^ 2 * ε ^ 2 / 4 := by
    rw [show (σ : ℝ) = ((n : ℝ) * z.im ^ 2)⁻¹ by
      dsimp only [σ]; rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (sq_nonneg z.im)]]
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
    have hz2 : z.im ^ 2 ≠ 0 := pow_ne_zero 2 hz
    field_simp [hn, hz2]; ring
  have hre := two_sided_measureReal_of_subgaussian
    (hasSubgaussianMGF_linear_resolventTransform_companionSampleCovariance hA hZ_meas hZ_indep hz
      Complex.re Complex.continuous_re.measurable
      fun u v ↦ Complex.sub_re u v ▸ Complex.abs_re_le_norm _) hδ
  have him := two_sided_measureReal_of_subgaussian
    (hasSubgaussianMGF_linear_resolventTransform_companionSampleCovariance hA hZ_meas hZ_indep hz
      Complex.im Complex.continuous_im.measurable
      fun u v ↦ Complex.sub_im u v ▸ Complex.abs_im_le_norm _) hδ
  rw [hexp] at hre him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Two-sided column-level McDiarmid exponential tail bound for the companion empirical spectral
CDF**: for any `t : ℝ` and `0 ≤ ε`,
`P.real {ω | ε ≤ |F_n(t) - ∫ F_n(t)|} ≤ 2 * exp (-n * ε ^ 2 / 2)`. -/
theorem measureReal_abs_spectralMeasure_companionSampleCovariance_Iic_sub_mean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |((Matrix.companionSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω)) : Measure ℝ).real
            (Set.Iic t) -
          ∫ ω', ((Matrix.companionSampleCovariance A (Z ω')).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance hA (Z ω')) : Measure ℝ).real
            (Set.Iic t) ∂P|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  let f : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦
    ((Matrix.companionSampleCovariance A (matrixOfCols Y)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance hA (matrixOfCols Y)) : Measure ℝ).real
      (Set.Iic t)
  have hf_meas : Measurable f :=
    measurable_spectralMeasure_companionSampleCovariance_Iic_matrixOfCols hA t
  have hf_bd (k : Fin n) (Y Y' : Fin n → Fin p → ℝ) (hYY' : ∀ l, l ≠ k → Y l = Y' l) :
      |f Y - f Y'| ≤ 2 / (n : ℝ) :=
    abs_spectralMeasure_companionSampleCovariance_Iic_sub_le hA k Y Y' hYY' t
  have hmc := (iIndepFun_cols_of_iIndepFun_entries hZ_meas
    hZ_indep).measureReal_abs_sub_integral_ge_le_of_bounded_differences
    (aemeasurable_cols_of_entries hZ_meas) f hf_meas (fun _ ↦ (2 / (n : ℝ)).toNNReal)
    (fun k Y Y' hYY' ↦ (hf_bd k Y Y' hYY').trans_eq (Real.coe_toNNReal _ (by positivity)).symm) hε
  have hexp : -2 * ε ^ 2 / (∑ _ : Fin n, (((2 / (n : ℝ)).toNNReal : ℝ≥0) : ℝ) ^ 2) =
      -(n : ℝ) * ε ^ 2 / 2 := by
    simp only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
    field_simp [hn]
  rw [hexp] at hmc
  simpa [f] using hmc

end ColumnConcentration

end ProbabilityTheory
