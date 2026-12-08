module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Positive Operator Product Trace Equivalence

This module establishes the positive operator product vanishing equivalences (repaired
Bottazzi--Conde Lemma 3.3):

1. For any bounded positive operators `A, B : H →L[ℂ] H` (`0 ≤ A`, `0 ≤ B`),
   `B.posSqrt ∘L A.posSqrt = 0 ↔ B ∘L A = 0` unconditionally
   (`ContinuousLinearMap.posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg`).
2. When `A ∘L B` lies in the trace-class ideal, `A ∘L B = 0 ↔ (A ∘L B).operatorTrace = 0`
   (`ContinuousLinearMap.operatorTrace_comp_eq_zero_iff_of_nonneg`), and all four conditions
   `A ∘L B = 0`, `B ∘L A = 0`, `B.posSqrt ∘L A.posSqrt = 0`, and `(A ∘L B).operatorTrace = 0`
   are equivalent (`ContinuousLinearMap.operatorTrace_comp_eq_zero_iff_posSqrt`).

## Main declarations

- `ContinuousLinearMap.posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg`
- `ContinuousLinearMap.operatorTrace_comp_eq_zero_iff_of_nonneg`
- `ContinuousLinearMap.operatorTrace_comp_eq_zero_iff_posSqrt`
-/

@[expose] public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ENNReal InnerProduct InnerProductSpace NNReal

namespace ContinuousLinearMap

section PositiveProductTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cfc_apply_eq_zero_of_apply_eq_zero' {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A)) (hf0 : f 0 = 0)
    {x : H} (hx : A x = 0) : cfc f A x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hAx : A x = ((0 : ℝ) : ℂ) • x := by simp [hx]
    simpa [hf0] using cfc_apply_of_eigenvector hA hx0 hAx hf

private lemma posSqrt_eq_cfc_real {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    A.posSqrt = cfc Real.sqrt A := by
  have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hC_nn : 0 ≤ cfc Real.sqrt A :=
    cfc_nonneg fun r _ ↦ Real.sqrt_nonneg r
  have hCC : cfc Real.sqrt A ∘L cfc Real.sqrt A = A := by
    rw [← ContinuousLinearMap.mul_def,
      ← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
        Real.continuous_sqrt.continuousOn]
    have heq : cfc (fun r : ℝ ↦ Real.sqrt r * Real.sqrt r) A = cfc id A :=
      cfc_congr fun r hr ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hr)
    rw [heq, cfc_id ℝ A]
  have hsa_sq : IsSelfAdjoint A.posSqrt :=
    (nonneg_iff_isPositive.mp A.posSqrt_nonneg).isSelfAdjoint
  have h1 : A.posSqrt = A.posSqrt.modulus :=
    eq_modulus_iff.2 ⟨nonneg_iff_isPositive.mp A.posSqrt_nonneg,
      by rw [hsa_sq.adjoint_eq]⟩
  have h2 : cfc Real.sqrt A = A.posSqrt.modulus :=
    eq_modulus_iff.2 ⟨nonneg_iff_isPositive.mp hC_nn,
      by rw [hCC, hsa_sq.adjoint_eq, posSqrt_comp_posSqrt hA]⟩
  exact h1.trans h2.symm

/-- **Unconditional positive product vanishing (Bottazzi--Conde Lemma 3.3 (3) ↔ (4)):**
for any bounded positive operators `A, B : H →L[ℂ] H` (`0 ≤ A`, `0 ≤ B`),
`B.posSqrt ∘L A.posSqrt = 0 ↔ B ∘L A = 0`. -/
theorem posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    B.posSqrt ∘L A.posSqrt = 0 ↔ B ∘L A = 0 := by
  constructor
  · intro h
    calc B ∘L A
        = (B.posSqrt ∘L B.posSqrt) ∘L (A.posSqrt ∘L A.posSqrt) := by
          rw [posSqrt_comp_posSqrt hB, posSqrt_comp_posSqrt hA]
      _ = B.posSqrt ∘L (B.posSqrt ∘L A.posSqrt) ∘L A.posSqrt := by
          simp only [comp_assoc]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  · intro h
    have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
    have hB_sa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint
    have hAB0 : A ∘L B = 0 := by
      have hadj := congrArg adjoint h
      simpa only [adjoint_comp, map_zero, hA_sa.adjoint_eq, hB_sa.adjoint_eq] using hadj
    have hAsqrt_B : A.posSqrt ∘L B = 0 := by
      ext y
      have hBy : A (B y) = 0 := by
        simpa [comp_apply] using congrFun (congrArg DFunLike.coe hAB0) y
      rw [comp_apply, posSqrt_eq_cfc_real hA]
      exact cfc_apply_eq_zero_of_apply_eq_zero' hA_sa
        Real.continuous_sqrt.continuousOn Real.sqrt_zero hBy
    have hB_Asqrt : B ∘L A.posSqrt = 0 := by
      have hadj := congrArg adjoint hAsqrt_B
      have hsa_Asqrt : IsSelfAdjoint A.posSqrt :=
        (nonneg_iff_isPositive.mp A.posSqrt_nonneg).isSelfAdjoint
      simpa only [adjoint_comp, map_zero, hsa_Asqrt.adjoint_eq, hB_sa.adjoint_eq] using hadj
    ext x
    have hsq : ‖(B.posSqrt ∘L A.posSqrt) x‖ ^ 2 = 0 := by
      have hsa_Bsqrt : IsSelfAdjoint B.posSqrt :=
        (nonneg_iff_isPositive.mp B.posSqrt_nonneg).isSelfAdjoint
      have hB_Asqrt_x : B (A.posSqrt x) = 0 := by
        simpa [comp_apply] using congrFun (congrArg DFunLike.coe hB_Asqrt) x
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), comp_apply,
        hsa_Bsqrt.isSymmetric.apply_clm (A.posSqrt x) (B.posSqrt (A.posSqrt x)),
        ← comp_apply, posSqrt_comp_posSqrt hB, hB_Asqrt_x, inner_zero_right, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private def cutoffG (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (2 * ((n : ℝ) + 1) * t - 1))

private def cutoffM (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (cutoffG n t)

private def cutoffR (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (cutoffG n t * max t 0)

private def cutoffS (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (cutoffG n t / max t (1 / (2 * ((n : ℝ) + 1))))

private lemma isHilbertSchmidt_of_adjoint_comp_mem_traceClass {W : H →L[ℂ] H}
    (hW : W† ∘L W ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    W.IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hsum : Summable fun i ↦ RCLike.re ⟪b₀ i, (W† ∘L W) (b₀ i)⟫_ℂ :=
    summable_re_inner_of_mem_traceClass hW b₀
  have hsq : Summable fun i ↦ ‖W (b₀ i)‖ ^ 2 := by
    refine hsum.congr fun i ↦ ?_
    simp only [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (W.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀).mpr
    ((W.hilbertSchmidtEnergy_ne_top_iff_summable b₀).mpr hsq)

private lemma isCompactOperator_of_isHilbertSchmidt {W : H →L[ℂ] H}
    (hW : W.IsHilbertSchmidt) : IsCompactOperator W := by
  have hgauge : (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge W < ∞ := by
    rw [TauCeti.OperatorIdealFamily.schatten_two]
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
    rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt W b]
    exact (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (hW.hilbertSchmidtEnergy_ne_top b)).lt_top
  exact TauCeti.isCompactOperator_of_gauge_schatten_lt_top one_le_two hgauge

private lemma cutoffG_continuous (n : ℕ) : Continuous (cutoffG n) :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
    continuous_const))

private lemma cutoffG_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cutoffG n t :=
  le_min zero_le_one (le_max_left _ _)

private lemma cutoffG_le_one (n : ℕ) (t : ℝ) : cutoffG n t ≤ 1 :=
  min_le_left _ _

private lemma cutoffG_eq_zero_of_lt {n : ℕ} {t : ℝ}
    (ht : t < 1 / (2 * ((n : ℝ) + 1))) : cutoffG n t = 0 := by
  have h2n_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h1 : 2 * ((n : ℝ) + 1) * t - 1 < 0 := by rw [lt_div_iff₀' h2n_pos] at ht; linarith
  simp [cutoffG, max_eq_left h1.le]

private lemma cutoffG_eq_one_of_ge {n : ℕ} {t : ℝ}
    (ht : 1 / ((n : ℝ) + 1) ≤ t) : cutoffG n t = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ 2 * ((n : ℝ) + 1) * t - 1 := by rw [div_le_iff₀' hn_pos] at ht; linarith
  simp [cutoffG, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma cfc_cutoff_norms {A : H →L[ℂ] H} (hA : 0 ≤ A) (n : ℕ) :
    ‖cfc (cutoffG n) A‖ ≤ 1 ∧
      ‖1 - cfc (cutoffG n) A‖ ≤ 1 ∧
      ‖A.posSqrt - cfc (cutoffR n) A‖ ≤ 1 / Real.sqrt ((n : ℝ) + 1) ∧
      ‖(1 - cfc (cutoffG n) A) ∘L A‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hg_cont := cutoffG_continuous n
  have hr_cont : Continuous (cutoffR n) :=
    (hg_cont.mul (continuous_id.max continuous_const)).sqrt
  have hP_norm : ‖cfc (cutoffG n) A‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoffG_nonneg n t)]
    exact cutoffG_le_one n t
  have h1mP_eq : 1 - cfc (cutoffG n) A = cfc (fun t : ℝ ↦ 1 - cutoffG n t) A := by
    rw [← cfc_one (R := ℝ) A,
      ← cfc_sub 1 (cutoffG n) A continuous_const.continuousOn hg_cont.continuousOn]
    rfl
  have h1mP_norm : ‖1 - cfc (cutoffG n) A‖ ≤ 1 := by
    rw [h1mP_eq]
    refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [cutoffG_nonneg n t, cutoffG_le_one n t]
  have hAsqrt_R : ‖A.posSqrt - cfc (cutoffR n) A‖ ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    rw [posSqrt_eq_cfc_real hA, ← cfc_sub Real.sqrt (cutoffR n) A
      Real.continuous_sqrt.continuousOn hr_cont.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    have hr_eq : cutoffR n t = Real.sqrt (cutoffG n t) * Real.sqrt t := by
      dsimp only [cutoffR]
      rw [max_eq_left ht0, Real.sqrt_mul (cutoffG_nonneg n t) t]
    rw [hr_eq, ← one_sub_mul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (cutoffG_le_one n t)))
        (Real.sqrt_nonneg t))]
    rcases le_total (1 / ((n : ℝ) + 1)) t with ht_ge | ht_le
    · rw [cutoffG_eq_one_of_ge ht_ge, Real.sqrt_one, sub_self, zero_mul]
      positivity
    · have h1 : 1 - Real.sqrt (cutoffG n t) ≤ 1 := sub_le_self 1 (Real.sqrt_nonneg _)
      have h2 : Real.sqrt t ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
        calc Real.sqrt t ≤ Real.sqrt (1 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt ht_le
          _ = 1 / Real.sqrt ((n : ℝ) + 1) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      calc (1 - Real.sqrt (cutoffG n t)) * Real.sqrt t
          ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)
        _ = Real.sqrt t := one_mul _
        _ ≤ 1 / Real.sqrt ((n : ℝ) + 1) := h2
  have h1mP_A : ‖(1 - cfc (cutoffG n) A) ∘L A‖ ≤ 1 / ((n : ℝ) + 1) := by
    rw [h1mP_eq, ← ContinuousLinearMap.mul_def]
    nth_rw 2 [← cfc_id ℝ A]
    rw [← cfc_mul (fun t : ℝ ↦ 1 - cutoffG n t) id A
      (continuous_const.sub hg_cont).continuousOn continuous_id.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (cutoffG_le_one n t)) ht0)]
    rcases le_total (1 / ((n : ℝ) + 1)) t with ht_ge | ht_le
    · rw [cutoffG_eq_one_of_ge ht_ge, sub_self, zero_mul]
      positivity
    · calc (1 - cutoffG n t) * t ≤ 1 * t :=
            mul_le_mul_of_nonneg_right (sub_le_self 1 (cutoffG_nonneg n t)) ht0
        _ = t := one_mul t
        _ ≤ 1 / ((n : ℝ) + 1) := ht_le
  exact ⟨hP_norm, h1mP_norm, hAsqrt_R, h1mP_A⟩

private lemma cfc_cutoff_SA {A : H →L[ℂ] H} (hA : 0 ≤ A) (n : ℕ) :
    cfc (cutoffS n) A ∘L A = cfc (cutoffR n) A := by
  have hcut_pos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hg_cont := cutoffG_continuous n
  have hs_denom_pos : ∀ t : ℝ, 0 < max t (1 / (2 * ((n : ℝ) + 1))) := fun t ↦
    lt_of_lt_of_le hcut_pos (le_max_right _ _)
  have hs_cont : Continuous (cutoffS n) :=
    (hg_cont.div (continuous_id.max continuous_const) fun t ↦ (hs_denom_pos t).ne').sqrt
  rw [← ContinuousLinearMap.mul_def]
  nth_rw 2 [← cfc_id ℝ A]
  rw [← cfc_mul (cutoffS n) id A hs_cont.continuousOn continuous_id.continuousOn]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
  dsimp only [cutoffS, cutoffR, id_eq]
  rw [max_eq_left ht0]
  by_cases hgt : t < 1 / (2 * ((n : ℝ) + 1))
  · simp [cutoffG_eq_zero_of_lt hgt]
  · have ht_ge : 1 / (2 * ((n : ℝ) + 1)) ≤ t := not_lt.mp hgt
    have ht_pos : 0 < t := hcut_pos.trans_le ht_ge
    calc Real.sqrt (cutoffG n t / max t (1 / (2 * ((n : ℝ) + 1)))) * t
        = Real.sqrt (cutoffG n t / t) * Real.sqrt (t ^ 2) := by
            rw [max_eq_left ht_ge, Real.sqrt_sq ht0]
      _ = Real.sqrt (cutoffG n t / t * t ^ 2) :=
            (Real.sqrt_mul (div_nonneg (cutoffG_nonneg n t) ht0) (t ^ 2)).symm
      _ = Real.sqrt (cutoffG n t * t) := by
            congr 1
            field_simp [ht_pos.ne']

private lemma cfc_cutoff_RS {A : H →L[ℂ] H} (hA : 0 ≤ A) (n : ℕ) :
    cfc (cutoffS n) A ∘L A = cfc (cutoffR n) A ∧
      cfc (cutoffR n) A ∘L cfc (cutoffS n) A = cfc (cutoffG n) A := by
  have hcut_pos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hg_cont := cutoffG_continuous n
  have hr_cont : Continuous (cutoffR n) :=
    (hg_cont.mul (continuous_id.max continuous_const)).sqrt
  have hs_denom_pos : ∀ t : ℝ, 0 < max t (1 / (2 * ((n : ℝ) + 1))) := fun t ↦
    lt_of_lt_of_le hcut_pos (le_max_right _ _)
  have hs_cont : Continuous (cutoffS n) :=
    (hg_cont.div (continuous_id.max continuous_const) fun t ↦ (hs_denom_pos t).ne').sqrt
  have hRS : cfc (cutoffR n) A ∘L cfc (cutoffS n) A = cfc (cutoffG n) A := by
    rw [← ContinuousLinearMap.mul_def,
      ← cfc_mul (cutoffR n) (cutoffS n) A hr_cont.continuousOn hs_cont.continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    dsimp only [cutoffR, cutoffS]
    rw [max_eq_left ht0]
    by_cases hgt : t < 1 / (2 * ((n : ℝ) + 1))
    · simp [cutoffG_eq_zero_of_lt hgt]
    · have ht_ge : 1 / (2 * ((n : ℝ) + 1)) ≤ t := not_lt.mp hgt
      have ht_pos : 0 < t := hcut_pos.trans_le ht_ge
      calc Real.sqrt (cutoffG n t * t) *
            Real.sqrt (cutoffG n t / max t (1 / (2 * ((n : ℝ) + 1))))
          = Real.sqrt (cutoffG n t * t) * Real.sqrt (cutoffG n t / t) := by
              rw [max_eq_left ht_ge]
        _ = Real.sqrt ((cutoffG n t * t) * (cutoffG n t / t)) :=
              (Real.sqrt_mul (mul_nonneg (cutoffG_nonneg n t) ht0) _).symm
        _ = Real.sqrt (cutoffG n t ^ 2) := by
              congr 1
              field_simp [ht_pos.ne']
        _ = cutoffG n t := Real.sqrt_sq (cutoffG_nonneg n t)
  exact ⟨cfc_cutoff_SA hA n, hRS⟩

private lemma cfc_cutoff_MM {A : H →L[ℂ] H} (n : ℕ) :
    IsSelfAdjoint (cfc (cutoffM n) A) ∧
      IsSelfAdjoint (cfc (cutoffR n) A) ∧
      cfc (cutoffM n) A ∘L cfc (cutoffM n) A = cfc (cutoffG n) A := by
  have hm_cont : Continuous (cutoffM n) := (cutoffG_continuous n).sqrt
  have hM0 : (0 : H →L[ℂ] H) ≤ cfc (cutoffM n) A :=
    cfc_nonneg fun t _ ↦ Real.sqrt_nonneg (cutoffG n t)
  have hR0 : (0 : H →L[ℂ] H) ≤ cfc (cutoffR n) A :=
    cfc_nonneg fun t _ ↦ Real.sqrt_nonneg (cutoffG n t * max t 0)
  refine ⟨(nonneg_iff_isPositive.mp hM0).isSelfAdjoint,
    (nonneg_iff_isPositive.mp hR0).isSelfAdjoint, ?_⟩
  rw [← ContinuousLinearMap.mul_def,
    ← cfc_mul (cutoffM n) (cutoffM n) A hm_cont.continuousOn hm_cont.continuousOn]
  exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (cutoffG_nonneg n t)

private lemma cfc_cutoff_RM {A : H →L[ℂ] H} (hA : 0 ≤ A) (n : ℕ) :
    IsSelfAdjoint (cfc (cutoffM n) A) ∧
      IsSelfAdjoint (cfc (cutoffR n) A) ∧
      cfc (cutoffM n) A ∘L cfc (cutoffM n) A = cfc (cutoffG n) A ∧
      cfc (cutoffR n) A = cfc (cutoffM n) A ∘L A.posSqrt ∧
      cfc (cutoffR n) A = A.posSqrt ∘L cfc (cutoffM n) A := by
  obtain ⟨hM_sa, hR_sa, hMM⟩ := cfc_cutoff_MM (A := A) n
  have hm_cont : Continuous (cutoffM n) := (cutoffG_continuous n).sqrt
  have hRM : cfc (cutoffR n) A = cfc (cutoffM n) A ∘L A.posSqrt := by
    rw [posSqrt_eq_cfc_real hA, ← ContinuousLinearMap.mul_def,
      ← cfc_mul (cutoffM n) Real.sqrt A hm_cont.continuousOn Real.continuous_sqrt.continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    dsimp only [cutoffR, cutoffM]
    rw [max_eq_left ht0, Real.sqrt_mul (cutoffG_nonneg n t) t]
  have hMR : cfc (cutoffR n) A = A.posSqrt ∘L cfc (cutoffM n) A := by
    rw [posSqrt_eq_cfc_real hA, ← ContinuousLinearMap.mul_def,
      ← cfc_mul Real.sqrt (cutoffM n) A Real.continuous_sqrt.continuousOn hm_cont.continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    dsimp only [cutoffR, cutoffM]
    rw [max_eq_left ht0, Real.sqrt_mul (cutoffG_nonneg n t) t, mul_comm]
  exact ⟨hM_sa, hR_sa, hMM, hRM, hMR⟩

private lemma tendsto_cutoff_comp_operatorTrace {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hker : ∀ k : H, A k = 0 → (T†) k = 0) :
    Tendsto (fun n : ℕ ↦ (cfc (cutoffG n) A ∘L T).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  classical
  set Q : H →L[ℂ] H := (T†).modulus
  have hQ0 : 0 ≤ Q := (T†).modulus_nonneg
  have hQ_tc : Q ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorIdealFamily.modulus_mem_finiteSubmodule_iff,
      TauCeti.OperatorIdealFamily.adjoint_mem_finiteSubmodule_iff]
    exact hT
  have hQc : IsCompactOperator Q :=
    isCompactOperator_of_nonneg_of_le_traceClass hQ0 le_rfl hQ_tc
  set S : H →L[ℂ] H := Q.posSqrt
  have hS0 : 0 ≤ S := Q.posSqrt_nonneg
  have hS_hs : S.IsHilbertSchmidt := (nonneg_iff_isPositive.mp hQ0).isHilbertSchmidt_posSqrt hQ_tc
  have hSc : IsCompactOperator S := isCompactOperator_of_isHilbertSchmidt hS_hs
  obtain ⟨ι, w, σ, _, hw, hσ_pos, _, hSw, _, -, -, hS_vec⟩ :=
    exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hS0 hSc
  set U : H →L[ℂ] H := (T†).polarFactor
  have hT_fac : T = S ∘L (S ∘L U†) := by
    have hadj := congrArg adjoint (T†).polarFactor_comp_modulus
    rw [adjoint_comp, adjoint_adjoint, (nonneg_iff_isPositive.mp hQ0).isSelfAdjoint.adjoint_eq,
      ← posSqrt_comp_posSqrt hQ0] at hadj
    simpa only [S, comp_assoc] using hadj.symm
  have hS_ker : ∀ k : H, A k = 0 → S k = 0 := by
    intro k hk
    have hQk_sq : ‖Q k‖ ^ 2 = 0 := by
      have hQsa : IsSelfAdjoint Q := (nonneg_iff_isPositive.mp hQ0).isSelfAdjoint
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hQsa.isSymmetric.apply_clm k (Q k), ← comp_apply,
        modulus_comp_modulus, adjoint_adjoint, comp_apply, hker k hk, map_zero, inner_zero_right,
        map_zero]
    have hQk0 : Q k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hQk_sq)
    have hSk_sq : ‖S k‖ ^ 2 = 0 := by
      have hSsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hSsa.isSymmetric.apply_clm k (S k), ← comp_apply,
        posSqrt_comp_posSqrt hQ0, hQk0, inner_zero_right, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSk_sq)
  have hSw_range : ∀ r : ι, w r ∈ A.range.topologicalClosure := by
    intro r
    have hAmod : A.modulus = A := (nonneg_iff_isPositive.mp hA).modulus_eq
    rw [← hAmod, topologicalClosure_range_modulus, Submodule.mem_orthogonal]
    intro k hk
    have hSk : S k = 0 := hS_ker k (LinearMap.mem_ker.mp hk)
    have hSw_r : S (w r) = (σ r : ℂ) • w r := hSw r
    have hSsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
    have hmul : (σ r : ℂ) * ⟪k, w r⟫_ℂ = 0 := by
      calc (σ r : ℂ) * ⟪k, w r⟫_ℂ
          = ⟪k, (σ r : ℂ) • w r⟫_ℂ := (inner_smul_right k (w r) (σ r : ℂ)).symm
        _ = ⟪k, S (w r)⟫_ℂ := by rw [hSw_r]
        _ = ⟪S k, w r⟫_ℂ := (hSsa.isSymmetric.apply_clm k (w r)).symm
        _ = 0 := by rw [hSk, inner_zero_left]
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (hσ_pos r).ne')
  let P : ℕ → H →L[ℂ] H := fun n ↦ cfc (cutoffG n) A
  have h1mP_lim_vec : ∀ y ∈ A.range.topologicalClosure,
      Tendsto (fun n ↦ ‖(1 - P n) y‖) atTop (𝓝 0) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hy_mem : y ∈ closure (Set.range (A : H → H)) := hy
    obtain ⟨_, ⟨v, rfl⟩, hv_dist⟩ := Metric.mem_closure_iff.mp hy_mem (ε / 2) (by positivity)
    rw [dist_eq_norm] at hv_dist
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (‖v‖ + 1)) by positivity)
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨-, h1mP_norm, -, h1mP_A⟩ := cfc_cutoff_norms hA n
    have hn_le : (1 : ℝ) / ((n : ℝ) + 1) < ε / (2 * (‖v‖ + 1)) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact h1.trans_lt hN
    have hterm1 : ‖(1 - P n) (y - A v)‖ ≤ ε / 2 := by
      calc ‖(1 - P n) (y - A v)‖
          ≤ ‖1 - P n‖ * ‖y - A v‖ := le_opNorm _ _
        _ ≤ 1 * (ε / 2) := mul_le_mul h1mP_norm hv_dist.le (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
    have hterm2 : ‖(1 - P n) (A v)‖ < ε / 2 := by
      calc ‖(1 - P n) (A v)‖
          = ‖((1 - P n) ∘L A) v‖ := rfl
        _ ≤ ‖(1 - P n) ∘L A‖ * ‖v‖ := le_opNorm _ v
        _ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right h1mP_A (norm_nonneg v)
        _ < (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
            by_cases hv0 : ‖v‖ = 0
            · simp only [hv0, mul_zero]; positivity
            · exact mul_lt_mul hn_le (lt_add_one ‖v‖).le
                (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv0)) (by positivity)
        _ = ε / 2 := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc ‖(1 - P n) y‖
        = ‖(1 - P n) (y - A v) + (1 - P n) (A v)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖(1 - P n) (y - A v)‖ + ‖(1 - P n) (A v)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
      _ = ε := by ring
  have hw_inj : Function.Injective w := hw.linearIndependent.injective
  have hrange : Orthonormal ℂ ((↑) : Set.range w → H) :=
    ⟨by rintro ⟨_, r, rfl⟩; exact hw.1 r,
     by
       rintro ⟨_, r₁, rfl⟩ ⟨_, r₂, rfl⟩ hne
       exact hw.2 fun h ↦ hne (Subtype.ext (congrArg w h))⟩
  obtain ⟨B, bB, hB_sub, hbB_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun r ↦ ⟨w r, hB_sub ⟨r, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hw_inj (congrArg Subtype.val h)
  have hb_emb (r : ι) : bB (emb r) = w r := by rw [hbB_coe]
  have hS_off (β : B) (hβ : β ∉ Set.range emb) : S (bB β) = 0 := by
    have hzero : HasSum (fun _ : ι ↦ (0 : H)) (S (bB β)) := by
      refine (hS_vec (bB β)).congr_fun fun r ↦ ?_
      have horth : ⟪w r, bB β⟫_ℂ = 0 := by
        rw [← hb_emb r]
        exact bB.orthonormal.2 fun h ↦ hβ ⟨r, h⟩
      rw [inner_smul_left, horth, mul_zero, zero_smul]
    exact hzero.unique hasSum_zero
  have hσ_sq_sum : Summable (fun r : ι ↦ σ r ^ 2) := by
    have h1 : Summable (fun β : B ↦ ‖S (bB β)‖ ^ 2) :=
      (S.hilbertSchmidtEnergy_ne_top_iff_summable bB).mp
        ((S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top bB).mp hS_hs)
    have hcomp := h1.comp_injective hemb_inj
    refine hcomp.congr fun r ↦ ?_
    rw [Function.comp_apply, hb_emb r, hSw r, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hσ_pos r).le, hw.1 r, mul_one]
  have hHS_lim : Tendsto (fun n ↦ ((1 - P n) ∘L S).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    have hpt : ∀ r : ι, Tendsto (fun n ↦ σ r ^ 2 * ‖(1 - P n) (w r)‖ ^ 2) atTop (𝓝 0) := by
      intro r
      have h1 := (h1mP_lim_vec (w r) (hSw_range r)).pow 2
      simpa only [zero_pow two_ne_zero, mul_zero] using h1.const_mul (σ r ^ 2)
    have hbound : ∀ᶠ n in atTop, ∀ r : ι, ‖σ r ^ 2 * ‖(1 - P n) (w r)‖ ^ 2‖ ≤ σ r ^ 2 := by
      refine Eventually.of_forall fun n r ↦ ?_
      obtain ⟨-, h1mP_norm, -, -⟩ := cfc_cutoff_norms hA n
      have hnn : 0 ≤ σ r ^ 2 * ‖(1 - P n) (w r)‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hw_le : ‖(1 - P n) (w r)‖ ^ 2 ≤ 1 := by
        have h1 : ‖(1 - P n) (w r)‖ ≤ 1 := by
          calc ‖(1 - P n) (w r)‖ ≤ ‖1 - P n‖ * ‖w r‖ := le_opNorm _ _
            _ ≤ 1 * 1 := mul_le_mul h1mP_norm (hw.1 r).le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg ((1 - P n) (w r))]
      exact mul_le_of_le_one_right (sq_nonneg _) hw_le
    have htsum_lim := tendsto_tsum_of_dominated_convergence hσ_sq_sum hpt hbound
    rw [tsum_zero] at htsum_lim
    refine htsum_lim.congr fun n ↦ ?_
    have hn_hs : ((1 - P n) ∘L S).IsHilbertSchmidt := hS_hs.comp_left (1 - P n)
    rw [← hn_hs.tsum_norm_sq_apply bB]
    have hsupp : Function.support
        (fun β : B ↦ ‖((1 - P n) ∘L S) (bB β)‖ ^ 2) ⊆ Set.range emb := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_contra hnot
      rw [comp_apply, hS_off β hnot, map_zero, norm_zero, zero_pow two_ne_zero] at hβ
      exact hβ rfl
    let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    have he1 := e_range.tsum_eq (fun γ : Set.range emb ↦ ‖((1 - P n) ∘L S) (bB γ.1)‖ ^ 2)
    have hsub := tsum_subtype_eq_of_support_subset hsupp
    refine (tsum_congr fun r ↦ ?_).trans (he1.trans hsub)
    rw [Equiv.ofInjective_apply, hb_emb r, comp_apply, hSw r, map_smul, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (hσ_pos r).le, mul_pow]
  have hS₂_hs : (S ∘L U†).IsHilbertSchmidt := hS_hs.comp_right (U†)
  have htail_norm_lim :
      Tendsto (fun n ↦ ‖((1 - P n) ∘L T).operatorTrace‖) atTop (𝓝 0) := by
    have hHS_norm_lim : Tendsto (fun n ↦ ((1 - P n) ∘L S).hilbertSchmidtNorm) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hHS_lim
      rw [Real.sqrt_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [Function.comp_apply, Real.sqrt_sq (((1 - P n) ∘L S).hilbertSchmidtNorm_nonneg)]
    have hprod_lim : Tendsto (fun n ↦ ((1 - P n) ∘L S).hilbertSchmidtNorm *
        (S ∘L U†).hilbertSchmidtNorm) atTop (𝓝 0) := by
      simpa using hHS_norm_lim.mul_const (S ∘L U†).hilbertSchmidtNorm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_lim
    set W_n : H →L[ℂ] H := (1 - P n) ∘L S
    have hW_n_hs : W_n.IsHilbertSchmidt := hS_hs.comp_left (1 - P n)
    have hfac_n : (1 - P n) ∘L T = ((W_n†)†) ∘L (S ∘L U†) := by
      rw [adjoint_adjoint, hT_fac, comp_assoc]
    rw [hfac_n, operatorTrace_adjoint_comp]
    calc ‖PaperLib.ContinuousLinearMap.hilbertSchmidtInner (W_n†) (S ∘L U†)‖
        ≤ (W_n†).hilbertSchmidtNorm * (S ∘L U†).hilbertSchmidtNorm :=
          norm_hilbertSchmidtInner_le hW_n_hs.adjoint hS₂_hs
      _ = W_n.hilbertSchmidtNorm * (S ∘L U†).hilbertSchmidtNorm := by
          rw [hilbertSchmidtNorm_adjoint]
  have htail_lim : Tendsto (fun n ↦ ((1 - P n) ∘L T).operatorTrace) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htail_norm_lim
  have hsub_lim :
      Tendsto (fun n ↦ T.operatorTrace - ((1 - P n) ∘L T).operatorTrace)
        atTop (𝓝 T.operatorTrace) := by
    simpa using tendsto_const_nhds.sub htail_lim
  refine hsub_lim.congr fun n ↦ ?_
  have hPn_tc : (P n ∘L T) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (P n) hT
  have h1mPn_tc : ((1 - P n) ∘L T) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (1 - P n) hT
  have hsum_op : P n ∘L T + (1 - P n) ∘L T = T := by
    rw [← add_comp, add_sub_cancel, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have htr_add := operatorTrace_add_of_mem_traceClass hPn_tc h1mPn_tc
  rw [hsum_op] at htr_add
  rw [htr_add]
  ring

private lemma tendsto_inv_sqrt_nat_add_one :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hε hε)
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 < ε ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    simpa [sq] using h1.trans_lt hN
  have hlt : 1 / Real.sqrt ((n : ℝ) + 1) < ε := by
    nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((n : ℝ) + 1) by positivity]
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]

/-- **Repaired Bottazzi--Conde Lemma 3.3 (trace equivalence under trace-class product):**
for any bounded positive operators `A, B : H →L[ℂ] H` (`0 ≤ A`, `0 ≤ B`) such that `A ∘L B` is
trace class, `A ∘L B = 0 ↔ (A ∘L B).operatorTrace = 0`. -/
theorem operatorTrace_comp_eq_zero_iff_of_nonneg {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ∘L B ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    A ∘L B = 0 ↔ (A ∘L B).operatorTrace = 0 := by
  have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hB_sa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hAsqrt_sa : IsSelfAdjoint A.posSqrt :=
    (nonneg_iff_isPositive.mp A.posSqrt_nonneg).isSelfAdjoint
  have hBsqrt_sa : IsSelfAdjoint B.posSqrt :=
    (nonneg_iff_isPositive.mp B.posSqrt_nonneg).isSelfAdjoint
  let P : ℕ → H →L[ℂ] H := fun n ↦ cfc (cutoffG n) A
  let M : ℕ → H →L[ℂ] H := fun n ↦ cfc (cutoffM n) A
  let R : ℕ → H →L[ℂ] H := fun n ↦ cfc (cutoffR n) A
  let S : ℕ → H →L[ℂ] H := fun n ↦ cfc (cutoffS n) A
  let C : ℝ := Real.sqrt (A ∘L B).nuclearENorm.toReal
  have hWn_gauge : ∀ n : ℕ,
      (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (B.posSqrt ∘L R n) ≤
        ENNReal.ofReal C := by
    intro n
    obtain ⟨hP_norm, -, -, -⟩ := cfc_cutoff_norms hA n
    obtain ⟨hSA, hRS⟩ := cfc_cutoff_RS hA n
    obtain ⟨-, hRn_sa, -, -, -⟩ := cfc_cutoff_RM hA n
    set W_n : H →L[ℂ] H := B.posSqrt ∘L R n
    have hGram_eq : W_n† ∘L W_n = S n ∘L ((A ∘L B) ∘L R n) := by
      calc W_n† ∘L W_n
          = ((R n)† ∘L B.posSqrt†) ∘L (B.posSqrt ∘L R n) := by simp [W_n, adjoint_comp]
        _ = (R n)† ∘L (B.posSqrt† ∘L B.posSqrt) ∘L R n := by simp only [comp_assoc]
        _ = cfc (cutoffR n) A ∘L (B.posSqrt ∘L B.posSqrt) ∘L R n := by
            rw [hRn_sa.adjoint_eq, hBsqrt_sa.adjoint_eq]
        _ = cfc (cutoffR n) A ∘L B ∘L R n := by rw [posSqrt_comp_posSqrt hB]
        _ = (S n ∘L A) ∘L B ∘L R n := by rw [← hSA]
        _ = S n ∘L ((A ∘L B) ∘L R n) := by simp only [comp_assoc]
    have hAB_Rn : (A ∘L B) ∘L R n ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hAB (R n)
    have hGram_tc : W_n† ∘L W_n ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      rw [hGram_eq]
      exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (S n) hAB_Rn
    have hWn_hs : W_n.IsHilbertSchmidt :=
      isHilbertSchmidt_of_adjoint_comp_mem_traceClass hGram_tc
    have hWn_sq : W_n.hilbertSchmidtNorm ^ 2 ≤ (A ∘L B).nuclearENorm.toReal := by
      have htr_eq : ((W_n.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2 =
          ((A ∘L B) ∘L P n).operatorTrace := by
        calc ((W_n.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2
            = PaperLib.ContinuousLinearMap.hilbertSchmidtInner W_n W_n :=
              (PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
                (𝕜 := ℂ) W_n).symm
          _ = (W_n† ∘L W_n).operatorTrace := (operatorTrace_adjoint_comp W_n W_n).symm
          _ = (S n ∘L ((A ∘L B) ∘L R n)).operatorTrace := by rw [hGram_eq]
          _ = (((A ∘L B) ∘L R n) ∘L S n).operatorTrace :=
              operatorTrace_comp_comm_of_mem_traceClass hAB_Rn (S n)
          _ = ((A ∘L B) ∘L (R n ∘L S n)).operatorTrace := by rw [comp_assoc]
          _ = ((A ∘L B) ∘L P n).operatorTrace :=
              congrArg operatorTrace (congrArg ((A ∘L B) ∘L ·) hRS)
      have hnorm_eq : W_n.hilbertSchmidtNorm ^ 2 = ‖((A ∘L B) ∘L P n).operatorTrace‖ := by
        calc W_n.hilbertSchmidtNorm ^ 2
            = ‖((W_n.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2‖ := by
              rw [norm_pow, Complex.norm_of_nonneg W_n.hilbertSchmidtNorm_nonneg]
          _ = ‖((A ∘L B) ∘L P n).operatorTrace‖ := congrArg norm htr_eq
      have hcomm : ((A ∘L B) ∘L P n).operatorTrace = (((P n)†)† ∘L (A ∘L B)).operatorTrace := by
        rw [adjoint_adjoint, operatorTrace_comp_comm_of_mem_traceClass hAB (P n)]
      have hAB_schatten : TauCeti.IsSchatten 1 le_rfl (A ∘L B) := by
        refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
        rw [TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.schatten_one]
        simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
          TauCeti.OperatorGauge.mem_finiteSubmodule.mp hAB
      have hle := TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul ((P n)†) hAB_schatten
      rw [← hcomm, ← hnorm_eq] at hle
      have hg1 : ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (A ∘L B)).toReal =
          (A ∘L B).nuclearENorm.toReal := by
        rw [TauCeti.OperatorIdealFamily.schatten_one, TauCeti.OperatorIdealFamily.gauge_traceClass]
      rw [LinearIsometryEquiv.norm_map, hg1] at hle
      exact hle.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg hP_norm)
    have hWn_le_C : W_n.hilbertSchmidtNorm ≤ C := by
      calc W_n.hilbertSchmidtNorm
          = Real.sqrt (W_n.hilbertSchmidtNorm ^ 2) :=
            (Real.sqrt_sq W_n.hilbertSchmidtNorm_nonneg).symm
        _ ≤ Real.sqrt (A ∘L B).nuclearENorm.toReal := Real.sqrt_le_sqrt hWn_sq
    rw [TauCeti.OperatorIdealFamily.schatten_two]
    have hfin : (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge W_n ≠ ∞ := by
      obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
      rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt W_n b]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hWn_hs.hilbertSchmidtEnergy_ne_top b)
    rw [← ENNReal.ofReal_toReal hfin,
      TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt W_n]
    exact ENNReal.ofReal_le_ofReal hWn_le_C
  have hW_lim : Tendsto (fun n : ℕ ↦ B.posSqrt ∘L R n) atTop (𝓝 (B.posSqrt ∘L A.posSqrt)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hprod_lim : Tendsto (fun n : ℕ ↦ ‖B.posSqrt‖ * (1 / Real.sqrt ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_nat_add_one.const_mul ‖B.posSqrt‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_lim
    obtain ⟨-, -, hAsqrt_R, -⟩ := cfc_cutoff_norms hA n
    have hnorm_rev : ‖R n - A.posSqrt‖ = ‖A.posSqrt - R n‖ := norm_sub_rev _ _
    rw [← comp_sub]
    exact (opNorm_comp_le B.posSqrt (R n - A.posSqrt)).trans
      (mul_le_mul_of_nonneg_left (hnorm_rev ▸ hAsqrt_R) (norm_nonneg _))
  have hW_hs : (B.posSqrt ∘L A.posSqrt).IsHilbertSchmidt := by
    have hgauge_le :
        (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (B.posSqrt ∘L A.posSqrt) ≤
          ENNReal.ofReal C := by
      by_contra! hlt
      have hev := (TauCeti.OperatorIdealFamily.lowerSemicontinuous_gauge_schatten 2
        one_le_two) (B.posSqrt ∘L A.posSqrt) (ENNReal.ofReal C) hlt
      obtain ⟨n, hn⟩ := (hW_lim.eventually hev).exists
      exact absurd (hn.trans_le (hWn_gauge n)) (lt_irrefl _)
    have hgauge_lt :
        (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge (B.posSqrt ∘L A.posSqrt) < ∞ := by
      rw [← TauCeti.OperatorIdealFamily.schatten_two]
      exact hgauge_le.trans_lt ENNReal.ofReal_lt_top
    have hmem : (B.posSqrt ∘L A.posSqrt) ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply]
    exact (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff
      (B.posSqrt ∘L A.posSqrt) _).mp hmem
  set Q₀ : H →L[ℂ] H := A.posSqrt ∘L B ∘L A.posSqrt
  have hQ₀_fac : (B.posSqrt ∘L A.posSqrt)† ∘L (B.posSqrt ∘L A.posSqrt) = Q₀ := by
    calc (B.posSqrt ∘L A.posSqrt)† ∘L (B.posSqrt ∘L A.posSqrt)
        = (A.posSqrt† ∘L B.posSqrt†) ∘L (B.posSqrt ∘L A.posSqrt) := by simp [adjoint_comp]
      _ = A.posSqrt ∘L (B.posSqrt ∘L B.posSqrt) ∘L A.posSqrt := by
          rw [hAsqrt_sa.adjoint_eq, hBsqrt_sa.adjoint_eq]
          simp only [comp_assoc]
      _ = Q₀ := by rw [posSqrt_comp_posSqrt hB]
  have hQ₀_tc : Q₀ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [← hQ₀_fac]
    exact hW_hs.adjoint.comp_mem_traceClass hW_hs
  have hQ₀_pos : Q₀.IsPositive := by
    rw [← hQ₀_fac]
    exact isPositive_adjoint_comp_self (B.posSqrt ∘L A.posSqrt)
  have hker_AB : ∀ k : H, A k = 0 → ((A ∘L B)†) k = 0 := by
    intro k hk
    rw [adjoint_comp, hA_sa.adjoint_eq, comp_apply, hk, map_zero]
  have hker_Q₀ : ∀ k : H, A k = 0 → (Q₀†) k = 0 := by
    intro k hk
    have hk_sqrt : A.posSqrt k = 0 := by
      rw [posSqrt_eq_cfc_real hA]
      exact cfc_apply_eq_zero_of_apply_eq_zero' hA_sa
        Real.continuous_sqrt.continuousOn Real.sqrt_zero hk
    rw [hQ₀_pos.isSelfAdjoint.adjoint_eq]
    simp [Q₀, comp_apply, hk_sqrt]
  have hlim_AB := tendsto_cutoff_comp_operatorTrace hA hAB hker_AB
  have hlim_Q₀ := tendsto_cutoff_comp_operatorTrace hA hQ₀_tc hker_Q₀
  have hcutoff_eq : ∀ n : ℕ, (P n ∘L (A ∘L B)).operatorTrace = (P n ∘L Q₀).operatorTrace := by
    intro n
    obtain ⟨hSA, hRS⟩ := cfc_cutoff_RS hA n
    obtain ⟨-, -, hMM, hRM, hMR⟩ := cfc_cutoff_RM hA n
    have hAB_Rn : (A ∘L B) ∘L R n ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hAB (R n)
    have hMn_Q₀ : M n ∘L Q₀ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule (M n) hQ₀_tc
    have hop_eq : R n ∘L B ∘L R n = (M n ∘L Q₀) ∘L M n := by
      dsimp only [R, M]
      nth_rw 1 [hRM]
      rw [hMR]
      simp only [Q₀, comp_assoc]
    calc (P n ∘L (A ∘L B)).operatorTrace
        = ((A ∘L B) ∘L P n).operatorTrace :=
          operatorTrace_comp_comm_of_mem_traceClass hAB (P n)
      _ = ((A ∘L B) ∘L (R n ∘L S n)).operatorTrace := by
          dsimp only [P, R, S]; rw [← hRS]
      _ = (((A ∘L B) ∘L R n) ∘L S n).operatorTrace := by rw [← comp_assoc]
      _ = (S n ∘L ((A ∘L B) ∘L R n)).operatorTrace :=
          (operatorTrace_comp_comm_of_mem_traceClass hAB_Rn (S n)).symm
      _ = ((S n ∘L A) ∘L B ∘L R n).operatorTrace := by simp only [comp_assoc]
      _ = (R n ∘L B ∘L R n).operatorTrace := by rw [hSA]
      _ = ((M n ∘L Q₀) ∘L M n).operatorTrace := by rw [hop_eq]
      _ = (M n ∘L (M n ∘L Q₀)).operatorTrace :=
          (operatorTrace_comp_comm_of_mem_traceClass hMn_Q₀ (M n)).symm
      _ = ((M n ∘L M n) ∘L Q₀).operatorTrace := by rw [comp_assoc]
      _ = (P n ∘L Q₀).operatorTrace := by rw [hMM]
  have htrace_eq : (A ∘L B).operatorTrace = Q₀.operatorTrace :=
    tendsto_nhds_unique hlim_AB (hlim_Q₀.congr fun n ↦ (hcutoff_eq n).symm)
  have hQ₀_zero_iff : Q₀ = 0 ↔ B.posSqrt ∘L A.posSqrt = 0 := by
    constructor
    · intro h
      ext x
      have hsq : ‖(B.posSqrt ∘L A.posSqrt) x‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right, ← comp_apply, hQ₀_fac, h,
          zero_apply, inner_zero_right, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h
      rw [← hQ₀_fac, h, comp_zero]
  have hBA_iff : B ∘L A = 0 ↔ A ∘L B = 0 := by
    constructor <;> intro h <;>
      simpa only [adjoint_comp, map_zero, hA_sa.adjoint_eq, hB_sa.adjoint_eq] using
        congrArg adjoint h
  rw [htrace_eq, hQ₀_pos.operatorTrace_eq_zero_iff hQ₀_tc, hQ₀_zero_iff,
    posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg hA hB, hBA_iff]

/-- **Repaired Bottazzi--Conde Lemma 3.3 (full 4-way equivalence):** for bounded positive
operators `A, B : H →L[ℂ] H` (`0 ≤ A`, `0 ≤ B`) with `A ∘L B` trace class, all four conditions
`A ∘L B = 0`, `B ∘L A = 0`, `B.posSqrt ∘L A.posSqrt = 0`, and `(A ∘L B).operatorTrace = 0` are
equivalent. -/
theorem operatorTrace_comp_eq_zero_iff_posSqrt {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ∘L B ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (A ∘L B = 0 ↔ B ∘L A = 0) ∧
      (B ∘L A = 0 ↔ B.posSqrt ∘L A.posSqrt = 0) ∧
      (B.posSqrt ∘L A.posSqrt = 0 ↔ (A ∘L B).operatorTrace = 0) := by
  have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hB_sa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have h1 : A ∘L B = 0 ↔ B ∘L A = 0 := by
    constructor <;> intro h <;>
      simpa only [adjoint_comp, map_zero, hA_sa.adjoint_eq, hB_sa.adjoint_eq] using
        congrArg adjoint h
  have h2 : B ∘L A = 0 ↔ B.posSqrt ∘L A.posSqrt = 0 :=
    (posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg hA hB).symm
  have h3 : B.posSqrt ∘L A.posSqrt = 0 ↔ (A ∘L B).operatorTrace = 0 := by
    rw [← h2, ← h1]
    exact operatorTrace_comp_eq_zero_iff_of_nonneg hA hB hAB
  exact ⟨h1, h2, h3⟩

end PositiveProductTrace

end ContinuousLinearMap
