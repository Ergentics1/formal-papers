module

public import PaperLib.Probability.SpinGlassConformalKPZ.NestedParisi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Parametric Differentiation and Gaussian IBP for Nested Parisi Cascades

Pure-proofs under standard Lean axioms of:
- `parisiDeltaM` and its telescoping / nonnegativity properties;
- `nestedExpect` linearity and `nestedExpect2` scaling;
- Lemma A (`hasDerivAt_nestedParisi_add_smul`): derivative of `nestedParisi` in a linear tilt;
- Lemma B (`hasDerivAt_nestedExpect_add_smul`): derivative of `nestedExpect` in a linear tilt;
- `zDerivTerm_eq`: Gaussian integration by parts in `z_p` for every level `p : Fin r`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section ParisiDeltaM

/-- Padded Parisi weight sequence `mPad m i = m i` for `i < r` and `1` for `r ≤ i`. -/
noncomputable def mPad {r : ℕ} (m : Fin r → ℝ) (i : ℕ) : ℝ :=
  if h : i < r then m ⟨i, h⟩ else 1

lemma mPad_def {r : ℕ} (m : Fin r → ℝ) (i : ℕ) :
    mPad m i = if h : i < r then m ⟨i, h⟩ else 1 := rfl

@[simp] lemma mPad_lt {r : ℕ} (m : Fin r → ℝ) {i : ℕ} (hi : i < r) :
    mPad m i = m ⟨i, hi⟩ := by simp [mPad_def, hi]

@[simp] lemma mPad_ge {r : ℕ} (m : Fin r → ℝ) {i : ℕ} (hi : r ≤ i) :
    mPad m i = 1 := by simp [mPad_def, not_lt.mpr hi]

@[simp] lemma mPad_tail {r : ℕ} (m : Fin (r + 1) → ℝ) (j : ℕ) :
    mPad (fun i : Fin r ↦ m i.succ) j = mPad m (j + 1) := by
  by_cases hj : j < r
  · have hj1 : j + 1 < r + 1 := Nat.succ_lt_succ hj
    rw [mPad_lt _ hj, mPad_lt _ hj1]; rfl
  · have hj1 : r + 1 ≤ j + 1 := Nat.succ_le_succ (not_lt.mp hj)
    rw [mPad_ge _ (not_lt.mp hj), mPad_ge _ hj1]

lemma mPad_mono {r : ℕ} {m : Fin r → ℝ} (hm : Monotone m) (hm1 : ∀ i, m i ≤ 1) :
    Monotone (mPad m) := by
  intro i j hij
  by_cases hj : j < r
  · have hi : i < r := lt_of_le_of_lt hij hj
    rw [mPad_lt _ hi, mPad_lt _ hj]
    exact hm (Fin.mk_le_mk.mpr hij)
  · rw [mPad_ge _ (not_lt.mp hj)]
    by_cases hi : i < r
    · rw [mPad_lt _ hi]; exact hm1 _
    · rw [mPad_ge _ (not_lt.mp hi)]

lemma mPad_nonneg {r : ℕ} {m : Fin r → ℝ} (hm0 : ∀ i, 0 ≤ m i) (i : ℕ) : 0 ≤ mPad m i := by
  by_cases hi : i < r
  · rw [mPad_lt _ hi]; exact hm0 _
  · rw [mPad_ge _ (not_lt.mp hi)]; exact zero_le_one

/-- Increment weights `Δm_c = m_c - m_{c-1}` with conventions `m_{-1} = 0` and `m_r = 1`. -/
noncomputable def parisiDeltaM (r : ℕ) (m : Fin r → ℝ) (c : Fin (r + 1)) : ℝ :=
  mPad m c - if (c : ℕ) = 0 then 0 else mPad m ((c : ℕ) - 1)

lemma parisiDeltaM_def (r : ℕ) (m : Fin r → ℝ) (c : Fin (r + 1)) :
    parisiDeltaM r m c = mPad m c - if (c : ℕ) = 0 then 0 else mPad m ((c : ℕ) - 1) := rfl

@[simp] lemma parisiDeltaM_zero (m : Fin 0 → ℝ) (c : Fin 1) : parisiDeltaM 0 m c = 1 := by
  fin_cases c; simp [parisiDeltaM_def]

@[simp] lemma parisiDeltaM_succ_zero {r : ℕ} (m : Fin (r + 1) → ℝ) :
    parisiDeltaM (r + 1) m 0 = m 0 := by
  simp [parisiDeltaM_def]

lemma parisiDeltaM_succ_one {r : ℕ} (m : Fin (r + 1) → ℝ) :
    parisiDeltaM (r + 1) m (0 : Fin (r + 1)).succ =
      parisiDeltaM r (fun i ↦ m i.succ) 0 - m 0 := by
  simp only [parisiDeltaM_def, Fin.val_succ, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte,
    Nat.sub_self, mPad_tail, mPad_lt m (Nat.zero_lt_succ r)]
  norm_num

@[simp] lemma parisiDeltaM_succ_succ_of_ne_zero {r : ℕ} (m : Fin (r + 1) → ℝ)
    {c : Fin (r + 1)} (hc : c ≠ 0) :
    parisiDeltaM (r + 1) m c.succ = parisiDeltaM r (fun i ↦ m i.succ) c := by
  have hc0 : (c : ℕ) ≠ 0 := Fin.val_ne_of_ne hc
  simp only [parisiDeltaM_def, hc0, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero,
    Nat.add_sub_cancel, mPad_tail]
  congr 2
  exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hc0)).symm

lemma parisiDeltaM_nonneg {r : ℕ} {m : Fin r → ℝ} (hm : Monotone m)
    (hmIcc : ∀ i, m i ∈ Set.Icc 0 1) (c : Fin (r + 1)) : 0 ≤ parisiDeltaM r m c := by
  rw [parisiDeltaM_def]
  split_ifs with hc
  · rw [sub_zero]; exact mPad_nonneg (fun i ↦ (hmIcc i).1) c
  · exact sub_nonneg.mpr (mPad_mono hm (fun i ↦ (hmIcc i).2) (Nat.sub_le c 1))

lemma sum_parisiDeltaM_eq_one (r : ℕ) (m : Fin r → ℝ) :
    ∑ c : Fin (r + 1), parisiDeltaM r m c = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, parisiDeltaM_succ_zero, Fin.sum_univ_succ, parisiDeltaM_succ_one]
    have htail : ∑ i : Fin r, parisiDeltaM (r + 1) m i.succ.succ =
        ∑ i : Fin r, parisiDeltaM r (fun j ↦ m j.succ) i.succ :=
      Finset.sum_congr rfl fun i _ ↦ parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero i)
    rw [htail]
    have ih' := ih (fun j ↦ m j.succ)
    rw [Fin.sum_univ_succ] at ih'
    linarith

end ParisiDeltaM

section LinearAndIntegrabilityHelpers

lemma nestedExpect_const {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (c : ℝ) :
    nestedExpect N r m a F (fun _ ↦ c) = c := by
  induction r generalizing F with
  | zero =>
    rw [nestedExpect_zero, ← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty, one_mul]
  | succ r ih =>
    rw [nestedExpect_succ]
    have hcongr : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) (fun _ ↦ c) ∂gaussVec N) =
        (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
          (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N) * c := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [ih (fun i ↦ hm i.succ)])
    rw [hcongr, mul_div_cancel_left₀ _ (integral_exp_nestedParisi_pos hm a F).ne']

lemma nestedExpect_smul {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F Φ : (Fin N → Bool) → ℝ) (c : ℝ) :
    nestedExpect N r m a F (fun σ ↦ c * Φ σ) = c * nestedExpect N r m a F Φ := by
  induction r generalizing F with
  | zero =>
    simp_rw [nestedExpect_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  | succ r ih =>
    rw [nestedExpect_succ, nestedExpect_succ]
    have hcongr : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ c * Φ σ) ∂gaussVec N) =
        c * ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
          (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) Φ ∂gaussVec N := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [ih (fun i ↦ hm i.succ)]
      ring
    rw [hcongr, mul_div_assoc]

private lemma integrable_exp_nestedParisi_mul_of_le {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ)
    {g : (Fin N → ℝ) → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C * (1 + vecAbsSum z)) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * g z) (gaussVec N) := by
  obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) (fun i ↦ hm i.succ)
    (norm_nonneg a)
  set B : ℝ := Real.exp (m 0 * ((N : ℝ) * Real.log 2 + ‖F‖ + K)) * C
  have hcont : Continuous (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r
      (fun i ↦ m i.succ) (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * g z) :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_nestedParisi
      (fun i ↦ hm i.succ)).comp (Continuous.prodMk continuous_const (continuous_pi fun σ ↦
        continuous_const.add (continuous_const.mul (continuous_spinLin σ))))))).mul hg_cont
  have hdom : Integrable (fun z : Fin N → ℝ ↦ B * (prodExpAbs (m 0 * ‖a‖) z +
      vecAbsSum z * prodExpAbs (m 0 * ‖a‖) z)) (gaussVec N) :=
    ((integrable_prodExpAbs _).add (integrable_vecAbsSum_mul_prodExpAbs _)).const_mul B
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE := exp_nestedParisi_shift_le (hm 0) (norm_nonneg a) hK (a := a) (F := F)
    (le_rfl : ‖a‖ ≤ ‖a‖) (le_rfl : ‖F‖ ≤ ‖F‖) z
  calc Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
        (fun σ ↦ F σ + a 0 * spinLin z σ)) * |g z|
      ≤ (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + ‖F‖ + K)) * prodExpAbs (m 0 * ‖a‖) z) *
          (C * (1 + vecAbsSum z)) :=
        mul_le_mul hE (hC z) (abs_nonneg _) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
    _ = B * (prodExpAbs (m 0 * ‖a‖) z + vecAbsSum z * prodExpAbs (m 0 * ‖a‖) z) := by
        dsimp only [B]; ring

lemma nestedExpect_add {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F Φ Ψ : (Fin N → Bool) → ℝ) :
    nestedExpect N r m a F (fun σ ↦ Φ σ + Ψ σ) =
      nestedExpect N r m a F Φ + nestedExpect N r m a F Ψ := by
  induction r generalizing F with
  | zero =>
    simp_rw [nestedExpect_zero, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    rw [nestedExpect_succ, nestedExpect_succ, nestedExpect_succ]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hcont_Y (χ : (Fin N → Bool) → ℝ) :
        Continuous (fun z : Fin N → ℝ ↦ nestedExpect N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) χ) :=
      (continuous_nestedExpect hm' χ).comp (Continuous.prodMk continuous_const (continuous_pi
        fun σ ↦ continuous_const.add (continuous_const.mul (continuous_spinLin σ))))
    have hInt (χ : (Fin N → Bool) → ℝ) :
        Integrable (fun z : Fin N → ℝ ↦
          Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) χ) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_of_le hm a F (hcont_Y χ) fun z ↦
        (abs_nestedExpect_le hm' _ _ χ).trans
          (le_mul_of_one_le_right (norm_nonneg χ) (by linarith [vecAbsSum_nonneg z]))
    have hcongr : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect N r m' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)
          (fun σ ↦ Φ σ + Ψ σ) ∂gaussVec N) =
        (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect N r m' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) Φ ∂gaussVec N) +
        (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) Ψ ∂gaussVec N) := by
      rw [← integral_add (hInt Φ) (hInt Ψ)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [ih hm', mul_add]
    rw [hcongr, add_div]

lemma nestedExpect2_smul_right {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) (k : ℝ) :
    nestedExpect2 N r c m a F (fun σ τ ↦ k * Φ₂ σ τ) = k * nestedExpect2 N r c m a F Φ₂ := by
  induction r generalizing c F with
  | zero =>
    cases c with
    | zero =>
      simp only [nestedExpect2_zero, nestedExpectPair_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    | succ c =>
      simp only [nestedExpect2_zero_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
  | succ r ih =>
    cases c with
    | zero =>
      have hpair : ∀ (s : ℕ) (ms : Fin s → ℝ), (∀ i, 0 < ms i) →
          ∀ (as : Fin s → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ),
            nestedExpectPair N s ms as F₁ F₂ (fun σ τ ↦ k * Φ₂ σ τ) =
              k * nestedExpectPair N s ms as F₁ F₂ Φ₂ := by
        intro s ms hms as F₁ F₂
        induction s generalizing F₁ F₂ with
        | zero =>
          simp only [nestedExpectPair_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
        | succ s ihs =>
          simp only [nestedExpectPair_succ]
          have h1 : ∀ z₁, (∫ z₂, Real.exp (ms 0 * nestedParisi N s (fun i ↦ ms i.succ)
              (fun i ↦ as i.succ) (fun τ ↦ F₂ τ + as 0 * spinLin z₂ τ)) *
              nestedExpectPair N s (fun i ↦ ms i.succ) (fun i ↦ as i.succ)
                (fun σ ↦ F₁ σ + as 0 * spinLin z₁ σ) (fun τ ↦ F₂ τ + as 0 * spinLin z₂ τ)
                (fun σ τ ↦ k * Φ₂ σ τ) ∂gaussVec N) =
              k * ∫ z₂, Real.exp (ms 0 * nestedParisi N s (fun i ↦ ms i.succ)
                (fun i ↦ as i.succ) (fun τ ↦ F₂ τ + as 0 * spinLin z₂ τ)) *
                nestedExpectPair N s (fun i ↦ ms i.succ) (fun i ↦ as i.succ)
                  (fun σ ↦ F₁ σ + as 0 * spinLin z₁ σ) (fun τ ↦ F₂ τ + as 0 * spinLin z₂ τ)
                  Φ₂ ∂gaussVec N := fun z₁ ↦ by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun z₂ ↦ by
              dsimp only; rw [ihs (fun i ↦ ms i.succ) (fun i ↦ hms i.succ)]; ring)
          simp_rw [h1, ← mul_assoc, mul_comm _ k, mul_assoc, integral_const_mul, mul_div_assoc]
      rw [nestedExpect2_zero, nestedExpect2_zero]
      exact hpair (r + 1) m hm a F F
    | succ c =>
      rw [nestedExpect2_succ_succ, nestedExpect2_succ_succ]
      have h1 : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
          (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect2 N r c (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ τ ↦ k * Φ₂ σ τ) ∂gaussVec N) =
          k * ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
            (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
            nestedExpect2 N r c (fun i ↦ m i.succ) (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ) Φ₂ ∂gaussVec N := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [ih (fun i ↦ hm i.succ)]; ring)
      rw [h1, mul_div_assoc]

end LinearAndIntegrabilityHelpers

section ParametricDerivatives

private lemma integrable_exp_nestedParisi_mul_const_shift {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ)
    {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * g z) (gaussVec N) :=
  integrable_exp_nestedParisi_mul_of_le hm a F hg fun z ↦
    (hC z).trans (le_mul_of_one_le_right (abs_nonneg (g 0) |>.trans (hC 0))
      (by linarith [vecAbsSum_nonneg z]))

private lemma continuous_shift_nestedParisi {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F Δ : (Fin N → Bool) → ℝ) :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + p.1 * Δ σ + a 0 * spinLin p.2 σ)) :=
  (continuous_nestedParisi (fun i ↦ hm i.succ)).comp (Continuous.prodMk continuous_const
    (continuous_pi fun σ ↦ ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_const.mul ((continuous_spinLin σ).comp continuous_snd)))))

private lemma continuous_shift_nestedExpect {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F Δ Φ : (Fin N → Bool) → ℝ) :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ nestedExpect N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + p.1 * Δ σ + a 0 * spinLin p.2 σ) Φ) :=
  (continuous_nestedExpect (fun i ↦ hm i.succ) Φ).comp (Continuous.prodMk continuous_const
    (continuous_pi fun σ ↦ ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_const.mul ((continuous_spinLin σ).comp continuous_snd)))))

private lemma continuous_shift_nestedExpect2 {N r c : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F Δ : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ nestedExpect2 N r c (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + p.1 * Δ σ + a 0 * spinLin p.2 σ) Φ₂) :=
  (continuous_nestedExpect2 (fun i ↦ hm i.succ) Φ₂).comp (Continuous.prodMk continuous_const
    (continuous_pi fun σ ↦ ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_const.mul ((continuous_spinLin σ).comp continuous_snd)))))

private lemma exp_nestedParisi_tilt_le {N r : ℕ} {m : Fin (r + 1) → ℝ} (hm0 : 0 < m 0)
    {a : Fin (r + 1) → ℝ} {K R : ℝ}
    (hK : ∀ (a' : Fin r → ℝ) (F' : (Fin N → Bool) → ℝ), ‖a'‖ ≤ ‖a‖ →
      |nestedParisi N r (fun i ↦ m i.succ) a' F' - Finset.univ.logSumExp F'| ≤ K)
    {F Δ : (Fin N → Bool) → ℝ} {u₀ u : ℝ} (hu : u ∈ Metric.ball u₀ 1)
    (hR : R = ‖F‖ + (|u₀| + 1) * ‖Δ‖) (z : Fin N → ℝ) :
    Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
      (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ)) ≤
      Real.exp (m 0 * ((N : ℝ) * Real.log 2 + R + K)) * prodExpAbs (m 0 * ‖a‖) z := by
  have hu_le : |u| ≤ |u₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith [abs_sub_abs_le_abs_sub u u₀]
  have hF_le : ‖fun σ ↦ F σ + u * Δ σ‖ ≤ R := by
    rw [hR]
    calc ‖fun σ ↦ F σ + u * Δ σ‖ ≤ ‖F‖ + ‖fun σ ↦ u * Δ σ‖ := norm_add_le F (fun σ ↦ u * Δ σ)
      _ = ‖F‖ + |u| * ‖Δ‖ := by
          congr 1; rw [show (fun σ ↦ u * Δ σ) = u • Δ from rfl, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖F‖ + (|u₀| + 1) * ‖Δ‖ := by gcongr
  exact exp_nestedParisi_shift_le hm0 (norm_nonneg a) hK le_rfl hF_le z

/-- **Lemma A**: directional derivative of `nestedParisi` along `u ↦ F + u • Δ`. -/
lemma hasDerivAt_nestedParisi_add_smul {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F Δ : (Fin N → Bool) → ℝ) (u₀ : ℝ) :
    HasDerivAt (fun u ↦ nestedParisi N r m a (fun σ ↦ F σ + u * Δ σ))
      (nestedExpect N r m a (fun σ ↦ F σ + u₀ * Δ σ) Δ) u₀ := by
  induction r generalizing F u₀ with
  | zero =>
    simp_rw [nestedParisi_zero, nestedExpect_zero]
    refine hasDerivAt_logSumExp_comp Finset.univ_nonempty fun σ _ ↦ ?_
    exact ((hasDerivAt_id u₀).mul_const (Δ σ)).const_add (F σ) |>.congr_deriv (by simp)
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ Real.exp (m 0 * nestedParisi N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ))
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ nestedExpect N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) Δ
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ m 0 * (E u z * YΔ u z)
    have hX_cont := continuous_shift_nestedParisi (N := N) hm a F Δ
    have hY_cont := continuous_shift_nestedExpect (N := N) hm a F Δ Δ
    obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' (norm_nonneg a)
    set R : ℝ := ‖F‖ + (|u₀| + 1) * ‖Δ‖
    set bound : (Fin N → ℝ) → ℝ := fun z ↦
      m 0 * (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + R + K)) * prodExpAbs (m 0 * ‖a‖) z) * ‖Δ‖
    have hE_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (E u) (gaussVec N) :=
      Eventually.of_forall fun u ↦ (Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp ((continuous_const (y := u)).prodMk continuous_id)))).aestronglyMeasurable
    have hE'_meas : AEStronglyMeasurable (E' u₀) (gaussVec N) :=
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).mul
        (hY_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).aestronglyMeasurable
    have h_diff : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1,
        HasDerivAt (fun t ↦ E t z) (E' u z) u := by
      refine ae_of_all _ fun z u _ ↦ ?_
      have hX_d : HasDerivAt (fun t ↦ nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + t * Δ σ + a 0 * spinLin z σ)) (YΔ u z) u := by
        have heq : (fun t : ℝ ↦ nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + t * Δ σ + a 0 * spinLin z σ)) =
            fun t ↦ nestedParisi N r m' (fun i ↦ a i.succ)
              (fun σ ↦ (F σ + a 0 * spinLin z σ) + t * Δ σ) := by
          ext t; congr 2; ext σ; ring
        have hY_eq : YΔ u z = nestedExpect N r m' (fun i ↦ a i.succ)
            (fun σ ↦ (F σ + a 0 * spinLin z σ) + u * Δ σ) Δ := by
          dsimp only [YΔ]; congr 2; ext σ; ring
        rw [heq, hY_eq]
        exact ih (fun i ↦ hm i.succ) (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) u
      exact ((hX_d.const_mul (m 0)).exp).congr_deriv (by dsimp only [E', E]; ring)
    have h_bound : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1, ‖E' u z‖ ≤ bound z := by
      refine ae_of_all _ fun z u hu ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [E', E, YΔ, bound]
      rw [abs_mul, abs_of_pos (hm 0), abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (exp_nestedParisi_tilt_le (hm 0) (F := F) (Δ := Δ) (K := K) hK hu rfl z)
        (abs_nestedExpect_le hm' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) Δ) (abs_nonneg _)
        (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le) (hm 0).le).trans_eq ?_
      dsimp only [R]; ring
    have h_int_bound : Integrable bound (gaussVec N) :=
      ((integrable_prodExpAbs _).const_mul _).const_mul _ |>.mul_const _
    have hI_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u₀ zero_lt_one) hE_meas
      (by simpa [E, add_assoc, add_left_comm] using
        integrable_exp_nestedParisi hm a (fun σ ↦ F σ + u₀ * Δ σ))
      hE'_meas h_bound h_int_bound h_diff).2
    have hD_pos : 0 < ∫ z, E u₀ z ∂gaussVec N := by
      simpa [E, add_assoc, add_left_comm] using
        integral_exp_nestedParisi_pos hm a (fun σ ↦ F σ + u₀ * Δ σ)
    have hlog := (hI_deriv.log hD_pos.ne').const_mul (m 0)⁻¹
    have heq_f : (fun u ↦ nestedParisi N (r + 1) m a (fun σ ↦ F σ + u * Δ σ)) =
        fun u ↦ (m 0)⁻¹ * Real.log (∫ z, E u z ∂gaussVec N) := by
      ext u; simp only [nestedParisi_succ, E, m', add_assoc]
    rw [heq_f]
    refine hlog.congr_deriv ?_
    have hI'_eq : (∫ z, E' u₀ z ∂gaussVec N) = m 0 * ∫ z, E u₀ z * YΔ u₀ z ∂gaussVec N := by
      rw [← integral_const_mul]
    rw [hI'_eq, nestedExpect_succ]
    have hcongr_num : (∫ z, E u₀ z * YΔ u₀ z ∂gaussVec N) =
        ∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + u₀ * Δ σ + a 0 * spinLin z σ)) *
          nestedExpect N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + u₀ * Δ σ + a 0 * spinLin z σ) Δ ∂gaussVec N := rfl
    have hcongr_den : (∫ z, E u₀ z ∂gaussVec N) =
        ∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + u₀ * Δ σ + a 0 * spinLin z σ)) ∂gaussVec N := rfl
    rw [← hcongr_num, ← hcongr_den]
    have hm0_ne : m 0 ≠ 0 := (hm 0).ne'
    field_simp [hm0_ne, hD_pos.ne']

/-- **Lemma B**: directional derivative of `nestedExpect` along `u ↦ F + u • Δ`. -/
lemma hasDerivAt_nestedExpect_add_smul {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F Δ Φ : (Fin N → Bool) → ℝ) (u₀ : ℝ) :
    HasDerivAt (fun u ↦ nestedExpect N r m a (fun σ ↦ F σ + u * Δ σ) Φ)
      (nestedExpect N r m a (fun σ ↦ F σ + u₀ * Δ σ) (fun σ ↦ Φ σ * Δ σ) -
        ∑ c : Fin (r + 1), parisiDeltaM r m c *
          nestedExpect2 N r c m a (fun σ ↦ F σ + u₀ * Δ σ) (fun σ τ ↦ Φ σ * Δ τ)) u₀ := by
  induction r generalizing F u₀ with
  | zero =>
    have hsum : HasDerivAt (fun u ↦ ∑ σ : Fin N → Bool,
        Finset.univ.softmax (fun τ ↦ F τ + u * Δ τ) σ * Φ σ)
        (∑ σ : Fin N → Bool, (Finset.univ.softmax (fun τ ↦ F τ + u₀ * Δ τ) σ *
          (Δ σ - ∑ τ : Fin N → Bool,
            Finset.univ.softmax (fun ρ ↦ F ρ + u₀ * Δ ρ) τ * Δ τ)) * Φ σ) u₀ := by
      refine HasDerivAt.fun_sum fun σ _ ↦ ?_
      exact ((hasDerivAt_softmax_comp (Finset.mem_univ σ) fun ρ _ ↦
        ((hasDerivAt_id u₀).mul_const (Δ ρ)).const_add (F ρ) |>.congr_deriv
          (by simp)).mul_const (Φ σ))
    rw [show (fun u ↦ nestedExpect N 0 m a (fun σ ↦ F σ + u * Δ σ) Φ) = _ from
      funext fun u ↦ nestedExpect_zero m a _ Φ]
    refine hsum.congr_deriv ?_
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, parisiDeltaM_zero, one_mul, nestedExpect2_zero,
      nestedExpectPair_zero, nestedExpect_zero]
    set w := Finset.univ.softmax (fun τ ↦ F τ + u₀ * Δ τ)
    calc ∑ σ, w σ * (Δ σ - ∑ τ, w τ * Δ τ) * Φ σ
        = ∑ σ, (w σ * (Φ σ * Δ σ) - (w σ * Φ σ) * ∑ τ, w τ * Δ τ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = ∑ σ, w σ * (Φ σ * Δ σ) - (∑ σ, w σ * Φ σ) * (∑ τ, w τ * Δ τ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ σ, w σ * (Φ σ * Δ σ) - ∑ σ, ∑ τ, w σ * w τ * (Φ σ * Δ τ) := by
          congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ Real.exp (m 0 * nestedParisi N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ))
    set Y : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ nestedExpect N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) Φ
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ nestedExpect N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) Δ
    set YΦΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ nestedExpect N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) (fun σ ↦ Φ σ * Δ σ)
    set Y₂ : Fin (r + 1) → ℝ → (Fin N → ℝ) → ℝ := fun c u z ↦ nestedExpect2 N r c m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + u * Δ σ + a 0 * spinLin z σ) (fun σ τ ↦ Φ σ * Δ τ)
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ m 0 * (E u z * YΔ u z)
    set J' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ E u z *
      (m 0 * (Y u z * YΔ u z) + YΦΔ u z - ∑ c : Fin (r + 1), parisiDeltaM r m' c * Y₂ c u z)
    have hX_cont := continuous_shift_nestedParisi (N := N) hm a F Δ
    have hY_cont := continuous_shift_nestedExpect (N := N) hm a F Δ Φ
    have hYΔ_cont := continuous_shift_nestedExpect (N := N) hm a F Δ Δ
    have hYΦΔ_cont := continuous_shift_nestedExpect (N := N) hm a F Δ (fun σ ↦ Φ σ * Δ σ)
    have hY₂_cont (c : Fin (r + 1)) :=
      continuous_shift_nestedExpect2 (N := N) (c := c) hm a F Δ (fun σ τ ↦ Φ σ * Δ τ)
    obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' (norm_nonneg a)
    set R : ℝ := ‖F‖ + (|u₀| + 1) * ‖Δ‖
    set CE := Real.exp (m 0 * ((N : ℝ) * Real.log 2 + R + K))
    set KE : (Fin N → ℝ) → ℝ := fun z ↦ CE * prodExpAbs (m 0 * ‖a‖) z
    have hE_le (u : ℝ) (hu : u ∈ Metric.ball u₀ 1) (z : Fin N → ℝ) : E u z ≤ KE z :=
      exp_nestedParisi_tilt_le (hm 0) (K := K) hK hu rfl z
    have hE_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (E u) (gaussVec N) :=
      Eventually.of_forall fun u ↦ (Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp ((continuous_const (y := u)).prodMk continuous_id)))).aestronglyMeasurable
    have hEY_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (fun z ↦ E u z * Y u z) (gaussVec N) :=
      Eventually.of_forall fun u ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp ((continuous_const (y := u)).prodMk continuous_id)))).mul
        (hY_cont.comp ((continuous_const (y := u)).prodMk continuous_id))).aestronglyMeasurable
    have hE'_meas : AEStronglyMeasurable (E' u₀) (gaussVec N) :=
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).mul
        (hYΔ_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).aestronglyMeasurable
    have hJ'_meas : AEStronglyMeasurable (J' u₀) (gaussVec N) := by
      have hc : Continuous (J' u₀) := by
        dsimp only [J']
        refine (Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).mul ?_
        refine ((continuous_const.mul ((hY_cont.comp ((continuous_const (y := u₀)).prodMk
          continuous_id)).mul (hYΔ_cont.comp ((continuous_const (y := u₀)).prodMk
          continuous_id)))).add (hYΦΔ_cont.comp ((continuous_const (y := u₀)).prodMk
          continuous_id))).sub (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
          ((hY₂_cont c).comp ((continuous_const (y := u₀)).prodMk continuous_id)))
      exact hc.aestronglyMeasurable
    have h_diffE : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1,
        HasDerivAt (fun t ↦ E t z) (E' u z) u := by
      refine ae_of_all _ fun z u _ ↦ ?_
      have hX_d : HasDerivAt (fun t ↦ nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ (F σ + a 0 * spinLin z σ) + t * Δ σ)) (YΔ u z) u :=
        (hasDerivAt_nestedParisi_add_smul hm' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) Δ u).congr_deriv (by
            dsimp only [YΔ]; congr 2; ext σ; ring)
      have hX_d' : HasDerivAt (fun t ↦ nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + t * Δ σ + a 0 * spinLin z σ)) (YΔ u z) u := by
        simpa only [add_assoc, add_left_comm, add_comm] using hX_d
      exact ((hX_d'.const_mul (m 0)).exp).congr_deriv (by dsimp only [E', E]; ring)
    have h_diffEY : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1,
        HasDerivAt (fun t ↦ E t z * Y t z) (J' u z) u := by
      filter_upwards [h_diffE] with z hz
      intro u hu
      have hE_d := hz u hu
      have hY_d : HasDerivAt (fun t ↦ Y t z) (YΦΔ u z -
          ∑ c : Fin (r + 1), parisiDeltaM r m' c * Y₂ c u z) u := by
        have hid : (fun t ↦ Y t z) = fun t ↦ nestedExpect N r m' (fun i ↦ a i.succ)
            (fun σ ↦ (F σ + a 0 * spinLin z σ) + t * Δ σ) Φ := by
          ext t; dsimp only [Y]; congr 2; ext σ; ring
        rw [hid]
        exact (ih hm' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) u).congr_deriv (by
          dsimp only [YΦΔ, Y₂]
          congr 1
          · congr 2; ext σ; ring
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            congr 2; ext σ; ring)
      exact (hE_d.mul hY_d).congr_deriv (by dsimp only [J', E']; ring)
    have h_boundE : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1,
        ‖E' u z‖ ≤ (m 0 * ‖Δ‖) * KE z := by
      refine ae_of_all _ fun z u hu ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [E']
      rw [abs_mul, abs_of_pos (hm 0), abs_mul, abs_of_pos (Real.exp_pos _)]
      calc m 0 * (E u z * |YΔ u z|) ≤ m 0 * (KE z * ‖Δ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hE_le u hu z)
              (abs_nestedExpect_le hm' _ _ Δ) (abs_nonneg _)
              (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le) (hm 0).le
        _ = (m 0 * ‖Δ‖) * KE z := by ring
    set CJ : ℝ := m 0 * (‖Φ‖ * ‖Δ‖) + ‖fun σ ↦ Φ σ * Δ σ‖ +
      ∑ c : Fin (r + 1), |parisiDeltaM r m' c| * ‖fun σ τ ↦ Φ σ * Δ τ‖
    have h_boundEY : ∀ᵐ z ∂gaussVec N, ∀ u ∈ Metric.ball u₀ 1,
        ‖J' u z‖ ≤ CJ * KE z := by
      refine ae_of_all _ fun z u hu ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [J']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb_in : |m 0 * (Y u z * YΔ u z) + YΦΔ u z -
          ∑ c : Fin (r + 1), parisiDeltaM r m' c * Y₂ c u z| ≤ CJ := by
        have h1 : |m 0 * (Y u z * YΔ u z)| ≤ m 0 * (‖Φ‖ * ‖Δ‖) := by
          rw [abs_mul, abs_of_pos (hm 0), abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_nestedExpect_le hm' _ _ Φ)
            (abs_nestedExpect_le hm' _ _ Δ) (abs_nonneg _) (norm_nonneg Φ)) (hm 0).le
        have h2 : |YΦΔ u z| ≤ ‖fun σ ↦ Φ σ * Δ σ‖ := abs_nestedExpect_le hm' _ _ _
        have h3 : |∑ c : Fin (r + 1), parisiDeltaM r m' c * Y₂ c u z| ≤
            ∑ c : Fin (r + 1), |parisiDeltaM r m' c| * ‖fun σ τ ↦ Φ σ * Δ τ‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_nestedExpect2_le hm' _ _ _) (abs_nonneg _))
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      calc E u z * |m 0 * (Y u z * YΔ u z) + YΦΔ u z -
            ∑ c : Fin (r + 1), parisiDeltaM r m' c * Y₂ c u z|
          ≤ KE z * CJ := mul_le_mul (hE_le u hu z) hb_in (abs_nonneg _)
            (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
        _ = CJ * KE z := by ring
    have hKE_int : Integrable KE (gaussVec N) := (integrable_prodExpAbs _).const_mul _
    have hI_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u₀ zero_lt_one) hE_meas
      (by simpa [E, add_assoc, add_left_comm] using
        integrable_exp_nestedParisi hm a (fun σ ↦ F σ + u₀ * Δ σ))
      hE'_meas h_boundE (hKE_int.const_mul _) h_diffE).2
    have hJ_int : Integrable (fun z ↦ E u₀ z * Y u₀ z) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_const_shift hm a (fun σ ↦ F σ + u₀ * Δ σ)
        (hY_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id))
        (fun z ↦ abs_nestedExpect_le hm' _ _ Φ)
    have hJ_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u₀ zero_lt_one) hEY_meas hJ_int
      hJ'_meas h_boundEY (hKE_int.const_mul _) h_diffEY).2
    have hD_pos : 0 < ∫ z, E u₀ z ∂gaussVec N := by
      simpa [E, add_assoc, add_left_comm] using
        integral_exp_nestedParisi_pos hm a (fun σ ↦ F σ + u₀ * Δ σ)
    have hdiv := hJ_deriv.div hI_deriv hD_pos.ne'
    have heq_f : (fun u ↦ nestedExpect N (r + 1) m a (fun σ ↦ F σ + u * Δ σ) Φ) =
        fun u ↦ (∫ z, E u z * Y u z ∂gaussVec N) / ∫ z, E u z ∂gaussVec N := by
      ext u; rfl
    rw [heq_f]
    refine hdiv.congr_deriv ?_
    set F₀ : (Fin N → Bool) → ℝ := fun σ ↦ F σ + u₀ * Δ σ
    have hInt_YΔ : Integrable (fun z ↦ E u₀ z * YΔ u₀ z) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_const_shift hm a F₀
        (hYΔ_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id))
        (fun z ↦ abs_nestedExpect_le hm' _ _ Δ)
    have hInt_YYΔ : Integrable (fun z ↦ E u₀ z * (Y u₀ z * YΔ u₀ z)) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_const_shift hm a F₀
        ((hY_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)).mul
          (hYΔ_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))
        (fun z ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_nestedExpect_le hm' _ _ Φ) (abs_nestedExpect_le hm' _ _ Δ)
            (abs_nonneg _) (norm_nonneg Φ))
    have hInt_YΦΔ : Integrable (fun z ↦ E u₀ z * YΦΔ u₀ z) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_const_shift hm a F₀
        (hYΦΔ_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id))
        (fun z ↦ abs_nestedExpect_le hm' _ _ _)
    have hInt_Y₂ (c : Fin (r + 1)) :
        Integrable (fun z ↦ E u₀ z * (parisiDeltaM r m' c * Y₂ c u₀ z)) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_const_shift hm a F₀
        (continuous_const.mul ((hY₂_cont c).comp ((continuous_const (y := u₀)).prodMk
          continuous_id)))
        (fun z ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_nestedExpect2_le hm' _ _ _) (abs_nonneg _))
    have hJ'_eq : ∫ z, J' u₀ z ∂gaussVec N =
        m 0 * (∫ z, E u₀ z * (Y u₀ z * YΔ u₀ z) ∂gaussVec N) +
        (∫ z, E u₀ z * YΦΔ u₀ z ∂gaussVec N) -
        ∑ c : Fin (r + 1), parisiDeltaM r m' c * ∫ z, E u₀ z * Y₂ c u₀ z ∂gaussVec N := by
      have h1 : (fun z ↦ J' u₀ z) = fun z ↦
          m 0 * (E u₀ z * (Y u₀ z * YΔ u₀ z)) + (E u₀ z * YΦΔ u₀ z) -
            ∑ c : Fin (r + 1), E u₀ z * (parisiDeltaM r m' c * Y₂ c u₀ z) := by
        ext z; dsimp only [J']; simp only [mul_sub, Finset.mul_sum]; ring
      rw [h1, integral_sub
          (f := fun z ↦ m 0 * (E u₀ z * (Y u₀ z * YΔ u₀ z)) + E u₀ z * YΦΔ u₀ z)
          (g := fun z ↦ ∑ c : Fin (r + 1), E u₀ z * (parisiDeltaM r m' c * Y₂ c u₀ z))
          ((hInt_YYΔ.const_mul (m 0)).add hInt_YΦΔ)
          (integrable_finsetSum Finset.univ fun c _ ↦ hInt_Y₂ c),
        integral_add (hInt_YYΔ.const_mul (m 0)) hInt_YΦΔ, integral_const_mul,
        integral_finsetSum Finset.univ fun c _ ↦ hInt_Y₂ c]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
    have hI'_eq : ∫ z, E' u₀ z ∂gaussVec N = m 0 * ∫ z, E u₀ z * YΔ u₀ z ∂gaussVec N := by
      rw [← integral_const_mul]
    have hD_ne : ∫ z, E u₀ z ∂gaussVec N ≠ 0 := hD_pos.ne'
    have hdiv_eq : ((∫ z, J' u₀ z ∂gaussVec N) * (∫ z, E u₀ z ∂gaussVec N) -
        (∫ z, E u₀ z * Y u₀ z ∂gaussVec N) * (∫ z, E' u₀ z ∂gaussVec N)) /
        (∫ z, E u₀ z ∂gaussVec N) ^ 2 =
        (∫ z, J' u₀ z ∂gaussVec N) / (∫ z, E u₀ z ∂gaussVec N) -
          m 0 * (((∫ z, E u₀ z * Y u₀ z ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N) *
            ((∫ z, E u₀ z * YΔ u₀ z ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N)) := by
      rw [hI'_eq]; field_simp [hD_ne]
    rw [hdiv_eq, hJ'_eq, sub_div, add_div, Finset.sum_div]
    have hterm_0 : ((∫ z, E u₀ z * Y u₀ z ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N) *
        ((∫ z, E u₀ z * YΔ u₀ z ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N) =
        nestedExpect2 N (r + 1) 0 m a F₀ (fun σ τ ↦ Φ σ * Δ τ) := by
      change nestedExpect N (r + 1) m a F₀ Φ * nestedExpect N (r + 1) m a F₀ Δ = _
      rw [nestedExpect2_zero, nestedExpectPair_mul hm]
    have hterm_1 : (∫ z, E u₀ z * (Y u₀ z * YΔ u₀ z) ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N =
        nestedExpect2 N (r + 1) 1 m a F₀ (fun σ τ ↦ Φ σ * Δ τ) := by
      have hcongr : (fun z ↦ E u₀ z * (Y u₀ z * YΔ u₀ z)) =
          fun z ↦ E u₀ z * Y₂ 0 u₀ z := by
        ext z; dsimp only [Y, YΔ, Y₂]
        congr 1
        rw [Fin.val_zero, nestedExpect2_zero, nestedExpectPair_mul hm']
      rw [hcongr]; rfl
    have hterm_ΦΔ : (∫ z, E u₀ z * YΦΔ u₀ z ∂gaussVec N) / ∫ z, E u₀ z ∂gaussVec N =
        nestedExpect N (r + 1) m a F₀ (fun σ ↦ Φ σ * Δ σ) := rfl
    have hterm_c (c : Fin (r + 1)) :
        parisiDeltaM r m' c * (∫ z, E u₀ z * Y₂ c u₀ z ∂gaussVec N) /
          (∫ z, E u₀ z ∂gaussVec N) =
          parisiDeltaM r m' c * nestedExpect2 N (r + 1) (c + 1) m a F₀
            (fun σ τ ↦ Φ σ * Δ τ) := by
      rw [mul_div_assoc]; rfl
    rw [mul_div_assoc (m 0), hterm_0, hterm_1, hterm_ΦΔ,
      Finset.sum_congr rfl fun c _ ↦ hterm_c c]
    conv_rhs =>
      rw [Fin.sum_univ_succ, parisiDeltaM_succ_zero, Fin.sum_univ_succ, parisiDeltaM_succ_one]
    have htail_eq : ∑ j : Fin r, parisiDeltaM (r + 1) m j.succ.succ *
        nestedExpect2 N (r + 1) j.succ.succ m a F₀ (fun σ τ ↦ Φ σ * Δ τ) =
        ∑ j : Fin r, parisiDeltaM r m' j.succ *
          nestedExpect2 N (r + 1) (j.succ + 1) m a F₀ (fun σ τ ↦ Φ σ * Δ τ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero j)]
      rfl
    rw [htail_eq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add]
    ring

end ParametricDerivatives

section GaussianIBP

private lemma abs_nestedExpect_ising_le {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (i : Fin N) :
    |nestedExpect N r m a F (fun σ ↦ isingSpin (σ i))| ≤ 1 :=
  (abs_nestedExpect_le hm _ _ _).trans
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by rw [Real.norm_eq_abs, abs_isingSpin])

private lemma abs_nestedExpect2_ising_le {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (i : Fin N) :
    |nestedExpect2 N r c m a F (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))| ≤ 1 :=
  (abs_nestedExpect2_le hm _ _ _).trans
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun τ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_isingSpin, abs_isingSpin, mul_one])

private lemma abs_ibp_comb_ising_le {N r : ℕ} {m0 : ℝ} (hm0 : 0 < m0) {m' : Fin r → ℝ}
    (hm' : ∀ i, 0 < m' i) (a' : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (i : Fin N) :
    |1 + m0 * nestedExpect2 N r 0 m' a' F (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
      ∑ c : Fin (r + 1), parisiDeltaM r m' c *
        nestedExpect2 N r c m' a' F (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))| ≤
      1 + m0 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c| := by
  have hA : |1 + m0 * nestedExpect2 N r 0 m' a' F
      (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))| ≤ 1 + m0 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hm0]
    nlinarith [abs_nestedExpect2_ising_le (c := 0) hm' a' F i]
  have hB : |∑ c : Fin (r + 1), parisiDeltaM r m' c *
      nestedExpect2 N r c m' a' F (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))| ≤
      ∑ c : Fin (r + 1), |parisiDeltaM r m' c| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_nestedExpect2_ising_le hm' a' F i))
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-- **Gaussian IBP identity for `zDerivTerm` at every level `p : Fin r`**. -/
theorem zDerivTerm_eq {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (p : Fin r) :
    zDerivTerm N r m a F p = a p * ∑ i : Fin N,
      (1 - ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
        parisiDeltaM r m c * nestedExpect2 N r c m a F
          (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) := by
  induction r generalizing F with
  | zero => exact Fin.elim0 p
  | succ r ih =>
    set m' : Fin r → ℝ := fun j ↦ m j.succ
    have hm' : ∀ j, 0 < m' j := fun j ↦ hm j.succ
    set a' : Fin r → ℝ := fun j ↦ a j.succ
    set E : (Fin N → ℝ) → ℝ := fun z ↦
      Real.exp (m 0 * nestedParisi N r m' a' (fun σ ↦ F σ + a 0 * spinLin z σ))
    have hD_pos : 0 < ∫ z, E z ∂gaussVec N := integral_exp_nestedParisi_pos hm a F
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rw [zDerivTerm_succ, Fin.cases_zero]
      have hterm_int (i : Fin N) : Integrable (fun z : Fin N → ℝ ↦
          z i * (E z * nestedExpect N r m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i)))) (gaussVec N) := by
        have hcont : Continuous (fun z : Fin N → ℝ ↦
            z i * (E z * nestedExpect N r m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i)))) :=
          (continuous_apply i).mul
            ((Real.continuous_exp.comp (continuous_const.mul
              ((continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
                (continuous_pi fun σ ↦ continuous_const.add
                  (continuous_const.mul (continuous_spinLin σ))))))).mul
              ((continuous_nestedExpect hm' _).comp (Continuous.prodMk continuous_const
                (continuous_pi fun σ ↦ continuous_const.add
                  (continuous_const.mul (continuous_spinLin σ))))))
        have hcont_prod : Continuous (fun z : Fin N → ℝ ↦ E z * (z i *
            nestedExpect N r m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ ↦ isingSpin (σ i)))) := by
          convert hcont using 1; ext z; ring
        have hint' := integrable_exp_nestedParisi_mul_of_le hm a F
          (g := fun z ↦ z i * nestedExpect N r m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i)))
          ((continuous_apply i).mul ((continuous_nestedExpect hm' _).comp
            (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
              (continuous_const.mul (continuous_spinLin σ))))))
          (C := 1) fun z ↦ by
            rw [abs_mul, one_mul]
            have h1 : |z i| ≤ vecAbsSum z :=
              Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
            calc |z i| * |nestedExpect N r m' a' _ _| ≤ vecAbsSum z * 1 :=
                  mul_le_mul h1 (abs_nestedExpect_ising_le hm' _ _ i)
                    (abs_nonneg _) (vecAbsSum_nonneg z)
              _ ≤ 1 + vecAbsSum z := by linarith
        exact hint'.congr (ae_of_all _ fun z ↦ by ring)
      have hswap : (∫ z : Fin N → ℝ, E z * ∑ i : Fin N, z i *
          nestedExpect N r m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ ↦ isingSpin (σ i)) ∂gaussVec N) =
          ∑ i : Fin N, ∫ z : Fin N → ℝ, z i * (E z * nestedExpect N r m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) ∂gaussVec N := by
        have heq : (fun z : Fin N → ℝ ↦ E z * ∑ i : Fin N, z i *
            nestedExpect N r m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ ↦ isingSpin (σ i))) =
            fun z ↦ ∑ i : Fin N, z i * (E z * nestedExpect N r m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) := by
          ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      have hibp (i : Fin N) :
          (∫ z : Fin N → ℝ, z i * (E z * nestedExpect N r m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) ∂gaussVec N) =
          a 0 * ∫ z : Fin N → ℝ, E z * (1 + m 0 * nestedExpect2 N r 0 m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
            ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) ∂gaussVec N := by
        have hLHS := TauCeti.integral_integral_update_pi
          (fun _ : Fin N ↦ gaussianReal 0 1) i (hterm_int i)
        have h_each_z (z : Fin N → ℝ) :
            (∫ y : ℝ, Function.update z i y i * (E (Function.update z i y) *
              nestedExpect N r m' a' (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                (fun σ ↦ isingSpin (σ i))) ∂gaussianReal 0 1) =
            ∫ y : ℝ, a 0 * (E (Function.update z i y) * (1 + m 0 * nestedExpect2 N r 0 m' a'
              (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
              ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))) ∂gaussianReal 0 1 := by
          set Fz : (Fin N → Bool) → ℝ := fun σ ↦ F σ + a 0 * spinLin (Function.update z i 0) σ
          set Δ : (Fin N → Bool) → ℝ := fun σ ↦ a 0 * isingSpin (σ i)
          have hspin (y : ℝ) (σ : Fin N → Bool) :
              F σ + a 0 * spinLin (Function.update z i y) σ = Fz σ + y * Δ σ := by
            have hupd : spinLin (Function.update z i y) σ =
                spinLin (Function.update z i 0) σ + y * isingSpin (σ i) := by
              simp only [spinLin_def,
                ← Finset.add_sum_erase Finset.univ
                  (fun j ↦ Function.update z i y j * isingSpin (σ j)) (Finset.mem_univ i),
                ← Finset.add_sum_erase Finset.univ
                  (fun j ↦ Function.update z i 0 j * isingSpin (σ j)) (Finset.mem_univ i)]
              rw [Function.update_self, Function.update_self, zero_mul, zero_add]
              have hrest : ∑ j ∈ Finset.univ.erase i, Function.update z i y j * isingSpin (σ j) =
                  ∑ j ∈ Finset.univ.erase i, Function.update z i 0 j * isingSpin (σ j) :=
                Finset.sum_congr rfl fun j hj ↦ by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                    Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest]; ring
            rw [hupd]; dsimp only [Fz, Δ]; ring
          set φ : ℝ → ℝ := fun y ↦ E (Function.update z i y) *
            nestedExpect N r m' a' (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
              (fun σ ↦ isingSpin (σ i))
          set φ' : ℝ → ℝ := fun y ↦ a 0 * (E (Function.update z i y) *
            (1 + m 0 * nestedExpect2 N r 0 m' a'
              (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
              ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))))
          have hφ_deriv (y : ℝ) : HasDerivAt φ (φ' y) y := by
            have hA : HasDerivAt (fun t ↦ nestedParisi N r m' a' (fun σ ↦ Fz σ + t * Δ σ))
                (a 0 * nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ)
                  (fun σ ↦ isingSpin (σ i))) y := by
              have h0 := hasDerivAt_nestedParisi_add_smul hm' a' Fz Δ y
              rwa [show nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ) Δ =
                  a 0 * nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ)
                    (fun σ ↦ isingSpin (σ i)) from
                nestedExpect_smul hm' a' _ _ (a 0)] at h0
            have hE_d : HasDerivAt (fun t ↦ E (Function.update z i t))
                (m 0 * a 0 * E (Function.update z i y) *
                  nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ)
                    (fun σ ↦ isingSpin (σ i))) y := by
              have heq_E : (fun t ↦ E (Function.update z i t)) =
                  fun t ↦ Real.exp (m 0 * nestedParisi N r m' a' (fun σ ↦ Fz σ + t * Δ σ)) := by
                ext t; simp only [E, hspin t]
              rw [heq_E]
              exact ((hA.const_mul (m 0)).exp).congr_deriv (by
                rw [← congr_fun heq_E y]; ring)
            have hY_d : HasDerivAt (fun t ↦ nestedExpect N r m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i t) σ)
                (fun σ ↦ isingSpin (σ i)))
                (a 0 * (1 - ∑ c : Fin (r + 1), parisiDeltaM r m' c *
                  nestedExpect2 N r c m' a' (fun σ ↦ Fz σ + y * Δ σ)
                    (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))) y := by
              have heq_Y : (fun t ↦ nestedExpect N r m' a'
                  (fun σ ↦ F σ + a 0 * spinLin (Function.update z i t) σ)
                  (fun σ ↦ isingSpin (σ i))) =
                  fun t ↦ nestedExpect N r m' a' (fun σ ↦ Fz σ + t * Δ σ)
                    (fun σ ↦ isingSpin (σ i)) := by
                ext t; simp only [hspin t]
              rw [heq_Y]
              refine (hasDerivAt_nestedExpect_add_smul hm' a' Fz Δ
                (fun σ ↦ isingSpin (σ i)) y).congr_deriv ?_
              have hprod1 : (fun σ ↦ isingSpin (σ i) * Δ σ) = fun _ ↦ a 0 := by
                ext σ; dsimp only [Δ]; cases (σ i) <;> simp [isingSpin_true, isingSpin_false]
              have h1 : nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ)
                  (fun σ ↦ isingSpin (σ i) * Δ σ) = a 0 := by
                rw [hprod1, nestedExpect_const hm']
              have h2 : ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                  (fun σ ↦ Fz σ + y * Δ σ) (fun σ τ ↦ isingSpin (σ i) * Δ τ) =
                  a 0 * ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                    (fun σ ↦ Fz σ + y * Δ σ) (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hprod2 : (fun (σ τ : Fin N → Bool) ↦ isingSpin (σ i) * Δ τ) =
                    fun σ τ ↦ a 0 * (isingSpin (σ i) * isingSpin (τ i)) := by
                  ext σ τ; dsimp only [Δ]; ring
                rw [hprod2, nestedExpect2_smul_right hm']
                ring
              rw [h1, h2]; ring
            refine (hE_d.mul hY_d).congr_deriv ?_
            have h0eq : nestedExpect2 N r 0 m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) =
                nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ) (fun σ ↦ isingSpin (σ i)) *
                  nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ)
                    (fun σ ↦ isingSpin (σ i)) := by
              rw [nestedExpect2_zero, nestedExpectPair_mul hm']
              congr 1 <;> simp only [hspin y]
            have hceq (c : Fin (r + 1)) :
                nestedExpect2 N r c m' a'
                  (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) =
                nestedExpect2 N r c m' a' (fun σ ↦ Fz σ + y * Δ σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) := by
              simp only [hspin y]
            have hsum_eq : ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                  (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) =
                ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                  (fun σ ↦ Fz σ + y * Δ σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) :=
              Finset.sum_congr rfl fun c _ ↦ congrArg _ (hceq c)
            have hYeq : nestedExpect N r m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                (fun σ ↦ isingSpin (σ i)) =
                nestedExpect N r m' a' (fun σ ↦ Fz σ + y * Δ σ) (fun σ ↦ isingSpin (σ i)) := by
              simp only [hspin y]
            dsimp only [φ']
            rw [h0eq, hsum_eq, hYeq]
            ring
          have hderiv_eq : deriv φ = φ' := funext fun y ↦ (hφ_deriv y).deriv
          set X₀ : ℝ := nestedParisi N r m' a' Fz
          have hE_y (y : ℝ) : E (Function.update z i y) ≤
              Real.exp (m 0 * X₀) * Real.exp (m 0 * |a 0| * |y|) := by
            dsimp only [E]
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hdiff : |nestedParisi N r m' a'
                (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ) - X₀| ≤
                |a 0| * |y| := by
              simp only [hspin y]
              refine (abs_nestedParisi_sub_le hm' a' _ Fz).trans ?_
              refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
                fun σ ↦ ?_
              simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, Δ, abs_mul,
                abs_isingSpin, mul_one]
              rw [mul_comm]
            have hle := (le_abs_self _).trans hdiff
            nlinarith [hm 0]
          have hφ_cont : Continuous φ := by
            have heq : φ = fun y ↦ Real.exp (m 0 * nestedParisi N r m' a'
                (fun σ ↦ Fz σ + y * Δ σ)) * nestedExpect N r m' a'
                  (fun σ ↦ Fz σ + y * Δ σ) (fun σ ↦ isingSpin (σ i)) := by
              ext y; simp only [φ, E, hspin y]
            rw [heq]
            refine (Real.continuous_exp.comp (continuous_const.mul
              ((continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
                (continuous_pi fun σ ↦ continuous_const.add
                  (continuous_id.mul continuous_const)))))).mul ?_
            exact (continuous_nestedExpect hm' _).comp (Continuous.prodMk continuous_const
              (continuous_pi fun σ ↦ continuous_const.add (continuous_id.mul continuous_const)))
          have hφ'_cont : Continuous φ' := by
            have heq : φ' = fun y ↦ a 0 * (Real.exp (m 0 * nestedParisi N r m' a'
                (fun σ ↦ Fz σ + y * Δ σ)) *
                (1 + m 0 * nestedExpect2 N r 0 m' a' (fun σ ↦ Fz σ + y * Δ σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
                  ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                    (fun σ ↦ Fz σ + y * Δ σ)
                    (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))) := by
              ext y; simp only [φ', E, hspin y]
            rw [heq]
            refine continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
              ((continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
                (continuous_pi fun σ ↦ continuous_const.add
                  (continuous_id.mul continuous_const)))))).mul ?_)
            refine (continuous_const.add (continuous_const.mul
              ((continuous_nestedExpect2 hm' _).comp (Continuous.prodMk continuous_const
                (continuous_pi fun σ ↦ continuous_const.add
                  (continuous_id.mul continuous_const)))))).sub
              (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
                ((continuous_nestedExpect2 hm' _).comp (Continuous.prodMk continuous_const
                  (continuous_pi fun σ ↦ continuous_const.add
                    (continuous_id.mul continuous_const)))))
          have hyφ_int : Integrable (fun y ↦ y * φ y) (gaussianReal 0 1) := by
            refine ((integrable_abs_mul_exp_abs_gaussianReal (m 0 * |a 0|)).const_mul
              (Real.exp (m 0 * X₀))).mono' (continuous_id.mul hφ_cont).aestronglyMeasurable
              (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hφ_abs : |φ y| ≤ Real.exp (m 0 * X₀) * Real.exp (m 0 * |a 0| * |y|) := by
              dsimp only [φ]
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul (hE_y y) (abs_nestedExpect_ising_le hm' a' _ i) (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq (mul_one _)
            calc |y| * |φ y| ≤ |y| * (Real.exp (m 0 * X₀) * Real.exp (m 0 * |a 0| * |y|)) :=
                  mul_le_mul_of_nonneg_left hφ_abs (abs_nonneg y)
              _ = Real.exp (m 0 * X₀) * (|y| * Real.exp (m 0 * |a 0| * |y|)) := by ring
          have hφ'_int : Integrable (deriv φ) (gaussianReal 0 1) := by
            rw [hderiv_eq]
            set C₀ : ℝ := |a 0| * Real.exp (m 0 * X₀) *
              (1 + m 0 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|)
            refine ((integrable_exp_abs_mul_gaussianReal (m 0 * |a 0|)).const_mul C₀).mono'
              hφ'_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_eq_abs]
            dsimp only [φ']
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := abs_ibp_comb_ising_le (hm 0) hm' a'
              (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ) i
            calc |a 0| * (E (Function.update z i y) *
                  |1 + m 0 * nestedExpect2 N r 0 m' a'
                      (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                      (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
                    ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                      (fun σ ↦ F σ + a 0 * spinLin (Function.update z i y) σ)
                      (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))|)
                ≤ |a 0| * ((Real.exp (m 0 * X₀) * Real.exp (m 0 * |a 0| * |y|)) *
                    (1 + m 0 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (hE_y y) h1 (abs_nonneg _)
                    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) (abs_nonneg _)
              _ = C₀ * Real.exp (m 0 * |a 0| * |y|) := by dsimp only [C₀]; ring
          have hibp1 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
            (fun y ↦ (hφ_deriv y).differentiableAt) hyφ_int hφ'_int
          rw [hderiv_eq] at hibp1
          simpa only [Function.update_self, φ, φ'] using hibp1
        have hRHS_int : Integrable (fun z : Fin N → ℝ ↦
            a 0 * (E z * (1 + m 0 * nestedExpect2 N r 0 m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
              ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                (fun σ ↦ F σ + a 0 * spinLin z σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))))) (gaussVec N) := by
          have hcont_g : Continuous (fun z : Fin N → ℝ ↦
              1 + m 0 * nestedExpect2 N r 0 m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
              ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
                (fun σ ↦ F σ + a 0 * spinLin z σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) :=
            (continuous_const.add (continuous_const.mul ((continuous_nestedExpect2 hm' _).comp
              (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
                (continuous_const.mul (continuous_spinLin σ))))))).sub
              (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
                ((continuous_nestedExpect2 hm' _).comp (Continuous.prodMk continuous_const
                  (continuous_pi fun σ ↦ continuous_const.add
                    (continuous_const.mul (continuous_spinLin σ))))))
          have hint0 := integrable_exp_nestedParisi_mul_const_shift hm a F hcont_g
            (C := 1 + m 0 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|) fun z ↦
              abs_ibp_comb_ising_le (hm 0) hm' a' (fun σ ↦ F σ + a 0 * spinLin z σ) i
          exact (hint0.const_mul (a 0)).congr (ae_of_all _ fun z ↦ by ring)
        have hRHS := TauCeti.integral_integral_update_pi
          (fun _ : Fin N ↦ gaussianReal 0 1) i hRHS_int
        rw [← gaussVec_def] at hLHS hRHS
        rw [← hLHS, integral_congr_ae (ae_of_all _ h_each_z), hRHS, integral_const_mul]
      rw [hswap, Finset.sum_congr rfl fun i _ ↦ hibp i, ← Finset.mul_sum, mul_div_assoc]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint1 : Integrable E (gaussVec N) := integrable_exp_nestedParisi hm a F
      have hint2 : Integrable (fun z ↦ E z * nestedExpect2 N r 0 m' a'
          (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))
          (gaussVec N) :=
        integrable_exp_nestedParisi_mul_const_shift hm a F
          ((continuous_nestedExpect2 hm' _).comp (Continuous.prodMk continuous_const
            (continuous_pi fun σ ↦ continuous_const.add
              (continuous_const.mul (continuous_spinLin σ)))))
          (C := 1) fun z ↦ abs_nestedExpect2_ising_le hm' a' _ i
      have hintc (c : Fin (r + 1)) : Integrable (fun z ↦ E z * (parisiDeltaM r m' c *
          nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))) (gaussVec N) :=
        integrable_exp_nestedParisi_mul_const_shift hm a F
          (continuous_const.mul ((continuous_nestedExpect2 hm' _).comp
            (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
              (continuous_const.mul (continuous_spinLin σ))))))
          (C := |parisiDeltaM r m' c|) fun z ↦ by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_nestedExpect2_ising_le hm' a' _ i)
      have heq_in : (fun z ↦ E z * (1 + m 0 * nestedExpect2 N r 0 m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) -
            ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N r c m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)))) =
          fun z ↦ E z + m 0 * (E z * nestedExpect2 N r 0 m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) -
            ∑ c : Fin (r + 1), E z * (parisiDeltaM r m' c * nestedExpect2 N r c m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) := by
        ext z; simp only [mul_sub, Finset.mul_sum]; ring
      rw [heq_in,
        integral_sub (f := fun z ↦ E z + m 0 * (E z * nestedExpect2 N r 0 m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))))
          (g := fun z ↦ ∑ c : Fin (r + 1), E z * (parisiDeltaM r m' c * nestedExpect2 N r c m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))))
          (hint1.add (hint2.const_mul _)) (integrable_finsetSum Finset.univ fun c _ ↦ hintc c),
        integral_add hint1 (hint2.const_mul _), integral_const_mul,
        integral_finsetSum Finset.univ fun c _ ↦ hintc c, sub_div, add_div,
        div_self hD_pos.ne', mul_div_assoc]
      have hterm1 : (∫ z, E z * nestedExpect2 N r 0 m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) ∂gaussVec N) / ∫ z, E z ∂gaussVec N =
          nestedExpect2 N (r + 1) 1 m a F (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) := rfl
      have hsum_c : (∑ c : Fin (r + 1), ∫ z, E z * (parisiDeltaM r m' c *
            nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) ∂gaussVec N) /
          ∫ z, E z ∂gaussVec N =
          ∑ c : Fin (r + 1), parisiDeltaM r m' c * nestedExpect2 N (r + 1) (c + 1) m a F
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hcm : (∫ z, E z * (parisiDeltaM r m' c * nestedExpect2 N r c m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) ∂gaussVec N) =
            parisiDeltaM r m' c * ∫ z, E z * nestedExpect2 N r c m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) ∂gaussVec N := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
        rw [hcm, mul_div_assoc]; rfl
      rw [hterm1, hsum_c]
      conv_rhs =>
        rw [Fin.sum_univ_succ]
        simp [Fin.val_zero, Fin.val_succ]
        rw [Fin.sum_univ_succ, parisiDeltaM_succ_one]
      have htail : ∑ j : Fin r, parisiDeltaM (r + 1) m j.succ.succ *
          nestedExpect2 N (r + 1) (j.succ + 1) m a F
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) =
          ∑ j : Fin r, parisiDeltaM r m' j.succ *
            nestedExpect2 N (r + 1) (j.succ + 1) m a F
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero j)]
      rw [htail, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero_add]
      ring
    · rw [zDerivTerm_succ, Fin.cases_succ]
      have heq_num : (∫ z : Fin N → ℝ, E z * zDerivTerm N r m' a'
          (fun σ ↦ F σ + a 0 * spinLin z σ) q ∂gaussVec N) =
          a q.succ * ∑ i : Fin N, ∫ z : Fin N → ℝ, E z *
            (1 - ∑ c : Fin (r + 1), if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
              nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) ∂gaussVec N := by
        have hih (z : Fin N → ℝ) :
            zDerivTerm N r m' a' (fun σ ↦ F σ + a 0 * spinLin z σ) q =
              a q.succ * ∑ i : Fin N, (1 - ∑ c : Fin (r + 1),
                if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
                  nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
                    (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) :=
          ih hm' a' _ q
        have hint_i (i : Fin N) : Integrable (fun z : Fin N → ℝ ↦ E z *
            (1 - ∑ c : Fin (r + 1), if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
              nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)) (gaussVec N) := by
          refine integrable_exp_nestedParisi_mul_const_shift hm a F
            (continuous_const.sub (continuous_finsetSum _ fun c _ ↦ by
              split_ifs
              · exact continuous_const.mul ((continuous_nestedExpect2 hm' _).comp
                  (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
                    (continuous_const.mul (continuous_spinLin σ)))))
              · exact continuous_const))
            (C := 1 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|) fun z ↦ by
              refine (abs_sub _ _).trans (add_le_add (by norm_num) ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              split_ifs
              · rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (abs_nestedExpect2_ising_le hm' a' _ i)
              · simp [abs_nonneg]
        have heq_s : (fun z : Fin N → ℝ ↦ E z * zDerivTerm N r m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ) q) =
            fun z ↦ a q.succ * ∑ i : Fin N, E z * (1 - ∑ c : Fin (r + 1),
              if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
                nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
                  (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) := by
          ext z; rw [hih, mul_left_comm, Finset.mul_sum]
        rw [heq_s, integral_const_mul]
        congr 1
        exact integral_finsetSum Finset.univ fun i _ ↦ hint_i i
      rw [heq_num, mul_div_assoc]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint1 : Integrable E (gaussVec N) := integrable_exp_nestedParisi hm a F
      have hintc (c : Fin (r + 1)) : Integrable (fun z ↦ E z *
          (if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
            nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)) (gaussVec N) := by
        split_ifs
        · refine integrable_exp_nestedParisi_mul_const_shift hm a F
            (continuous_const.mul ((continuous_nestedExpect2 hm' _).comp
              (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
                (continuous_const.mul (continuous_spinLin σ))))))
            (C := |parisiDeltaM r m' c|) fun z ↦ by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (abs_nestedExpect2_ising_le hm' a' _ i)
        · simp
      have heq_in : (fun z ↦ E z * (1 - ∑ c : Fin (r + 1), if (q : ℕ) < (c : ℕ) then
            parisiDeltaM r m' c * nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)) =
          fun z ↦ E z - ∑ c : Fin (r + 1), E z * (if (q : ℕ) < (c : ℕ) then
            parisiDeltaM r m' c * nestedExpect2 N r c m' a' (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) := by
        ext z; rw [mul_sub, mul_one, Finset.mul_sum]
      rw [heq_in, integral_sub hint1 (integrable_finsetSum Finset.univ fun c _ ↦ hintc c),
        integral_finsetSum Finset.univ fun c _ ↦ hintc c, sub_div, div_self hD_pos.ne',
        Finset.sum_div]
      congr 1
      nth_rw 2 [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hlt : ((q.succ : ℕ) < (c.succ : ℕ)) ↔ ((q : ℕ) < (c : ℕ)) := by
        simp [Fin.val_succ]
      by_cases hqc : (q : ℕ) < (c : ℕ)
      · have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hqc
        have hqc' : (q.succ : ℕ) < (c.succ : ℕ) := hlt.mpr hqc
        simp only [hqc, hqc', ↓reduceIte, parisiDeltaM_succ_succ_of_ne_zero m hc0]
        have hcm : (∫ z, E z * (parisiDeltaM r m' c * nestedExpect2 N r c m' a'
            (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i))) ∂gaussVec N) =
            parisiDeltaM r m' c * ∫ z, E z * nestedExpect2 N r c m' a'
              (fun σ ↦ F σ + a 0 * spinLin z σ)
              (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) ∂gaussVec N := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
        rw [hcm, mul_div_assoc]; rfl
      · have hqc' : ¬ ((q.succ : ℕ) < (c.succ : ℕ)) := fun h ↦ hqc (hlt.mp h)
        simp [hqc]

lemma abs_zDerivTerm_le {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (p : Fin r) :
    |zDerivTerm N r m a F p| ≤ |a p| * (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by
  rw [zDerivTerm_eq hm a F p, abs_mul]
  have hsum : |∑ i : Fin N, (1 - ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
      parisiDeltaM r m c * nestedExpect2 N r c m a F
        (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)| ≤
      (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |1 - ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
          parisiDeltaM r m c * nestedExpect2 N r c m a F
            (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0|
        ≤ ∑ _i : Fin N, (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (abs_sub _ _).trans (add_le_add (by norm_num) ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
          split_ifs
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_nestedExpect2_ising_le hm a F i)
          · simp [abs_nonneg]
      _ = (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |a p| * |∑ i : Fin N, (1 - ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
        parisiDeltaM r m c * nestedExpect2 N r c m a F
          (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)|
      ≤ |a p| * ((N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |a p| * (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by ring

end GaussianIBP

end ProbabilityTheory

