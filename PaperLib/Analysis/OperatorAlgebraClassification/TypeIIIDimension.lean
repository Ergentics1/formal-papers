/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIIProjection
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace

/-!
# Dyadic Dimension Function and Absence of Finite Projections in Type III

This module constructs the normalized dyadic dimension function on any separable
projection-central von Neumann algebra without abelian projections whose identity is finite,
identifies its dimension range with `[0, 1]`, and deduces via `FactorTrace` that any separable
projection-central von Neumann algebra satisfying `NoTracialCorner` contains no nonzero finite
projections.
-/

@[expose] public section

open Filter Topology TauCeti TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section TypeIIIDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dyadic approximation `(dyadicCount e q k) / 2^k` to the relative dimension of `q`. -/
noncomputable def dyadicApprox {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) (k : ℕ) : ℝ :=
  (dyadicCount e q k : ℝ) / (2 : ℝ) ^ k

@[simp] theorem dyadicApprox_zero_count {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) (k : ℕ) (h : dyadicCount e q k = 0) :
    dyadicApprox e q k = 0 := by simp [dyadicApprox, h]

lemma dyadicApprox_nonneg {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) (k : ℕ) :
    0 ≤ dyadicApprox e q k := by
  dsimp [dyadicApprox]
  positivity

lemma dyadicApprox_le_one {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicApprox e q k ≤ 1 := by
  dsimp [dyadicApprox]
  rw [div_le_one (by positivity)]
  have hle : (dyadicCount e q k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (dyadicCount_le e hq k)
  simpa using hle

lemma dyadicApprox_le_succ {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicApprox e q k ≤ dyadicApprox e q (k + 1) := by
  dsimp [dyadicApprox]
  have hcnt : (2 : ℝ) * (dyadicCount e q k : ℝ) ≤ (dyadicCount e q (k + 1) : ℝ) := by
    exact_mod_cast dyadicCount_double_le hPC hfin1 he_proj he_orth he_equiv he_sum hq k
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by ring
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcnt hp.le
  linarith

lemma dyadicApprox_succ_le {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicApprox e q (k + 1) ≤ dyadicApprox e q k + (2⁻¹ : ℝ) ^ (k + 1) := by
  dsimp [dyadicApprox]
  have hcnt : (dyadicCount e q (k + 1) : ℝ) ≤
      2 * (dyadicCount e q k : ℝ) + 1 := by
    exact_mod_cast dyadicCount_succ_le hPC hfin1 he_proj he_orth he_equiv he_sum hq k
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by ring
  have hinv : (2⁻¹ : ℝ) ^ (k + 1) = 1 / ((2 : ℝ) ^ k * 2) := by
    rw [inv_pow, one_div, hpow]
  rw [hpow, hinv]
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : (dyadicCount e q (k + 1) : ℝ) / ((2 : ℝ) ^ k * 2) ≤
      (2 * (dyadicCount e q k : ℝ) + 1) / ((2 : ℝ) ^ k * 2) :=
    div_le_div_of_nonneg_right hcnt (by positivity)
  have h2 : (2 * (dyadicCount e q k : ℝ) + 1) / ((2 : ℝ) ^ k * 2) =
      (dyadicCount e q k : ℝ) / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k * 2) := by
    field_simp
  linarith

lemma dyadicApprox_mono {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) :
    Monotone (dyadicApprox e q) :=
  monotone_nat_of_le_succ fun k ↦
    dyadicApprox_le_succ hPC hfin1 he_proj he_orth he_equiv he_sum hq k

lemma dyadicApprox_le_add_pow {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) {m n : ℕ} (hmn : m ≤ n) :
    dyadicApprox e q n ≤ dyadicApprox e q m + (2⁻¹ : ℝ) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have haux : ∀ j : ℕ,
      dyadicApprox e q (m + j) ≤
        dyadicApprox e q m + (2⁻¹ : ℝ) ^ m - (2⁻¹ : ℝ) ^ (m + j) := by
    intro j
    induction j with
    | zero => simp
    | @succ j ih =>
      have hstep :=
        dyadicApprox_succ_le hPC hfin1 he_proj he_orth he_equiv he_sum hq (m + j)
      have hhalf : (2⁻¹ : ℝ) ^ (m + j) = 2 * (2⁻¹ : ℝ) ^ (m + j + 1) := by
        rw [pow_succ]; ring
      have hpow_eq : m + (j + 1) = m + j + 1 := by omega
      rw [hpow_eq]
      linarith
  have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (m + k) := by positivity
  linarith [haux k]

/-- Real-valued supremum of the dyadic dimension approximations `dyadicApprox e q k`. -/
noncomputable def dyadicReal {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) : ℝ :=
  ⨆ k : ℕ, dyadicApprox e q k

lemma dyadicApprox_bddAbove {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) :
    BddAbove (Set.range (dyadicApprox e q)) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact dyadicApprox_le_one e hq k⟩

lemma tendsto_dyadicApprox {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) :
    Tendsto (dyadicApprox e q) atTop (𝓝 (dyadicReal e q)) :=
  tendsto_atTop_ciSup
    (dyadicApprox_mono hPC hfin1 he_proj he_orth he_equiv he_sum hq)
    (dyadicApprox_bddAbove e hq)

lemma dyadicApprox_le_dyadicReal {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicApprox e q k ≤ dyadicReal e q :=
  le_ciSup (dyadicApprox_bddAbove e hq) k

lemma dyadicReal_nonneg {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) :
    0 ≤ dyadicReal e q :=
  (dyadicApprox_nonneg e q 0).trans (dyadicApprox_le_dyadicReal e hq 0)

lemma dyadicReal_le_one {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) :
    dyadicReal e q ≤ 1 :=
  ciSup_le fun k ↦ dyadicApprox_le_one e hq k

lemma dyadicReal_le_add_pow {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (m : ℕ) :
    dyadicReal e q ≤ dyadicApprox e q m + (2⁻¹ : ℝ) ^ m := by
  refine ciSup_le fun n ↦ ?_
  rcases le_or_gt m n with hmn | hnm
  · exact dyadicApprox_le_add_pow hPC hfin1 he_proj he_orth he_equiv he_sum hq hmn
  · have hmono := dyadicApprox_mono hPC hfin1 he_proj he_orth he_equiv he_sum hq hnm.le
    have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m := by positivity
    linarith

lemma dyadicCount_zero {M : VonNeumannAlgebra H}
    (h1ne0 : (1 : M) ≠ 0) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    (k : ℕ) :
    dyadicCount e (0 : M) k = 0 := by
  have hsub : StarProjection.MurrayVonNeumannSubequiv
      (dyadicSum e k (dyadicCount e (0 : M) k)) (dyadicSum e k 0) := by
    rw [dyadicSum_zero]
    exact dyadicCount_subequiv e (.zero M) k
  have hle : dyadicCount e (0 : M) k ≤ 0 :=
    (dyadicSum_subequiv_iff h1ne0 hfin1 he_proj he_orth he_equiv he_sum k
      (dyadicCount_le e (.zero M) k) (Nat.zero_le _)).mp hsub
  omega

lemma dyadicReal_zero {M : VonNeumannAlgebra H}
    (h1ne0 : (1 : M) ≠ 0) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) :
    dyadicReal e (0 : M) = 0 := by
  dsimp [dyadicReal, dyadicApprox]
  simp [dyadicCount_zero h1ne0 hfin1 he_proj he_orth he_equiv he_sum]

lemma dyadicCount_one {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M}
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) (k : ℕ) :
    dyadicCount e (1 : M) k = 2 ^ k := by
  refine le_antisymm (dyadicCount_le e (.one M) k) ?_
  refine le_dyadicCount e le_rfl ?_
  rw [dyadicSum_full he_sum k le_rfl]
  exact StarProjection.murrayVonNeumannSubequiv_refl (.one M)

lemma dyadicReal_one {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M}
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) :
    dyadicReal e (1 : M) = 1 := by
  dsimp [dyadicReal, dyadicApprox]
  have h1 : ∀ k : ℕ, (dyadicCount e (1 : M) k : ℝ) / (2 : ℝ) ^ k = 1 := fun k ↦ by
    rw [dyadicCount_one he_sum k]
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    rw [div_self hpow]
  simp [h1]

lemma dyadicReal_congr {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (heq : StarProjection.MurrayVonNeumannEquiv q₁ q₂) :
    dyadicReal e q₁ = dyadicReal e q₂ := by
  dsimp [dyadicReal, dyadicApprox]
  refine congrArg iSup (funext fun k ↦ ?_)
  rw [dyadicCount_congr he_proj he_orth hq₁ hq₂ heq k]

lemma dyadicReal_mono {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (hsub : StarProjection.MurrayVonNeumannSubequiv q₁ q₂) :
    dyadicReal e q₁ ≤ dyadicReal e q₂ := by
  refine ciSup_le fun k ↦ ?_
  have hle : dyadicApprox e q₁ k ≤ dyadicApprox e q₂ k := by
    dsimp [dyadicApprox]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast dyadicCount_mono he_proj he_orth hq₁ hq₂ hsub k
  exact hle.trans (dyadicApprox_le_dyadicReal e hq₂ k)

lemma dyadicReal_add {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (horth : q₁ * q₂ = 0) :
    dyadicReal e (q₁ + q₂) = dyadicReal e q₁ + dyadicReal e q₂ := by
  have hq₁₂ : IsStarProjection (q₁ + q₂) := hq₁.add hq₂ horth
  have ht1 := tendsto_dyadicApprox hPC hfin1 he_proj he_orth he_equiv he_sum hq₁
  have ht2 := tendsto_dyadicApprox hPC hfin1 he_proj he_orth he_equiv he_sum hq₂
  have ht12 := tendsto_dyadicApprox hPC hfin1 he_proj he_orth he_equiv he_sum hq₁₂
  have hsum_lim := ht1.add ht2
  have herr : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
  have hlow : ∀ k : ℕ, dyadicApprox e q₁ k + dyadicApprox e q₂ k ≤
      dyadicApprox e (q₁ + q₂) k := fun k ↦ by
    dsimp [dyadicApprox]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast dyadicCount_add_ge hPC.one_ne_zero hfin1 he_proj he_orth he_equiv he_sum
      hq₁ hq₂ horth k
  have hhigh : ∀ k : ℕ,
      dyadicApprox e (q₁ + q₂) k ≤
        dyadicApprox e q₁ k + dyadicApprox e q₂ k + 2 * (2⁻¹ : ℝ) ^ k := fun k ↦ by
    dsimp [dyadicApprox]
    have hcnt : (dyadicCount e (q₁ + q₂) k : ℝ) ≤
        (dyadicCount e q₁ k : ℝ) + (dyadicCount e q₂ k : ℝ) + 2 := by
      exact_mod_cast dyadicCount_add_le hPC he_proj he_orth he_equiv hq₁ hq₂ horth k
        hPC.one_ne_zero hfin1 he_sum
    have hdiv : (dyadicCount e (q₁ + q₂) k : ℝ) / (2 : ℝ) ^ k ≤
        ((dyadicCount e q₁ k : ℝ) + (dyadicCount e q₂ k : ℝ) + 2) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcnt (by positivity)
    have hrew : ((dyadicCount e q₁ k : ℝ) + (dyadicCount e q₂ k : ℝ) + 2) / (2 : ℝ) ^ k =
        (dyadicCount e q₁ k : ℝ) / (2 : ℝ) ^ k +
          (dyadicCount e q₂ k : ℝ) / (2 : ℝ) ^ k + 2 * (2⁻¹ : ℝ) ^ k := by
      rw [inv_pow]; ring
    exact hdiv.trans_eq hrew
  have hle1 : dyadicReal e q₁ + dyadicReal e q₂ ≤ dyadicReal e (q₁ + q₂) :=
    le_of_tendsto_of_tendsto' hsum_lim ht12 hlow
  have hle2 : dyadicReal e (q₁ + q₂) ≤ dyadicReal e q₁ + dyadicReal e q₂ := by
    have hlim' : Tendsto
        (fun k ↦ dyadicApprox e q₁ k + dyadicApprox e q₂ k + 2 * (2⁻¹ : ℝ) ^ k)
        atTop (𝓝 (dyadicReal e q₁ + dyadicReal e q₂ + 0)) := hsum_lim.add herr
    rw [add_zero] at hlim'
    exact le_of_tendsto_of_tendsto' ht12 hlim' hhigh
  exact le_antisymm hle2 hle1

lemma exists_dyadicCount_pos [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (hq0 : q ≠ 0) :
    ∃ k : ℕ, 0 < dyadicCount e q k := by
  let Pset : Set (Set M) :=
    {S | (∀ s ∈ S, IsStarProjection s ∧ StarProjection.MurrayVonNeumannEquiv q s) ∧
      S.Pairwise (fun s₁ s₂ ↦ s₁ * s₂ = 0)}
  obtain ⟨S, hSmax⟩ := zorn_subset Pset fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun s ⟨T, hTc, hsT⟩ ↦ (hc hTc).1 s hsT,
      fun s₁ ⟨T₁, hT₁, hs₁⟩ s₂ ⟨T₂, hT₂, hs₂⟩ hne ↦
        (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2 (h hs₁) hs₂ hne)
          (fun h ↦ (hc hT₁).2 hs₁ (h hs₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hS := hSmax.prop
  have hS_ne : ∀ s ∈ S, s ≠ 0 := fun s hs hs0 ↦
    hq0 (eq_zero_of_murrayVonNeumannEquiv_zero' (hs0 ▸ (hS.1 s hs).2))
  have hS_count : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun s hs ↦ ⟨(hS.1 s hs).1, hS_ne s hs⟩) hS.2
  have hnot_inf : ¬ Infinite S := by
    intro hinf
    have : Countable S := hS_count.to_subtype
    let fS : ℕ ≃ S := Classical.choice nonempty_equiv_of_countable
    let r : ℕ → M := fun n ↦ (fS n).1
    have hr : ∀ n, IsStarProjection (r n) := fun n ↦ (hS.1 (fS n).1 (fS n).2).1
    have hr_orth : ∀ i j, i ≠ j → r i * r j = 0 := fun i j hij ↦
      hS.2 (fS i).2 (fS j).2 (Subtype.coe_ne_coe.mpr (fS.injective.ne hij))
    have hr_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv q (r n) :=
      fun n ↦ (hS.1 (fS n).1 (fS n).2).2
    let rEven : ℕ → M := fun n ↦ r (2 * n)
    have hrEven : ∀ n, IsStarProjection (rEven n) := fun n ↦ hr (2 * n)
    have hrEven_orth : ∀ i j, i ≠ j → rEven i * rEven j = 0 :=
      fun i j hij ↦ hr_orth (2 * i) (2 * j) (by omega)
    let P : M := projSupFamily r
    let PEven : M := projSupFamily rEven
    have hP : IsStarProjection P := isStarProjection_projSupFamily r
    have hPEven : IsStarProjection PEven := isStarProjection_projSupFamily rEven
    have hPEven_le_P : StarProjection.ProjLe PEven P :=
      projSupFamily_projLe hrEven hP fun n ↦ projLe_projSupFamily r hr (2 * n)
    have hP_eq_PEven : StarProjection.MurrayVonNeumannEquiv P PEven :=
      murrayVonNeumannEquiv_projSupFamily hr hrEven hr_orth hrEven_orth fun n ↦
        (hr_eq n).symm.trans (hr n) hq (hrEven n) (hr_eq (2 * n))
    have hP_fin : StarProjection.IsFiniteProjection P :=
      isFiniteProjection_of_projLe_aux hfin1 hP (StarProjection.projLe_one_right _)
    have hPEven_eq_P : PEven = P := hP_fin.2 PEven hPEven hPEven_le_P hP_eq_PEven
    have hr1_le_P : StarProjection.ProjLe (r 1) P := projLe_projSupFamily r hr 1
    have hr1_orth_PEven : r 1 * PEven = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection hPEven (hr 1)
        (projSupFamily_mul_eq_zero hrEven (hr 1) fun n ↦ hr_orth (2 * n) 1 (by omega))
    have hr1_eq0 : r 1 = 0 := by
      calc r 1 = r 1 * P := hr1_le_P.mul_eq.symm
        _ = r 1 * PEven := by rw [hPEven_eq_P]
        _ = 0 := hr1_orth_PEven
    exact hS_ne (r 1) (fS 1).2 hr1_eq0
  have : Finite S := not_infinite_iff_finite.mp hnot_inf
  classical
  have : Fintype S := Fintype.ofFinite S
  have hnot_sub : ∀ {R : M}, IsStarProjection R → (∀ s ∈ S, s * R = 0) →
      ¬ StarProjection.MurrayVonNeumannSubequiv q R := by
    intro R hR horthR hsub
    obtain ⟨snew, hsnew, hsnewR, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hsnew_orth : ∀ s ∈ S, s * snew = 0 := fun s hs ↦ by
      calc s * snew = s * (R * snew) := by rw [hsnewR.mul_eq_right hsnew hR]
        _ = (s * R) * snew := by rw [mul_assoc]
        _ = 0 := by rw [horthR s hs, zero_mul]
    have hins : insert snew S ∈ Pset := ⟨by
      rintro s (rfl | hsS)
      · exact ⟨hsnew, heq⟩
      · exact hS.1 s hsS, by
      rintro s₁ (rfl | hs₁) s₂ (rfl | hs₂) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hS.1 s₂ hs₂).1 hsnew (hsnew_orth s₂ hs₂)
      · exact hsnew_orth s₁ hs₁
      · exact hS.2 hs₁ hs₂ hne⟩
    have hmem : snew ∈ S :=
      hSmax.eq_of_le hins (Set.subset_insert snew S) ▸ Set.mem_insert snew S
    exact hS_ne snew hmem (hsnewR.mul_eq.symm.trans (horthR snew hmem))
  let Pfin : M := ∑ x : S, x.1
  have hPfin : IsStarProjection Pfin := isStarProjection_finset_sum Finset.univ (fun x : S ↦ x.1)
    (fun x _ ↦ (hS.1 x.1 x.2).1)
    (fun x _ y _ hxy ↦ hS.2 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))
  let R : M := 1 - Pfin
  have hR : IsStarProjection R := hPfin.one_sub
  have hR_orth : ∀ s ∈ S, s * R = 0 := fun s hs ↦ by
    have hsle : StarProjection.ProjLe s Pfin :=
      projLe_finset_sum (p := fun x : S ↦ x.1) (fun x _ ↦ (hS.1 x.1 x.2).1)
        (fun x _ y _ hxy ↦ hS.2 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))
        (Finset.mem_univ (⟨s, hs⟩ : S))
    rw [mul_sub, mul_one, hsle.mul_eq, sub_self]
  have hR_sub : StarProjection.MurrayVonNeumannSubequiv R q :=
    (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hq hR).resolve_left
      (hnot_sub hR hR_orth)
  set n := Fintype.card S
  have hpow_gt : n + 1 < 2 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | @succ n ih => rw [pow_succ']; omega
  refine ⟨n + 1, ?_⟩
  by_contra h0
  have hcnt0 : dyadicCount e q (n + 1) = 0 := by omega
  have hq_sub_e0 : StarProjection.MurrayVonNeumannSubequiv q
      (dyadicSum e (n + 1) 1) := by
    have h := subequiv_dyadicCount_succ hPC he_proj he_orth hq (n + 1) (by omega)
    rwa [hcnt0, zero_add] at h
  have he0_eq_sum : dyadicSum e (n + 1) 1 = e (n + 1) ⟨0, pow_pos (by decide) (n + 1)⟩ := by
    rw [dyadicSum_def]
    rw [Finset.sum_eq_single ⟨0, pow_pos (by decide) (n + 1)⟩]
    · simp
    · intro j _ hj; simp [show ¬ j.1 < 1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [he0_eq_sum] at hq_sub_e0
  let φ := (Fintype.equivFin S).symm
  let f : Fin (n + 1) → M := fun j ↦
    if hj : j.1 < n then (φ ⟨j.1, hj⟩).1 else R
  have hf_proj : ∀ j, IsStarProjection (f j) := fun j ↦ by
    dsimp [f]; split_ifs with hj
    · exact (hS.1 _ (φ ⟨j.1, hj⟩).2).1
    · exact hR
  have hf_orth : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    dsimp [f]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [hi, hj, ↓reduceDIte]
    · exact hS.2 (φ ⟨i.1, hi⟩).2 (φ ⟨j.1, hj⟩).2
        (Subtype.coe_ne_coe.mpr (φ.injective.ne (fun h ↦ hij (Fin.ext (by
          have := congrArg (Fin.val (n := n)) h; dsimp at this; exact this)))))
    · exact hR_orth _ (φ ⟨i.1, hi⟩).2
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
        (hS.1 _ (φ ⟨j.1, hj⟩).2).1 hR (hR_orth _ (φ ⟨j.1, hj⟩).2)
    · exact False.elim (hij (Fin.ext (by omega)))
  have hf_sum : ∑ j : Fin (n + 1), f j = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin n, f i.castSucc = Pfin := by
      have h1 : ∀ i : Fin n, f i.castSucc = (φ i).1 := fun i ↦ by
        dsimp [f]; simp [i.isLt]
      simp_rw [h1]
      dsimp [Pfin]
      exact Finset.sum_bij (fun i _ ↦ φ i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun x _ ↦ ⟨φ.symm x, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    have hlast : f (Fin.last n) = R := by
      dsimp [f]; simp
    rw [hfront, hlast]
    exact add_sub_cancel Pfin 1
  have hf_sub : ∀ j : Fin (n + 1),
      StarProjection.MurrayVonNeumannSubequiv (f j)
        (e (n + 1) ⟨j.1, lt_trans j.isLt hpow_gt⟩) := fun j ↦ by
    have hj_e : StarProjection.MurrayVonNeumannSubequiv q
        (e (n + 1) ⟨j.1, lt_trans j.isLt hpow_gt⟩) :=
      hq_sub_e0.trans hq (he_proj (n + 1) _)
        ((he_equiv (n + 1) ⟨0, pow_pos (by decide) (n + 1)⟩
          ⟨j.1, lt_trans j.isLt hpow_gt⟩).murrayVonNeumannSubequiv (he_proj (n + 1) _))
    dsimp [f]; split_ifs with hj
    · exact ((hS.1 _ (φ ⟨j.1, hj⟩).2).2.symm.murrayVonNeumannSubequiv hq).trans
        (hS.1 _ (φ ⟨j.1, hj⟩).2).1 hq hj_e
    · exact hR_sub.trans hR hq hj_e
  have hsum_sub : StarProjection.MurrayVonNeumannSubequiv (1 : M)
      (∑ j : Fin (n + 1), e (n + 1) ⟨j.1, lt_trans j.isLt hpow_gt⟩) := by
    rw [← hf_sum]
    refine murrayVonNeumannSubequiv_finset_sum Finset.univ
      (fun j _ ↦ hf_proj j) (fun j _ ↦ he_proj (n + 1) _)
      (fun i _ j _ hij ↦ hf_orth i j hij)
      (fun i _ j _ hij ↦ he_orth (n + 1) _ _ (fun h ↦ hij (Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ (n + 1))) h; dsimp at this; exact this))))
      (fun j _ ↦ hf_sub j)
  have hsum_eq : ∑ j : Fin (n + 1), e (n + 1) ⟨j.1, lt_trans j.isLt hpow_gt⟩ =
      dyadicSum e (n + 1) (n + 1) := by
    rw [dyadicSum_def]
    have hsplit : (∑ i : Fin (2 ^ (n + 1)), if i.1 < n + 1 then e (n + 1) i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (n + 1)) ↦ i.1 < n + 1),
          e (n + 1) i := by
      rw [Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.isLt hpow_gt⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ (n + 1))) h; dsimp at this; exact this))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq] at hsum_sub
  rw [← dyadicSum_full he_sum (n + 1) le_rfl] at hsum_sub
  have hle := (dyadicSum_subequiv_iff hPC.one_ne_zero hfin1 he_proj he_orth he_equiv he_sum
    (n + 1) le_rfl hpow_gt.le).mp hsum_sub
  omega

lemma dyadicReal_pos [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (hq0 : q ≠ 0) :
    0 < dyadicReal e q := by
  obtain ⟨k, hk⟩ := exists_dyadicCount_pos hPC hfin1 he_proj he_orth he_equiv he_sum hq hq0
  have hpos : (0 : ℝ) < dyadicApprox e q k := by
    dsimp [dyadicApprox]
    exact div_pos (Nat.cast_pos.mpr hk) (by positivity)
  exact lt_of_lt_of_le hpos (dyadicApprox_le_dyadicReal e hq k)

/-- `ℝ≥0∞`-valued dimension function induced by dyadic projection approximations. -/
noncomputable def dyadicDim {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) : ℝ≥0∞ :=
  ENNReal.ofReal (dyadicReal e q)

lemma isDimensionFunction_dyadicDim [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) :
    StarProjection.IsDimensionFunction (dyadicDim e) := by
  refine StarProjection.isDimensionFunction_iff.mpr
    ⟨?_, ?_, ?_, ?_, fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  · dsimp [dyadicDim]
    rw [dyadicReal_zero hPC.one_ne_zero hfin1 he_proj he_orth he_equiv he_sum, ENNReal.ofReal_zero]
  · intro p hp hp0
    dsimp [dyadicDim]
    exact ENNReal.ofReal_pos.mpr
      (dyadicReal_pos hPC hfin1 he_proj he_orth he_equiv he_sum hp hp0)
  · intro p q hp hq hpq
    dsimp [dyadicDim]
    rw [dyadicReal_add hPC hfin1 he_proj he_orth he_equiv he_sum hp hq hpq,
      ENNReal.ofReal_add (dyadicReal_nonneg e hp) (dyadicReal_nonneg e hq)]
  · intro p q hp hq heq
    dsimp [dyadicDim]
    rw [dyadicReal_congr he_proj he_orth hp hq heq]

private structure DyadicCutState {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (r : ℝ) (n : ℕ) where
  P : M
  R : M
  hP : IsStarProjection P
  hR : IsStarProjection R
  hPR : P * R = 0
  hDR : dyadicReal e R = (2⁻¹ : ℝ) ^ n
  hle : dyadicReal e P ≤ r
  hup : r ≤ dyadicReal e P + (2⁻¹ : ℝ) ^ n

private lemma halving_dyadicReal {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {R a b : M} (ha : IsStarProjection a) (hb : IsStarProjection b)
    (hab0 : a * b = 0) (hab : a + b = R)
    (heq : StarProjection.MurrayVonNeumannEquiv a b) :
    dyadicReal e a = dyadicReal e R / 2 ∧ dyadicReal e b = dyadicReal e R / 2 := by
  have hadd := dyadicReal_add hPC hfin1 he_proj he_orth he_equiv he_sum ha hb hab0
  have hcongr := dyadicReal_congr he_proj he_orth ha hb heq
  rw [hab] at hadd
  constructor <;> linarith

private noncomputable def dyadicCutStep [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {r : ℝ} {n : ℕ} (ih : DyadicCutState e r n) :
    DyadicCutState e r (n + 1) :=
  let hal := exists_halving_of_no_abelian hno_ab ih.hR
  let a := hal.choose
  let b := hal.choose_spec.choose
  have hspec := hal.choose_spec.choose_spec
  have ha := hspec.1
  have hb := hspec.2.1
  have hab0 := hspec.2.2.1
  have hab := hspec.2.2.2.1
  have heq := hspec.2.2.2.2
  have hhalf := halving_dyadicReal hPC hfin1 he_proj he_orth he_equiv he_sum
    ha hb hab0 hab heq
  have hDa : dyadicReal e a = (2⁻¹ : ℝ) ^ (n + 1) := by
    rw [hhalf.1, ih.hDR, pow_succ]; ring
  have hDb : dyadicReal e b = (2⁻¹ : ℝ) ^ (n + 1) := by
    rw [hhalf.2, ih.hDR, pow_succ]; ring
  have ha_le : StarProjection.ProjLe a ih.R := by
    rw [StarProjection.projLe_iff, ← hab, mul_add, ha.isIdempotentElem.eq, hab0, add_zero]
  have hb_le : StarProjection.ProjLe b ih.R := by
    rw [StarProjection.projLe_iff, ← hab, mul_add,
      StarProjection.mul_eq_zero_symm_of_isStarProjection ha hb hab0,
      hb.isIdempotentElem.eq, zero_add]
  have hPa : ih.P * a = 0 := by
    calc ih.P * a = ih.P * (ih.R * a) := by rw [ha_le.mul_eq_right ha ih.hR]
      _ = (ih.P * ih.R) * a := by rw [mul_assoc]
      _ = 0 := by rw [ih.hPR, zero_mul]
  have hPb : ih.P * b = 0 := by
    calc ih.P * b = ih.P * (ih.R * b) := by rw [hb_le.mul_eq_right hb ih.hR]
      _ = (ih.P * ih.R) * b := by rw [mul_assoc]
      _ = 0 := by rw [ih.hPR, zero_mul]
  if _hcond : dyadicReal e ih.P + (2⁻¹ : ℝ) ^ (n + 1) ≤ r then
    { P := ih.P + a
      R := b
      hP := ih.hP.add ha hPa
      hR := hb
      hPR := by rw [add_mul, hPb, hab0, add_zero]
      hDR := hDb
      hle := by
        rw [dyadicReal_add hPC hfin1 he_proj he_orth he_equiv he_sum ih.hP ha hPa, hDa]
        exact _hcond
      hup := by
        rw [dyadicReal_add hPC hfin1 he_proj he_orth he_equiv he_sum ih.hP ha hPa, hDa]
        have h2 : (2⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) ^ (n + 1) := by
          rw [pow_succ]; ring
        linarith [ih.hup] }
  else
    { P := ih.P
      R := a
      hP := ih.hP
      hR := ha
      hPR := hPa
      hDR := hDa
      hle := ih.hle
      hup := (lt_of_not_ge _hcond).le }

private lemma dyadicCutStep_rel [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {r : ℝ} {n : ℕ} (ih : DyadicCutState e r n) :
    let s' := dyadicCutStep hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum ih
    IsStarProjection (s'.P - ih.P) ∧
      StarProjection.ProjLe (s'.P - ih.P) ih.R ∧
      StarProjection.ProjLe s'.R ih.R ∧
      (s'.P - ih.P) * s'.R = 0 := by
  dsimp only [dyadicCutStep]
  split_ifs with hcond
  · dsimp only
    let hal := exists_halving_of_no_abelian hno_ab ih.hR
    let a := hal.choose
    let b := hal.choose_spec.choose
    have hspec := hal.choose_spec.choose_spec
    have ha := hspec.1
    have hb := hspec.2.1
    have hab0 := hspec.2.2.1
    have hab := hspec.2.2.2.1
    have ha_le : StarProjection.ProjLe a ih.R := by
      rw [StarProjection.projLe_iff, ← hab, mul_add, ha.isIdempotentElem.eq, hab0, add_zero]
    have hb_le : StarProjection.ProjLe b ih.R := by
      rw [StarProjection.projLe_iff, ← hab, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection ha hb hab0,
        hb.isIdempotentElem.eq, zero_add]
    rw [add_sub_cancel_left]
    exact ⟨ha, ha_le, hb_le, hab0⟩
  · dsimp only
    let hal := exists_halving_of_no_abelian hno_ab ih.hR
    let a := hal.choose
    have hspec := hal.choose_spec.choose_spec
    have ha := hspec.1
    have hab0 := hspec.2.2.1
    have hab := hspec.2.2.2.1
    have ha_le : StarProjection.ProjLe a ih.R := by
      rw [StarProjection.projLe_iff, ← hab, mul_add, ha.isIdempotentElem.eq, hab0, add_zero]
    rw [sub_self]
    exact ⟨.zero M, StarProjection.projLe_zero_left _, ha_le, zero_mul _⟩

private noncomputable def dyadicCutBuild [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ n : ℕ, DyadicCutState e r n
  | 0 =>
      { P := 0
        R := 1
        hP := .zero M
        hR := .one M
        hPR := zero_mul 1
        hDR := by simp [dyadicReal_one he_sum]
        hle := by
          rw [dyadicReal_zero hPC.one_ne_zero hfin1 he_proj he_orth he_equiv he_sum]
          exact hr0
        hup := by
          rw [dyadicReal_zero hPC.one_ne_zero hfin1 he_proj he_orth he_equiv he_sum,
            pow_zero, zero_add]
          exact hr1 }
  | n + 1 =>
      dyadicCutStep hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum
        (dyadicCutBuild hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1 n)

private lemma dyadicCutBuild_step [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    let s := dyadicCutBuild hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1 n
    let s' := dyadicCutBuild hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1 (n + 1)
    IsStarProjection (s'.P - s.P) ∧
      StarProjection.ProjLe (s'.P - s.P) s.R ∧
      StarProjection.ProjLe s'.R s.R ∧
      (s'.P - s.P) * s'.R = 0 :=
  dyadicCutStep_rel hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum
    (dyadicCutBuild hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1 n)

lemma dimensionRange_dyadicDim [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) :
    StarProjection.dimensionRange M (dyadicDim e) = StarProjection.typeII1Range := by
  ext x
  rw [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ENNReal.ofReal_le_one.mpr (dyadicReal_le_one e hp)
  · intro hx
    have hne_top : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
    set r : ℝ := x.toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hr1 : r ≤ 1 := by simpa [r] using ENNReal.toReal_mono ENNReal.one_ne_top hx
    let build := dyadicCutBuild hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1
    let Pn : ℕ → M := fun n ↦ (build n).P
    let Rn : ℕ → M := fun n ↦ (build n).R
    let q : ℕ → M := fun n ↦ Pn (n + 1) - Pn n
    have hstep_rel : ∀ n : ℕ,
        IsStarProjection (q n) ∧
        StarProjection.ProjLe (q n) (Rn n) ∧
        StarProjection.ProjLe (Rn (n + 1)) (Rn n) ∧
        q n * Rn (n + 1) = 0 := fun n ↦
      dyadicCutBuild_step hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum hr0 hr1 n
    have hR_mono : ∀ {m n : ℕ}, m ≤ n → StarProjection.ProjLe (Rn n) (Rn m) := by
      intro m n hmn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => exact StarProjection.projLe_refl (build (m + 0)).hR
      | @succ k ih => exact (hstep_rel (m + k)).2.2.1.trans ih
    have hq_proj : ∀ n : ℕ, IsStarProjection (q n) := fun n ↦ (hstep_rel n).1
    have hq_orth_gt : ∀ {i j : ℕ}, i < j → q i * q j = 0 := fun {i j} hij ↦ by
      have hRj : StarProjection.ProjLe (Rn j) (Rn (i + 1)) := hR_mono hij
      have hqR : q i * Rn j = 0 := by
        calc q i * Rn j = q i * (Rn (i + 1) * Rn j) :=
              by rw [hRj.mul_eq_right (build j).hR (build (i + 1)).hR]
          _ = (q i * Rn (i + 1)) * Rn j := by rw [mul_assoc]
          _ = 0 := by rw [(hstep_rel i).2.2.2, zero_mul]
      have hqj_R : StarProjection.ProjLe (q j) (Rn j) := (hstep_rel j).2.1
      calc q i * q j = q i * (Rn j * q j) :=
            by rw [hqj_R.mul_eq_right (hq_proj j) (build j).hR]
        _ = (q i * Rn j) * q j := by rw [mul_assoc]
        _ = 0 := by rw [hqR, zero_mul]
    have hq_orth : ∀ i j : ℕ, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hq_orth_gt hlt
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hq_proj j) (hq_proj i) (hq_orth_gt hgt)
    have hP_sum : ∀ n : ℕ, Pn n = ∑ i ∈ Finset.range n, q i := fun n ↦ by
      induction n with
      | zero => rfl
      | @succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        dsimp [q]; abel
    let Psup : M := projSupFamily q
    have hPsup : IsStarProjection Psup := isStarProjection_projSupFamily q
    have hP_le_Psup : ∀ n : ℕ, StarProjection.ProjLe (Pn n) Psup := fun n ↦ by
      rw [StarProjection.projLe_iff, hP_sum n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (projLe_projSupFamily q hq_proj i).mul_eq
    have hPsup_le : ∀ n : ℕ, StarProjection.ProjLe Psup (Pn n + Rn n) := fun n ↦ by
      have hsum_proj : IsStarProjection (Pn n + Rn n) :=
        (build n).hP.add (build n).hR (build n).hPR
      refine projSupFamily_projLe hq_proj hsum_proj fun j ↦ ?_
      rcases lt_or_ge j n with hjn | hnj
      · have hqj_P : StarProjection.ProjLe (q j) (Pn n) := by
          rw [hP_sum n]
          exact projLe_finset_sum (fun i _ ↦ hq_proj i)
            (fun i _ k _ hik ↦ hq_orth i k hik) (Finset.mem_range.mpr hjn)
        have hP_le : StarProjection.ProjLe (Pn n) (Pn n + Rn n) := by
          rw [StarProjection.projLe_iff, mul_add,
            (build n).hP.isIdempotentElem.eq, (build n).hPR, add_zero]
        exact hqj_P.trans hP_le
      · have hqj_R : StarProjection.ProjLe (q j) (Rn n) :=
          (hstep_rel j).2.1.trans (hR_mono hnj)
        have hR_le : StarProjection.ProjLe (Rn n) (Pn n + Rn n) := by
          rw [StarProjection.projLe_iff, mul_add,
            StarProjection.mul_eq_zero_symm_of_isStarProjection
              (build n).hP (build n).hR (build n).hPR,
            (build n).hR.isIdempotentElem.eq, zero_add]
        exact hqj_R.trans hR_le
    have hDPsup_eq : dyadicReal e Psup = r := by
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      have ht : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      have hlow : dyadicReal e (Pn n) ≤ dyadicReal e Psup :=
        dyadicReal_mono he_proj he_orth (build n).hP hPsup
          ((hP_le_Psup n).murrayVonNeumannSubequiv (build n).hP)
      have hhigh : dyadicReal e Psup ≤ dyadicReal e (Pn n) + (2⁻¹ : ℝ) ^ n := by
        have hsum_proj : IsStarProjection (Pn n + Rn n) :=
          (build n).hP.add (build n).hR (build n).hPR
        have h1 := dyadicReal_mono he_proj he_orth hPsup hsum_proj
          ((hPsup_le n).murrayVonNeumannSubequiv hPsup)
        have h2 := dyadicReal_add hPC hfin1 he_proj he_orth he_equiv he_sum
          (build n).hP (build n).hR (build n).hPR
        rw [h2, (build n).hDR] at h1
        exact h1
      have hdiff : |dyadicReal e Psup - r| ≤ (2⁻¹ : ℝ) ^ n := by
        rw [abs_sub_le_iff]
        have hP_le_r := (build n).hle
        have hr_le_P := (build n).hup
        constructor <;> linarith
      exact hdiff.trans hn.le
    refine ⟨Psup, hPsup, ?_⟩
    dsimp [dyadicDim]
    rw [hDPsup_eq]
    exact ENNReal.ofReal_toReal hne_top

private lemma pullback_tracial_of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (U : H₂ ≃ₗᵢ[ℂ] H₁) (e : M₁ ≃⋆ₐ[ℂ] M₂)
    (hconj : ∀ (y : M₁) (u : H₂), (e y).1 u = U.symm (y.1 (U u)))
    (τ₂ : M₂ →ₚ[ℂ] ℂ) (hτ₂_tr : τ₂.IsTracialState) (hτ₂_fa : τ₂.IsFaithful)
    (hτ₂_app : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H₂),
      ∀ x : M₂,
        ‖τ₂ x - ∑ j : Fin N, ⟪η j, (x : H₂ →L[ℂ] H₂) (η j)⟫_ℂ‖ ≤
          ε * ‖x‖) :
    ∃ τ₁ : M₁ →ₚ[ℂ] ℂ,
      τ₁.IsTracialState ∧ τ₁.IsFaithful ∧ IsUltraweakNormLimit τ₁ := by
  let eHom : M₁ →⋆ₐ[ℂ] M₂ := e.toStarAlgHom
  let τ₁ : M₁ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (τ₂.toLinearMap.comp eHom.toLinearMap) fun x hx ↦ by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have he : eHom x = star (eHom y) * eHom y := by rw [hy, map_mul, map_star]
      change 0 ≤ τ₂ (eHom x); rw [he]
      exact τ₂.map_nonneg (star_mul_self_nonneg (eHom y))
  refine ⟨τ₁,
    ⟨by change τ₂ (eHom 1) = 1; rw [map_one, hτ₂_tr.map_one],
     fun x y ↦ by
       change τ₂ (eHom (x * y)) = τ₂ (eHom (y * x))
       have hxy : eHom (x * y) = eHom x * eHom y := map_mul eHom x y
       have hyx : eHom (y * x) = eHom y * eHom x := map_mul eHom y x
       rw [hxy, hyx, hτ₂_tr.map_mul_comm]⟩,
    fun x hx ↦ by
      change τ₂ (eHom (star x * x)) = 0 at hx
      have hsxx : eHom (star x * x) = star (eHom x) * eHom x := by rw [map_mul, map_star]
      rw [hsxx] at hx
      exact e.injective ((hτ₂_fa _ hx).trans (map_zero eHom).symm),
    fun ε hε ↦ by
      obtain ⟨n, η, happrox⟩ := hτ₂_app ε hε
      refine ⟨n, fun i ↦ U (η i), fun i ↦ U (η i), fun y ↦ ?_⟩
      have hsum : ∑ i : Fin n, ⟪U (η i), y.1 (U (η i))⟫_ℂ =
          ∑ i : Fin n, ⟪η i, (e y).1 (η i)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hconj y (η i), ← U.inner_map_map (η i) (U.symm (y.1 (U (η i)))),
          U.apply_symm_apply]
      have hnorm : ‖e y‖ ≤ ‖y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ ?_
        change ‖(e y).1 u‖ ≤ ‖y.1‖ * ‖u‖
        rw [hconj y u, U.symm.norm_map]
        exact (ContinuousLinearMap.le_opNorm y.1 (U u)).trans_eq (by rw [U.norm_map])
      change ‖τ₂ (eHom y) - ∑ i : Fin n, ⟪U (η i), y.1 (U (η i))⟫_ℂ‖ ≤
        ε * ‖y‖
      rw [hsum]
      exact (happrox (e y)).trans (mul_le_mul_of_nonneg_left hnorm hε.le)⟩

theorem not_isFiniteProjection_of_noTracialCorner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hPC : StarProjection.IsProjectionCentral M)
    (hnt : NoTracialCorner M) :
    ¬ StarProjection.IsFiniteProjection (1 : M) := by
  intro hfin1
  have hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0 :=
    fun _ hq ↦ no_abelian_of_noTracialCorner hnt hq
  have hdiff : StarProjection.IsDiffuse M := isDiffuse_of_no_abelian hno_ab
  choose e he_proj he_orth he_equiv he_sum using
    fun k : ℕ ↦ exists_dyadic_partition_no_abelian hno_ab k (.one M)
  have hdim := isDimensionFunction_dyadicDim hPC hfin1 he_proj he_orth he_equiv he_sum
  have hrng := dimensionRange_dyadicDim hPC hfin1 hno_ab he_proj he_orth he_equiv he_sum
  have hII1 : StarProjection.IsTypeII1Factor M (dyadicDim e) :=
    ⟨hPC, hdiff, hdim, hrng⟩
  obtain ⟨τ, hτ_tr, hτ_fa, _, hτ_app⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hII1
  let h1' : IsStarProjection (1 : H →L[ℂ] H) := .one (H →L[ℂ] H)
  let U : H ≃ₗᵢ[ℂ] cornerSubspace (1 : H →L[ℂ] H) :=
    { toFun := fun u ↦ ⟨u, mem_cornerSubspace_iff.mpr rfl⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hU : ∀ u : H,
      (cornerSubspace (1 : H →L[ℂ] H)).orthogonalProjectionOnto u = U u := fun u ↦
    Subtype.ext <| by
      change ((cornerSubspace (1 : H →L[ℂ] H)).starProjection u : H) = u
      rw [starProjection_cornerSubspace_eq h1']; rfl
  obtain ⟨τ₁, hτ₁⟩ := pullback_tracial_of_starAlgEquiv U
    (cornerVonNeumannAlgebraOneStarAlgEquiv M)
    (fun y u ↦ by
      change liftCornerOp 1 y.1 u = (y.1 (U u) : H)
      rw [liftCornerOp_apply, hU u])
    τ hτ_tr hτ_fa hτ_app
  exact hnt (1 : M) (.one M) hPC.one_ne_zero τ₁ hτ₁

theorem not_isFiniteProjection_of_ne_zero_noTracialCorner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hPC : StarProjection.IsProjectionCentral M)
    (hnt : NoTracialCorner M) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ¬ StarProjection.IsFiniteProjection p := by
  intro hpfin
  have _ : SeparableSpace (cornerSubspace p.1) := separableSpace_cornerSubspace p.1
  have _ : Nontrivial (cornerSubspace p.1) := by
    have hex : ∃ x : H, p.1 x ≠ 0 := by
      by_contra h; push Not at h
      exact hp0 (Subtype.ext (ContinuousLinearMap.ext h))
    obtain ⟨x, hx⟩ := hex
    have hmem : p.1 x ∈ cornerSubspace p.1 := mem_cornerSubspace_iff.mpr <| by
      have hid : p.1 * p.1 = p.1 := (isStarProjection_coe hp).isIdempotentElem.eq
      calc p.1 (p.1 x) = (p.1 * p.1) x := (mul_apply_eq_comp p.1 p.1 x).symm
        _ = p.1 x := by rw [hid]
    exact ⟨⟨⟨p.1 x, hmem⟩, 0, fun h0 ↦ hx (congrArg Subtype.val h0)⟩⟩
  have hPC_p := isProjectionCentral_cornerVonNeumannAlgebra hPC hp hp0
  have hnt_p := noTracialCorner_corner hnt hp
  have hfin_p := isFiniteProjection_one_corner hp hpfin
  exact not_isFiniteProjection_of_noTracialCorner hPC_p hnt_p hfin_p

end TypeIIIDimension

end VonNeumannAlgebra
