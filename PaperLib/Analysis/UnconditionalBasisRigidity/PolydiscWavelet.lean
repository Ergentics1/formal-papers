module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicMaximal
public import PaperLib.Analysis.UnconditionalBasisRigidity.SmoothRamp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Log

/-!
# Coifman–Meyer Local Cosine / DCT-IV Wavelet Coefficients

This module constructs an exact orthonormal basis `{waveletCoeff N I}` (`I : DyadicInterval`) of
$\ell^2(\mathbb{N})$ consisting of finitely supported real sequences indexed by `DyadicInterval`,
together with their smooth frequency-bell factorization:

1. Dyadic block partition `blockStart j := 2 ^ j - 1` of exact length `2 ^ j` and folding radii
   `foldRadius j := if j ≤ 1 then 0 else 2 ^ (j - 2)`.
2. Symmetric DCT-IV orthogonal matrix `dct4Z` with even left / odd right boundary polarity and
   block-localized basis `dctBlock`.
3. Unitary folding operators `unfoldOp` and `foldOp` preserving finite inner products.
4. Compactly supported wavelet coefficient sequences `waveletCoeff N I`, exact
   $\ell^2(\mathbb{N})$ orthonormality (`waveletCoeff_orthonormal`), and completeness
   (`waveletCoeff_complete`).
5. Smooth frequency bell `bell N j` and product representation `waveletCoeff_eq_bell_mul_dct4Z`
   factoring each level-`j` (`j ≥ 2`) coefficient sequence as `bell N j n * dct4Z ...`.
-/

@[expose] public section

namespace PolydiscWavelet

open Complex Real Finset SmoothRamp PolydiscHardy

/-! ### Section 1: Dyadic block partition of `ℕ` and folding geometry -/

/-- Starting index of frequency block `j`: `0, 1, 3, 7, 15, ...`. -/
def blockStart (j : ℕ) : ℕ :=
  2 ^ j - 1

/-- Folding radius at boundary `blockStart j`: `0, 0, 1, 2, 4, ...`. -/
def foldRadius (j : ℕ) : ℕ :=
  if j ≤ 1 then 0 else 2 ^ (j - 2)

/-- Unique block index containing `n : ℕ`. -/
def blockOf (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1)

/-- Strict upper bound for the frequency support of any level-`j` wavelet. -/
def waveletSupportEnd (j : ℕ) : ℕ :=
  blockStart (j + 1) + foldRadius (j + 1)

@[simp] theorem blockStart_zero : blockStart 0 = 0 := rfl

@[simp] theorem blockStart_one : blockStart 1 = 1 := rfl

theorem blockStart_eq_of_pos {j : ℕ} (hj : 0 < j) : blockStart j = 2 ^ j - 1 :=
  (fun _ ↦ rfl) hj

theorem blockStart_succ (j : ℕ) : blockStart (j + 1) = blockStart j + 2 ^ j := by
  simp only [blockStart, pow_succ]; omega

theorem blockStart_eq_pow_sub_one (j : ℕ) : blockStart j = 2 ^ j - 1 := rfl

theorem blockStart_mono : Monotone blockStart := by
  intro a b hab
  simp only [blockStart_eq_pow_sub_one]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hab) 1

theorem blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [blockStart_succ]; have : 0 < 2 ^ j := by positivity
  omega

@[simp] theorem foldRadius_zero : foldRadius 0 = 0 := rfl

@[simp] theorem foldRadius_one : foldRadius 1 = 0 := rfl

theorem foldRadius_eq_of_ge_two {j : ℕ} (hj : 2 ≤ j) : foldRadius j = 2 ^ (j - 2) := by
  simp [foldRadius, show ¬ j ≤ 1 by omega]

theorem foldRadius_pos_of_ge_two {j : ℕ} (hj : 2 ≤ j) : 0 < foldRadius j := by
  rw [foldRadius_eq_of_ge_two hj]; positivity

theorem foldRadius_add_succ_le (j : ℕ) : foldRadius j + foldRadius (j + 1) ≤ 2 ^ j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j <;> simp [foldRadius]
  · rw [foldRadius_eq_of_ge_two hj, foldRadius_eq_of_ge_two (by omega)]
    have h1 : 2 ^ j = 4 * 2 ^ (j - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hj, pow_add]
      ring
    have h2 : 2 ^ (j + 1 - 2) = 2 * 2 ^ (j - 2) := by
      rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]; ring
    omega

theorem foldRadius_le_blockStart (j : ℕ) : foldRadius j ≤ blockStart j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j <;> simp [foldRadius, blockStart]
  · rw [foldRadius_eq_of_ge_two hj, blockStart_eq_pow_sub_one]
    have h1 : 2 ^ j = 4 * 2 ^ (j - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hj, pow_add]
      ring
    have h2 : 1 ≤ 2 ^ (j - 2) := Nat.one_le_pow _ _ two_pos
    omega

theorem blockStart_le_of_blockOf (n : ℕ) : blockStart (blockOf n) ≤ n := by
  rw [blockStart_eq_pow_sub_one, blockOf]
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  rw [Nat.succ_eq_add_one] at h
  omega

theorem lt_blockStart_succ_of_blockOf (n : ℕ) : n < blockStart (blockOf n + 1) := by
  rw [blockStart_eq_pow_sub_one, blockOf]
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
  omega

theorem blockOf_eq_of_mem {j n : ℕ} (h1 : blockStart j ≤ n) (h2 : n < blockStart (j + 1)) :
    blockOf n = j := by
  rw [blockStart_eq_pow_sub_one] at h1 h2
  have hpow1 : 2 ^ j ≤ n + 1 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ two_pos; omega
  have hpow2 : n + 1 < 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ two_pos; omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.succ_ne_zero n⟩)).mpr ⟨hpow1, hpow2⟩

theorem blockOf_le_self (n : ℕ) : blockOf n ≤ n := by
  have h1 := blockStart_le_of_blockOf n
  rw [blockStart_eq_pow_sub_one] at h1
  have h2 : blockOf n < 2 ^ blockOf n := Nat.lt_two_pow_self
  omega

theorem waveletSupportEnd_mono : Monotone waveletSupportEnd := by
  intro a b hab
  unfold waveletSupportEnd
  have h1 : blockStart (a + 1) ≤ blockStart (b + 1) := blockStart_mono (Nat.succ_le_succ hab)
  have h2 : foldRadius (a + 1) ≤ foldRadius (b + 1) := by
    rcases Nat.lt_or_ge (a + 1) 2 with ha | ha
    · have : a = 0 := by omega
      subst this; simp [foldRadius]
    · rw [foldRadius_eq_of_ge_two ha, foldRadius_eq_of_ge_two (by omega)]
      exact Nat.pow_le_pow_right two_pos (by omega)
  omega

theorem waveletSupportEnd_le_blockStart_add_two (j : ℕ) :
    waveletSupportEnd j ≤ blockStart (j + 2) := by
  unfold waveletSupportEnd
  rw [blockStart_succ (j + 1)]
  have := foldRadius_add_succ_le (j + 1)
  omega

/-! ### Section 2: Symmetric DCT-IV basis on each block -/

/-- Extended DCT-IV matrix entry for block length `L` and integer index `m`. -/
noncomputable def dct4Z (L k : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (2 / (L : ℝ)) *
    Real.cos (π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))

theorem dct4Z_comm (L k m : ℕ) : dct4Z L k (m : ℤ) = dct4Z L m (k : ℤ) := by
  simp only [dct4Z, Int.cast_natCast]; congr 2; ring

theorem dct4Z_even (L k : ℕ) (m : ℤ) : dct4Z L k (-1 - m) = dct4Z L k m := by
  simp only [dct4Z, Int.cast_sub, Int.cast_neg, Int.cast_one]
  rw [show π / (L : ℝ) * ((k : ℝ) + 1 / 2) * (-1 - (m : ℝ) + 1 / 2) =
      -(π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) by ring, Real.cos_neg]

theorem dct4Z_odd {L : ℕ} (hL : 0 < L) (k : ℕ) (m : ℤ) :
    dct4Z L k (2 * (L : ℤ) - 1 - m) = -dct4Z L k m := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp only [dct4Z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
  have harg : π / (L : ℝ) * ((k : ℝ) + 1 / 2) * (2 * (L : ℝ) - 1 - (m : ℝ) + 1 / 2) =
      ((2 * k + 1 : ℕ) : ℝ) * π -
        π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) := by
    push_cast; field_simp [hL0]; ring
  rw [harg,
    show ((2 * k + 1 : ℕ) : ℝ) * π -
        π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) =
      -(π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) - π) + (k : ℝ) * (2 * π) by
        push_cast; ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_sub_pi, mul_neg]

private lemma sum_cos_half_eq_zero {L : ℕ} (hL : 0 < L) {q : ℤ}
    (hq : ¬ ((2 * (L : ℤ)) ∣ q)) :
    ∑ m ∈ range L, Real.cos (π * (q : ℝ) / (L : ℝ) * ((m : ℝ) + 1 / 2)) = 0 := by
  set ω : ℝ := π * (q : ℝ) / (L : ℝ)
  set z : ℂ := Complex.exp ((ω : ℂ) * I)
  set w : ℂ := Complex.exp (((ω / 2 : ℝ) : ℂ) * I)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hre : ω = (k : ℝ) * (2 * π) := by
      have hmul' : (ω : ℂ) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ I_ne_zero
        rw [hk]; push_cast; ring
      exact Complex.ofReal_injective hmul'
    have hq_real : (q : ℝ) = ((2 * (L : ℤ) * k : ℤ) : ℝ) := by
      have : π * (q : ℝ) / (L : ℝ) = (k : ℝ) * (2 * π) := hre
      push_cast
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hL0] at this
      nlinarith
    have hq_int : q = 2 * (L : ℤ) * k := Int.cast_injective hq_real
    exact hq ⟨k, hq_int⟩
  have hsum_re :
      ∑ m ∈ range L, Real.cos (ω * ((m : ℝ) + 1 / 2)) =
        (∑ m ∈ range L, w * z ^ m).re := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hexp : w * z ^ m = Complex.exp (((ω * ((m : ℝ) + 1 / 2) : ℝ) : ℂ) * I) := by
      simp only [w, z, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [hsum_re, ← mul_sum, geom_sum_eq hz_ne]
  have hw_sq : w * w = z := by
    simp only [w, z, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hden : z - 1 = w * (w - w⁻¹) := by
    rw [mul_sub, hw_sq, mul_inv_cancel₀ hw_ne]
  have hfrac : w * ((z ^ L - 1) / (z - 1)) = (z ^ L - 1) / (w - w⁻¹) := by
    rw [hden, mul_div_assoc', mul_div_mul_left _ _ hw_ne]
  rw [hfrac]
  have hzL_im : (z ^ L - 1).im = 0 := by
    have hzL : z ^ L = Complex.exp ((((q : ℝ) * π : ℝ) : ℂ) * I) := by
      simp only [z, ← Complex.exp_nat_mul]
      congr 1
      have : (L : ℝ) * ω = (q : ℝ) * π := by
        simp only [ω]; field_simp [hL0]
      have hC : ((L : ℂ) * (ω : ℂ)) = (((q : ℝ) * π : ℝ) : ℂ) := by
        exact_mod_cast this
      linear_combination hC * I
    rw [hzL, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero,
      Real.sin_int_mul_pi]
  have hw_sub : w - w⁻¹ = ((2 * Real.sin (ω / 2) : ℝ) : ℂ) * I := by
    have hw_inv : w⁻¹ = Complex.exp (((-(ω / 2) : ℝ) : ℂ) * I) := by
      simp only [w, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hw_inv]
    simp only [w, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hw_sub]
  have hreal : z ^ L - 1 = ((z ^ L - 1).re : ℂ) := by
    apply Complex.ext <;> simp [hzL_im]
  rw [hreal]
  set a : ℝ := (z ^ L - 1).re
  set b : ℝ := 2 * Real.sin (ω / 2)
  by_cases hb : b = 0
  · simp [hb]
  · have hEq : (a : ℂ) / ((b : ℂ) * I) = ((-(a / b) : ℝ) : ℂ) * I := by
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      rw [div_eq_iff (mul_ne_zero hbC I_ne_zero)]
      push_cast; field_simp [hbC]
      linear_combination (a : ℂ) * I_sq
    rw [hEq]; simp

/-- Exact row orthonormality of the DCT-IV matrix on `range L`. -/
theorem dct4Z_orthonormal {L k k' : ℕ} (hL : 0 < L) (hk : k < L) (hk' : k' < L) :
    ∑ m ∈ range L, dct4Z L k (m : ℤ) * dct4Z L k' (m : ℤ) = if k = k' then 1 else 0 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hsqrt : Real.sqrt (2 / (L : ℝ)) * Real.sqrt (2 / (L : ℝ)) = 2 / (L : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hterm : ∀ m : ℕ,
      dct4Z L k (m : ℤ) * dct4Z L k' (m : ℤ) =
        (1 / (L : ℝ)) * (Real.cos (π * (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) / (L : ℝ) *
            ((m : ℝ) + 1 / 2)) +
          Real.cos (π * (((k : ℤ) + (k' : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ) *
            ((m : ℝ) + 1 / 2))) := by
    intro m
    simp only [dct4Z, Int.cast_natCast]
    have hmul :
        (Real.sqrt (2 / (L : ℝ)) *
            Real.cos (π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))) *
          (Real.sqrt (2 / (L : ℝ)) *
            Real.cos (π / (L : ℝ) * ((k' : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))) =
        (1 / (L : ℝ)) *
          (2 * Real.cos (π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
            Real.cos (π / (L : ℝ) * ((k' : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))) := by
      linear_combination
        (Real.cos (π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
          Real.cos (π / (L : ℝ) * ((k' : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))) * hsqrt
    rw [hmul, Real.two_mul_cos_mul_cos]
    congr 1
    congr 1 <;> congr 1 <;> (push_cast; field_simp [hL0]; ring)
  simp_rw [hterm]
  rw [← mul_sum, sum_add_distrib]
  have hsum_add :
      ∑ m ∈ range L, Real.cos (π * (((k : ℤ) + (k' : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ) *
        ((m : ℝ) + 1 / 2)) = 0 := by
    refine sum_cos_half_eq_zero hL ?_
    rintro ⟨c, hc⟩
    have hlo : (0 : ℤ) < (k : ℤ) + (k' : ℤ) + 1 := by omega
    have hhi : (k : ℤ) + (k' : ℤ) + 1 < 2 * (L : ℤ) := by omega
    have hc1 : c ≤ 0 ∨ 1 ≤ c := by omega
    rcases hc1 with hc0 | hc1
    · nlinarith
    · nlinarith
  rw [hsum_add, add_zero]
  split_ifs with hkk'
  · subst hkk'; simp [hL0]
  · have hsum_sub :
        ∑ m ∈ range L, Real.cos (π * (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) / (L : ℝ) *
          ((m : ℝ) + 1 / 2)) = 0 := by
      refine sum_cos_half_eq_zero hL ?_
      rintro ⟨c, hc⟩
      have hne : (k : ℤ) - (k' : ℤ) ≠ 0 := by omega
      have hlo : -(2 * (L : ℤ)) < (k : ℤ) - (k' : ℤ) := by omega
      have hhi : (k : ℤ) - (k' : ℤ) < 2 * (L : ℤ) := by omega
      have hc_cases : c ≤ -1 ∨ c = 0 ∨ 1 ≤ c := by omega
      rcases hc_cases with h | rfl | h
      · nlinarith
      · rw [mul_zero] at hc; exact hne hc
      · nlinarith
    rw [hsum_sub, mul_zero]

/-- Exact column completeness of the DCT-IV matrix on `range L`. -/
theorem dct4Z_complete {L m m' : ℕ} (hL : 0 < L) (hm : m < L) (hm' : m' < L) :
    ∑ k ∈ range L, dct4Z L k (m : ℤ) * dct4Z L k (m' : ℤ) = if m = m' then 1 else 0 := by
  have h := dct4Z_orthonormal (L := L) (k := m) (k' := m') hL hm hm'
  simpa only [dct4Z_comm] using h

/-- Unfolded block-localized DCT-IV basis vector indexed by `I : DyadicInterval`. -/
noncomputable def dctBlock (I : DyadicInterval) (n : ℕ) : ℝ :=
  if blockStart I.level ≤ n ∧ n < blockStart (I.level + 1) then
    dct4Z (2 ^ I.level) I.pos.1 ((n : ℤ) - (blockStart I.level : ℤ))
  else 0

theorem dctBlock_eq_zero_of_ne_block {I : DyadicInterval} {n : ℕ} (h : blockOf n ≠ I.level) :
    dctBlock I n = 0 := by
  unfold dctBlock; split_ifs with hn
  · exact False.elim (h (blockOf_eq_of_mem hn.1 hn.2))
  · rfl

theorem dctBlock_orthonormal {I J : DyadicInterval} {M : ℕ}
    (hM : blockStart (max I.level J.level + 1) ≤ M) :
    ∑ n ∈ range M, dctBlock I n * dctBlock J n = if I = J then 1 else 0 := by
  by_cases hlv : I.level = J.level
  · have hsub : Finset.Ico (blockStart I.level) (blockStart (I.level + 1)) ⊆ range M := by
      intro n hn
      rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]
      exact lt_of_lt_of_le hn.2 ((blockStart_mono (by omega)).trans hM)
    rw [← sum_subset hsub (fun n _ hnot ↦ by
      rw [Finset.mem_Ico] at hnot
      simp [dctBlock, hnot])]
    have hbij :
        ∑ n ∈ Finset.Ico (blockStart I.level) (blockStart (I.level + 1)),
          dctBlock I n * dctBlock J n =
        ∑ m ∈ range (2 ^ I.level),
          dct4Z (2 ^ I.level) I.pos.1 (m : ℤ) * dct4Z (2 ^ I.level) J.pos.1 (m : ℤ) := by
      refine sum_bij (fun n _ ↦ n - blockStart I.level) (fun n hn ↦ ?_)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
        (fun m hm ↦ ⟨blockStart I.level + m, ?_, by omega⟩) (fun n hn ↦ ?_)
      · rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]
        have := blockStart_succ I.level; omega
      · rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]
        have := blockStart_succ I.level; omega
      · rw [Finset.mem_Ico] at hn
        have hnJ : blockStart J.level ≤ n ∧ n < blockStart (J.level + 1) := by
          rw [← hlv]; exact hn
        simp only [dctBlock, hnJ, and_self, ↓reduceIte, hlv]
        have hcast :
            ((n - blockStart J.level : ℕ) : ℤ) = (n : ℤ) - (blockStart J.level : ℤ) := by
          omega
        rw [hcast]
    have hJlt : J.pos.1 < 2 ^ I.level := by rw [hlv]; exact J.pos.2
    rw [hbij, dct4Z_orthonormal (by positivity) I.pos.2 hJlt]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      cases I; cases J; simp only at hlv h1
      subst hlv; congr; exact Fin.ext h1
    · exfalso; exact h1 (by rw [h2])
    · rfl
  · have hne : I ≠ J := fun h ↦ hlv (congrArg DyadicInterval.level h)
    simp only [hne, ↓reduceIte]
    refine sum_eq_zero fun n _ ↦ ?_
    unfold dctBlock; split_ifs with h1 h2
    · exact False.elim
        (hlv ((blockOf_eq_of_mem h1.1 h1.2).symm.trans (blockOf_eq_of_mem h2.1 h2.2)))
    · simp
    · simp
    · simp

theorem dctBlock_complete {K n m : ℕ} (hK : blockOf n ≤ K) :
    ∑ I ∈ dyadicIntervalsUpTo K, dctBlock I n * dctBlock I m = if n = m then 1 else 0 := by
  set j := blockOf n
  have hn_mem : blockStart j ≤ n ∧ n < blockStart (j + 1) :=
    ⟨blockStart_le_of_blockOf n, lt_blockStart_succ_of_blockOf n⟩
  have hsub :
      (univ.image fun k : Fin (2 ^ j) ↦ (⟨j, k⟩ : DyadicInterval)) ⊆
        dyadicIntervalsUpTo K := by
    intro I hI
    rw [mem_image] at hI; rcases hI with ⟨k, _, rfl⟩
    exact mem_dyadicIntervalsUpTo_iff.mpr hK
  rw [← sum_subset hsub (fun I _ hnot ↦ by
    have hne : j ≠ I.level := by
      intro heq
      apply hnot
      rw [mem_image]
      rcases I with ⟨lv, pos⟩
      dsimp only at heq
      subst lv
      exact ⟨pos, mem_univ _, rfl⟩
    rw [dctBlock_eq_zero_of_ne_block hne, zero_mul])]
  rw [sum_image (fun a _ b _ h ↦ by cases h; rfl)]
  by_cases hm_block : blockOf m = j
  · have hm_mem : blockStart j ≤ m ∧ m < blockStart (j + 1) := by
      rw [← hm_block]; exact ⟨blockStart_le_of_blockOf m, lt_blockStart_succ_of_blockOf m⟩
    have hsum_eq :
        ∑ k : Fin (2 ^ j), dctBlock ⟨j, k⟩ n * dctBlock ⟨j, k⟩ m =
        ∑ k ∈ range (2 ^ j),
          dct4Z (2 ^ j) k ((n - blockStart j : ℕ) : ℤ) *
            dct4Z (2 ^ j) k ((m - blockStart j : ℕ) : ℤ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [dctBlock, hn_mem, hm_mem, and_self, ↓reduceIte]
      have hc1 : ((n - blockStart j : ℕ) : ℤ) = (n : ℤ) - (blockStart j : ℤ) := by omega
      have hc2 : ((m - blockStart j : ℕ) : ℤ) = (m : ℤ) - (blockStart j : ℤ) := by omega
      rw [hc1, hc2]
    rw [hsum_eq, dct4Z_complete (by positivity)
      (by have := blockStart_succ j; omega) (by have := blockStart_succ j; omega)]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  · have hne : n ≠ m := fun h ↦ hm_block (by simp [← h, j])
    simp only [hne, ↓reduceIte]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [dctBlock_eq_zero_of_ne_block (n := m) hm_block, mul_zero]

/-! ### Section 3: Unitary local cosine folding operators `unfoldOp` and `foldOp` -/

/-- Sine-like smooth ramp weight at boundary `j` (`j ≥ 2`, `0 ≤ ℓ < foldRadius j`). -/
noncomputable def foldRamp (N j ℓ : ℕ) : ℝ :=
  betaRamp N (((ℓ : ℝ) + (foldRadius j : ℝ) + 1 / 2) / (2 * (foldRadius j : ℝ)))

/-- Cosine-like smooth ramp weight at boundary `j` (`j ≥ 2`, `0 ≤ ℓ < foldRadius j`). -/
noncomputable def foldCos (N j ℓ : ℕ) : ℝ :=
  betaRamp N (((foldRadius j : ℝ) - (ℓ : ℝ) - 1 / 2) / (2 * (foldRadius j : ℝ)))

theorem foldRamp_sq_add_foldCos_sq {N j ℓ : ℕ} (hj : 2 ≤ j) :
    foldRamp N j ℓ ^ 2 + foldCos N j ℓ ^ 2 = 1 := by
  have hr : (foldRadius j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (foldRadius_pos_of_ge_two hj).ne'
  unfold foldRamp foldCos
  have h1sub :
      1 - ((ℓ : ℝ) + (foldRadius j : ℝ) + 1 / 2) / (2 * (foldRadius j : ℝ)) =
      ((foldRadius j : ℝ) - (ℓ : ℝ) - 1 / 2) / (2 * (foldRadius j : ℝ)) := by
    field_simp [hr]; ring
  rw [← h1sub]
  exact betaRamp_sq_add_sq N _

/-- Unitary unfolding operator mapping block-localized sequences to smooth-bell wavelets. -/
noncomputable def unfoldOp (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  let j := blockOf n
  if n < blockStart j + foldRadius j then
    let ℓ := n - blockStart j
    (-foldCos N j ℓ) * x (blockStart j - 1 - ℓ) + foldRamp N j ℓ * x n
  else if blockStart (j + 1) - foldRadius (j + 1) ≤ n then
    let ℓ := blockStart (j + 1) - 1 - n
    foldRamp N (j + 1) ℓ * x n + foldCos N (j + 1) ℓ * x (blockStart (j + 1) + ℓ)
  else
    x n

/-- Adjoint / inverse folding operator of `unfoldOp`. -/
noncomputable def foldOp (N : ℕ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  let j := blockOf n
  if n < blockStart j + foldRadius j then
    let ℓ := n - blockStart j
    foldCos N j ℓ * y (blockStart j - 1 - ℓ) + foldRamp N j ℓ * y n
  else if blockStart (j + 1) - foldRadius (j + 1) ≤ n then
    let ℓ := blockStart (j + 1) - 1 - n
    foldRamp N (j + 1) ℓ * y n - foldCos N (j + 1) ℓ * y (blockStart (j + 1) + ℓ)
  else
    y n

private lemma partner_left_block {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ : ℓ < foldRadius j) :
    blockOf (blockStart j - 1 - ℓ) = j - 1 ∧
      ¬ (blockStart j - 1 - ℓ < blockStart (j - 1) + foldRadius (j - 1)) ∧
      blockStart ((j - 1) + 1) - foldRadius ((j - 1) + 1) ≤ blockStart j - 1 - ℓ := by
  have hj1 : (j - 1) + 1 = j := by omega
  have hsucc : blockStart j = blockStart (j - 1) + 2 ^ (j - 1) := by
    conv_lhs => rw [← hj1, blockStart_succ]
  have hrad := foldRadius_add_succ_le (j - 1)
  rw [hj1] at hrad
  have hmem1 : blockStart (j - 1) ≤ blockStart j - 1 - ℓ := by omega
  have hmem2 : blockStart j - 1 - ℓ < blockStart ((j - 1) + 1) := by rw [hj1]; omega
  refine ⟨blockOf_eq_of_mem hmem1 hmem2, by omega, by rw [hj1]; omega⟩

private lemma partner_right_block {j ℓ : ℕ} (hℓ : ℓ < foldRadius (j + 1)) :
    2 ≤ j + 1 ∧ blockOf (blockStart (j + 1) + ℓ) = j + 1 ∧
      blockStart (j + 1) + ℓ < blockStart (j + 1) + foldRadius (j + 1) := by
  have hj2 : 2 ≤ j + 1 := by
    by_contra h
    have : foldRadius (j + 1) = 0 := by
      have : j + 1 ≤ 1 := by omega
      simp [foldRadius, this]
    omega
  have hrad := foldRadius_add_succ_le (j + 1)
  have hsucc := blockStart_succ (j + 1)
  have hmem : blockOf (blockStart (j + 1) + ℓ) = j + 1 :=
    blockOf_eq_of_mem (by omega) (by omega)
  exact ⟨hj2, hmem, by omega⟩

theorem foldOp_unfoldOp (N : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    foldOp N (unfoldOp N x) n = x n := by
  set j := blockOf n with hj_def
  have hn1 : blockStart j ≤ n := blockStart_le_of_blockOf n
  have hn2 : n < blockStart (j + 1) := lt_blockStart_succ_of_blockOf n
  unfold foldOp
  dsimp only
  rw [← hj_def]
  split_ifs with hL hR
  · have hj2 : 2 ≤ j := by
      by_contra h; have : foldRadius j = 0 := by simp [foldRadius, show j ≤ 1 by omega]
      omega
    set ℓ := n - blockStart j
    have hℓ : ℓ < foldRadius j := by omega
    have hpart := partner_left_block hj2 hℓ
    have hu_n : unfoldOp N x n =
        (-foldCos N j ℓ) * x (blockStart j - 1 - ℓ) + foldRamp N j ℓ * x n := by
      unfold unfoldOp; dsimp only; simp only [← hj_def, hL, ↓reduceIte, ℓ]
    have hu_p : unfoldOp N x (blockStart j - 1 - ℓ) =
        foldRamp N j ℓ * x (blockStart j - 1 - ℓ) + foldCos N j ℓ * x n := by
      unfold unfoldOp; dsimp only
      simp only [hpart.1, hpart.2.1, hpart.2.2, ↓reduceIte]
      have hj1 : j - 1 + 1 = j := by omega
      have hℓ' : blockStart j - 1 - (blockStart j - 1 - ℓ) = ℓ := by
        have := foldRadius_le_blockStart j; omega
      have hn' : blockStart j + ℓ = n := by omega
      simp only [hj1, hℓ', hn']
    rw [hu_p, hu_n]
    have hsq := foldRamp_sq_add_foldCos_sq (N := N) (ℓ := ℓ) hj2
    linear_combination x n * hsq
  · set ℓ := blockStart (j + 1) - 1 - n
    have hℓ : ℓ < foldRadius (j + 1) := by omega
    have hpart := partner_right_block hℓ
    have hu_n : unfoldOp N x n =
        foldRamp N (j + 1) ℓ * x n + foldCos N (j + 1) ℓ * x (blockStart (j + 1) + ℓ) := by
      unfold unfoldOp; dsimp only; simp only [← hj_def, hL, hR, ↓reduceIte, ℓ]
    have hu_p : unfoldOp N x (blockStart (j + 1) + ℓ) =
        (-foldCos N (j + 1) ℓ) * x n + foldRamp N (j + 1) ℓ * x (blockStart (j + 1) + ℓ) := by
      unfold unfoldOp; dsimp only
      simp only [hpart.2.1, hpart.2.2, ↓reduceIte]
      have hℓ' : blockStart (j + 1) + ℓ - blockStart (j + 1) = ℓ := by omega
      have hn' : blockStart (j + 1) - 1 - ℓ = n := by omega
      simp only [hℓ', hn']
    rw [hu_n, hu_p]
    have hsq := foldRamp_sq_add_foldCos_sq (N := N) (ℓ := ℓ) hpart.1
    linear_combination x n * hsq
  · unfold unfoldOp; dsimp only; simp only [← hj_def, hL, hR, ↓reduceIte]

theorem unfoldOp_foldOp (N : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    unfoldOp N (foldOp N y) n = y n := by
  set j := blockOf n with hj_def
  have hn1 : blockStart j ≤ n := blockStart_le_of_blockOf n
  have hn2 : n < blockStart (j + 1) := lt_blockStart_succ_of_blockOf n
  unfold unfoldOp
  dsimp only
  rw [← hj_def]
  split_ifs with hL hR
  · have hj2 : 2 ≤ j := by
      by_contra h; have : foldRadius j = 0 := by simp [foldRadius, show j ≤ 1 by omega]
      omega
    set ℓ := n - blockStart j
    have hℓ : ℓ < foldRadius j := by omega
    have hpart := partner_left_block hj2 hℓ
    have hf_n : foldOp N y n =
        foldCos N j ℓ * y (blockStart j - 1 - ℓ) + foldRamp N j ℓ * y n := by
      unfold foldOp; dsimp only; simp only [← hj_def, hL, ↓reduceIte, ℓ]
    have hf_p : foldOp N y (blockStart j - 1 - ℓ) =
        foldRamp N j ℓ * y (blockStart j - 1 - ℓ) - foldCos N j ℓ * y n := by
      unfold foldOp; dsimp only
      simp only [hpart.1, hpart.2.1, hpart.2.2, ↓reduceIte]
      have hj1 : j - 1 + 1 = j := by omega
      have hℓ' : blockStart j - 1 - (blockStart j - 1 - ℓ) = ℓ := by
        have := foldRadius_le_blockStart j; omega
      have hn' : blockStart j + ℓ = n := by omega
      simp only [hj1, hℓ', hn']
    rw [hf_p, hf_n]
    have hsq := foldRamp_sq_add_foldCos_sq (N := N) (ℓ := ℓ) hj2
    linear_combination y n * hsq
  · set ℓ := blockStart (j + 1) - 1 - n
    have hℓ : ℓ < foldRadius (j + 1) := by omega
    have hpart := partner_right_block hℓ
    have hf_n : foldOp N y n =
        foldRamp N (j + 1) ℓ * y n - foldCos N (j + 1) ℓ * y (blockStart (j + 1) + ℓ) := by
      unfold foldOp; dsimp only; simp only [← hj_def, hL, hR, ↓reduceIte, ℓ]
    have hf_p : foldOp N y (blockStart (j + 1) + ℓ) =
        foldCos N (j + 1) ℓ * y n + foldRamp N (j + 1) ℓ * y (blockStart (j + 1) + ℓ) := by
      unfold foldOp; dsimp only
      simp only [hpart.2.1, hpart.2.2, ↓reduceIte]
      have hℓ' : blockStart (j + 1) + ℓ - blockStart (j + 1) = ℓ := by omega
      have hn' : blockStart (j + 1) - 1 - ℓ = n := by omega
      simp only [hℓ', hn']
    rw [hf_n, hf_p]
    have hsq := foldRamp_sq_add_foldCos_sq (N := N) (ℓ := ℓ) hpart.1
    linear_combination y n * hsq
  · unfold foldOp; dsimp only; simp only [← hj_def, hL, hR, ↓reduceIte]

theorem unfoldOp_sum {α : Type*} (N : ℕ) (s : Finset α) (f : α → ℕ → ℝ) (n : ℕ) :
    unfoldOp N (fun m ↦ ∑ a ∈ s, f a m) n = ∑ a ∈ s, unfoldOp N (f a) n := by
  unfold unfoldOp; dsimp only
  split_ifs
  · simp [mul_sum, sum_add_distrib]
  · simp [mul_sum, sum_add_distrib]
  · rfl

theorem unfoldOp_const_mul (N : ℕ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    unfoldOp N (fun m ↦ c * x m) n = c * unfoldOp N x n := by
  unfold unfoldOp; dsimp only
  split_ifs <;> ring

/-- Adjointness of `unfoldOp` and `foldOp` on finite ranges `range (blockStart K)`. -/
theorem sum_unfoldOp_mul (N K : ℕ) (x y : ℕ → ℝ)
    (hx : ∀ n, blockStart K - foldRadius K ≤ n → x n = 0)
    (hy : ∀ n, blockStart K - foldRadius K ≤ n → y n = 0) :
    ∑ n ∈ range (blockStart K), unfoldOp N x n * y n =
      ∑ n ∈ range (blockStart K), x n * foldOp N y n := by
  have hdiff :
      ∑ n ∈ range (blockStart K), (unfoldOp N x n * y n - x n * foldOp N y n) = 0 := by
    let pA (n : ℕ) : Prop := n < blockStart (blockOf n) + foldRadius (blockOf n)
    let pB (n : ℕ) : Prop :=
      ¬ pA n ∧ blockStart (blockOf n + 1) - foldRadius (blockOf n + 1) ≤ n
    have hterm : ∀ n ∈ range (blockStart K),
        unfoldOp N x n * y n - x n * foldOp N y n =
          (if pA n then
              let j := blockOf n
              let ℓ := n - blockStart j
              (-foldCos N j ℓ) *
                (x (blockStart j - 1 - ℓ) * y n + x n * y (blockStart j - 1 - ℓ))
            else 0) +
          (if pB n then
              let j := blockOf n
              let ℓ := blockStart (j + 1) - 1 - n
              foldCos N (j + 1) ℓ *
                (x (blockStart (j + 1) + ℓ) * y n + x n * y (blockStart (j + 1) + ℓ))
            else 0) := by
      intro n _
      unfold unfoldOp foldOp; dsimp only [pA, pB]
      by_cases h1 : n < blockStart (blockOf n) + foldRadius (blockOf n)
      · simp only [h1, not_true_eq_false, false_and, ↓reduceIte]; ring
      · by_cases h2 : blockStart (blockOf n + 1) - foldRadius (blockOf n + 1) ≤ n
        · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]; ring
        · simp only [h1, h2, not_false_eq_true, and_false, ↓reduceIte]; ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    have hA_eq :
        ∑ n ∈ range (blockStart K),
          (if pA n then
            let j := blockOf n
            let ℓ := n - blockStart j
            (-foldCos N j ℓ) *
              (x (blockStart j - 1 - ℓ) * y n + x n * y (blockStart j - 1 - ℓ))
          else 0) =
        -∑ n ∈ (range (blockStart K)).filter pB,
          let j := blockOf n
          let ℓ := blockStart (j + 1) - 1 - n
          foldCos N (j + 1) ℓ *
            (x (blockStart (j + 1) + ℓ) * y n + x n * y (blockStart (j + 1) + ℓ)) := by
      rw [← sum_filter, ← sum_neg_distrib]
      have hlt_K : ∀ n ∈ (range (blockStart K)).filter pB,
          blockOf n + 1 < K ∨ x n = 0 ∧ y n = 0 ∧
            x (blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n)) = 0 ∧
            y (blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n)) = 0 := by
        intro n hn
        rw [mem_filter, mem_range] at hn
        have hlt : blockOf n < K := by
          by_contra h
          have : blockStart K ≤ blockStart (blockOf n) := blockStart_mono (by omega)
          have := blockStart_le_of_blockOf n; omega
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt1 | heq
        · exact Or.inl hlt1
        · right
          have heq' : blockOf n + 1 = K := heq
          have hge1 : blockStart K - foldRadius K ≤ n := by
            have := hn.2.2; rwa [heq'] at this
          have hge2 : blockStart K - foldRadius K ≤
              blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n) := by
            rw [heq']; omega
          exact ⟨hx n hge1, hy n hge1, hx _ hge2, hy _ hge2⟩
      set sB := ((range (blockStart K)).filter pB).filter fun n ↦ blockOf n + 1 < K
      set sA := (range (blockStart K)).filter pA
      have hsB_eq :
          ∑ n ∈ (range (blockStart K)).filter pB,
            -(let j := blockOf n; let ℓ := blockStart (j + 1) - 1 - n
              foldCos N (j + 1) ℓ *
                (x (blockStart (j + 1) + ℓ) * y n + x n * y (blockStart (j + 1) + ℓ))) =
          ∑ n ∈ sB,
            -(let j := blockOf n; let ℓ := blockStart (j + 1) - 1 - n
              foldCos N (j + 1) ℓ *
                (x (blockStart (j + 1) + ℓ) * y n + x n * y (blockStart (j + 1) + ℓ))) := by
        symm; refine sum_subset (filter_subset _ _) fun n hn hnot ↦ ?_
        rw [mem_filter] at hnot
        rcases hlt_K n hn with hlt1 | ⟨hx1, hy1, hx2, hy2⟩
        · exact False.elim (hnot ⟨hn, hlt1⟩)
        · dsimp only; rw [hx1, hy1, hx2, hy2]; ring
      rw [hsB_eq]
      refine sum_bij (fun n _ ↦ blockStart (blockOf n) - 1 - (n - blockStart (blockOf n)))
        (fun n hn ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun m hm ↦ ?_) (fun n hn ↦ ?_)
      · rw [mem_filter, mem_range] at hn
        have hn1 := blockStart_le_of_blockOf n
        have hj2 : 2 ≤ blockOf n := by
          by_contra h
          have : foldRadius (blockOf n) = 0 := by simp [foldRadius, show blockOf n ≤ 1 by omega]
          have := hn.2; dsimp only [pA] at this; omega
        have hℓ : n - blockStart (blockOf n) < foldRadius (blockOf n) := by
          have := hn.2; dsimp only [pA] at this; omega
        have hpart := partner_left_block hj2 hℓ
        have hjK : blockOf n < K := by
          by_contra h
          have := blockStart_mono (show K ≤ blockOf n by omega); omega
        simp only [sB, mem_filter, mem_range, pB, pA]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact lt_of_le_of_lt (by omega) hn.1
        · rw [hpart.1]; exact hpart.2.1
        · rw [hpart.1]; exact hpart.2.2
        · rw [hpart.1]; omega
      · rw [mem_filter, mem_range] at ha hb
        have ha1 := blockStart_le_of_blockOf a
        have hb1 := blockStart_le_of_blockOf b
        have hja2 : 2 ≤ blockOf a := by
          by_contra h
          have : foldRadius (blockOf a) = 0 := by simp [foldRadius, show blockOf a ≤ 1 by omega]
          have := ha.2; dsimp only [pA] at this; omega
        have hjb2 : 2 ≤ blockOf b := by
          by_contra h
          have : foldRadius (blockOf b) = 0 := by simp [foldRadius, show blockOf b ≤ 1 by omega]
          have := hb.2; dsimp only [pA] at this; omega
        have hℓa : a - blockStart (blockOf a) < foldRadius (blockOf a) := by
          have := ha.2; dsimp only [pA] at this; omega
        have hℓb : b - blockStart (blockOf b) < foldRadius (blockOf b) := by
          have := hb.2; dsimp only [pA] at this; omega
        have hpa := partner_left_block hja2 hℓa
        have hpb := partner_left_block hjb2 hℓb
        have hbl : blockOf a = blockOf b := by
          have h1 := congrArg blockOf hab
          rw [hpa.1, hpb.1] at h1; omega
        have hra := foldRadius_le_blockStart (blockOf a)
        rw [hbl] at ha1 hℓa hra hab
        omega
      · simp only [sB, mem_filter, mem_range, pB, pA] at hm
        set j := blockOf m with hj_def
        have hm2 := lt_blockStart_succ_of_blockOf m
        rw [← hj_def] at hm2
        set ℓ := blockStart (j + 1) - 1 - m
        have hℓ : ℓ < foldRadius (j + 1) := by omega
        have hpart := partner_right_block hℓ
        refine ⟨blockStart (j + 1) + ℓ, ?_, ?_⟩
        · rw [mem_filter, mem_range]
          have hltK : blockStart (j + 1) + ℓ < blockStart K := by
            have hle : blockStart (j + 2) ≤ blockStart K := blockStart_mono (by omega)
            have hrad := foldRadius_add_succ_le (j + 1)
            have hsucc := blockStart_succ (j + 1)
            have h2 : j + 1 + 1 = j + 2 := rfl
            rw [h2] at hsucc
            omega
          refine ⟨hltK, ?_⟩
          dsimp only [pA]; rw [hpart.2.1]; exact hpart.2.2
        · rw [hpart.2.1]
          have hsub : blockStart (j + 1) + ℓ - blockStart (j + 1) = ℓ := by omega
          have hrad_le := foldRadius_le_blockStart (j + 1)
          rw [hsub]; omega
      · rw [mem_filter, mem_range] at hn
        have hn1 := blockStart_le_of_blockOf n
        have hj2 : 2 ≤ blockOf n := by
          by_contra h
          have : foldRadius (blockOf n) = 0 := by simp [foldRadius, show blockOf n ≤ 1 by omega]
          have := hn.2; dsimp only [pA] at this; omega
        have hℓ : n - blockStart (blockOf n) < foldRadius (blockOf n) := by
          have := hn.2; dsimp only [pA] at this; omega
        have hpart := partner_left_block hj2 hℓ
        have hj1 : blockOf n - 1 + 1 = blockOf n := by omega
        have hra := foldRadius_le_blockStart (blockOf n)
        dsimp only
        rw [hpart.1, hj1]
        have hℓ' : blockStart (blockOf n) - 1 -
            (blockStart (blockOf n) - 1 - (n - blockStart (blockOf n))) =
            n - blockStart (blockOf n) := by omega
        have hn' : blockStart (blockOf n) + (n - blockStart (blockOf n)) = n := by omega
        rw [hℓ', hn']; ring
    rw [hA_eq, ← sum_filter]
    ring
  rw [sum_sub_distrib, sub_eq_zero] at hdiff
  exact hdiff

theorem sum_unfoldOp_mul_unfoldOp (N K : ℕ) (x y : ℕ → ℝ)
    (hx : ∀ n, blockStart K - foldRadius K ≤ n → x n = 0)
    (hy : ∀ n, blockStart K - foldRadius K ≤ n → y n = 0) :
    ∑ n ∈ range (blockStart K), unfoldOp N x n * unfoldOp N y n =
      ∑ n ∈ range (blockStart K), x n * y n := by
  have hy_u : ∀ n, blockStart K - foldRadius K ≤ n → unfoldOp N y n = 0 := by
    intro n hn
    unfold unfoldOp; dsimp only
    have hK_le : K ≤ blockOf n ∨
        (blockOf n + 1 = K ∧ blockStart K - foldRadius K ≤ n) := by
      rcases lt_or_ge (blockOf n) K with hlt | hge
      · right
        have h1 : blockOf n + 1 ≤ K := hlt
        rcases eq_or_lt_of_le h1 with heq | hlt2
        · exact ⟨heq, hn⟩
        · exfalso
          have h2 : blockStart (blockOf n + 1) ≤ blockStart (K - 1) :=
            blockStart_mono (by omega)
          have h3 : blockStart K = blockStart (K - 1) + 2 ^ (K - 1) := by
            have hK1 : (K - 1) + 1 = K := by omega
            conv_lhs => rw [← hK1, blockStart_succ]
          have h4 := foldRadius_add_succ_le (K - 1)
          have hK1 : (K - 1) + 1 = K := by omega
          rw [hK1] at h4
          have h5 := lt_blockStart_succ_of_blockOf n
          omega
      · exact Or.inl hge
    split_ifs with hL hR
    · have h1 : blockStart K - foldRadius K ≤
          blockStart (blockOf n) - 1 - (n - blockStart (blockOf n)) := by
        rcases hK_le with hge | ⟨heq, _⟩
        · have hbl := blockStart_mono hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [← heq] at hL ⊢
            have : n - blockStart K < foldRadius K := by omega
            omega
          · have h2 : blockStart K ≤ blockStart (blockOf n - 1) := blockStart_mono (by omega)
            have h3 := foldRadius_le_blockStart (blockOf n)
            have h4 :
                blockStart (blockOf n) = blockStart (blockOf n - 1) + 2 ^ (blockOf n - 1) := by
              have : blockOf n - 1 + 1 = blockOf n := by omega
              conv_lhs => rw [← this, blockStart_succ]
            have h5 := foldRadius_add_succ_le (blockOf n - 1)
            have : blockOf n - 1 + 1 = blockOf n := by omega
            rw [this] at h5
            omega
        · exfalso
          have h1 := blockStart_succ (blockOf n)
          have h2 := foldRadius_add_succ_le (blockOf n)
          rw [heq] at h1 h2; omega
      rw [hy _ h1, hy _ hn]; ring
    · have h1 : blockStart K - foldRadius K ≤
          blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n) := by
        have := lt_blockStart_succ_of_blockOf n; omega
      rw [hy _ hn, hy _ h1]; ring
    · exact hy _ hn
  rw [sum_unfoldOp_mul N K x (unfoldOp N y) hx hy_u]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [foldOp_unfoldOp]

/-! ### Section 4: Wavelet coefficients, orthonormality, and completeness -/

/-- Wavelet Fourier coefficient sequence `waveletCoeff N I n := unfoldOp N (dctBlock I) n`. -/
noncomputable def waveletCoeff (N : ℕ) (I : DyadicInterval) (n : ℕ) : ℝ :=
  unfoldOp N (dctBlock I) n

theorem waveletCoeff_eq_zero_of_lt {N : ℕ} {I : DyadicInterval} {n : ℕ}
    (hn : n < blockStart I.level - foldRadius I.level) : waveletCoeff N I n = 0 := by
  unfold waveletCoeff unfoldOp; dsimp only
  have hn_not : blockOf n ≠ I.level := by
    intro h; have := blockStart_le_of_blockOf n; rw [h] at this; omega
  have h1 : dctBlock I n = 0 := dctBlock_eq_zero_of_ne_block hn_not
  split_ifs with hL hR
  · have h2 : dctBlock I (blockStart (blockOf n) - 1 - (n - blockStart (blockOf n))) = 0 := by
      refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
      have : blockStart I.level ≤ blockStart (blockOf n) - 1 - (n - blockStart (blockOf n)) := by
        rw [← heq]; exact blockStart_le_of_blockOf _
      have := blockStart_le_of_blockOf n
      omega
    rw [h1, h2]; ring
  · have h2 :
        dctBlock I (blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n)) = 0 := by
      refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
      have hℓ : blockStart (blockOf n + 1) - 1 - n < foldRadius (blockOf n + 1) := by
        have := lt_blockStart_succ_of_blockOf n; omega
      have hpart := partner_right_block hℓ
      rw [hpart.2.1] at heq
      rw [heq] at hR; omega
    rw [h1, h2]; ring
  · exact h1

theorem waveletCoeff_eq_zero_of_ge {N : ℕ} {I : DyadicInterval} {n : ℕ}
    (hn : waveletSupportEnd I.level ≤ n) : waveletCoeff N I n = 0 := by
  unfold waveletSupportEnd at hn
  unfold waveletCoeff unfoldOp; dsimp only
  have hn_not : blockOf n ≠ I.level := by
    intro h; have := lt_blockStart_succ_of_blockOf n; rw [h] at this; omega
  have h1 : dctBlock I n = 0 := dctBlock_eq_zero_of_ne_block hn_not
  split_ifs with hL hR
  · have h2 : dctBlock I (blockStart (blockOf n) - 1 - (n - blockStart (blockOf n))) = 0 := by
      refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
      have hn1 := blockStart_le_of_blockOf n
      have hj2 : 2 ≤ blockOf n := by
        by_contra h
        have : foldRadius (blockOf n) = 0 := by simp [foldRadius, show blockOf n ≤ 1 by omega]
        omega
      have hℓ : n - blockStart (blockOf n) < foldRadius (blockOf n) := by omega
      have hpart := partner_left_block hj2 hℓ
      rw [hpart.1] at heq
      have : blockOf n = I.level + 1 := by omega
      rw [this] at hL; omega
    rw [h1, h2]; ring
  · have h2 :
        dctBlock I (blockStart (blockOf n + 1) + (blockStart (blockOf n + 1) - 1 - n)) = 0 := by
      refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
      have hℓ : blockStart (blockOf n + 1) - 1 - n < foldRadius (blockOf n + 1) := by
        have := lt_blockStart_succ_of_blockOf n; omega
      have hpart := partner_right_block hℓ
      rw [hpart.2.1] at heq
      have := lt_blockStart_succ_of_blockOf n
      have := blockStart_mono (show blockOf n + 1 ≤ I.level + 1 by omega)
      omega
    rw [h1, h2]; ring
  · exact h1

/-- Exact $\ell^2(\mathbb{N})$ orthonormality of `waveletCoeff N I`. -/
theorem waveletCoeff_orthonormal (N : ℕ) (I J : DyadicInterval) {M : ℕ}
    (hM : waveletSupportEnd (max I.level J.level) ≤ M) :
    ∑ n ∈ range M, waveletCoeff N I n * waveletCoeff N J n = if I = J then 1 else 0 := by
  set K := max I.level J.level + 2
  have hM_sub : waveletSupportEnd (max I.level J.level) ≤ blockStart K :=
    waveletSupportEnd_le_blockStart_add_two (max I.level J.level)
  have hsum_eq :
      ∑ n ∈ range M, waveletCoeff N I n * waveletCoeff N J n =
      ∑ n ∈ range (blockStart K), waveletCoeff N I n * waveletCoeff N J n := by
    have hzero : ∀ n, waveletSupportEnd (max I.level J.level) ≤ n →
        waveletCoeff N I n * waveletCoeff N J n = 0 := by
      intro n hn
      have hI : waveletSupportEnd I.level ≤ n :=
        (waveletSupportEnd_mono (le_max_left _ _)).trans hn
      rw [waveletCoeff_eq_zero_of_ge hI, zero_mul]
    rcases le_total M (blockStart K) with hle | hle
    · exact sum_subset (range_mono hle) fun n _ hnot ↦
        hzero n (le_trans hM (not_lt.mp (by simpa [mem_range] using hnot)))
    · symm
      exact sum_subset (range_mono hle) fun n _ hnot ↦
        hzero n (le_trans hM_sub (not_lt.mp (by simpa [mem_range] using hnot)))
  rw [hsum_eq]
  have hvan : ∀ Q : DyadicInterval, Q.level ≤ max I.level J.level →
      ∀ n, blockStart K - foldRadius K ≤ n → dctBlock Q n = 0 := by
    intro Q hQ n hn
    refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
    have h1 := lt_blockStart_succ_of_blockOf n
    rw [heq] at h1
    have h2 : blockStart (Q.level + 1) ≤ blockStart (K - 1) := blockStart_mono (by omega)
    have h3 : blockStart K = blockStart (K - 1) + 2 ^ (K - 1) := by
      have : K - 1 + 1 = K := by omega
      conv_lhs => rw [← this, blockStart_succ]
    have h4 := foldRadius_add_succ_le (K - 1)
    have : K - 1 + 1 = K := by omega
    rw [this] at h4; omega
  simp only [waveletCoeff]
  rw [sum_unfoldOp_mul_unfoldOp N K (dctBlock I) (dctBlock J)
    (hvan I (le_max_left _ _)) (hvan J (le_max_right _ _))]
  exact dctBlock_orthonormal (blockStart_mono (by omega))

/-- Exact completeness of `waveletCoeff N I` on `ℕ`. -/
theorem waveletCoeff_complete (N : ℕ) {K n m : ℕ} (hK : blockOf n + 1 ≤ K) :
    ∑ I ∈ dyadicIntervalsUpTo K, waveletCoeff N I n * waveletCoeff N I m =
      if n = m then 1 else 0 := by
  let δ : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
  -- Expand `foldOp N δ` in `dctBlock` and apply `unfoldOp N`.
  have hfold_supp : ∀ k, blockStart (K + 1) ≤ k → foldOp N δ k = 0 := by
    intro k hk
    have hbl_k : K + 1 ≤ blockOf k := by
      by_contra h
      have h1 := lt_blockStart_succ_of_blockOf k
      have h2 := blockStart_mono (show blockOf k + 1 ≤ K + 1 by omega)
      omega
    have hkn : k ≠ n := by
      have := lt_blockStart_succ_of_blockOf n
      have := blockStart_mono (show blockOf n + 1 ≤ K + 1 by omega)
      omega
    unfold foldOp; dsimp only
    split_ifs with hL hR
    · have hpn : blockStart (blockOf k) - 1 - (k - blockStart (blockOf k)) ≠ n := by
        have hj2 : 2 ≤ blockOf k := by omega
        have hℓ : k - blockStart (blockOf k) < foldRadius (blockOf k) := by
          have := blockStart_le_of_blockOf k; omega
        have hpart := partner_left_block hj2 hℓ
        intro heq; rw [heq] at hpart
        have : blockOf n = blockOf k - 1 := hpart.1; omega
      simp [δ, hkn, hpn]
    · have hpn : blockStart (blockOf k + 1) + (blockStart (blockOf k + 1) - 1 - k) ≠ n := by
        have := lt_blockStart_succ_of_blockOf n
        have := blockStart_mono (show blockOf n + 1 ≤ blockOf k + 1 by omega)
        omega
      simp [δ, hkn, hpn]
    · simp [δ, hkn]
  have hrecon : ∀ k, foldOp N δ k =
      ∑ I ∈ dyadicIntervalsUpTo K, waveletCoeff N I n * dctBlock I k := by
    intro k
    have hinner : ∀ I ∈ dyadicIntervalsUpTo K,
        waveletCoeff N I n =
          ∑ r ∈ range (blockStart (K + 2)), dctBlock I r * foldOp N δ r := by
      intro I hI
      have hI_lv : I.level ≤ K := mem_dyadicIntervalsUpTo_iff.mp hI
      have h1 : waveletCoeff N I n =
          ∑ r ∈ range (blockStart (K + 2)), unfoldOp N (dctBlock I) r * δ r := by
        have hn_lt : n < blockStart (K + 2) := lt_of_lt_of_le (lt_blockStart_succ_of_blockOf n)
          (blockStart_mono (by omega))
        rw [sum_eq_single n (fun r _ hne ↦ by simp [δ, hne])
          (fun hnot ↦ by simp [mem_range, hn_lt] at hnot)]
        simp [δ, waveletCoeff]
      rw [h1]
      refine sum_unfoldOp_mul N (K + 2) (dctBlock I) δ ?_ ?_
      · intro r hr
        refine dctBlock_eq_zero_of_ne_block fun heq ↦ ?_
        have hlt := lt_blockStart_succ_of_blockOf r; rw [heq] at hlt
        have h2 : blockStart (I.level + 1) ≤ blockStart (K + 1) := blockStart_mono (by omega)
        have h3 := blockStart_succ (K + 1)
        have h4 := foldRadius_add_succ_le (K + 1)
        have hK2 : K + 2 = (K + 1) + 1 := rfl
        rw [hK2] at hr; omega
      · intro r hr
        have hne : r ≠ n := by
          have hlt := lt_blockStart_succ_of_blockOf n
          have h2 : blockStart (blockOf n + 1) ≤ blockStart (K + 1) := blockStart_mono (by omega)
          have h3 := blockStart_succ (K + 1)
          have h4 := foldRadius_add_succ_le (K + 1)
          have hK2 : K + 2 = (K + 1) + 1 := rfl
          rw [hK2] at hr; omega
        simp [δ, hne]
    by_cases hk : blockOf k ≤ K
    · rw [sum_congr rfl fun I hI ↦ by rw [hinner I hI]]
      simp_rw [sum_mul]
      rw [sum_comm]
      have hk_lt : k < blockStart (K + 2) := lt_of_lt_of_le (lt_blockStart_succ_of_blockOf k)
        (blockStart_mono (by omega))
      have hsum_k : ∀ r ∈ range (blockStart (K + 2)),
          ∑ I ∈ dyadicIntervalsUpTo K, dctBlock I r * foldOp N δ r * dctBlock I k =
            if r = k then foldOp N δ r else 0 := by
        intro r _
        have hfac :
            ∑ I ∈ dyadicIntervalsUpTo K, dctBlock I r * foldOp N δ r * dctBlock I k =
              foldOp N δ r * ∑ I ∈ dyadicIntervalsUpTo K, dctBlock I k * dctBlock I r := by
          rw [mul_sum]; refine sum_congr rfl fun I _ ↦ by ring
        rw [hfac, dctBlock_complete hk]
        split_ifs with h1 h2 h2
        · rw [mul_one]
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · rw [mul_zero]
      rw [sum_congr rfl hsum_k, sum_ite_eq' _ k]
      simp [mem_range, hk_lt]
    · have hge : blockStart (K + 1) ≤ k := by
        have := blockStart_le_of_blockOf k
        have := blockStart_mono (show K + 1 ≤ blockOf k by omega); omega
      rw [hfold_supp k hge]
      symm; refine sum_eq_zero fun I hI ↦ ?_
      have hI_lv : I.level ≤ K := mem_dyadicIntervalsUpTo_iff.mp hI
      rw [dctBlock_eq_zero_of_ne_block (by omega), mul_zero]
  have happly := congrArg (fun f ↦ unfoldOp N f m) (funext hrecon)
  rw [unfoldOp_foldOp, unfoldOp_sum] at happly
  have hsimp :
      ∑ I ∈ dyadicIntervalsUpTo K, unfoldOp N (fun k ↦ waveletCoeff N I n * dctBlock I k) m =
        ∑ I ∈ dyadicIntervalsUpTo K, waveletCoeff N I n * waveletCoeff N I m := by
    refine sum_congr rfl fun I _ ↦ ?_
    rw [unfoldOp_const_mul]; rfl
  rw [hsimp] at happly
  rw [← happly]; simp [δ, eq_comm]

/-! ### Section 5: Smooth frequency bell `bell` and product representation -/

/-- Smooth frequency bell for level `j ≥ 2`. -/
noncomputable def bell (N j : ℕ) (x : ℝ) : ℝ :=
  betaRamp N ((x - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
      (2 * (foldRadius j : ℝ))) *
    betaRamp N (1 - (x - (blockStart (j + 1) : ℝ) + (foldRadius (j + 1) : ℝ) + 1 / 2) /
      (2 * (foldRadius (j + 1) : ℝ)))

theorem bell_eq_zero_of_le {N j : ℕ} (hj : 2 ≤ j) {x : ℝ}
    (hx : x ≤ 3 / 8 * (2 ^ j : ℝ)) : bell N j x = 0 := by
  have hs : (4 : ℝ) ≤ (2 ^ j : ℝ) := by
    have : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
    exact_mod_cast this
  have ha : (blockStart j : ℝ) = (2 ^ j : ℝ) - 1 := by
    rw [blockStart_eq_pow_sub_one]; have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ two_pos
    rw [Nat.cast_sub this]; simp
  have hr : (foldRadius j : ℝ) = (2 ^ j : ℝ) / 4 := by
    rw [foldRadius_eq_of_ge_two hj]
    have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpowR : (2 ^ j : ℝ) = 4 * ((2 ^ (j - 2) : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith
  unfold bell
  have harg : (x - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
      (2 * (foldRadius j : ℝ)) ≤ 0 := by
    rw [ha, hr]
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  rw [betaRamp_eq_zero harg, zero_mul]

theorem bell_eq_zero_of_ge {N j : ℕ} (hj : 2 ≤ j) {x : ℝ}
    (hx : 5 / 2 * (2 ^ j : ℝ) ≤ x) : bell N j x = 0 := by
  have hs : (4 : ℝ) ≤ (2 ^ j : ℝ) := by
    have : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
    exact_mod_cast this
  have ha1 : (blockStart (j + 1) : ℝ) = 2 * (2 ^ j : ℝ) - 1 := by
    rw [blockStart_eq_pow_sub_one]; have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ two_pos
    rw [Nat.cast_sub this, pow_succ]; push_cast; ring
  have hr1 : (foldRadius (j + 1) : ℝ) = (2 ^ j : ℝ) / 2 := by
    rw [foldRadius_eq_of_ge_two (by omega)]
    have hpow : 2 ^ j = 2 * 2 ^ (j + 1 - 2) := by
      have : j = (j + 1 - 2) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpowR : (2 ^ j : ℝ) = 2 * ((2 ^ (j + 1 - 2) : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith
  unfold bell
  have harg : 1 - (x - (blockStart (j + 1) : ℝ) + (foldRadius (j + 1) : ℝ) + 1 / 2) /
      (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 := by
    rw [ha1, hr1]
    have hpos : (0 : ℝ) < 2 * ((2 ^ j : ℝ) / 2) := by linarith
    rw [sub_nonpos, le_div_iff₀ hpos]; linarith
  rw [betaRamp_eq_zero harg, mul_zero]

/-- For `I.level ≥ 2`, `waveletCoeff N I n` equals `bell N I.level n * dct4Z ...` for ALL `n`. -/
theorem waveletCoeff_eq_bell_mul_dct4Z {N : ℕ} {I : DyadicInterval}
    (hI : 2 ≤ I.level) (n : ℕ) :
    waveletCoeff N I n =
      bell N I.level (n : ℝ) *
        dct4Z (2 ^ I.level) I.pos.1 ((n : ℤ) - (blockStart I.level : ℤ)) := by
  set j := I.level with hj_def
  have hrj : 0 < foldRadius j := foldRadius_pos_of_ge_two hI
  have hrj1 : 0 < foldRadius (j + 1) := foldRadius_pos_of_ge_two (by omega)
  have hrjR : (0 : ℝ) < (foldRadius j : ℝ) := Nat.cast_pos.mpr hrj
  have hrj1R : (0 : ℝ) < (foldRadius (j + 1) : ℝ) := Nat.cast_pos.mpr hrj1
  have hsum_r := foldRadius_add_succ_le j
  have hsucc := blockStart_succ j
  have hle_a := foldRadius_le_blockStart j
  by_cases hlt : n < blockStart j - foldRadius j
  · rw [waveletCoeff_eq_zero_of_lt hlt]
    unfold bell
    have harg : ((n : ℝ) - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
        (2 * (foldRadius j : ℝ)) ≤ 0 := by
      have hnle : (n : ℝ) + 1 ≤ (blockStart j : ℝ) - (foldRadius j : ℝ) := by
        have h : n + 1 ≤ blockStart j - foldRadius j := by omega
        have hsub : ((blockStart j - foldRadius j : ℕ) : ℝ) =
            (blockStart j : ℝ) - (foldRadius j : ℝ) := Nat.cast_sub hle_a
        have hR : ((n + 1 : ℕ) : ℝ) ≤ ((blockStart j - foldRadius j : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hR; linarith
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    rw [betaRamp_eq_zero harg, zero_mul, zero_mul]
  · by_cases hge : waveletSupportEnd j ≤ n
    · rw [waveletCoeff_eq_zero_of_ge hge]
      unfold waveletSupportEnd at hge
      unfold bell
      have harg : 1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
          (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 := by
        have hnge : (blockStart (j + 1) : ℝ) + (foldRadius (j + 1) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hge
        rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
      rw [betaRamp_eq_zero harg, mul_zero, zero_mul]
    · push Not at hlt hge
      unfold waveletSupportEnd at hge
      -- 5 regions inside `[a_j - r_j, a_{j+1} + r_{j+1})`:
      by_cases h1 : n < blockStart j
      · -- Region 1: `[a_j - r_j, a_j)`
        set ℓ := blockStart j - 1 - n
        have hℓ : ℓ < foldRadius j := by omega
        have hpart := partner_left_block hI hℓ
        have hn_eq : blockStart j - 1 - ℓ = n := by omega
        rw [hn_eq] at hpart
        have hwc : waveletCoeff N I n = foldCos N j ℓ * dctBlock I (blockStart j + ℓ) := by
          unfold waveletCoeff unfoldOp; dsimp only
          simp only [hpart.1, hpart.2.1, hpart.2.2, ↓reduceIte]
          have hj1 : j - 1 + 1 = j := by omega
          simp only [hj1, show blockStart j - 1 - n = ℓ from rfl]
          have hne : blockOf n ≠ I.level := by rw [hpart.1]; omega
          rw [dctBlock_eq_zero_of_ne_block hne, mul_zero, zero_add]
        have hdct : dctBlock I (blockStart j + ℓ) =
            dct4Z (2 ^ j) I.pos.1 ((n : ℤ) - (blockStart j : ℤ)) := by
          have hmem : blockStart j ≤ blockStart j + ℓ ∧
              blockStart j + ℓ < blockStart (j + 1) := by omega
          simp only [dctBlock, ← hj_def, hmem, and_self, ↓reduceIte]
          rw [← dct4Z_even]
          congr 1; omega
        have hright1 : 1 ≤ 1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
            (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) := by
          have hltR : (n : ℝ) + 1 ≤
              (blockStart (j + 1) : ℝ) - (foldRadius (j + 1) : ℝ) := by
            have hle1 : foldRadius (j + 1) ≤ blockStart (j + 1) :=
              foldRadius_le_blockStart (j + 1)
            have hnat : n + 1 ≤ blockStart (j + 1) - foldRadius (j + 1) := by omega
            have hR : ((n + 1 : ℕ) : ℝ) ≤
                ((blockStart (j + 1) - foldRadius (j + 1) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_sub hle1] at hR; push_cast at hR; linarith
          have hneg : ((n : ℝ) - (blockStart (j + 1) : ℝ) +
              (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith
        have hleft_eq :
            ((n : ℝ) - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
              (2 * (foldRadius j : ℝ)) =
            ((foldRadius j : ℝ) - (ℓ : ℝ) - 1 / 2) / (2 * (foldRadius j : ℝ)) := by
          have hℓR : (ℓ : ℝ) = (blockStart j : ℝ) - 1 - (n : ℝ) := by
            have : ℓ + 1 + n = blockStart j := by omega
            have hR : ((ℓ + 1 + n : ℕ) : ℝ) = (blockStart j : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          rw [hℓR]; ring
        rw [hwc, hdct]; unfold bell foldCos
        rw [betaRamp_eq_one hright1, mul_one, hleft_eq]
      · by_cases h2 : n < blockStart j + foldRadius j
        · -- Region 2: `[a_j, a_j + r_j)`
          have hbl : blockOf n = j := blockOf_eq_of_mem (by omega) (by omega)
          set ℓ := n - blockStart j
          have hwc : waveletCoeff N I n = foldRamp N j ℓ * dctBlock I n := by
            unfold waveletCoeff unfoldOp; dsimp only
            simp only [hbl, h2, ↓reduceIte]
            have hpart := partner_left_block hI (by omega : ℓ < foldRadius j)
            have hne : blockOf (blockStart j - 1 - ℓ) ≠ I.level := by rw [hpart.1]; omega
            rw [dctBlock_eq_zero_of_ne_block hne, mul_zero, zero_add]
          have hdct : dctBlock I n =
              dct4Z (2 ^ j) I.pos.1 ((n : ℤ) - (blockStart j : ℤ)) := by
            have hmem : blockStart j ≤ n ∧ n < blockStart (j + 1) := by omega
            simp only [dctBlock, ← hj_def, hmem, and_self, ↓reduceIte]
          have hright1 : 1 ≤ 1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
              (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) := by
            have hle1 : foldRadius (j + 1) ≤ blockStart (j + 1) :=
              foldRadius_le_blockStart (j + 1)
            have hnat : n + 1 ≤ blockStart (j + 1) - foldRadius (j + 1) := by omega
            have hR : ((n + 1 : ℕ) : ℝ) ≤
                ((blockStart (j + 1) - foldRadius (j + 1) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_sub hle1] at hR; push_cast at hR
            have hneg : ((n : ℝ) - (blockStart (j + 1) : ℝ) +
                (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            linarith
          have hleft_eq :
              ((n : ℝ) - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
                (2 * (foldRadius j : ℝ)) =
              ((ℓ : ℝ) + (foldRadius j : ℝ) + 1 / 2) / (2 * (foldRadius j : ℝ)) := by
            have hℓR : (ℓ : ℝ) = (n : ℝ) - (blockStart j : ℝ) := Nat.cast_sub (by omega)
            rw [hℓR]
          rw [hwc, hdct]; unfold bell foldRamp
          rw [betaRamp_eq_one hright1, mul_one, hleft_eq]
        · by_cases h3 : n < blockStart (j + 1) - foldRadius (j + 1)
          · -- Region 3: interior `[a_j + r_j, a_{j+1} - r_{j+1})`
            have hbl : blockOf n = j := blockOf_eq_of_mem (by omega) (by omega)
            have hwc : waveletCoeff N I n = dctBlock I n := by
              unfold waveletCoeff unfoldOp; dsimp only
              simp only [hbl, h2, not_le.mpr h3, ↓reduceIte]
            have hdct : dctBlock I n =
                dct4Z (2 ^ j) I.pos.1 ((n : ℤ) - (blockStart j : ℤ)) := by
              have hmem : blockStart j ≤ n ∧ n < blockStart (j + 1) := by omega
              simp only [dctBlock, ← hj_def, hmem, and_self, ↓reduceIte]
            have hleft1 : 1 ≤ ((n : ℝ) - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
                (2 * (foldRadius j : ℝ)) := by
              have hR : (blockStart j : ℝ) + (foldRadius j : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (show blockStart j + foldRadius j ≤ n by omega)
              rw [le_div_iff₀ (by positivity)]; linarith
            have hright1 : 1 ≤ 1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
                (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) := by
              have hle1 : foldRadius (j + 1) ≤ blockStart (j + 1) :=
                foldRadius_le_blockStart (j + 1)
              have hnat : n + 1 ≤ blockStart (j + 1) - foldRadius (j + 1) := by omega
              have hR : ((n + 1 : ℕ) : ℝ) ≤
                  ((blockStart (j + 1) - foldRadius (j + 1) : ℕ) : ℝ) := by
                exact_mod_cast hnat
              rw [Nat.cast_sub hle1] at hR; push_cast at hR
              have hneg : ((n : ℝ) - (blockStart (j + 1) : ℝ) +
                  (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              linarith
            rw [hwc, hdct]; unfold bell
            rw [betaRamp_eq_one hleft1, betaRamp_eq_one hright1, one_mul, one_mul]
          · by_cases h4 : n < blockStart (j + 1)
            · -- Region 4: `[a_{j+1} - r_{j+1}, a_{j+1})`
              have hbl : blockOf n = j := blockOf_eq_of_mem (by omega) h4
              set ℓ := blockStart (j + 1) - 1 - n
              have hℓ : ℓ < foldRadius (j + 1) := by omega
              have hpart := partner_right_block hℓ
              have hwc : waveletCoeff N I n = foldRamp N (j + 1) ℓ * dctBlock I n := by
                unfold waveletCoeff unfoldOp; dsimp only
                simp only [hbl, h2, not_lt.mp h3, ↓reduceIte]
                have hne : blockOf (blockStart (j + 1) + ℓ) ≠ I.level := by
                  rw [hpart.2.1]; omega
                rw [dctBlock_eq_zero_of_ne_block hne, mul_zero, add_zero]
              have hdct : dctBlock I n =
                  dct4Z (2 ^ j) I.pos.1 ((n : ℤ) - (blockStart j : ℤ)) := by
                have hmem : blockStart j ≤ n ∧ n < blockStart (j + 1) := by omega
                simp only [dctBlock, ← hj_def, hmem, and_self, ↓reduceIte]
              have hleft1 : 1 ≤ ((n : ℝ) - (blockStart j : ℝ) +
                  (foldRadius j : ℝ) + 1 / 2) / (2 * (foldRadius j : ℝ)) := by
                have hR : (blockStart j : ℝ) + (foldRadius j : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (show blockStart j + foldRadius j ≤ n by omega)
                rw [le_div_iff₀ (by positivity)]; linarith
              have hright_eq :
                  1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
                      (foldRadius (j + 1) : ℝ) + 1 / 2) /
                    (2 * (foldRadius (j + 1) : ℝ)) =
                  ((ℓ : ℝ) + (foldRadius (j + 1) : ℝ) + 1 / 2) /
                    (2 * (foldRadius (j + 1) : ℝ)) := by
                have hℓR : (ℓ : ℝ) = (blockStart (j + 1) : ℝ) - 1 - (n : ℝ) := by
                  have : ℓ + 1 + n = blockStart (j + 1) := by omega
                  have hR : ((ℓ + 1 + n : ℕ) : ℝ) = (blockStart (j + 1) : ℝ) := by
                    exact_mod_cast this
                  push_cast at hR; linarith
                rw [hℓR]; field_simp [hrj1R.ne']; ring
              rw [hwc, hdct]; unfold bell foldRamp
              rw [betaRamp_eq_one hleft1, one_mul, hright_eq]
            · -- Region 5: `[a_{j+1}, a_{j+1} + r_{j+1})`
              set ℓ := n - blockStart (j + 1)
              have hℓ : ℓ < foldRadius (j + 1) := by omega
              have hpart := partner_right_block hℓ
              have hn_eq : blockStart (j + 1) + ℓ = n := by omega
              rw [hn_eq] at hpart
              have hwc : waveletCoeff N I n =
                  -foldCos N (j + 1) ℓ * dctBlock I (blockStart (j + 1) - 1 - ℓ) := by
                unfold waveletCoeff unfoldOp; dsimp only
                simp only [hpart.2.1, hpart.2.2, ↓reduceIte]
                have hne : blockOf n ≠ I.level := by rw [hpart.2.1]; omega
                rw [dctBlock_eq_zero_of_ne_block hne, mul_zero, add_zero]
              have hdct : -dctBlock I (blockStart (j + 1) - 1 - ℓ) =
                  dct4Z (2 ^ j) I.pos.1 ((n : ℤ) - (blockStart j : ℤ)) := by
                have hmem : blockStart j ≤ blockStart (j + 1) - 1 - ℓ ∧
                    blockStart (j + 1) - 1 - ℓ < blockStart (j + 1) := by omega
                simp only [dctBlock, ← hj_def, hmem, and_self, ↓reduceIte]
                have hodd := dct4Z_odd (L := 2 ^ j) (by positivity) I.pos.1
                  ((n : ℤ) - (blockStart j : ℤ))
                have hidx : 2 * ((2 ^ j : ℕ) : ℤ) - 1 - ((n : ℤ) - (blockStart j : ℤ)) =
                    ((blockStart (j + 1) - 1 - ℓ : ℕ) : ℤ) - (blockStart j : ℤ) := by
                  have : blockStart (j + 1) = blockStart j + 2 ^ j := hsucc
                  omega
                rw [hidx] at hodd
                linarith
              have hleft1 : 1 ≤ ((n : ℝ) - (blockStart j : ℝ) +
                  (foldRadius j : ℝ) + 1 / 2) / (2 * (foldRadius j : ℝ)) := by
                have hR : (blockStart j : ℝ) + (foldRadius j : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (show blockStart j + foldRadius j ≤ n by omega)
                rw [le_div_iff₀ (by positivity)]; linarith
              have hright_eq :
                  1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
                      (foldRadius (j + 1) : ℝ) + 1 / 2) /
                    (2 * (foldRadius (j + 1) : ℝ)) =
                  ((foldRadius (j + 1) : ℝ) - (ℓ : ℝ) - 1 / 2) /
                    (2 * (foldRadius (j + 1) : ℝ)) := by
                have hℓR : (ℓ : ℝ) = (n : ℝ) - (blockStart (j + 1) : ℝ) :=
                  Nat.cast_sub (by omega)
                rw [hℓR]; field_simp [hrj1R.ne']; ring
              rw [hwc,
                show -foldCos N (j + 1) ℓ * dctBlock I (blockStart (j + 1) - 1 - ℓ) =
                  foldCos N (j + 1) ℓ * (-dctBlock I (blockStart (j + 1) - 1 - ℓ)) by ring,
                hdct]
              unfold bell foldCos
              rw [betaRamp_eq_one hleft1, one_mul, hright_eq]


theorem waveletSupportEnd_def (j : ℕ) :
    waveletSupportEnd j = blockStart (j + 1) + foldRadius (j + 1) := rfl

theorem blockStart_succ_le_waveletSupportEnd (j : ℕ) :
    blockStart (j + 1) ≤ waveletSupportEnd j := Nat.le_add_right _ _

theorem waveletSupportEnd_le_three_mul {j : ℕ} (hj : 2 ≤ j) :
    (waveletSupportEnd j : ℝ) ≤ 3 * (2 ^ j : ℝ) := by
  unfold waveletSupportEnd
  rw [blockStart_eq_pow_sub_one, foldRadius_eq_of_ge_two (by omega)]
  have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have h2 : 2 ^ (j + 1 - 2) ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
  have hnat : 2 ^ (j + 1) - 1 + 2 ^ (j + 1 - 2) ≤ 3 * 2 ^ j := by omega
  exact_mod_cast hnat

theorem dct4Z_def (L k : ℕ) (m : ℤ) :
    dct4Z L k m =
      Real.sqrt (2 / (L : ℝ)) *
        Real.cos (π / (L : ℝ) * ((k : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) :=
  rfl

theorem bell_def (N j : ℕ) (x : ℝ) :
    bell N j x =
      betaRamp N ((x - (blockStart j : ℝ) + (foldRadius j : ℝ) + 1 / 2) /
          (2 * (foldRadius j : ℝ))) *
        betaRamp N (1 - (x - (blockStart (j + 1) : ℝ) + (foldRadius (j + 1) : ℝ) + 1 / 2) /
          (2 * (foldRadius (j + 1) : ℝ))) := rfl

theorem bell_eq_zero_of_ge_supportEnd {N j : ℕ} (hj : 2 ≤ j) {n : ℤ}
    (hn : (waveletSupportEnd j : ℤ) ≤ n) : bell N j (n : ℝ) = 0 := by
  unfold waveletSupportEnd at hn
  unfold bell
  have hr1 : 0 < (foldRadius (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (foldRadius_pos_of_ge_two (by omega))
  have hnge : (blockStart (j + 1) : ℝ) + (foldRadius (j + 1) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have harg : 1 - ((n : ℝ) - (blockStart (j + 1) : ℝ) +
      (foldRadius (j + 1) : ℝ) + 1 / 2) / (2 * (foldRadius (j + 1) : ℝ)) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
  rw [betaRamp_eq_zero harg, mul_zero]

end PolydiscWavelet
