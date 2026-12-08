/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.RankSum.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Canonical Tie Patterns and Unconditional Rank-Sum Mixtures

Canonical MSB-first tie-pattern bijection, canonical rank equivalence for arbitrary finite tuples
`Fin N → ℝ`, and unconditional tie-pattern mixture probabilities building on
`PaperLib.Statistics.Nonparametric.RankSum.Basic`.

## Main definitions

- `ProbabilityTheory.patternToNat`, `ProbabilityTheory.natToPattern`,
  `ProbabilityTheory.patternEquivFin`: MSB-first encoding/decoding bijection
  `(Fin m → Bool) ≃ Fin (2 ^ m)`.
- `ProbabilityTheory.patternOfFin`, `ProbabilityTheory.patternOfTuple`: tie-pattern extraction
  from indices in `Fin (2 ^ (N - 1))` and real tuples `x : Fin N → ℝ`.
- `ProbabilityTheory.canonicalSampleOfPattern`, `ProbabilityTheory.canonicalRankTwoOfPattern`,
  `ProbabilityTheory.canonicalRankOfPattern`: canonical monotone sample and doubled/real midrank
  vectors realizing a given tie pattern.
- `ProbabilityTheory.unconditionalRankSumProb`: unconditional mixture of conditional null
  rank-sum probabilities over all `2 ^ (N - 1)` tie patterns.

## Main results

- `ProbabilityTheory.patternToNat_lt`, `ProbabilityTheory.patternToNat_natToPattern`,
  `ProbabilityTheory.patternEquivFin_apply_val`, `ProbabilityTheory.patternEquivFin_symm_apply`:
  bounds and inverse properties of the MSB-first tie-pattern encoding.
- `ProbabilityTheory.midrankTwo_sort_eq_canonicalRankTwoOfPattern`,
  `ProbabilityTheory.midrank_sort_eq_canonicalRankOfPattern`,
  `ProbabilityTheory.nullRankSumProb_eq_canonicalRankOfPattern`: invariance of sorted midranks
  and conditional null rank-sum distributions under tie-pattern equivalence.
- `ProbabilityTheory.unconditionalRankSumProb_nonneg`,
  `ProbabilityTheory.sum_range_unconditionalRankSumProb`,
  `ProbabilityTheory.sum_range_unconditionalRankSumProb_eq_one`,
  `ProbabilityTheory.unconditionalRankSumProb_single_pattern`: nonnegativity, normalization, and
  Dirac specialization for unconditional tie-pattern mixtures.
- `ProbabilityTheory.canonicalRankOfPattern_const_false`,
  `ProbabilityTheory.canonicalRankOfPattern_const_true`: closed-form canonical midranks for the
  all-ties and untied patterns of arbitrary length `N`.

## References

- J. Hájek, Z. Šidák, and P. K. Sen, *Theory of Rank Tests*, 2nd ed., Academic Press /
  Elsevier, 1999, `doi:10.1016/b978-0-12-642350-1.x5017-6`, `ISBN 0-12-642350-4`,
  Zbl `0944.62045`.
- H. B. Mann and D. R. Whitney, *On a test of whether one of two random variables is
  stochastically larger than the other*, Ann. Math. Statist. **18** (1947), no. 1, 50–60,
  `doi:10.1214/aoms/1177730491`.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, New York,
  2004, `doi:10.1007/978-0-387-21736-9`, `ISBN 0-387-40272-1`, Zbl `1053.62005`.

## Tags

tie pattern, midrank, rank-sum test, Wilcoxon, Mann–Whitney
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Canonical tie patterns and unconditional rank-sum mixtures -/

section TiePatterns

/-- MSB-first binary encoding of a tie pattern `b : Fin m → Bool` into `ℕ`. -/
@[expose]
def patternToNat : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, b => (if b 0 then 2 ^ m else 0) + patternToNat (fun j : Fin m ↦ b j.succ)

/-- Decoding of `k : ℕ` into an `m`-bit MSB-first tie pattern `Fin m → Bool`. -/
@[expose]
def natToPattern : (m : ℕ) → ℕ → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, k => fun i ↦ Fin.cases (Nat.testBit k m) (fun j ↦ natToPattern m k j) i

/-- Every `m`-bit MSB-first pattern encodes to a natural number strictly below `2 ^ m`. -/
theorem patternToNat_lt : ∀ {m : ℕ} (b : Fin m → Bool), patternToNat b < 2 ^ m
  | 0, _ => by simp [patternToNat]
  | m + 1, b => by
    have ih := patternToNat_lt (fun j : Fin m ↦ b j.succ)
    rw [patternToNat, pow_succ']
    split_ifs <;> omega

private lemma natToPattern_mod : ∀ (m k : ℕ), natToPattern m (k % 2 ^ m) = natToPattern m k
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, k => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToPattern, Fin.cases_zero, Nat.testBit_eq_decide_div_mod_eq]
      rw [pow_succ 2 m, Nat.mod_mul_right_div_self, Nat.mod_mod]
    · intro j
      change natToPattern m (k % 2 ^ (m + 1)) j = natToPattern m k j
      rw [← natToPattern_mod m (k % 2 ^ (m + 1)),
        Nat.mod_mod_of_dvd k ⟨2, pow_succ 2 m⟩, natToPattern_mod]

/-- Encoding the `m`-bit MSB-first decoding of `k < 2 ^ m` recovers `k`. -/
theorem patternToNat_natToPattern :
    ∀ {m : ℕ} {k : ℕ}, k < 2 ^ m → patternToNat (natToPattern m k) = k
  | 0, k, hk => by rw [pow_zero] at hk; simp [patternToNat]; omega
  | m + 1, k, hk => by
    -- Step 1: Decode the lower `m` bits inductively via `k % 2 ^ m`.
    rw [patternToNat]
    have htail : (fun j : Fin m ↦ natToPattern (m + 1) k j.succ) = natToPattern m (k % 2 ^ m) :=
      (natToPattern_mod m k).symm
    rw [htail, patternToNat_natToPattern (Nat.mod_lt k (Nat.two_pow_pos m))]
    -- Step 2: Reassemble the leading bit `k / 2 ^ m ∈ {0, 1}` with `k % 2 ^ m`.
    have hdiv : k / 2 ^ m < 2 := by
      rw [pow_succ'] at hk
      exact Nat.div_lt_of_lt_mul (by linarith)
    have htb : Nat.testBit k m = decide (k / 2 ^ m = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hdiv]
    change (if Nat.testBit k m = true then 2 ^ m else 0) + k % 2 ^ m = k
    rw [htb]
    have hlt2 : k / 2 ^ m = 0 ∨ k / 2 ^ m = 1 := by
      generalize k / 2 ^ m = q at hdiv
      omega
    rcases hlt2 with h0 | h1
    · have hlt : k < 2 ^ m := Nat.lt_of_div_eq_zero (Nat.two_pow_pos m) h0
      rw [h0]
      simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt hlt
    · have hdm : 2 ^ m * (k / 2 ^ m) + k % 2 ^ m = k := Nat.div_add_mod k (2 ^ m)
      rw [h1] at hdm ⊢
      simp only [decide_true, ↓reduceIte, mul_one] at hdm ⊢
      exact hdm

/-- Canonical MSB-first bijection `(Fin m → Bool) ≃ Fin (2 ^ m)`. -/
@[expose]
def patternEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  let f : Fin (2 ^ m) → (Fin m → Bool) := fun k ↦ natToPattern m k.1
  let g : (Fin m → Bool) → Fin (2 ^ m) := fun b ↦ ⟨patternToNat b, patternToNat_lt b⟩
  have hgf : ∀ k : Fin (2 ^ m), g (f k) = k := fun k ↦ Fin.ext (patternToNat_natToPattern k.2)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun k₁ k₂ h ↦ by simpa [hgf] using congrArg g h, by simp⟩
  { toFun := g, invFun := f,
    left_inv := fun b ↦ by obtain ⟨k, rfl⟩ := hf_bij.2 b; rw [hgf],
    right_inv := hgf }

/-- Unfolding formula for `ProbabilityTheory.patternEquivFin` applied to `b`. -/
@[simp, grind =]
theorem patternEquivFin_apply_val (m : ℕ) (b : Fin m → Bool) :
    ((patternEquivFin m b : Fin (2 ^ m)) : ℕ) = patternToNat b := rfl

/-- Unfolding formula for `(ProbabilityTheory.patternEquivFin m).symm`. -/
@[simp, grind =]
theorem patternEquivFin_symm_apply (m : ℕ) (k : Fin (2 ^ m)) :
    (patternEquivFin m).symm k = natToPattern m k.1 := rfl

/-- Tie pattern `Fin (N - 1) → Bool` corresponding to `k : Fin (2 ^ (N - 1))`. -/
@[expose]
def patternOfFin (N : ℕ) (k : Fin (2 ^ (N - 1))) : Fin (N - 1) → Bool :=
  (patternEquivFin (N - 1)).symm k

/-- Unfolding formula for `ProbabilityTheory.patternOfFin`. -/
theorem patternOfFin_def (N : ℕ) (k : Fin (2 ^ (N - 1))) :
    patternOfFin N k = (patternEquivFin (N - 1)).symm k := rfl

/-- Tie pattern `Fin (N - 1) → Bool` extracted from a real sample `x : Fin N → ℝ`. -/
@[expose]
noncomputable def patternOfTuple {N : ℕ} (x : Fin N → ℝ) : Fin (N - 1) → Bool :=
  fun k ↦ decide (x (Tuple.sort x ⟨k.1, by omega⟩) < x (Tuple.sort x ⟨k.1 + 1, by omega⟩))

/-- Unfolding formula for `ProbabilityTheory.patternOfTuple`. -/
theorem patternOfTuple_def {N : ℕ} (x : Fin N → ℝ) (k : Fin (N - 1)) :
    patternOfTuple x k =
      decide (x (Tuple.sort x ⟨k.1, by omega⟩) < x (Tuple.sort x ⟨k.1 + 1, by omega⟩)) := rfl

/-- Monotone canonical real sample realizing tie pattern `b : Fin (N - 1) → Bool`. -/
@[expose]
def canonicalSampleOfPattern (N : ℕ) (b : Fin (N - 1) → Bool) : Fin N → ℝ :=
  fun i ↦ ∑ k ∈ (Finset.univ : Finset (Fin (N - 1))).filter (fun k ↦ k.1 < i.1),
    if b k then (1 : ℝ) else 0

/-- Unfolding formula for `ProbabilityTheory.canonicalSampleOfPattern`. -/
theorem canonicalSampleOfPattern_def (N : ℕ) (b : Fin (N - 1) → Bool) (i : Fin N) :
    canonicalSampleOfPattern N b i =
      ∑ k ∈ (Finset.univ : Finset (Fin (N - 1))).filter (fun k ↦ k.1 < i.1),
        if b k then (1 : ℝ) else 0 := rfl

/-- Doubled canonical midrank vector on `Fin N` for tie pattern `b`. -/
@[expose]
noncomputable def canonicalRankTwoOfPattern (N : ℕ) (b : Fin (N - 1) → Bool) : Fin N → ℕ :=
  midrankTwo (canonicalSampleOfPattern N b)

/-- Unfolding formula for `ProbabilityTheory.canonicalRankTwoOfPattern`. -/
theorem canonicalRankTwoOfPattern_def (N : ℕ) (b : Fin (N - 1) → Bool) :
    canonicalRankTwoOfPattern N b = midrankTwo (canonicalSampleOfPattern N b) := rfl

/-- Real canonical midrank vector on `Fin N` for tie pattern `b`. -/
@[expose]
noncomputable def canonicalRankOfPattern (N : ℕ) (b : Fin (N - 1) → Bool) : Fin N → ℝ :=
  midrank (canonicalSampleOfPattern N b)

/-- Unfolding formula for `ProbabilityTheory.canonicalRankOfPattern`. -/
theorem canonicalRankOfPattern_def (N : ℕ) (b : Fin (N - 1) → Bool) :
    canonicalRankOfPattern N b = midrank (canonicalSampleOfPattern N b) := rfl

private lemma canonicalSampleOfPattern_mono {N : ℕ} (b : Fin (N - 1) → Bool) :
    Monotone (canonicalSampleOfPattern N b) := fun _ _ hab ↦ by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ by
    split_ifs <;> norm_num)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hab

private lemma canonicalSampleOfPattern_lt_iff {N : ℕ} (b : Fin (N - 1) → Bool)
    {p q : Fin N} (hpq : p ≤ q) :
    canonicalSampleOfPattern N b p < canonicalSampleOfPattern N b q ↔
      ∃ k : Fin (N - 1), p.1 ≤ k.1 ∧ k.1 < q.1 ∧ b k = true := by
  let f : Fin (N - 1) → ℝ := fun k ↦ if b k then 1 else 0
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by dsimp [f]; split_ifs <;> norm_num
  have hsub : (Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < p.1) ⊆
      (Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < q.1) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk hpq
  have hdiff : canonicalSampleOfPattern N b q - canonicalSampleOfPattern N b p =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (N - 1) ↦ p.1 ≤ k.1 ∧ k.1 < q.1), f k := by
    rw [canonicalSampleOfPattern, canonicalSampleOfPattern, ← Finset.sum_sdiff hsub (f := f),
      add_sub_cancel_right]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    tauto
  rw [← sub_pos, hdiff]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ k ∈ (Finset.univ.filter fun k : Fin (N - 1) ↦ p.1 ≤ k.1 ∧ k.1 < q.1),
        f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [f, Bool.eq_false_iff.mpr (hnone k hk.1 hk.2)]
    linarith
  · rintro ⟨k, hpk, hkq, hbk⟩
    have hle := Finset.single_le_sum (fun u _ ↦ hf0 u) (by simp [hpk, hkq] :
      k ∈ Finset.univ.filter fun u : Fin (N - 1) ↦ p.1 ≤ u.1 ∧ u.1 < q.1)
    have hfk : f k = 1 := by simp [f, hbk]
    linarith

private lemma sorted_lt_iff_pattern {N : ℕ} (x : Fin N → ℝ) {p q : Fin N} (hpq : p ≤ q) :
    x (Tuple.sort x p) < x (Tuple.sort x q) ↔
      ∃ k : Fin (N - 1), p.1 ≤ k.1 ∧ k.1 < q.1 ∧ patternOfTuple x k = true := by
  have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have hstep : ∀ d : ℕ, (hd : p.1 + d ≤ q.1) →
        x (Tuple.sort x ⟨p.1 + d, Nat.lt_of_le_of_lt hd q.isLt⟩) = x (Tuple.sort x p) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hdk : p.1 + d < N - 1 := by have := q.isLt; omega
        have hnot := hnone ⟨p.1 + d, hdk⟩ (by change p.1 ≤ p.1 + d; omega)
          (by change p.1 + d < q.1; omega)
        have hle' : x (Tuple.sort x ⟨p.1 + d + 1, by have := q.isLt; omega⟩) ≤
            x (Tuple.sort x ⟨p.1 + d, by have := q.isLt; omega⟩) := by
          by_contra hlt'
          push Not at hlt'
          exact hnot (by simp [patternOfTuple, hlt'])
        have hle := hmono (show (⟨p.1 + d, by have := q.isLt; omega⟩ : Fin N) ≤
            ⟨p.1 + d + 1, by have := q.isLt; omega⟩ from Fin.le_def.mpr (Nat.le_succ _))
        have heq : x (Tuple.sort x ⟨p.1 + (d + 1), Nat.lt_of_le_of_lt hd q.isLt⟩) =
            x (Tuple.sort x ⟨p.1 + d, by have := q.isLt; omega⟩) :=
          le_antisymm hle' hle
        rw [heq, ih (by omega)]
    have : p.1 ≤ q.1 := hpq
    have hq := hstep (q.1 - p.1) (by omega)
    have hfin : (⟨p.1 + (q.1 - p.1), Nat.lt_of_le_of_lt (by omega) q.isLt⟩ : Fin N) = q :=
      Fin.ext (show p.1 + (q.1 - p.1) = q.1 by omega)
    rw [hfin] at hq
    linarith
  · rintro ⟨k, hpk, hkq, hbk⟩
    simp only [patternOfTuple, decide_eq_true_eq] at hbk
    exact lt_of_le_of_lt (hmono (show p ≤ ⟨k.1, by omega⟩ from hpk))
      (lt_of_lt_of_le hbk (hmono (show (⟨k.1 + 1, by omega⟩ : Fin N) ≤ q from hkq)))

/-- Sorted doubled midranks of any sample `x : Fin N → ℝ` match `canonicalRankTwoOfPattern`. -/
theorem midrankTwo_sort_eq_canonicalRankTwoOfPattern {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    midrankTwo x (Tuple.sort x i) = canonicalRankTwoOfPattern N (patternOfTuple x) i := by
  rw [(midrankTwo_comp_equiv (Tuple.sort x) x i).symm, canonicalRankTwoOfPattern, midrankTwo_def,
    midrankTwo_def]
  -- Step 1: Match strict order between `x ∘ Tuple.sort x` and `canonicalSampleOfPattern`.
  have hlt : ∀ u v : Fin N, (x (Tuple.sort x u) < x (Tuple.sort x v)) ↔
      (canonicalSampleOfPattern N (patternOfTuple x) u <
        canonicalSampleOfPattern N (patternOfTuple x) v) := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · exact (sorted_lt_iff_pattern x huv).trans (canonicalSampleOfPattern_lt_iff _ huv).symm
    · exact ⟨fun h ↦ absurd (Tuple.monotone_sort x hvu) (not_le_of_gt h),
        fun h ↦ absurd (canonicalSampleOfPattern_mono _ hvu) (not_le_of_gt h)⟩
  -- Step 2: Deduce equality equivalence from strict order equivalence.
  have heq : ∀ j : Fin N, (x (Tuple.sort x j) = x (Tuple.sort x i)) ↔
      (canonicalSampleOfPattern N (patternOfTuple x) j =
        canonicalSampleOfPattern N (patternOfTuple x) i) := fun j ↦ by
    simp only [le_antisymm_iff, ← not_lt, hlt]
  congr 1; congr 1
  · congr 1; congr 1; ext j; simp [hlt j i]
  · congr 1; ext j; simp [heq j]

/-- Sorted real midranks of any sample `x : Fin N → ℝ` match `canonicalRankOfPattern`. -/
theorem midrank_sort_eq_canonicalRankOfPattern {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    midrank x (Tuple.sort x i) = canonicalRankOfPattern N (patternOfTuple x) i := by
  rw [midrank_def, canonicalRankOfPattern, midrank_def]
  exact congrArg (fun n : ℕ ↦ (n : ℝ) / 2) (midrankTwo_sort_eq_canonicalRankTwoOfPattern x i)

private lemma rankSumCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) : rankSumCount w n₁ (z ∘ e) = rankSumCount w n₁ z := by
  classical
  rw [rankSumCount_def, rankSumCount_def]
  have hsum : ∀ s : Finset ι', subsetRankSum (z ∘ e) s = subsetRankSum z (s.map e.toEmbedding) :=
    fun s ↦ by
      rw [subsetRankSum_def, subsetRankSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ midrank_comp_equiv e z i
  refine Finset.card_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs ⊢
    exact ⟨by rw [Finset.card_map, hs.1], (hsum s).symm.trans hs.2⟩
  · intro s₁ _ s₂ _ h; ext i; simpa using Finset.ext_iff.mp h (e i)
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at ht
    refine ⟨t.map e.symm.toEmbedding, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_map]
    exact ⟨ht.1, by rw [hsum]; convert ht.2 using 2; ext x; simp⟩

/-- Conditional null rank-sum distribution depends only on `patternOfTuple x`. -/
theorem nullRankSumProb_eq_canonicalRankOfPattern {N : ℕ} (x : Fin N → ℝ) (n₁ : ℕ) (w : ℝ) :
    nullRankSumProb x n₁ w =
      nullRankSumProb (canonicalRankOfPattern N (patternOfTuple x)) n₁ w := by
  rw [nullRankSumProb_def, nullRankSumProb_def, Fintype.card_fin]
  have hcnt : rankSumCount w n₁ x =
      rankSumCount w n₁ (canonicalRankOfPattern N (patternOfTuple x)) := by
    calc rankSumCount w n₁ x = rankSumCount w n₁ (x ∘ Tuple.sort x) :=
          (rankSumCount_comp_equiv (Tuple.sort x) x n₁ w).symm
      _ = rankSumCount w n₁ (midrank (x ∘ Tuple.sort x)) := by
          classical
          rw [rankSumCount_def, rankSumCount_def]
          congr 1
          ext s
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [subsetRankSum_def, midrank_midrank]
      _ = rankSumCount w n₁ (canonicalRankOfPattern N (patternOfTuple x)) := by
          congr 1
          ext i
          rw [midrank_comp_equiv, midrank_sort_eq_canonicalRankOfPattern]
  rw [hcnt]

/-- Unconditional mixture of conditional null rank-sum probabilities across all `2 ^ (N - 1)`
tie patterns. -/
@[expose]
noncomputable def unconditionalRankSumProb (N n₁ : ℕ) (p : Fin (2 ^ (N - 1)) → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin (2 ^ (N - 1)), p k * nullRankSumProb (canonicalRankOfPattern N (patternOfFin N k)) n₁ w

/-- Unfolding formula for `ProbabilityTheory.unconditionalRankSumProb`. -/
theorem unconditionalRankSumProb_def (N n₁ : ℕ) (p : Fin (2 ^ (N - 1)) → ℝ) (w : ℝ) :
    unconditionalRankSumProb N n₁ p w =
      ∑ k : Fin (2 ^ (N - 1)),
        p k * nullRankSumProb (canonicalRankOfPattern N (patternOfFin N k)) n₁ w := rfl

/-- Nonnegativity of `unconditionalRankSumProb` when pattern weights are nonnegative. -/
theorem unconditionalRankSumProb_nonneg {N n₁ : ℕ} {p : Fin (2 ^ (N - 1)) → ℝ}
    (hp : ∀ k, 0 ≤ p k) (w : ℝ) : 0 ≤ unconditionalRankSumProb N n₁ p w :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (nullRankSumProb_nonneg _ _ _)

/-- Summing `unconditionalRankSumProb N n₁ p (m / 2)` over `m ≤ N * (N + 1)` equals `∑ k, p k`. -/
theorem sum_range_unconditionalRankSumProb {N n₁ : ℕ} (hn : n₁ ≤ N)
    (p : Fin (2 ^ (N - 1)) → ℝ) :
    ∑ m ∈ Finset.range (N * (N + 1) + 1),
        unconditionalRankSumProb N n₁ p ((m : ℝ) / 2) = ∑ k : Fin (2 ^ (N - 1)), p k := by
  simp_rw [unconditionalRankSumProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have h1 := sum_range_nullRankSumProb_half_eq_one
    (canonicalRankOfPattern N (patternOfFin N k)) (by simpa using hn)
  simp only [Fintype.card_fin] at h1
  rw [h1, mul_one]

/-- When `∑ k, p k = 1`, `unconditionalRankSumProb N n₁ p` sums to `1` over `m ≤ N * (N + 1)`. -/
theorem sum_range_unconditionalRankSumProb_eq_one {N n₁ : ℕ} (hn : n₁ ≤ N)
    {p : Fin (2 ^ (N - 1)) → ℝ} (hp : ∑ k : Fin (2 ^ (N - 1)), p k = 1) :
    ∑ m ∈ Finset.range (N * (N + 1) + 1),
        unconditionalRankSumProb N n₁ p ((m : ℝ) / 2) = 1 := by
  rw [sum_range_unconditionalRankSumProb hn p, hp]

/-- Evaluating `unconditionalRankSumProb` on a Dirac weight at `k₀` recovers the conditional null
probability for `patternOfFin N k₀`. -/
theorem unconditionalRankSumProb_single_pattern (N n₁ : ℕ) (k₀ : Fin (2 ^ (N - 1))) (w : ℝ) :
    unconditionalRankSumProb N n₁ (fun k ↦ if k = k₀ then 1 else 0) w =
      nullRankSumProb (canonicalRankOfPattern N (patternOfFin N k₀)) n₁ w := by
  rw [unconditionalRankSumProb_def, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

/-- For the all-ties pattern `fun _ ↦ false`, every canonical midrank on `Fin N` equals
`(N + 1) / 2`. -/
theorem canonicalRankOfPattern_const_false (N : ℕ) (i : Fin N) :
    canonicalRankOfPattern N (fun _ ↦ false) i = ((N : ℝ) + 1) / 2 := by
  have hc : canonicalSampleOfPattern N (fun _ ↦ false) = fun _ ↦ 0 := by
    ext j
    simp [canonicalSampleOfPattern]
  rw [canonicalRankOfPattern, hc, midrank_const, Fintype.card_fin]

/-- For the untied pattern `fun _ ↦ true`, the canonical midrank of `i : Fin N` equals `i + 1`. -/
theorem canonicalRankOfPattern_const_true (N : ℕ) (i : Fin N) :
    canonicalRankOfPattern N (fun _ ↦ true) i = (i.1 : ℝ) + 1 := by
  have hs : canonicalSampleOfPattern N (fun _ ↦ true) = fun j : Fin N ↦ (j.1 : ℝ) := by
    ext j
    simp only [canonicalSampleOfPattern, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < j.1).card = j.1 := by
      have hbij :
          (Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < j.1).card = (Finset.range j.1).card := by
        refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        · intro k₁ _ k₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hlt : m < N - 1 := by have := j.isLt; omega
          exact ⟨⟨m, hlt⟩, by simp [hm], rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard]
  have hinj : Function.Injective (canonicalSampleOfPattern N (fun _ ↦ true)) := by
    intro a b hab
    rw [hs] at hab
    exact Fin.ext (Nat.cast_injective hab)
  rw [canonicalRankOfPattern, midrank_eq_add_one_of_injective hinj, hs]
  have heq : (Finset.univ.filter fun j : Fin N ↦ (j.1 : ℝ) < (i.1 : ℝ)) = Finset.Iio i := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]
    exact ⟨fun h ↦ Nat.cast_lt.mp h.2, fun h ↦ ⟨Finset.mem_univ j, Nat.cast_lt.mpr h⟩⟩
  rw [heq, Fin.card_Iio]

end TiePatterns

/-! ### Concrete finite-sample witnesses -/

section Witnesses

private lemma midrank_eq_card_formula {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    midrank x i =
      (2 * ((Finset.univ.filter fun j : Fin N ↦ x j < x i).card : ℝ) +
        ((Finset.univ.filter fun j : Fin N ↦ x j = x i).card : ℝ) + 1) / 2 := by
  rw [midrank_def, midrankTwo_def]
  push_cast
  rfl

private lemma canonicalSampleOfPattern_fin3_eq (k : Fin 4) (b₀ b₁ : Bool)
    (hb : patternOfFin 3 k = ![b₀, b₁]) :
    canonicalSampleOfPattern 3 (patternOfFin 3 k) =
      ![0, if b₀ then 1 else 0, (if b₀ then 1 else 0) + (if b₁ then 1 else 0)] := by
  ext j
  rw [canonicalSampleOfPattern, hb, Finset.sum_filter, Fin.sum_univ_two]
  cases b₀ <;> cases b₁ <;> fin_cases j <;> simp

/-- Concrete `Fin 5` tied sample witness: `![10, 20, 20, 40, 50]` has midranks
`1, 2.5, 2.5, 4, 5` and total rank-sum `15`. -/
theorem midrank_fin5_tied_witness :
    let x : Fin 5 → ℝ := ![10, 20, 20, 40, 50]
    midrank x 0 = 1 ∧ midrank x 1 = 5 / 2 ∧ midrank x 2 = 5 / 2 ∧
      midrank x 3 = 4 ∧ midrank x 4 = 5 ∧ ∑ i : Fin 5, midrank x i = 15 := by
  intro x
  have heval : ∀ (i : Fin 5) (r : ℝ),
      (2 * ((∑ j : Fin 5, if x j < x i then (1 : ℕ) else 0 : ℕ) : ℝ) +
        ((∑ j : Fin 5, if x j = x i then (1 : ℕ) else 0 : ℕ) : ℝ) + 1) / 2 = r →
      midrank x i = r := fun i r hr ↦ by
    rw [midrank_eq_card_formula, Finset.card_filter, Finset.card_filter]
    exact hr
  have hm0 : midrank x 0 = 1 := heval 0 1 (by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hm1 : midrank x 1 = 5 / 2 := heval 1 (5 / 2) (by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hm2 : midrank x 2 = 5 / 2 := by
    rw [show midrank x 2 = midrank x 1 from (midrank_eq_iff_eq x 2 1).mpr rfl, hm1]
  have hm3 : midrank x 3 = 4 := heval 3 4 (by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hm4 : midrank x 4 = 5 := heval 4 5 (by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  refine ⟨hm0, hm1, hm2, hm3, hm4, ?_⟩
  rw [Fin.sum_univ_five, hm0, hm1, hm2, hm3, hm4]
  norm_num

/-- Concrete `Fin 3` vs `Fin 2` witness verifying `wilcoxonRankSum`, `mannWhitneyU`, and
`empiricalAuc` with ties. -/
theorem wilcoxonRankSum_mannWhitneyU_fin3_fin2_witness :
    let x : Fin 3 → ℝ := ![2, 5, 6]
    let y : Fin 2 → ℝ := ![1, 5]
    mannWhitneyU x y = 9 / 2 ∧ empiricalAuc x y = 3 / 4 ∧
      wilcoxonRankSum x y = 21 / 2 ∧ wilcoxonRankSum y x = 9 / 2 := by
  intro x y
  have hU : mannWhitneyU x y = 9 / 2 := by
    rw [mannWhitneyU_def, Fin.sum_univ_three]
    have h0 : ∑ j : Fin 2, rocIndicator (x 0) (y j) = 1 := by
      rw [Fin.sum_univ_two]; change rocIndicator 2 1 + rocIndicator 2 5 = 1
      rw [rocIndicator_of_lt (by norm_num), rocIndicator_of_gt (by norm_num)]; norm_num
    have h1 : ∑ j : Fin 2, rocIndicator (x 1) (y j) = 3 / 2 := by
      rw [Fin.sum_univ_two]; change rocIndicator 5 1 + rocIndicator 5 5 = 3 / 2
      rw [rocIndicator_of_lt (by norm_num), rocIndicator_self 5]; norm_num
    have h2 : ∑ j : Fin 2, rocIndicator (x 2) (y j) = 2 := by
      rw [Fin.sum_univ_two]; change rocIndicator 6 1 + rocIndicator 6 5 = 2
      rw [rocIndicator_of_lt (by norm_num), rocIndicator_of_lt (by norm_num)]; norm_num
    rw [h0, h1, h2]
    norm_num
  have hauc : empiricalAuc x y = 3 / 4 := by
    rw [empiricalAuc_eq_mannWhitneyU_div, hU, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hw1 : wilcoxonRankSum x y = 21 / 2 := by
    rw [wilcoxonRankSum_eq_mannWhitneyU_add, hU, Fintype.card_fin]; norm_num
  have hw2 : wilcoxonRankSum y x = 9 / 2 := by
    have hcons := wilcoxonRankSum_add_swap x y
    rw [hw1, Fintype.card_fin, Fintype.card_fin] at hcons
    linarith
  exact ⟨hU, hauc, hw1, hw2⟩

/-- Concrete `N = 5` pattern `0` (`0000`, all tied): canonical midranks all equal `3`. -/
theorem canonicalRankOfPattern_fin5_all_ties (i : Fin 5) :
    canonicalRankOfPattern 5 (patternOfFin 5 0) i = 3 := by
  have h0 : patternOfFin 5 0 = fun _ ↦ false := by ext k; fin_cases k <;> decide
  rw [h0, canonicalRankOfPattern_const_false]
  norm_num

/-- Concrete `N = 5` pattern `1` (`0001`): canonical midranks are `2.5, 2.5, 2.5, 2.5, 5`. -/
theorem canonicalRankOfPattern_fin5_one_four :
    let r := canonicalRankOfPattern 5 (patternOfFin 5 1)
    r 0 = 5 / 2 ∧ r 1 = 5 / 2 ∧ r 2 = 5 / 2 ∧ r 3 = 5 / 2 ∧ r 4 = 5 := by
  have h1 : patternOfFin 5 1 = ![false, false, false, true] := by ext k; fin_cases k <;> decide
  have hs : canonicalSampleOfPattern 5 (patternOfFin 5 1) = ![0, 0, 0, 0, 1] := by
    ext j; rw [canonicalSampleOfPattern, h1, Finset.sum_filter, Fin.sum_univ_four]
    fin_cases j <;> simp
  have hm : ∀ i, canonicalRankOfPattern 5 (patternOfFin 5 1) i =
      midrank (![0, 0, 0, 0, 1] : Fin 5 → ℝ) i := fun i ↦ by rw [canonicalRankOfPattern, hs]
  have hr0 : midrank (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 0 = 5 / 2 := by
    rw [midrank_eq_card_formula, Finset.card_filter, Finset.card_filter, Fin.sum_univ_five,
      Fin.sum_univ_five]
    norm_num
  have hr4 : midrank (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 4 = 5 := by
    rw [midrank_eq_card_formula, Finset.card_filter, Finset.card_filter, Fin.sum_univ_five,
      Fin.sum_univ_five]
    norm_num
  have h0123 : ∀ i : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ℝ) i = 0 →
      midrank (![0, 0, 0, 0, 1] : Fin 5 → ℝ) i = 5 / 2 := fun i hi ↦ by
    rw [(midrank_eq_iff_eq _ i 0).mpr hi, hr0]
  exact ⟨by rw [hm, hr0], by rw [hm, h0123 1 rfl], by rw [hm, h0123 2 rfl],
    by rw [hm, h0123 3 rfl], by rw [hm, hr4]⟩

/-- Concrete `N = 5` pattern `15` (`1111`, no ties): canonical midranks equal `1, 2, 3, 4, 5`. -/
theorem canonicalRankOfPattern_fin5_strict (i : Fin 5) :
    canonicalRankOfPattern 5 (patternOfFin 5 15) i = (i.1 : ℝ) + 1 := by
  have h15 : patternOfFin 5 15 = fun _ ↦ true := by ext k; fin_cases k <;> decide
  rw [h15, canonicalRankOfPattern_const_true]

/-- Concrete `N = 5, n₁ = 2` untied null probability witness: `P(W = 3) = 1 / 10`. -/
theorem nullRankSumProb_fin5_strict_witness :
    nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 15)) 2 3 = 1 / 10 := by
  classical
  have hchoose : (Fintype.card (Fin 5)).choose 2 = 10 := by decide
  rw [nullRankSumProb_def, rankSumCount_def, hchoose]
  have hm : ∀ i : Fin 5,
      midrank (canonicalRankOfPattern 5 (patternOfFin 5 15)) i = (i.1 : ℝ) + 1 := fun i ↦ by
    have h1 := canonicalRankOfPattern_fin5_strict i
    rw [canonicalRankOfPattern, midrank_midrank, ← canonicalRankOfPattern]
    exact h1
  have hflt :
      ((Finset.univ : Finset (Fin 5)).powersetCard 2).filter
          (fun s ↦ subsetRankSum (canonicalRankOfPattern 5 (patternOfFin 5 15)) s = 3) =
        {({0, 1} : Finset (Fin 5))} := by
    rw [Finset.ext_iff]
    intro s
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, subsetRankSum_def]
    simp_rw [hm]
    constructor
    · rintro ⟨⟨_, hs2⟩, hsum⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
      rw [Finset.sum_pair hab] at hsum
      have ha : (a.1 : ℕ) + (b.1 : ℕ) = 1 := by
        exact_mod_cast (show ((a.1 + b.1 : ℕ) : ℝ) = (1 : ℝ) by push_cast; linarith)
      rcases Nat.eq_zero_or_pos a.1 with ha0 | _
      · rw [show a = 0 from Fin.ext ha0, show b = 1 from Fin.ext (by omega)]
      · rw [show a = 1 from Fin.ext (by omega), show b = 0 from Fin.ext (by omega)]
        exact Finset.pair_comm 1 0
    · rintro rfl
      refine ⟨⟨Finset.subset_univ _, by decide⟩, ?_⟩
      rw [Finset.sum_pair (by decide)]
      norm_num
  rw [hflt, Finset.card_singleton]
  norm_num

/-- Concrete `N = 3, n₁ = 1` uniform tie-pattern mixture witness: under uniform weights `1 / 4`
across the `4` tie patterns on `Fin 3`, the unconditional null probability of `W = 2` is `1 / 3`. -/
theorem unconditionalRankSumProb_fin3_witness :
    unconditionalRankSumProb 3 1 (fun _ : Fin (2 ^ (3 - 1)) ↦ (1 / 4 : ℝ)) 2 = 1 / 3 := by
  -- Step 1: Reduce `n₁ = 1` null probabilities to counts of midrank `2`.
  have hprob : ∀ k : Fin 4, nullRankSumProb (canonicalRankOfPattern 3 (patternOfFin 3 k)) 1 2 =
      ((Finset.univ : Finset (Fin 3)).filter
        (fun i ↦ canonicalRankOfPattern 3 (patternOfFin 3 k) i = 2)).card / (3 : ℝ) := fun k ↦ by
    rw [nullRankSumProb_def, rankSumCount_one, Fintype.card_fin]
    have hm : ∀ i : Fin 3, midrank (canonicalRankOfPattern 3 (patternOfFin 3 k)) i =
        canonicalRankOfPattern 3 (patternOfFin 3 k) i := fun i ↦ by
      rw [canonicalRankOfPattern, midrank_midrank]
    simp_rw [hm]
    norm_num
  -- Step 2: Evaluate the four canonical samples and count occurrences of midrank `2`.
  have hp0 : canonicalSampleOfPattern 3 (patternOfFin 3 0) = ![0, 0, 0] := by
    simpa using canonicalSampleOfPattern_fin3_eq 0 false false (by ext k; fin_cases k <;> decide)
  have hp1 : canonicalSampleOfPattern 3 (patternOfFin 3 1) = ![0, 0, 1] := by
    simpa using canonicalSampleOfPattern_fin3_eq 1 false true (by ext k; fin_cases k <;> decide)
  have hp2 : canonicalSampleOfPattern 3 (patternOfFin 3 2) = ![0, 1, 1] := by
    simpa using canonicalSampleOfPattern_fin3_eq 2 true false (by ext k; fin_cases k <;> decide)
  have hp3 : canonicalSampleOfPattern 3 (patternOfFin 3 3) = ![0, 1, 2] := by
    have h := canonicalSampleOfPattern_fin3_eq 3 true true (by ext k; fin_cases k <;> decide)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hc0 : (Finset.univ.filter fun i : Fin 3 ↦
      canonicalRankOfPattern 3 (patternOfFin 3 0) i = 2).card = 3 := by
    simp only [canonicalRankOfPattern, hp0, Finset.card_filter, Fin.sum_univ_three,
      midrank_eq_card_formula]
    norm_num
  have hc1 : (Finset.univ.filter fun i : Fin 3 ↦
      canonicalRankOfPattern 3 (patternOfFin 3 1) i = 2).card = 0 := by
    simp only [canonicalRankOfPattern, hp1, Finset.card_filter, Fin.sum_univ_three,
      midrank_eq_card_formula]
    norm_num
  have hc2 : (Finset.univ.filter fun i : Fin 3 ↦
      canonicalRankOfPattern 3 (patternOfFin 3 2) i = 2).card = 0 := by
    simp only [canonicalRankOfPattern, hp2, Finset.card_filter, Fin.sum_univ_three,
      midrank_eq_card_formula]
    norm_num
  have hc3 : (Finset.univ.filter fun i : Fin 3 ↦
      canonicalRankOfPattern 3 (patternOfFin 3 3) i = 2).card = 1 := by
    simp only [canonicalRankOfPattern, hp3, Finset.card_filter, Fin.sum_univ_three,
      midrank_eq_card_formula]
    norm_num
  -- Step 3: Average the four conditional probabilities with uniform weight `1 / 4`.
  rw [unconditionalRankSumProb_def]
  change (∑ k : Fin 4, (1 / 4 : ℝ) *
      nullRankSumProb (canonicalRankOfPattern 3 (patternOfFin 3 k)) 1 2) = 1 / 3
  rw [Fin.sum_univ_four]
  simp_rw [hprob, hc0, hc1, hc2, hc3]
  norm_num

end Witnesses

end ProbabilityTheory
