module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.Partition.Restricted
import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Kaplansky's Lemma, Bounded-Gap Selections, and Independent Sets in Powers of Cycles

This module develops the enumerative combinatorics of bounded-sum integer tuples, ordered circular
$d$-gapped $s$-tuples on `Fin m`, and Kaplansky's linear and circular lemmas for $s$-element
$(d - 1)$-distance independent sets in `SimpleGraph.pathGraph n` and `SimpleGraph.cycleGraph m`:

1. **Bounded-sum and gap-increment tuples (`Combinatorics.boundedSumTuples`,
   `Combinatorics.lowerBoundedSumTuples`, `Combinatorics.circularGapIncrements`)**: stars-and-bars
   enumeration of integer tuples with bounded sum, lower-bounded entries, and circular return-gap
   constraints (`d + ∑ i, κ i ≤ m`, guarding truncated natural subtraction when `m < d`).
2. **Ordered circular $d$-gapped tuples and $s$-to-$1$ support correspondence
   (`Combinatorics.circularGapTuples`, `Combinatorics.IsCircularGapTuple`,
   `Combinatorics.tupleSupport`)**: injective parametrization by anchors and increments, cardinality
   $m \binom{m - sd + s - 1}{s - 1}$ when $sd \le m$ (and $0$ when $m < sd$), and the exact
   $s$-element fiber bijection over $(d - 1)$-distance independent $s$-subsets of `cycleGraph m`.
3. **Linear and circular Kaplansky lemmas (`SimpleGraph.ncard_isNDistIndepSet_pathGraph`,
   `SimpleGraph.mul_ncard_isNDistIndepSet_cycleGraph`,
   `SimpleGraph.ncard_isNDistIndepSet_cycleGraph`)**: exact counts
   $\binom{n - (s - 1)(d - 1)}{s}$ on `pathGraph n` and $\frac{m}{s}\binom{m - sd + s - 1}{s - 1}$
   on `cycleGraph m`, bridge to `Finset.cyclicallyStableFinsets` at $d = 2$, and witnesses.

## Main declarations

* `Combinatorics.boundedSumTuples`, `Combinatorics.mem_boundedSumTuples_iff`,
  `Combinatorics.card_boundedSumTuples`.
* `Combinatorics.lowerBoundedSumTuples`, `Combinatorics.mem_lowerBoundedSumTuples_iff`,
  `Combinatorics.card_lowerBoundedSumTuples_of_le`,
  `Combinatorics.lowerBoundedSumTuples_eq_empty_iff`, `Combinatorics.card_lowerBoundedSumTuples`.
* `Combinatorics.circularGapIncrements`, `Combinatorics.mem_circularGapIncrements_iff`,
  `Combinatorics.card_circularGapIncrements_of_le`,
  `Combinatorics.circularGapIncrements_eq_empty_iff`, `Combinatorics.card_circularGapIncrements`.
* `Combinatorics.prefixGapSum`, `Combinatorics.circularGapTuple`,
  `Combinatorics.circularGapTuples`, `Combinatorics.IsCircularGapTuple`,
  `Combinatorics.mem_circularGapTuples_iff`, `Combinatorics.card_circularGapTuples_of_le`,
  `Combinatorics.circularGapTuples_eq_empty_iff`, `Combinatorics.card_circularGapTuples`,
  `Combinatorics.tupleSupport`, `Combinatorics.card_tupleSupport_of_mem_circularGapTuples`,
  `Combinatorics.isNDistIndepSet_tupleSupport_of_mem_circularGapTuples`,
  `Combinatorics.card_filter_circularGapTuples_tupleSupport_eq`.
* `SimpleGraph.isDistIndepSet_pathGraph_iff`, `SimpleGraph.isNDistIndepSet_pathGraph_iff`,
  `SimpleGraph.ncard_isNDistIndepSet_pathGraph`,
  `SimpleGraph.isDistIndepSet_cycleGraph_iff`, `SimpleGraph.isNDistIndepSet_cycleGraph_iff`,
  `SimpleGraph.mul_ncard_isNDistIndepSet_cycleGraph`,
  `Combinatorics.dvd_mul_choose_circularGap`, `SimpleGraph.ncard_isNDistIndepSet_cycleGraph`,
  `SimpleGraph.ncard_isNDistIndepSet_cycleGraph_of_lt`,
  `SimpleGraph.isNDistIndepSet_one_cycleGraph_iff_mem_cyclicallyStableFinsets`,
  `SimpleGraph.kaplansky_witnesses`.
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### 1. Bounded-Sum, Lower-Bounded, and Circular Gap Increment Tuples -/

section BoundedTuples

/-- The finite set of integer `k`-tuples `x : Fin k → ℕ` satisfying `∑ i, x i ≤ B`. -/
def boundedSumTuples (k B : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (B + 1)).filter fun x ↦ ∑ i, x i ≤ B

/-- Definitional unfolding of `Combinatorics.boundedSumTuples`. -/
theorem boundedSumTuples_def (k B : ℕ) :
    boundedSumTuples k B =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (B + 1)).filter fun x ↦ ∑ i, x i ≤ B :=
  rfl

/-- Membership characterization for `Combinatorics.boundedSumTuples`. -/
@[simp, grind =]
theorem mem_boundedSumTuples_iff {k B : ℕ} {x : Fin k → ℕ} :
    x ∈ boundedSumTuples k B ↔ ∑ i, x i ≤ B := by
  simp only [boundedSumTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  have hle : x i ≤ ∑ j, x j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Stars-and-bars count for bounded-sum tuples:
`#{x : Fin k → ℕ | ∑ i, x i ≤ B} = (B + k).choose k`. -/
theorem card_boundedSumTuples (k B : ℕ) :
    (boundedSumTuples k B).card = (B + k).choose k := by
  have hweak : {y : Fin (k + 1) → ℕ | ∑ i, y i = B} =
      (((Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (B + 1)).filter
        fun y ↦ ∑ i, y i = B) : Set (Fin (k + 1) → ℕ)) := by
    ext y
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩, fun h ↦ h.2⟩
    have hle : y i ≤ ∑ j, y j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard_eq :
      ((Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (B + 1)).filter
        fun y ↦ ∑ i, y i = B).card = (B + k).choose k := by
    have hnc := Nat.Partition.ncard_weakCompositions_fin (Nat.succ_pos k) B
    rw [hweak, Set.ncard_coe_finset] at hnc
    simpa [Nat.add_sub_cancel] using hnc
  rw [← hcard_eq]
  refine Finset.card_bij
    (fun x _ ↦ Fin.snoc x (B - ∑ i, x i))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
  · rw [mem_boundedSumTuples_iff] at hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]; omega
      · rw [Fin.snoc_castSucc]
        have hle : x i ≤ ∑ r, x r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
  · ext i
    have hi := congrFun h i.castSucc
    simpa [Fin.snoc_castSucc] using hi
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
    refine ⟨fun i ↦ y i.castSucc, mem_boundedSumTuples_iff.mpr ?_, ?_⟩
    · rw [← hy.2, Fin.sum_univ_castSucc]
      exact Nat.le_add_right _ _
    · ext j
      refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.snoc_castSucc]) j
      rw [Fin.snoc_last, ← hy.2, Fin.sum_univ_castSucc]
      change (∑ i : Fin k, y i.castSucc) + y (Fin.last k) - ∑ i : Fin k, y i.castSucc =
        y (Fin.last k)
      exact Nat.add_sub_cancel_left _ _

/-- The finite set of `k`-tuples `κ : Fin k → ℕ` with `∀ i, d ≤ κ i` and `∑ i, κ i ≤ B`. -/
def lowerBoundedSumTuples (k d B : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (B + 1)).filter
    fun κ ↦ (∀ i, d ≤ κ i) ∧ ∑ i, κ i ≤ B

/-- Definitional unfolding of `Combinatorics.lowerBoundedSumTuples`. -/
theorem lowerBoundedSumTuples_def (k d B : ℕ) :
    lowerBoundedSumTuples k d B =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (B + 1)).filter
        fun κ ↦ (∀ i, d ≤ κ i) ∧ ∑ i, κ i ≤ B :=
  rfl

/-- Membership characterization for `Combinatorics.lowerBoundedSumTuples`. -/
@[simp, grind =]
theorem mem_lowerBoundedSumTuples_iff {k d B : ℕ} {κ : Fin k → ℕ} :
    κ ∈ lowerBoundedSumTuples k d B ↔ (∀ i, d ≤ κ i) ∧ ∑ i, κ i ≤ B := by
  simp only [lowerBoundedSumTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨hd, hsum⟩ ↦ ⟨fun i ↦ ?_, hd, hsum⟩⟩
  have hle : κ i ≤ ∑ j, κ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- When `k * d ≤ B`, `(lowerBoundedSumTuples k d B).card = (B - k * d + k).choose k`. -/
theorem card_lowerBoundedSumTuples_of_le {k d B : ℕ} (hkd : k * d ≤ B) :
    (lowerBoundedSumTuples k d B).card = (B - k * d + k).choose k := by
  rw [← card_boundedSumTuples k (B - k * d)]
  refine Finset.card_bij (fun κ _ i ↦ κ i - d) (fun κ hκ ↦ ?_)
    (fun κ₁ hκ₁ κ₂ hκ₂ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_lowerBoundedSumTuples_iff] at hκ
    rw [mem_boundedSumTuples_iff]
    have hsum : (∑ i : Fin k, (κ i - d)) + k * d = ∑ i : Fin k, κ i := by
      calc (∑ i : Fin k, (κ i - d)) + k * d
          = ∑ i : Fin k, (κ i - d + d) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
        _ = ∑ i : Fin k, κ i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hκ.1 i)
    omega
  · rw [mem_lowerBoundedSumTuples_iff] at hκ₁ hκ₂
    ext i
    have hi := congrFun h i
    have h1 := hκ₁.1 i
    have h2 := hκ₂.1 i
    omega
  · rw [mem_boundedSumTuples_iff] at hx
    refine ⟨fun i ↦ x i + d, mem_lowerBoundedSumTuples_iff.mpr ⟨fun _ ↦ Nat.le_add_left _ _, ?_⟩,
      funext fun i ↦ Nat.add_sub_cancel _ _⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- `lowerBoundedSumTuples k d B` is empty if and only if `B < k * d`. -/
theorem lowerBoundedSumTuples_eq_empty_iff {k d B : ℕ} :
    lowerBoundedSumTuples k d B = ∅ ↔ B < k * d := by
  constructor
  · intro hempty
    by_contra hle
    have hcard := card_lowerBoundedSumTuples_of_le (not_lt.mp hle)
    rw [hempty, Finset.card_empty] at hcard
    have hpos : 0 < (B - k * d + k).choose k := Nat.choose_pos (Nat.le_add_left k _)
    omega
  · intro hlt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro κ hκ
    rw [mem_lowerBoundedSumTuples_iff] at hκ
    have hsum : k * d ≤ ∑ i : Fin k, κ i := by
      calc k * d = ∑ _ : Fin k, d := by simp [smul_eq_mul]
        _ ≤ ∑ i : Fin k, κ i := Finset.sum_le_sum fun i _ ↦ hκ.1 i
    omega

/-- Exact cardinality of `Combinatorics.lowerBoundedSumTuples`. -/
theorem card_lowerBoundedSumTuples (k d B : ℕ) :
    (lowerBoundedSumTuples k d B).card =
      if k * d ≤ B then (B - k * d + k).choose k else 0 := by
  split_ifs with h
  · exact card_lowerBoundedSumTuples_of_le h
  · rw [lowerBoundedSumTuples_eq_empty_iff.mpr (not_le.mp h), Finset.card_empty]

/-- The finite set of circular gap increment vectors `κ : Fin (s - 1) → ℕ` satisfying
`∀ i, d ≤ κ i` and `d + ∑ i, κ i ≤ m`. -/
def circularGapIncrements (m s d : ℕ) : Finset (Fin (s - 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (s - 1) ↦ Finset.range (m + 1)).filter
    fun κ ↦ (∀ i, d ≤ κ i) ∧ d + ∑ i, κ i ≤ m

/-- Definitional unfolding of `Combinatorics.circularGapIncrements`. -/
theorem circularGapIncrements_def (m s d : ℕ) :
    circularGapIncrements m s d =
      (Fintype.piFinset fun _ : Fin (s - 1) ↦ Finset.range (m + 1)).filter
        fun κ ↦ (∀ i, d ≤ κ i) ∧ d + ∑ i, κ i ≤ m :=
  rfl

/-- Membership characterization for `Combinatorics.circularGapIncrements`. -/
@[simp, grind =]
theorem mem_circularGapIncrements_iff {m s d : ℕ} {κ : Fin (s - 1) → ℕ} :
    κ ∈ circularGapIncrements m s d ↔ (∀ i, d ≤ κ i) ∧ d + ∑ i, κ i ≤ m := by
  simp only [circularGapIncrements, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨hd, hsum⟩ ↦ ⟨fun i ↦ ?_, hd, hsum⟩⟩
  have hle : κ i ≤ ∑ j, κ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- When `1 ≤ s`, `1 ≤ d`, and `s * d ≤ m`,
`(circularGapIncrements m s d).card = (m - s * d + s - 1).choose (s - 1)`. -/
theorem card_circularGapIncrements_of_le {m s d : ℕ} (hs : 1 ≤ s) (_hd : 1 ≤ d) (hmsd : s * d ≤ m) :
    (circularGapIncrements m s d).card = (m - s * d + s - 1).choose (s - 1) := by
  have hdm : d ≤ m := le_trans (Nat.le_mul_of_pos_left d hs) hmsd
  have heq : circularGapIncrements m s d = lowerBoundedSumTuples (s - 1) d (m - d) := by
    ext κ
    simp only [mem_circularGapIncrements_iff, mem_lowerBoundedSumTuples_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hmul : (s - 1) * d + d = s * d := by
    calc (s - 1) * d + d = (s - 1 + 1) * d := by rw [Nat.succ_mul]
      _ = s * d := by rw [Nat.sub_add_cancel hs]
  have hkd : (s - 1) * d ≤ m - d := by omega
  have hsub : m - d - (s - 1) * d + (s - 1) = m - s * d + s - 1 := by omega
  rw [heq, card_lowerBoundedSumTuples_of_le hkd, hsub]

/-- For `1 ≤ s` and `1 ≤ d`, `circularGapIncrements m s d = ∅ ↔ m < s * d`. -/
theorem circularGapIncrements_eq_empty_iff {m s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    circularGapIncrements m s d = ∅ ↔ m < s * d := by
  constructor
  · intro hempty
    by_contra hle
    have hmsd : s * d ≤ m := not_lt.mp hle
    have hcard := card_circularGapIncrements_of_le hs hd hmsd
    rw [hempty, Finset.card_empty] at hcard
    have hpos : 0 < (m - s * d + s - 1).choose (s - 1) :=
      Nat.choose_pos (by omega)
    omega
  · intro hlt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro κ hκ
    rw [mem_circularGapIncrements_iff] at hκ
    have hsum : (s - 1) * d ≤ ∑ i : Fin (s - 1), κ i := by
      calc (s - 1) * d = ∑ _ : Fin (s - 1), d := by simp [smul_eq_mul]
        _ ≤ ∑ i : Fin (s - 1), κ i := Finset.sum_le_sum fun i _ ↦ hκ.1 i
    have hmul : d + (s - 1) * d = s * d := by
      calc d + (s - 1) * d = (s - 1) * d + d := add_comm _ _
        _ = (s - 1 + 1) * d := by rw [Nat.succ_mul]
        _ = s * d := by rw [Nat.sub_add_cancel hs]
    omega

/-- Exact cardinality of `Combinatorics.circularGapIncrements` for `1 ≤ s` and `1 ≤ d`. -/
theorem card_circularGapIncrements {m s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularGapIncrements m s d).card =
      if s * d ≤ m then (m - s * d + s - 1).choose (s - 1) else 0 := by
  split_ifs with h
  · exact card_circularGapIncrements_of_le hs hd h
  · rw [(circularGapIncrements_eq_empty_iff hs hd).mpr (not_le.mp h), Finset.card_empty]

end BoundedTuples

/-! ### 2. Ordered Circular `d`-Gapped Tuples and Support Correspondence -/

section OrderedCircularTuples

/-- Partial sum of the first `j` increments of `κ : Fin k → ℕ`. -/
def prefixGapSum {k : ℕ} (κ : Fin k → ℕ) (j : Fin (k + 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ i.1 < j.1, κ i

/-- Definitional unfolding of `Combinatorics.prefixGapSum`. -/
theorem prefixGapSum_def {k : ℕ} (κ : Fin k → ℕ) (j : Fin (k + 1)) :
    prefixGapSum κ j = ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ i.1 < j.1, κ i :=
  rfl

@[simp, grind =]
theorem prefixGapSum_zero {k : ℕ} (κ : Fin k → ℕ) :
    prefixGapSum κ 0 = 0 := by
  simp [prefixGapSum]

@[simp, grind =]
theorem prefixGapSum_last {k : ℕ} (κ : Fin k → ℕ) :
    prefixGapSum κ (Fin.last k) = ∑ i : Fin k, κ i := by
  simp [prefixGapSum]

theorem prefixGapSum_succ {k : ℕ} (κ : Fin k → ℕ) (j : Fin k) :
    prefixGapSum κ j.succ = prefixGapSum κ j.castSucc + κ j := by
  have hpart :
      (Finset.univ.filter fun i : Fin k ↦ i.1 < j.succ.1) =
        insert j (Finset.univ.filter fun i : Fin k ↦ i.1 < j.castSucc.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc]
    constructor
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  have hnot : j ∉ Finset.univ.filter fun i : Fin k ↦ i.1 < j.castSucc.1 := by
    simp [Fin.val_castSucc]
  rw [prefixGapSum, hpart, Finset.sum_insert hnot, add_comm, prefixGapSum]

theorem prefixGapSum_le_last {k : ℕ} (κ : Fin k → ℕ) (j : Fin (k + 1)) :
    prefixGapSum κ j ≤ ∑ i : Fin k, κ i := by
  rw [prefixGapSum]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem prefixGapSum_sub_eq {k : ℕ} (κ : Fin k → ℕ) {j₁ j₂ : Fin (k + 1)} (h : j₁ ≤ j₂) :
    prefixGapSum κ j₂ - prefixGapSum κ j₁ =
      ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1, κ i := by
  have hpart :
      (Finset.univ.filter fun i : Fin k ↦ i.1 < j₂.1) =
        (Finset.univ.filter fun i : Fin k ↦ i.1 < j₁.1) ∪
          (Finset.univ.filter fun i : Fin k ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hj : j₁.1 ≤ j₂.1 := h
    omega
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin k ↦ i.1 < j₁.1)
        (Finset.univ.filter fun i : Fin k ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [prefixGapSum, prefixGapSum, hpart, Finset.sum_union hdisj]
  exact Nat.add_sub_cancel_left _ _

theorem prefixGapSum_strictMono {k : ℕ} {κ : Fin k → ℕ} (hκ : ∀ i, 1 ≤ κ i) :
    StrictMono (prefixGapSum κ) := by
  intro j₁ j₂ hlt
  have hmem : (⟨j₁.1, by omega⟩ : Fin k) ∈
      Finset.univ.filter fun i : Fin k ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hlt⟩
  have hpos : 0 < ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1, κ i :=
    lt_of_lt_of_le (hκ ⟨j₁.1, by omega⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have hsub := prefixGapSum_sub_eq κ hlt.le
  have hle : prefixGapSum κ j₁ ≤ prefixGapSum κ j₂ := by
    rw [prefixGapSum, prefixGapSum]
    exact Finset.sum_le_sum_of_subset fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_trans hi hlt
  omega

/-- The ordered circular `s`-tuple `(a, a + k₁, ..., a + (k₁ + ... + k_{s-1}))` in `Fin m`
associated to anchor `a : Fin m` and increment vector `κ : Fin (s - 1) → ℕ`. -/
def circularGapTuple {m s : ℕ} [NeZero m] (a : Fin m) (κ : Fin (s - 1) → ℕ) : Fin s → Fin m :=
  fun j ↦ a + Fin.ofNat m (prefixGapSum κ ⟨j.1, by omega⟩)

/-- Definitional unfolding of `Combinatorics.circularGapTuple`. -/
theorem circularGapTuple_def {m s : ℕ} [NeZero m] (a : Fin m) (κ : Fin (s - 1) → ℕ) (j : Fin s) :
    circularGapTuple a κ j = a + Fin.ofNat m (prefixGapSum κ ⟨j.1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem circularGapTuple_zero {m s : ℕ} [NeZero m] (hs : 1 ≤ s) (a : Fin m)
    (κ : Fin (s - 1) → ℕ) :
    circularGapTuple a κ ⟨0, hs⟩ = a := by
  have h0 : (⟨0, by omega⟩ : Fin (s - 1 + 1)) = 0 := rfl
  simp [circularGapTuple, h0]

theorem circularGapTuple_succ {m s : ℕ} [NeZero m] (a : Fin m) (κ : Fin (s - 1) → ℕ)
    (i : Fin (s - 1)) :
    circularGapTuple a κ ⟨i.1 + 1, by omega⟩ =
      circularGapTuple a κ ⟨i.1, by omega⟩ + Fin.ofNat m (κ i) := by
  simp only [circularGapTuple]
  have hidx : (⟨i.1 + 1, by omega⟩ : Fin (s - 1 + 1)) = i.succ := rfl
  have hidx0 : (⟨i.1, by omega⟩ : Fin (s - 1 + 1)) = i.castSucc := rfl
  rw [hidx, hidx0, prefixGapSum_succ]
  have hadd :
      Fin.ofNat m (prefixGapSum κ i.castSucc + κ i) =
        Fin.ofNat m (prefixGapSum κ i.castSucc) + Fin.ofNat m (κ i) := by
    ext
    simp [Fin.val_add, Nat.add_mod]
  rw [hadd, add_assoc]

/-- The finite set of all admissible circular `d`-gapped `s`-tuples on `Fin m`. -/
def circularGapTuples (m s d : ℕ) [NeZero m] : Finset (Fin s → Fin m) :=
  ((Finset.univ : Finset (Fin m)) ×ˢ circularGapIncrements m s d).image
    fun p ↦ circularGapTuple p.1 p.2

/-- Predicate characterizing admissible circular `d`-gapped `s`-tuples in `Fin s → Fin m`. -/
def IsCircularGapTuple (m s d : ℕ) [NeZero m] (t : Fin s → Fin m) : Prop :=
  ∃ (a : Fin m) (κ : Fin (s - 1) → ℕ),
    κ ∈ circularGapIncrements m s d ∧ t = circularGapTuple a κ

/-- Definitional unfolding of `Combinatorics.IsCircularGapTuple`. -/
theorem isCircularGapTuple_def (m s d : ℕ) [NeZero m] (t : Fin s → Fin m) :
    IsCircularGapTuple m s d t =
      ∃ (a : Fin m) (κ : Fin (s - 1) → ℕ),
        κ ∈ circularGapIncrements m s d ∧ t = circularGapTuple a κ :=
  rfl

/-- Membership characterization for `Combinatorics.circularGapTuples`. -/
@[simp, grind =]
theorem mem_circularGapTuples_iff {m s d : ℕ} [NeZero m] {t : Fin s → Fin m} :
    t ∈ circularGapTuples m s d ↔ IsCircularGapTuple m s d t := by
  simp only [circularGapTuples, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    IsCircularGapTuple]
  exact ⟨fun ⟨p, hp, hpt⟩ ↦ ⟨p.1, p.2, hp, hpt.symm⟩,
    fun ⟨a, κ, hκ, ht⟩ ↦ ⟨(a, κ), hκ, ht.symm⟩⟩

instance instDecidablePredIsCircularGapTuple (m s d : ℕ) [NeZero m] :
    DecidablePred (IsCircularGapTuple m s d) :=
  fun t ↦ decidable_of_iff (t ∈ circularGapTuples m s d) mem_circularGapTuples_iff

/-- When `1 ≤ s` and `1 ≤ d`, the parametrization `(a, κ) ↦ circularGapTuple a κ` is injective
on `Fin m × circularGapIncrements m s d`. -/
theorem circularGapTuple_injOn (m : ℕ) [NeZero m] {s d : ℕ} (hs : 1 ≤ s) (_hd : 1 ≤ d) :
    Set.InjOn (fun p : Fin m × (Fin (s - 1) → ℕ) ↦ circularGapTuple p.1 p.2)
      ((Finset.univ : Finset (Fin m)) ×ˢ circularGapIncrements m s d :
        Set (Fin m × (Fin (s - 1) → ℕ))) := by
  rintro ⟨a₁, κ₁⟩ h₁ ⟨a₂, κ₂⟩ h₂ heq
  simp only [Finset.coe_univ, Set.univ_prod, Set.mem_preimage, Finset.mem_coe,
    mem_circularGapIncrements_iff] at h₁ h₂
  dsimp only at heq
  have ha : a₁ = a₂ := by
    have h0 := congrFun heq ⟨0, hs⟩
    simpa [circularGapTuple_zero hs] using h0
  subst ha
  suffices hκ : κ₁ = κ₂ by simp [hκ]
  ext i
  have hsucc := congrFun heq ⟨i.1 + 1, by omega⟩
  have hcur := congrFun heq ⟨i.1, by omega⟩
  rw [circularGapTuple_succ, circularGapTuple_succ, hcur] at hsucc
  have hcast : Fin.ofNat m (κ₁ i) = Fin.ofNat m (κ₂ i) := add_left_cancel hsucc
  have hlt1 : κ₁ i < m := by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (κ₁ j)) (Finset.mem_univ i)
    omega
  have hlt2 : κ₂ i < m := by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (κ₂ j)) (Finset.mem_univ i)
    omega
  have hval := congrArg Fin.val hcast
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval

/-- Cardinality of `circularGapTuples m s d` when `1 ≤ s`, `1 ≤ d`, and `s * d ≤ m`. -/
theorem card_circularGapTuples_of_le {m s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) :
    (circularGapTuples m s d).card = m * (m - s * d + s - 1).choose (s - 1) := by
  have hinj : Set.InjOn (fun p : Fin m × (Fin (s - 1) → ℕ) ↦ circularGapTuple p.1 p.2)
      (((Finset.univ : Finset (Fin m)) ×ˢ circularGapIncrements m s d :
        Finset (Fin m × (Fin (s - 1) → ℕ))) : Set (Fin m × (Fin (s - 1) → ℕ))) := by
    rw [Finset.coe_product]
    exact circularGapTuple_injOn m hs hd
  rw [circularGapTuples, Finset.card_image_of_injOn hinj,
    Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_circularGapIncrements_of_le hs hd hmsd]

/-- For `1 ≤ s` and `1 ≤ d`, `circularGapTuples m s d = ∅ ↔ m < s * d`. -/
theorem circularGapTuples_eq_empty_iff {m s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    circularGapTuples m s d = ∅ ↔ m < s * d := by
  rw [circularGapTuples, Finset.image_eq_empty, Finset.product_eq_empty,
    circularGapIncrements_eq_empty_iff hs hd]
  simp [Finset.univ_eq_empty_iff]

/-- Exact cardinality of `Combinatorics.circularGapTuples` for `1 ≤ s` and `1 ≤ d`. -/
theorem card_circularGapTuples {m s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularGapTuples m s d).card =
      if s * d ≤ m then m * (m - s * d + s - 1).choose (s - 1) else 0 := by
  split_ifs with h
  · exact card_circularGapTuples_of_le hs hd h
  · rw [(circularGapTuples_eq_empty_iff hs hd).mpr (not_le.mp h), Finset.card_empty]

/-- The unordered support finset `Finset.univ.image t` of a tuple `t : Fin s → Fin m`. -/
def tupleSupport {m s : ℕ} (t : Fin s → Fin m) : Finset (Fin m) :=
  Finset.univ.image t

/-- Definitional unfolding of `Combinatorics.tupleSupport`. -/
theorem tupleSupport_def {m s : ℕ} (t : Fin s → Fin m) :
    tupleSupport t = Finset.univ.image t :=
  rfl

@[simp, grind =]
theorem mem_tupleSupport_iff {m s : ℕ} {t : Fin s → Fin m} {x : Fin m} :
    x ∈ tupleSupport t ↔ ∃ j : Fin s, t j = x := by
  simp [tupleSupport]

private theorem circularGapTuple_injective {m s d : ℕ} [NeZero m] (hd : 1 ≤ d)
    (a : Fin m) {κ : Fin (s - 1) → ℕ} (hκ : κ ∈ circularGapIncrements m s d) :
    Function.Injective (circularGapTuple a κ) := by
  rw [mem_circularGapIncrements_iff] at hκ
  have hpos : ∀ i, 1 ≤ κ i := fun i ↦ le_trans hd (hκ.1 i)
  intro j₁ j₂ heq
  have hcast : Fin.ofNat m (prefixGapSum κ ⟨j₁.1, by omega⟩) =
      Fin.ofNat m (prefixGapSum κ ⟨j₂.1, by omega⟩) :=
    add_left_cancel heq
  have hlt1 : prefixGapSum κ ⟨j₁.1, by omega⟩ < m := by
    have := prefixGapSum_le_last κ ⟨j₁.1, by omega⟩
    omega
  have hlt2 : prefixGapSum κ ⟨j₂.1, by omega⟩ < m := by
    have := prefixGapSum_le_last κ ⟨j₂.1, by omega⟩
    omega
  have hval := congrArg Fin.val hcast
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  have hinj := (prefixGapSum_strictMono hpos).injective hval
  exact Fin.ext (Fin.mk.inj hinj)

/-- Every admissible circular `d`-gapped `s`-tuple (`1 ≤ d`) has distinct coordinates, so its
unordered support has cardinality `s`. -/
theorem card_tupleSupport_of_mem_circularGapTuples {m s d : ℕ} [NeZero m] (hd : 1 ≤ d)
    {t : Fin s → Fin m} (ht : t ∈ circularGapTuples m s d) :
    (tupleSupport t).card = s := by
  rw [mem_circularGapTuples_iff] at ht
  obtain ⟨a, κ, hκ, rfl⟩ := ht
  rw [tupleSupport, Finset.card_image_of_injective _ (circularGapTuple_injective hd a hκ),
    Finset.card_univ, Fintype.card_fin]

/-- Every admissible circular `d`-gapped `s`-tuple (`1 ≤ d`) has unordered support forming an
`s`-element `(d - 1)`-distance independent set of `SimpleGraph.cycleGraph m`. -/
theorem isNDistIndepSet_tupleSupport_of_mem_circularGapTuples {m s d : ℕ} [NeZero m]
    (hd : 1 ≤ d) {t : Fin s → Fin m} (ht : t ∈ circularGapTuples m s d) :
    (SimpleGraph.cycleGraph m).IsNDistIndepSet (d - 1) s (tupleSupport t) := by
  rw [SimpleGraph.isNDistIndepSet_iff]
  refine ⟨?_, card_tupleSupport_of_mem_circularGapTuples hd ht⟩
  rw [mem_circularGapTuples_iff] at ht
  obtain ⟨a, κ, hκ, rfl⟩ := ht
  rw [mem_circularGapIncrements_iff] at hκ
  rw [SimpleGraph.isDistIndepSet_iff]
  intro u hu v hv hne
  simp only [Finset.mem_coe, mem_tupleSupport_iff] at hu hv
  obtain ⟨j₁, rfl⟩ := hu
  obtain ⟨j₂, rfl⟩ := hv
  rw [SimpleGraph.edist_cycleGraph_eq_min, Nat.cast_lt]
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg _ h)
    have hgt : j₂ < j₁ := lt_of_le_of_ne (not_lt.mp hlt) hjne.symm
    simpa [min_comm] using this j₂ j₁ hne.symm hgt
  let S₁ := prefixGapSum κ ⟨j₁.1, by omega⟩
  let S₂ := prefixGapSum κ ⟨j₂.1, by omega⟩
  have hS₁₂ : S₁ ≤ S₂ := by
    have hpos : ∀ i, 1 ≤ κ i := fun i ↦ le_trans hd (hκ.1 i)
    exact (prefixGapSum_strictMono hpos hlt).le
  let Δ := S₂ - S₁
  have hΔ_ge : d ≤ Δ := by
    have hsub := prefixGapSum_sub_eq κ
      (show (⟨j₁.1, by omega⟩ : Fin (s - 1 + 1)) ≤ ⟨j₂.1, by omega⟩ from hlt.le)
    have hmem : (⟨j₁.1, by omega⟩ : Fin (s - 1)) ∈
        Finset.univ.filter fun i : Fin (s - 1) ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, hlt⟩
    calc d ≤ κ ⟨j₁.1, by omega⟩ := hκ.1 _
      _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin (s - 1) ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1, κ i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      _ = Δ := hsub.symm
  have hΔ_le : Δ ≤ m - d := by
    have hS₂_le : S₂ ≤ ∑ i, κ i := prefixGapSum_le_last κ _
    omega
  have hsub21 : circularGapTuple a κ j₂ - circularGapTuple a κ j₁ = Fin.ofNat m Δ := by
    simp only [circularGapTuple]
    have hadd : Fin.ofNat m S₂ = Fin.ofNat m S₁ + Fin.ofNat m Δ := by
      ext
      simp only [Fin.val_add, Fin.val_ofNat]
      rw [← Nat.add_mod, Nat.add_sub_cancel' hS₁₂]
    calc (a + Fin.ofNat m S₂) - (a + Fin.ofNat m S₁)
        = (a + (Fin.ofNat m S₁ + Fin.ofNat m Δ)) - (a + Fin.ofNat m S₁) := by rw [hadd]
      _ = ((a + Fin.ofNat m S₁) + Fin.ofNat m Δ) - (a + Fin.ofNat m S₁) := by rw [add_assoc]
      _ = Fin.ofNat m Δ := add_sub_cancel_left _ _
  have hsub12 : circularGapTuple a κ j₁ - circularGapTuple a κ j₂ = -Fin.ofNat m Δ := by
    rw [← neg_sub, hsub21]
  have hval21 : (circularGapTuple a κ j₂ - circularGapTuple a κ j₁).val = Δ := by
    rw [hsub21, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hval12 : (circularGapTuple a κ j₁ - circularGapTuple a κ j₂).val = m - Δ := by
    have hne0 : Fin.ofNat m Δ ≠ 0 := by
      intro h0
      have hv := congrArg Fin.val h0
      rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    rw [hsub12, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)),
      Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hval12, hval21]
  omega

/-- Helper extracting the sorted `Fin s → ℕ` coordinates of `S.image (· - a)`. -/
private noncomputable def shiftedSortedTuple {m s : ℕ} [NeZero m] {S : Finset (Fin m)}
    (hS : S.card = s) (a : Fin m) : Fin s → ℕ :=
  fun j ↦ ((S.image (· - a)).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h), hS]) j).val

private theorem shiftedSortedTuple_strictMono {m s : ℕ} [NeZero m] {S : Finset (Fin m)}
    (hS : S.card = s) (a : Fin m) :
    StrictMono (shiftedSortedTuple hS a) := by
  intro j₁ j₂ hlt
  exact (S.image (· - a)).orderEmbOfFin _ |>.strictMono hlt

private theorem shiftedSortedTuple_zero {m s : ℕ} [NeZero m] (hs : 1 ≤ s) {S : Finset (Fin m)}
    (hS : S.card = s) {a : Fin m} (ha : a ∈ S) :
    shiftedSortedTuple hS a ⟨0, hs⟩ = 0 := by
  let T := S.image (· - a)
  have hTcard : T.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h), hS]
  let emb := T.orderEmbOfFin hTcard
  have h0T : (0 : Fin m) ∈ T := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
  have hle : emb ⟨0, hs⟩ ≤ 0 := by
    have hmem : (0 : Fin m) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact h0T
    obtain ⟨j, hj⟩ := hmem
    have h0j : (⟨0, hs⟩ : Fin s) ≤ j := Nat.zero_le j.1
    exact (emb.monotone h0j).trans_eq hj
  exact Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)

private theorem circularGapIncrements_of_isNDistIndepSet {m s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) {S : Finset (Fin m)}
    (hS : (SimpleGraph.cycleGraph m).IsNDistIndepSet (d - 1) s S) {a : Fin m} (ha : a ∈ S) :
    ∃ κ ∈ circularGapIncrements m s d,
      circularGapTuple a κ ⟨0, hs⟩ = a ∧ tupleSupport (circularGapTuple a κ) = S := by
  have hScard : S.card = s := hS.card_eq
  have hSindep : (SimpleGraph.cycleGraph m).IsDistIndepSet (d - 1) (S : Set (Fin m)) :=
    hS.isDistIndepSet
  rw [SimpleGraph.isDistIndepSet_iff] at hSindep
  have hgap : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ min (u - v).val (v - u).val := by
    intro u hu v hv hne
    have hlt := hSindep hu hv hne
    rw [SimpleGraph.edist_cycleGraph_eq_min, Nat.cast_lt] at hlt
    omega
  let T := S.image (· - a)
  have hTcard : T.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h), hScard]
  let emb := T.orderEmbOfFin hTcard
  let u : Fin s → ℕ := shiftedSortedTuple hScard a
  let κ : Fin (s - 1) → ℕ := fun i ↦ u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩
  have hu_mono : StrictMono u := shiftedSortedTuple_strictMono hScard a
  have hu_val : ∀ j : Fin s, u j = (emb j).val := fun _ ↦ rfl
  have hmem_S : ∀ j : Fin s, a + emb j ∈ S := fun j ↦ by
    have hm : emb j ∈ T := Finset.orderEmbOfFin_mem T hTcard j
    obtain ⟨y, hyS, hya⟩ := Finset.mem_image.mp hm
    have hy_eq : a + emb j = y := by rw [← hya, add_sub_cancel]
    exact hy_eq ▸ hyS
  have hκ_ge : ∀ i : Fin (s - 1), d ≤ κ i := by
    intro i
    have hi_lt : (emb ⟨i.1, by omega⟩).val < (emb ⟨i.1 + 1, by omega⟩).val :=
      hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hne : a + emb ⟨i.1 + 1, by omega⟩ ≠ a + emb ⟨i.1, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val (add_left_cancel heq)
      omega
    have hg := hgap _ (hmem_S ⟨i.1 + 1, by omega⟩) _ (hmem_S ⟨i.1, by omega⟩) hne
    have hsub : (a + emb ⟨i.1 + 1, by omega⟩) - (a + emb ⟨i.1, by omega⟩) =
        emb ⟨i.1 + 1, by omega⟩ - emb ⟨i.1, by omega⟩ := by
      rw [add_sub_add_left_eq_sub]
    have hval_sub : ((a + emb ⟨i.1 + 1, by omega⟩) - (a + emb ⟨i.1, by omega⟩)).val = κ i := by
      rw [hsub, Fin.coe_sub_iff_le.mpr (emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i.1)))]
      rfl
    have hmin := le_trans hg (min_le_left _ _)
    rw [hval_sub] at hmin
    exact hmin
  have hpref_u : ∀ j : Fin s, prefixGapSum κ ⟨j.1, by omega⟩ = u j := by
    intro ⟨jv, hjv⟩
    induction jv with
    | zero =>
      change prefixGapSum κ 0 = u ⟨0, hjv⟩
      rw [prefixGapSum_zero]
      exact (shiftedSortedTuple_zero hs hScard ha).symm
    | succ jv ih =>
      have hjv' : jv < s := Nat.lt_of_succ_lt hjv
      have hjidx : (⟨jv + 1, by omega⟩ : Fin (s - 1 + 1)) =
          (⟨jv, by omega⟩ : Fin (s - 1)).succ := rfl
      have hcast : (⟨(⟨jv, hjv'⟩ : Fin s).1, by omega⟩ : Fin (s - 1 + 1)) =
          (⟨jv, by omega⟩ : Fin (s - 1)).castSucc := rfl
      rw [hjidx, prefixGapSum_succ, ← hcast, ih hjv']
      have hle : u ⟨jv, hjv'⟩ ≤ u ⟨jv + 1, hjv⟩ :=
        (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self jv))).le
      change u ⟨jv, hjv'⟩ + (u ⟨jv + 1, hjv⟩ - u ⟨jv, hjv'⟩) = u ⟨jv + 1, hjv⟩
      omega
  have hsum_le : d + ∑ i : Fin (s - 1), κ i ≤ m := by
    have hlast : ∑ i : Fin (s - 1), κ i = u ⟨s - 1, by omega⟩ := by
      have hp := hpref_u ⟨s - 1, by omega⟩
      have hl : (⟨s - 1, by omega⟩ : Fin (s - 1 + 1)) = Fin.last (s - 1) := rfl
      rw [hl, prefixGapSum_last] at hp
      exact hp
    rw [hlast]
    rcases eq_or_lt_of_le hs with rfl | hs2
    · have h0 : u ⟨0, hs⟩ = 0 := shiftedSortedTuple_zero hs hScard ha
      have h10 : (⟨1 - 1, by omega⟩ : Fin 1) = ⟨0, hs⟩ := rfl
      rw [h10, h0, add_zero]
      simpa using hmsd
    · have h0lt : (emb ⟨0, hs⟩).val < (emb ⟨s - 1, by omega⟩).val :=
        hu_mono (Fin.mk_lt_mk.mpr (by omega))
      have hne : a + emb ⟨0, hs⟩ ≠ a + emb ⟨s - 1, by omega⟩ := fun heq ↦ by
        have hv := congrArg Fin.val (add_left_cancel heq)
        omega
      have hg := hgap _ (hmem_S ⟨0, hs⟩) _ (hmem_S ⟨s - 1, by omega⟩) hne
      have h0emb : emb ⟨0, hs⟩ = 0 := by
        ext
        exact shiftedSortedTuple_zero hs hScard ha
      have hsub : (a + emb ⟨0, hs⟩) - (a + emb ⟨s - 1, by omega⟩) =
          -(emb ⟨s - 1, by omega⟩) := by
        rw [h0emb, add_zero, sub_add_eq_sub_sub, sub_self, zero_sub]
      have hne_last : emb ⟨s - 1, by omega⟩ ≠ 0 := by
        intro h0
        have hv := congrArg Fin.val h0
        have h0' : (emb ⟨0, hs⟩).val = 0 := congrArg Fin.val h0emb
        omega
      have hval_sub : ((a + emb ⟨0, hs⟩) - (a + emb ⟨s - 1, by omega⟩)).val =
          m - (emb ⟨s - 1, by omega⟩).val := by
        rw [hsub, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_last h))]
      have hmin := le_trans hg (min_le_left _ _)
      rw [hval_sub] at hmin
      have hult : (emb ⟨s - 1, by omega⟩).val < m := (emb ⟨s - 1, by omega⟩).isLt
      rw [hu_val]
      omega
  have hκ_mem : κ ∈ circularGapIncrements m s d :=
    mem_circularGapIncrements_iff.mpr ⟨hκ_ge, hsum_le⟩
  refine ⟨κ, hκ_mem, circularGapTuple_zero hs a κ, ?_⟩
  ext y
  rw [mem_tupleSupport_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have htu : Fin.ofNat m (prefixGapSum κ ⟨j.1, by omega⟩) = emb j := by
      rw [hpref_u j, hu_val]
      exact Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (emb j).isLt])
    rw [circularGapTuple, htu]
    exact hmem_S j
  · intro hy
    have hyT : y - a ∈ T := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hy_range : y - a ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hyT
    obtain ⟨j, hj⟩ := hy_range
    refine ⟨j, ?_⟩
    have htu : Fin.ofNat m (prefixGapSum κ ⟨j.1, by omega⟩) = emb j := by
      rw [hpref_u j, hu_val]
      exact Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (emb j).isLt])
    rw [circularGapTuple, htu, hj, add_sub_cancel]

/-- **Exact `s`-to-`1` fiber correspondence**: every `s`-element `(d - 1)`-distance independent
subset `S` of `cycleGraph m` (`1 ≤ s`, `1 ≤ d`, `s * d ≤ m`) supports exactly `s` admissible
circular `d`-gapped `s`-tuples, indexed bijectively by `t ↦ t ⟨0, hs⟩ ∈ S`. -/
theorem card_filter_circularGapTuples_tupleSupport_eq {m s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) {S : Finset (Fin m)}
    (hS : (SimpleGraph.cycleGraph m).IsNDistIndepSet (d - 1) s S) :
    ((circularGapTuples m s d).filter fun t ↦ tupleSupport t = S).card = s := by
  have hScard : S.card = s := hS.card_eq
  suffices h : ((circularGapTuples m s d).filter fun t ↦ tupleSupport t = S).card = S.card from
    h.trans hScard
  refine Finset.card_bij (fun t _ ↦ t ⟨0, hs⟩) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_circularGapTuples_iff] at ht
    rw [← ht.2, mem_tupleSupport_iff]
    exact ⟨⟨0, hs⟩, rfl⟩
  · simp only [Finset.mem_filter, mem_circularGapTuples_iff] at ht₁ ht₂
    obtain ⟨⟨a₁, κ₁, hκ₁, rfl⟩, hsup₁⟩ := ht₁
    obtain ⟨⟨a₂, κ₂, hκ₂, rfl⟩, hsup₂⟩ := ht₂
    have ha : a₁ = a₂ := by simpa [circularGapTuple_zero hs] using heq
    subst ha
    have hκ₁' := hκ₁
    have hκ₂' := hκ₂
    rw [mem_circularGapIncrements_iff] at hκ₁' hκ₂'
    let g₁ : Fin s → ℕ := fun j ↦ prefixGapSum κ₁ ⟨j.1, by omega⟩
    let g₂ : Fin s → ℕ := fun j ↦ prefixGapSum κ₂ ⟨j.1, by omega⟩
    have him12 : Finset.univ.image g₁ = Finset.univ.image g₂ := by
      let f : Fin m → ℕ := fun x ↦ (x - a₁).val
      have him_eq : (tupleSupport (circularGapTuple a₁ κ₁)).image f =
          (tupleSupport (circularGapTuple a₁ κ₂)).image f := by
        rw [hsup₁, hsup₂]
      have hsub : ∀ κ : Fin (s - 1) → ℕ, κ ∈ circularGapIncrements m s d →
          (tupleSupport (circularGapTuple a₁ κ)).image f =
            Finset.univ.image fun j : Fin s ↦ prefixGapSum κ ⟨j.1, by omega⟩ := by
        intro κ hκ
        rw [mem_circularGapIncrements_iff] at hκ
        ext z
        simp only [Finset.mem_image, mem_tupleSupport_iff, f, circularGapTuple]
        constructor
        · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
          have hlt : prefixGapSum κ ⟨j.1, by omega⟩ < m := by
            have := prefixGapSum_le_last κ ⟨j.1, by omega⟩; omega
          refine ⟨j, Finset.mem_univ _, ?_⟩
          rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
        · rintro ⟨j, _, rfl⟩
          have hlt : prefixGapSum κ ⟨j.1, by omega⟩ < m := by
            have := prefixGapSum_le_last κ ⟨j.1, by omega⟩; omega
          refine ⟨a₁ + Fin.ofNat m (prefixGapSum κ ⟨j.1, by omega⟩), ⟨j, rfl⟩, ?_⟩
          rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hsub κ₁ hκ₁, hsub κ₂ hκ₂] at him_eq
      exact him_eq
    have hpos1 : ∀ i, 1 ≤ κ₁ i := fun i ↦ le_trans hd (hκ₁'.1 i)
    have hpos2 : ∀ i, 1 ≤ κ₂ i := fun i ↦ le_trans hd (hκ₂'.1 i)
    have hg1_mono : StrictMono g₁ := fun j₁ j₂ h ↦
      prefixGapSum_strictMono hpos1
        (show (⟨j₁.1, by omega⟩ : Fin (s - 1 + 1)) < ⟨j₂.1, by omega⟩ from h)
    have hg2_mono : StrictMono g₂ := fun j₁ j₂ h ↦
      prefixGapSum_strictMono hpos2
        (show (⟨j₁.1, by omega⟩ : Fin (s - 1 + 1)) < ⟨j₂.1, by omega⟩ from h)
    let T := Finset.univ.image g₁
    have hTcard : T.card = s := by
      rw [Finset.card_image_of_injective _ hg1_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hg_eq : g₁ = g₂ := by
      have hg1_eq : g₁ = T.orderEmbOfFin hTcard :=
        Finset.orderEmbOfFin_unique hTcard
          (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hg1_mono
      have hg2_eq : g₂ = T.orderEmbOfFin hTcard :=
        Finset.orderEmbOfFin_unique hTcard (fun j ↦ by
          rw [show T = Finset.univ.image g₂ from him12]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hg2_mono
      exact hg1_eq.trans hg2_eq.symm
    have hκ_eq : κ₁ = κ₂ := by
      ext i
      have hsucc := congrFun hg_eq ⟨i.1 + 1, by omega⟩
      have hcur := congrFun hg_eq ⟨i.1, by omega⟩
      have hidx : (⟨i.1 + 1, by omega⟩ : Fin (s - 1 + 1)) = i.succ := rfl
      have hidx0 : (⟨i.1, by omega⟩ : Fin (s - 1 + 1)) = i.castSucc := rfl
      dsimp only [g₁, g₂] at hsucc hcur
      rw [hidx, prefixGapSum_succ, prefixGapSum_succ, ← hidx0, hcur] at hsucc
      exact add_left_cancel hsucc
    subst hκ_eq
    rfl
  · obtain ⟨κ, hκ, h0, hsup⟩ := circularGapIncrements_of_isNDistIndepSet hs hd hmsd hS ha
    exact ⟨circularGapTuple a κ, Finset.mem_filter.mpr ⟨mem_circularGapTuples_iff.mpr
      ⟨a, κ, hκ, rfl⟩, hsup⟩, h0⟩

end OrderedCircularTuples

end Combinatorics

/-! ### 3. Linear and Circular Kaplansky Lemmas on `pathGraph` and `cycleGraph` -/

namespace SimpleGraph

section KaplanskyPath

/-- Exact characterization of `(d - 1)`-distance independent sets in `SimpleGraph.pathGraph n`
for `1 ≤ d`: distinct elements `u ≠ v` satisfy `d ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ))`. -/
theorem isDistIndepSet_pathGraph_iff {n d : ℕ} (hd : 1 ≤ d) {S : Set (Fin n)} :
    (pathGraph n).IsDistIndepSet (d - 1) S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → d ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  rw [isDistIndepSet_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h u hu v hv hne ↦ ?_⟩
  · have hlt := h hu hv hne
    rw [edist_pathGraph, Nat.cast_lt] at hlt
    omega
  · rw [edist_pathGraph, Nat.cast_lt]
    have hg := h hu hv hne
    omega

/-- Exact characterization of `s`-element `(d - 1)`-distance independent sets in
`SimpleGraph.pathGraph n` for `1 ≤ d`. -/
theorem isNDistIndepSet_pathGraph_iff {n s d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)} :
    (pathGraph n).IsNDistIndepSet (d - 1) s S ↔
      S.card = s ∧
        ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v →
          d ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  rw [isNDistIndepSet_iff, isDistIndepSet_pathGraph_iff hd, and_comm]
  rfl

private lemma pathGraph_gap_mul_add {n s d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)}
    (hS : (pathGraph n).IsNDistIndepSet (d - 1) s S) {a b : Fin s} (hab : a ≤ b) :
    (S.orderEmbOfFin hS.card_eq a).val + (b.1 - a.1) * d ≤
      (S.orderEmbOfFin hS.card_eq b).val := by
  have hS' := (isNDistIndepSet_pathGraph_iff hd).mp hS
  let emb := S.orderEmbOfFin hS.card_eq
  obtain ⟨av, hav⟩ := a
  obtain ⟨bv, hbv⟩ := b
  change (emb ⟨av, hav⟩).val + (bv - av) * d ≤ (emb ⟨bv, hbv⟩).val
  have habv : av ≤ bv := hab
  obtain ⟨t, ht⟩ : ∃ t, bv = av + t := ⟨bv - av, by omega⟩
  subst ht
  induction t with
  | zero => simp
  | succ t ih =>
    have havt : av + t < s := by omega
    have hih := ih havt (Nat.le_add_right av t) (Nat.le_add_right av t)
    have hstep : emb ⟨av + t, havt⟩ < emb ⟨av + (t + 1), hbv⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hdist := hS'.2 (Finset.orderEmbOfFin_mem S hS.card_eq ⟨av + t, havt⟩)
      (Finset.orderEmbOfFin_mem S hS.card_eq ⟨av + (t + 1), hbv⟩) hstep.ne
    have hv : (emb ⟨av + t, havt⟩).val < (emb ⟨av + (t + 1), hbv⟩).val := hstep
    dsimp only [emb] at hv
    have h1 : d ≤ (emb ⟨av + (t + 1), hbv⟩).val - (emb ⟨av + t, havt⟩).val := by
      dsimp only [emb]
      have habs : Int.natAbs ((((S.orderEmbOfFin hS.card_eq) ⟨av + t, havt⟩).val : ℤ) -
          (((S.orderEmbOfFin hS.card_eq) ⟨av + (t + 1), hbv⟩).val : ℤ)) =
          ((S.orderEmbOfFin hS.card_eq) ⟨av + (t + 1), hbv⟩).val -
            ((S.orderEmbOfFin hS.card_eq) ⟨av + t, havt⟩).val := by
        omega
      omega
    rw [Nat.add_sub_cancel_left] at hih ⊢
    change (emb ⟨av, hav⟩).val + (t + 1) * d ≤ (emb ⟨av + (t + 1), hbv⟩).val
    calc (emb ⟨av, hav⟩).val + (t + 1) * d
        = (emb ⟨av, hav⟩).val + t * d + d := by rw [Nat.succ_mul, ← add_assoc]
      _ ≤ (emb ⟨av + t, havt⟩).val + d := Nat.add_le_add_right hih d
      _ ≤ (emb ⟨av + (t + 1), hbv⟩).val := by omega

private lemma pathGraph_compressed_strictMono {n s d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)}
    (hS : (pathGraph n).IsNDistIndepSet (d - 1) s S) :
    StrictMono fun r : Fin s ↦ (S.orderEmbOfFin hS.card_eq r).val - r.1 * (d - 1) := by
  intro r₁ r₂ hlt
  have h1s : r₁.1 < s := r₁.isLt
  let z : Fin s := ⟨0, lt_of_le_of_lt (Nat.zero_le r₁.1) h1s⟩
  have hz0 : z ≤ r₁ := Nat.zero_le r₁.1
  obtain ⟨t, ht⟩ : ∃ t, r₂.1 = r₁.1 + (t + 1) := ⟨r₂.1 - r₁.1 - 1, by omega⟩
  have hgap1 := pathGraph_gap_mul_add hd hS hz0
  have hgap12 := pathGraph_gap_mul_add hd hS hlt.le
  change (S.orderEmbOfFin hS.card_eq z).val + (r₁.1 - 0) * d ≤
    (S.orderEmbOfFin hS.card_eq r₁).val at hgap1
  rw [Nat.sub_zero] at hgap1
  rw [ht, Nat.add_sub_cancel_left] at hgap12
  have hmul1 : r₁.1 * (d - 1) ≤ r₁.1 * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
  have hmul2 : r₂.1 * (d - 1) = r₁.1 * (d - 1) + (t + 1) * (d - 1) := by rw [ht, Nat.add_mul]
  have hmul_sub : (t + 1) * (d - 1) + (t + 1) = (t + 1) * d := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hd]
  have hr₁_ge : r₁.1 * (d - 1) ≤ (S.orderEmbOfFin hS.card_eq r₁).val := le_trans hmul1 (by omega)
  change (S.orderEmbOfFin hS.card_eq r₁).val - r₁.1 * (d - 1) <
    (S.orderEmbOfFin hS.card_eq r₂).val - r₂.1 * (d - 1)
  omega

private lemma pathGraph_compressed_lt {n k d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)}
    (hS : (pathGraph n).IsNDistIndepSet (d - 1) (k + 1) S) (r : Fin (k + 1)) :
    (S.orderEmbOfFin hS.card_eq r).val - r.1 * (d - 1) < n - k * (d - 1) := by
  let z : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hgap0 := pathGraph_gap_mul_add hd hS (show z ≤ r from Nat.zero_le r.1)
  change (S.orderEmbOfFin hS.card_eq z).val + (r.1 - 0) * d ≤
    (S.orderEmbOfFin hS.card_eq r).val at hgap0
  rw [Nat.sub_zero] at hgap0
  have hrlast : r ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := Nat.le_of_lt_succ r.isLt
  have hgap_last := pathGraph_gap_mul_add hd hS hrlast
  change (S.orderEmbOfFin hS.card_eq r).val + (k - r.1) * d ≤
    (S.orderEmbOfFin hS.card_eq ⟨k, Nat.lt_succ_self k⟩).val at hgap_last
  have hn_last : (S.orderEmbOfFin hS.card_eq ⟨k, Nat.lt_succ_self k⟩).val < n :=
    (S.orderEmbOfFin hS.card_eq ⟨k, Nat.lt_succ_self k⟩).isLt
  have hmul1 : r.1 * (d - 1) ≤ r.1 * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
  have hrk : r.1 ≤ k := Nat.le_of_lt_succ r.isLt
  have hmul_k : k * (d - 1) = r.1 * (d - 1) + (k - r.1) * (d - 1) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hrk]
  have hmul_kr : (k - r.1) * (d - 1) ≤ (k - r.1) * d :=
    Nat.mul_le_mul_left _ (Nat.sub_le d 1)
  have hr_le : r.1 * (d - 1) ≤ (S.orderEmbOfFin hS.card_eq r).val := le_trans hmul1 (by omega)
  omega

private lemma ncard_isNDistIndepSet_pathGraph_zero {n d : ℕ} :
    {S : Finset (Fin n) | (pathGraph n).IsNDistIndepSet (d - 1) 0 S}.ncard = 1 := by
  have h : {S : Finset (Fin n) | (pathGraph n).IsNDistIndepSet (d - 1) 0 S} = {∅} := by
    ext S
    simp only [Set.mem_ofPred_eq, isNDistIndepSet_iff, Finset.card_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0 ▸ by simp, h0⟩⟩
  rw [h, Set.ncard_singleton]

/-- **Linear Kaplansky Lemma**: for `1 ≤ d`, the number of `s`-element `(d - 1)`-distance
independent subsets of `SimpleGraph.pathGraph n` equals
`Nat.choose (n - (s - 1) * (d - 1)) s`. -/
theorem ncard_isNDistIndepSet_pathGraph (n s d : ℕ) (hd : 1 ≤ d) :
    {S : Finset (Fin n) | (pathGraph n).IsNDistIndepSet (d - 1) s S}.ncard =
      (n - (s - 1) * (d - 1)).choose s := by
  classical
  let ℐ : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ (pathGraph n).IsNDistIndepSet (d - 1) s S
  have hnc : {S : Finset (Fin n) | (pathGraph n).IsNDistIndepSet (d - 1) s S}.ncard = ℐ.card := by
    rw [← Set.ncard_coe_finset ℐ]
    congr 1
    ext S
    simp [ℐ]
  rw [hnc]
  cases s with
  | zero =>
    rw [← hnc]
    simpa using ncard_isNDistIndepSet_pathGraph_zero
  | succ k =>
    let s := k + 1
    by_cases hn : n < k * d + 1
    · have hempty : ℐ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [Finset.mem_filter] at hS
        have hgap := pathGraph_gap_mul_add hd hS.2
          (show (⟨0, Nat.succ_pos k⟩ : Fin s) ≤ ⟨k, Nat.lt_succ_self k⟩ from Nat.zero_le k)
        have hlt_n := (S.orderEmbOfFin hS.2.card_eq ⟨k, Nat.lt_succ_self k⟩).isLt
        change (S.orderEmbOfFin hS.2.card_eq ⟨0, Nat.succ_pos k⟩).val + (k - 0) * d ≤
          (S.orderEmbOfFin hS.2.card_eq ⟨k, Nat.lt_succ_self k⟩).val at hgap
        rw [Nat.sub_zero] at hgap
        omega
      have hchoose : n - k * (d - 1) < k + 1 := by
        have hmul : k * (d - 1) + k = k * d := by
          calc k * (d - 1) + k = k * (d - 1 + 1) := by rw [Nat.mul_add, mul_one]
            _ = k * d := by rw [Nat.sub_add_cancel hd]
        omega
      rw [hempty, Finset.card_empty]
      exact (Nat.choose_eq_zero_of_lt hchoose).symm
    · push Not at hn
      let m := n - k * (d - 1)
      let compress (S : Finset (Fin n)) (hS : (pathGraph n).IsNDistIndepSet (d - 1) s S) :
          Fin s → Fin m := fun r ↦
        ⟨(S.orderEmbOfFin hS.card_eq r).val - r.1 * (d - 1),
          pathGraph_compressed_lt hd hS r⟩
      have hcompress_mono (S : Finset (Fin n))
          (hS : (pathGraph n).IsNDistIndepSet (d - 1) s S) :
          StrictMono (compress S hS) := fun r₁ r₂ hlt ↦
        pathGraph_compressed_strictMono hd hS hlt
      have hpow : (n - (k + 1 - 1) * (d - 1)).choose (k + 1) =
          ((Finset.univ : Finset (Fin m)).powersetCard s).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rfl
      rw [hpow]
      refine Finset.card_bij
        (fun S hS ↦ Finset.univ.image (compress S (Finset.mem_filter.mp hS).2))
        (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun T hT ↦ ?_)
      · rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _
            (hcompress_mono S (Finset.mem_filter.mp hS).2).injective,
          Finset.card_univ, Fintype.card_fin]
      · have hS₁' := (Finset.mem_filter.mp hS₁).2
        have hS₂' := (Finset.mem_filter.mp hS₂).2
        have hTcard : (Finset.univ.image (compress S₁ hS₁')).card = s := by
          rw [Finset.card_image_of_injective _ (hcompress_mono S₁ hS₁').injective,
            Finset.card_univ, Fintype.card_fin]
        have hf₁ : compress S₁ hS₁' =
            (Finset.univ.image (compress S₁ hS₁')).orderEmbOfFin hTcard :=
          Finset.orderEmbOfFin_unique hTcard
            (fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
            (hcompress_mono S₁ hS₁')
        have hf₂ : compress S₂ hS₂' =
            (Finset.univ.image (compress S₁ hS₁')).orderEmbOfFin hTcard :=
          Finset.orderEmbOfFin_unique hTcard (fun r ↦ by
            rw [h]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
            (hcompress_mono S₂ hS₂')
        have hcomp_eq : compress S₁ hS₁' = compress S₂ hS₂' := hf₁.trans hf₂.symm
        ext x
        rw [← Finset.image_orderEmbOfFin_univ S₁ hS₁'.card_eq,
          ← Finset.image_orderEmbOfFin_univ S₂ hS₂'.card_eq]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hemb_eq : S₁.orderEmbOfFin hS₁'.card_eq = S₂.orderEmbOfFin hS₂'.card_eq := by
          ext r
          have hr := congrArg Fin.val (congrFun hcomp_eq r)
          have h1 := pathGraph_gap_mul_add hd hS₁'
            (show (⟨0, Nat.succ_pos k⟩ : Fin s) ≤ r from Nat.zero_le r.1)
          have h2 := pathGraph_gap_mul_add hd hS₂'
            (show (⟨0, Nat.succ_pos k⟩ : Fin s) ≤ r from Nat.zero_le r.1)
          have hmul : r.1 * (d - 1) ≤ r.1 * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
          dsimp only [compress] at hr
          change (S₁.orderEmbOfFin hS₁'.card_eq ⟨0, Nat.succ_pos k⟩).val + (r.1 - 0) * d ≤
            (S₁.orderEmbOfFin hS₁'.card_eq r).val at h1
          change (S₂.orderEmbOfFin hS₂'.card_eq ⟨0, Nat.succ_pos k⟩).val + (r.1 - 0) * d ≤
            (S₂.orderEmbOfFin hS₂'.card_eq r).val at h2
          rw [Nat.sub_zero] at h1 h2
          have hle1 : r.1 * (d - 1) ≤ (S₁.orderEmbOfFin hS₁'.card_eq r).val :=
            le_trans hmul (by omega)
          have hle2 : r.1 * (d - 1) ≤ (S₂.orderEmbOfFin hS₂'.card_eq r).val :=
            le_trans hmul (by omega)
          omega
        rw [hemb_eq]
      · rw [Finset.mem_powersetCard] at hT
        let embT := T.orderEmbOfFin hT.2
        let f : Fin s → Fin n := fun r ↦
          ⟨(embT r).val + r.1 * (d - 1), by
            have hrk : r.1 ≤ k := Nat.le_of_lt_succ r.isLt
            have hle_m : (embT r).val ≤ m - 1 - (k - r.1) := by
              have htail : ∀ a b : Fin s, a ≤ b →
                  (embT a).val + (b.1 - a.1) ≤ (embT b).val := by
                intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab
                have habv : av ≤ bv := hab
                change (embT ⟨av, hav⟩).val + (bv - av) ≤ (embT ⟨bv, hbv⟩).val
                obtain ⟨t, ht⟩ : ∃ t, bv = av + t := ⟨bv - av, by omega⟩
                subst ht
                induction t with
                | zero => simp
                | succ t ih =>
                  have hlt : embT ⟨av + t, by omega⟩ < embT ⟨av + (t + 1), hbv⟩ :=
                    embT.strictMono (Fin.mk_lt_mk.mpr (by omega))
                  have hih := ih (by omega) (Nat.le_add_right av t) (Nat.le_add_right av t)
                  have hv : (embT ⟨av + t, by omega⟩).val < (embT ⟨av + (t + 1), hbv⟩).val := hlt
                  rw [Nat.add_sub_cancel_left] at hih ⊢
                  omega
              have hlast := htail r ⟨k, Nat.lt_succ_self k⟩ hrk
              change (embT r).val + (k - r.1) ≤ (embT ⟨k, Nat.lt_succ_self k⟩).val at hlast
              have hm_last := (embT ⟨k, Nat.lt_succ_self k⟩).isLt
              omega
            have hmul_k : k * (d - 1) = r.1 * (d - 1) + (k - r.1) * (d - 1) := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hrk]
            have hkr : k - r.1 ≤ (k - r.1) * d := Nat.le_mul_of_pos_right _ hd
            have hmul_kr : k - r.1 + (k - r.1) * (d - 1) = (k - r.1) * d := by
              calc k - r.1 + (k - r.1) * (d - 1)
                  = (k - r.1) * 1 + (k - r.1) * (d - 1) := by rw [mul_one]
                _ = (k - r.1) * (1 + (d - 1)) := by rw [Nat.mul_add]
                _ = (k - r.1) * d := by rw [Nat.add_sub_cancel' hd]
            omega⟩
        have hf_mono : StrictMono f := fun r₁ r₂ hlt ↦ by
          have hltT : (embT r₁).val < (embT r₂).val := embT.strictMono hlt
          have hle_mul : r₁.1 * (d - 1) ≤ r₂.1 * (d - 1) := Nat.mul_le_mul_right _ hlt.le
          change (embT r₁).val + r₁.1 * (d - 1) < (embT r₂).val + r₂.1 * (d - 1)
          omega
        let S := Finset.univ.image f
        have hScard : S.card = s := by
          rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ,
            Fintype.card_fin]
        have hS_indep : (pathGraph n).IsNDistIndepSet (d - 1) s S := by
          rw [isNDistIndepSet_pathGraph_iff hd]
          refine ⟨hScard, fun u hu v hv hne ↦ ?_⟩
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
          obtain ⟨r₁, rfl⟩ := hu
          obtain ⟨r₂, rfl⟩ := hv
          wlog hlt : r₁ < r₂ generalizing r₁ r₂
          · have hgt : r₂ < r₁ :=
              lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (congrArg f h).symm
            have hres := this r₂ r₁ hne.symm hgt
            have hsym : Int.natAbs (((f r₂).val : ℤ) - ((f r₁).val : ℤ)) =
                Int.natAbs (((f r₁).val : ℤ) - ((f r₂).val : ℤ)) := by
              rw [← Int.natAbs_neg, neg_sub]
            exact hsym ▸ hres
          have hltT : (embT r₁).val < (embT r₂).val := embT.strictMono hlt
          have hstep : r₁.1 + 1 ≤ r₂.1 := hlt
          have hmul_le : r₁.1 * (d - 1) + (d - 1) ≤ r₂.1 * (d - 1) := by
            calc r₁.1 * (d - 1) + (d - 1) = (r₁.1 + 1) * (d - 1) := by rw [Nat.succ_mul]
              _ ≤ r₂.1 * (d - 1) := Nat.mul_le_mul_right _ hstep
          change d ≤ Int.natAbs (((f r₁).val : ℤ) - ((f r₂).val : ℤ))
          dsimp only [f]
          have hltf : (embT r₁).val + r₁.1 * (d - 1) + d ≤ (embT r₂).val + r₂.1 * (d - 1) := by
            omega
          have hnat : Int.natAbs ((((embT r₁).val + r₁.1 * (d - 1) : ℕ) : ℤ) -
              (((embT r₂).val + r₂.1 * (d - 1) : ℕ) : ℤ)) =
              ((embT r₂).val + r₂.1 * (d - 1)) - ((embT r₁).val + r₁.1 * (d - 1)) := by
            omega
          omega
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_indep⟩, ?_⟩
        have hf_emb : f = S.orderEmbOfFin hS_indep.card_eq :=
          Finset.orderEmbOfFin_unique hS_indep.card_eq
            (fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩) hf_mono
        have hcomp_eq : compress S hS_indep = embT := by
          ext r
          change (S.orderEmbOfFin hS_indep.card_eq r).val - r.1 * (d - 1) = (embT r).val
          rw [← hf_emb]
          dsimp only [f]
          omega
        rw [hcomp_eq, Finset.image_orderEmbOfFin_univ T hT.2]

end KaplanskyPath

section KaplanskyCycle

/-- Exact characterization of `(d - 1)`-distance independent sets in `SimpleGraph.cycleGraph m`
for `1 ≤ d`: distinct elements `u ≠ v` satisfy `d ≤ min (u - v).val (v - u).val`. -/
theorem isDistIndepSet_cycleGraph_iff {m d : ℕ} (hd : 1 ≤ d) {S : Set (Fin m)} :
    (cycleGraph m).IsDistIndepSet (d - 1) S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → d ≤ min (u - v).val (v - u).val := by
  rw [isDistIndepSet_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h u hu v hv hne ↦ ?_⟩
  · have hlt := h hu hv hne
    rw [edist_cycleGraph_eq_min, Nat.cast_lt] at hlt
    omega
  · rw [edist_cycleGraph_eq_min, Nat.cast_lt]
    have hg := h hu hv hne
    omega

/-- Exact characterization of `s`-element `(d - 1)`-distance independent sets in
`SimpleGraph.cycleGraph m` for `1 ≤ d`. -/
theorem isNDistIndepSet_cycleGraph_iff {m s d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin m)} :
    (cycleGraph m).IsNDistIndepSet (d - 1) s S ↔
      S.card = s ∧
        ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → d ≤ min (u - v).val (v - u).val := by
  rw [isNDistIndepSet_iff, isDistIndepSet_cycleGraph_iff hd, and_comm]
  rfl

/-- **Double-counting identity for Circular Kaplansky Lemma**: whenever `1 ≤ s`, `1 ≤ d`, and
`s * d ≤ m`, `s * #{S | (cycleGraph m).IsNDistIndepSet (d - 1) s S} =
m * (m - s * d + s - 1).choose (s - 1)`. -/
theorem mul_ncard_isNDistIndepSet_cycleGraph {m s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) :
    s * {S : Finset (Fin m) | (cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard =
      m * (m - s * d + s - 1).choose (s - 1) := by
  classical
  let ℐ := (Finset.univ : Finset (Finset (Fin m))).filter
    fun S ↦ (cycleGraph m).IsNDistIndepSet (d - 1) s S
  have hnc : {S : Finset (Fin m) | (cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard = ℐ.card := by
    rw [← Set.ncard_coe_finset ℐ]
    congr 1
    ext S
    simp [ℐ]
  rw [hnc]
  have hmaps : ∀ t ∈ Combinatorics.circularGapTuples m s d,
      Combinatorics.tupleSupport t ∈ ℐ := fun t ht ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Combinatorics.isNDistIndepSet_tupleSupport_of_mem_circularGapTuples hd ht⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hconst : ∀ S ∈ ℐ,
      ((Combinatorics.circularGapTuples m s d).filter
        fun t ↦ Combinatorics.tupleSupport t = S).card = s := fun S hS ↦
    Combinatorics.card_filter_circularGapTuples_tupleSupport_eq hs hd hmsd
      (Finset.mem_filter.mp hS).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm ℐ.card s] at hsum
  rw [← hsum, Combinatorics.card_circularGapTuples_of_le hs hd hmsd]

/-- **Circular Kaplansky Lemma**: for `1 ≤ s`, `1 ≤ d`, and `s * d ≤ m`, the number of `s`-element
`(d - 1)`-distance independent subsets of `SimpleGraph.cycleGraph m` equals
`(m * (m - s * d + s - 1).choose (s - 1)) / s`. -/
theorem ncard_isNDistIndepSet_cycleGraph {m s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) :
    {S : Finset (Fin m) | (cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard =
      (m * (m - s * d + s - 1).choose (s - 1)) / s := by
  have hm_ne : NeZero m := ⟨by
    have := Nat.mul_pos hs hd
    omega⟩
  have hmul := mul_ncard_isNDistIndepSet_cycleGraph (m := m) hs hd hmsd
  exact Nat.eq_div_of_mul_eq_right (by omega) hmul

/-- Vanishing of the circular Kaplansky family whenever `2 ≤ s` and `m < s * d`. -/
theorem ncard_isNDistIndepSet_cycleGraph_of_lt {m s d : ℕ}
    (hs : 2 ≤ s) (hd : 1 ≤ d) (hmsd : m < s * d) :
    {S : Finset (Fin m) | (cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard = 0 := by
  rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro S hS
  have hS' := (isNDistIndepSet_cycleGraph_iff hd).mp hS
  let emb := S.orderEmbOfFin hS'.1
  have hgap : ∀ r : ℕ, (hr : r < s) →
      (emb ⟨0, by omega⟩).val + r * d ≤ (emb ⟨r, hr⟩).val := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r < s := Nat.lt_of_succ_lt hr
      have hlt : emb ⟨r, hr'⟩ < emb ⟨r + 1, hr⟩ :=
        emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hne : emb ⟨r, hr'⟩ ≠ emb ⟨r + 1, hr⟩ := hlt.ne
      have hg := hS'.2 (Finset.orderEmbOfFin_mem S hS'.1 ⟨r, hr'⟩)
        (Finset.orderEmbOfFin_mem S hS'.1 ⟨r + 1, hr⟩) hne
      have hv : (emb ⟨r, hr'⟩).val < (emb ⟨r + 1, hr⟩).val := hlt
      have hsub : ((emb ⟨r + 1, hr⟩) - (emb ⟨r, hr'⟩)).val =
          (emb ⟨r + 1, hr⟩).val - (emb ⟨r, hr'⟩).val :=
        Fin.coe_sub_iff_le.mpr hlt.le
      have hmin := le_trans hg (min_le_right _ _)
      rw [hsub] at hmin
      have ih' := ih hr'
      have hmul : (r + 1) * d = r * d + d := Nat.succ_mul r d
      omega
  have hlast := hgap (s - 1) (by omega)
  have hlt0 : emb ⟨0, by omega⟩ < emb ⟨s - 1, by omega⟩ :=
    emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hne0 : emb ⟨0, by omega⟩ ≠ emb ⟨s - 1, by omega⟩ := hlt0.ne
  have hg_ret := hS'.2 (Finset.orderEmbOfFin_mem S hS'.1 ⟨0, by omega⟩)
    (Finset.orderEmbOfFin_mem S hS'.1 ⟨s - 1, by omega⟩) hne0
  have hsub_ret : (emb ⟨0, by omega⟩ - emb ⟨s - 1, by omega⟩).val =
      m + (emb ⟨0, by omega⟩).val - (emb ⟨s - 1, by omega⟩).val := by
    rw [Fin.coe_sub_iff_lt.mpr hlt0]
  have hmin_ret := le_trans hg_ret (min_le_left _ _)
  rw [hsub_ret] at hmin_ret
  have hm_lt : (emb ⟨s - 1, by omega⟩).val < m := (emb ⟨s - 1, by omega⟩).isLt
  have h0le : (emb ⟨0, by omega⟩).val ≤ (emb ⟨s - 1, by omega⟩).val := hlt0.le
  have hle_me : (emb ⟨s - 1, by omega⟩).val ≤ m + (emb ⟨0, by omega⟩).val := by omega
  have hret_sum : d + (emb ⟨s - 1, by omega⟩).val ≤ m + (emb ⟨0, by omega⟩).val := by omega
  have hmul : (s - 1) * d + d = s * d := by
    calc (s - 1) * d + d = (s - 1 + 1) * d := by rw [Nat.succ_mul]
      _ = s * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  omega

/-- At `d = 2` (`1`-distance independence), `IsNDistIndepSet 1 s S` in `cycleGraph m` agrees
with `S ∈ Finset.cyclicallyStableFinsets m s`. -/
theorem isNDistIndepSet_one_cycleGraph_iff_mem_cyclicallyStableFinsets
    {m s : ℕ} {S : Finset (Fin m)} :
    (cycleGraph m).IsNDistIndepSet 1 s S ↔ S ∈ Finset.cyclicallyStableFinsets m s := by
  rw [isNDistIndepSet_one_iff, isNIndepSet_iff, Finset.mem_cyclicallyStableFinsets,
    Finset.isCyclicallyStable_def, and_comm]

/-- Concrete non-vacuity, `d = 2` bridge, and boundary-edge witnesses for Kaplansky's linear and
circular lemmas. -/
theorem kaplansky_witnesses :
    {S : Finset (Fin 5) | (cycleGraph 5).IsNDistIndepSet 1 2 S}.ncard = 5 ∧
      {S : Finset (Fin 6) | (cycleGraph 6).IsNDistIndepSet 1 3 S}.ncard = 2 ∧
      {S : Finset (Fin 5) | (pathGraph 5).IsNDistIndepSet 1 2 S}.ncard = 6 ∧
      {S : Finset (Fin 2) | (cycleGraph 2).IsNDistIndepSet 2 1 S}.ncard = 2 ∧
      {S : Finset (Fin 2) | (cycleGraph 2).IsNDistIndepSet 2 2 S}.ncard = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using ncard_isNDistIndepSet_cycleGraph (m := 5) (s := 2) (d := 2)
      (by decide) (by decide) (by decide)
  · simpa using ncard_isNDistIndepSet_cycleGraph (m := 6) (s := 3) (d := 2)
      (by decide) (by decide) (by decide)
  · rw [show (1 : ℕ) = 2 - 1 from rfl,
      ncard_isNDistIndepSet_pathGraph 5 2 2 (by decide)]
    decide
  · have huniv : {S : Finset (Fin 2) | (cycleGraph 2).IsNDistIndepSet 2 1 S} =
        {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} := by
      ext S
      simp only [Set.mem_ofPred_eq, isNDistIndepSet_iff, isDistIndepSet_iff,
        Finset.card_eq_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, a, rfl⟩
        fin_cases a <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by simp, 0, rfl⟩
        · exact ⟨by simp, 1, rfl⟩
    rw [huniv, Set.ncard_pair (by decide)]
  · exact ncard_isNDistIndepSet_cycleGraph_of_lt (m := 2) (s := 2) (d := 3)
      (by decide) (by decide) (by decide)

end KaplanskyCycle

end SimpleGraph

namespace Combinatorics

/-- Divisibility consequence of the circular Kaplansky fiber count: for `1 ≤ s`, `1 ≤ d`,
and `s * d ≤ m`, `s ∣ m * (m - s * d + s - 1).choose (s - 1)`. -/
theorem dvd_mul_choose_circularGap {m s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) :
    s ∣ m * (m - s * d + s - 1).choose (s - 1) := by
  have hm_ne : NeZero m := ⟨by
    have := Nat.mul_pos hs hd
    omega⟩
  exact ⟨{S : Finset (Fin m) | (SimpleGraph.cycleGraph m).IsNDistIndepSet (d - 1) s S}.ncard,
    (SimpleGraph.mul_ncard_isNDistIndepSet_cycleGraph hs hd hmsd).symm⟩

end Combinatorics
