module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Mustafa–Sims $G$-Metric Spaces and Choi–Kim–Yang Order-$l$ $g$-Metric Spaces

This module develops the foundational theory of Mustafa–Sims generalized $G$-metric spaces and
Choi–Kim–Yang order-$l$ $g$-metric spaces on a carrier $X$:

1. **Vector operations on `Fin (l + 1) → X`**: constant tuples (`PaperLib.GMetric.constVec`),
   two-point tuples (`PaperLib.GMetric.pairVec`), block two-value tuples
   (`PaperLib.GMetric.twoValVec`), prepending (`PaperLib.GMetric.consVec`), concatenation
   (`PaperLib.GMetric.splitVec`), and constant right-padding (`PaperLib.GMetric.padConst`),
   together with evaluation and `Set.range` APIs.
2. **Mustafa–Sims $G$-metric and order-$l$ $g$-metric predicates**:
   `PaperLib.GMetric.IsMustafaSimsGMetric` and `PaperLib.GMetric.IsGMetric`, basic projections,
   permutation symmetries, zero-characterization, and strict range monotonicity.
3. **Choi–Kim–Yang structural inequalities**: block-reversal symmetry
   `PaperLib.GMetric.IsGMetric.twoVal_rev`, block subadditivity
   `PaperLib.GMetric.IsGMetric.twoVal_add_le`, triangle inequality for `twoValVec` and `pairVec`,
   linear scaling bounds, the factor-$l$ asymmetry bound
   `PaperLib.GMetric.IsGMetric.pair_swap_le_mul`, the sum-of-pairs bound
   `PaperLib.GMetric.IsGMetric.le_sum_pair`, the single-coordinate Lipschitz bound
   `PaperLib.GMetric.IsGMetric.abs_sub_cons_le_max`, directed and symmetric index-count Lipschitz
   continuity (`PaperLib.GMetric.IsGMetric.twoVal_sub_le`,
   `PaperLib.GMetric.IsGMetric.abs_sub_twoVal_le`), and the coprime reverse pair comparisons
   (`PaperLib.GMetric.IsGMetric.pair_le_order_mul_twoVal`,
   `PaperLib.GMetric.IsGMetric.pair_le_mul_twoVal`).
4. **Metric bridges and concrete examples**: the symmetrized induced metric
   `PaperLib.GMetric.inducedDist` and `PaperLib.GMetric.IsGMetric.toMetricSpace`, equivalence at
   $l = 1$ with ordinary metrics (`PaperLib.GMetric.isGMetric_one_iff`), embedding into
   Mustafa–Sims $G$-metrics at $l = 2$ (`PaperLib.GMetric.IsGMetric.isMustafaSimsGMetric`), the
   diameter/supremum $g$-metric `PaperLib.GMetric.supDist`, the real-line example
   `PaperLib.GMetric.isGMetric_supDist_real`, the multiplicity-dependent order-$3$ $g$-metric
   `PaperLib.GMetric.twoTwoGMetric`, and the constant-zero counterexample
   `PaperLib.GMetric.not_isGMetric_const_zero`.

## Main definitions

- `PaperLib.GMetric.constVec`, `PaperLib.GMetric.pairVec`, `PaperLib.GMetric.twoValVec`,
  `PaperLib.GMetric.consVec`, `PaperLib.GMetric.splitVec`, `PaperLib.GMetric.padConst`:
  tuple operations on `Fin (l + 1) → X`.
- `PaperLib.GMetric.IsMustafaSimsGMetric`: Mustafa–Sims three-variable $G$-metric predicate.
- `PaperLib.GMetric.IsGMetric`: Choi–Kim–Yang order-$l$ $g$-metric predicate (with strict range
  monotonicity $\mathrm{range}(u) \subsetneq \mathrm{range}(v)$).
- `PaperLib.GMetric.inducedDist`, `PaperLib.GMetric.IsGMetric.toMetricSpace`: symmetrized induced
  distance $\max\{g(x, y, \dots, y), g(y, x, \dots, x)\}$ and canonical `MetricSpace` structure
  from an order-$l$ $g$-metric.
- `PaperLib.GMetric.supDist`: pairwise supremum order-$l$ $g$-metric on a pseudometric space.
- `PaperLib.GMetric.twoTwoGMetric`: multiplicity-dependent order-$3$ $g$-metric family on `Bool`.

## Main results

- `PaperLib.GMetric.IsMustafaSimsGMetric.symm_perm`,
  `PaperLib.GMetric.IsMustafaSimsGMetric.eq_zero_iff`: full $S_3$ symmetry and diagonal
  vanishing for Mustafa–Sims $G$-metrics.
- `PaperLib.GMetric.IsGMetric.twoVal_rev`, `PaperLib.GMetric.IsGMetric.twoVal_add_le`,
  `PaperLib.GMetric.IsGMetric.twoVal_triangle`, `PaperLib.GMetric.IsGMetric.pair_triangle`,
  `PaperLib.GMetric.IsGMetric.twoVal_le_mul_left`,
  `PaperLib.GMetric.IsGMetric.twoVal_le_mul_right`, `PaperLib.GMetric.IsGMetric.pair_swap_le_mul`,
  `PaperLib.GMetric.IsGMetric.le_sum_pair`, `PaperLib.GMetric.IsGMetric.abs_sub_cons_le_max`,
  `PaperLib.GMetric.IsGMetric.twoVal_sub_le`, `PaperLib.GMetric.IsGMetric.abs_sub_twoVal_le`,
  `PaperLib.GMetric.IsGMetric.pair_le_order_mul_twoVal`,
  `PaperLib.GMetric.IsGMetric.pair_le_mul_twoVal`:
  structural inequalities for order-$l$ $g$-metrics.
- `PaperLib.GMetric.pair_le_inducedDist`, `PaperLib.GMetric.pair_swap_le_inducedDist`,
  `PaperLib.GMetric.IsGMetric.inducedDist_le_mul_pair`,
  `PaperLib.GMetric.isGMetric_one_iff`, `PaperLib.GMetric.IsGMetric.isMustafaSimsGMetric`:
  induced-metric sandwich bounds and equivalences/embeddings with metric spaces ($l = 1$) and
  Mustafa–Sims $G$-metrics ($l = 2$).
- `PaperLib.GMetric.isGMetric_supDist`, `PaperLib.GMetric.supDist_one_eq`,
  `PaperLib.GMetric.supDist_two_eq`, `PaperLib.GMetric.supDist_pairVec`,
  `PaperLib.GMetric.isGMetric_supDist_real`, `PaperLib.GMetric.isGMetric_twoTwoGMetric`,
  `PaperLib.GMetric.not_isGMetric_const_zero`:
  supremum $g$-metric construction, multiplicity-dependent witness, and basic examples.

## Implementation notes

Declarations in this module use the shorter namespace `PaperLib.GMetric` rather than mirroring
the full file path `PaperLib.Topology.MetricSpace.GMetricSpace`.

## References

- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex
  Anal. (2006).
- H. Choi, S. Kim, and S. Y. Yang, *Structure for $g$-metric spaces and related fixed point
  theorems* (2018).
- M. Jleli and B. Samet, *Remarks on $G$-metric spaces and fixed point theorems*, Fixed Point
  Theory Appl. (2012), doi:10.1186/1687-1812-2012-210.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  doi:10.1007/978-3-319-10927-5.

## Tags

G-metric space, generalized metric space, Mustafa–Sims, Choi–Kim–Yang, metric space
-/

public section

open Set

namespace PaperLib.GMetric

/-! ### Tuple Operations on `Fin (l + 1) → X` -/

section Vectors

variable {X : Type*}

/-- Constant $(l + 1)$-tuple $(x, \dots, x)$. -/
@[expose] def constVec (l : ℕ) (x : X) : Fin (l + 1) → X := fun _ ↦ x

/-- Definitional unfolding of `PaperLib.GMetric.constVec`. -/
lemma constVec_def (l : ℕ) (x : X) : constVec l x = fun _ ↦ x := rfl

@[simp, grind =]
lemma constVec_apply (l : ℕ) (x : X) (i : Fin (l + 1)) : constVec l x i = x := rfl

@[simp, grind =]
lemma range_constVec (l : ℕ) (x : X) : Set.range (constVec l x) = {x} := by
  ext y
  simp [constVec, eq_comm]

/-- Two-point $(l + 1)$-tuple $(x, y, \dots, y)$ with $x$ at index $0$ and $y$ elsewhere. -/
@[expose] def pairVec (l : ℕ) (x y : X) : Fin (l + 1) → X :=
  fun i ↦ if i.val = 0 then x else y

/-- Definitional unfolding of `PaperLib.GMetric.pairVec`. -/
lemma pairVec_def (l : ℕ) (x y : X) :
    pairVec l x y = fun i ↦ if i.val = 0 then x else y := rfl

/-- Coordinate formula for `PaperLib.GMetric.pairVec`. -/
lemma pairVec_apply (l : ℕ) (x y : X) (i : Fin (l + 1)) :
    pairVec l x y i = if i.val = 0 then x else y := rfl

@[simp, grind =]
lemma pairVec_zero (l : ℕ) (x y : X) : pairVec l x y 0 = x := rfl

@[simp, grind =]
lemma pairVec_succ (l : ℕ) (x y : X) (i : Fin l) : pairVec l x y i.succ = y := rfl

/-- Evaluation of `PaperLib.GMetric.pairVec` at any nonzero index. -/
lemma pairVec_of_ne_zero {l : ℕ} (x y : X) {i : Fin (l + 1)} (hi : i ≠ 0) :
    pairVec l x y i = y := by
  have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  simp [pairVec, hne]

@[simp, grind =]
lemma pairVec_self (l : ℕ) (x : X) : pairVec l x x = constVec l x := by
  ext i
  simp [pairVec]

/-- The image of `PaperLib.GMetric.pairVec l x y` is $\{x, y\}$ whenever $1 \le l$. -/
lemma range_pairVec {l : ℕ} (hl : 1 ≤ l) (x y : X) : Set.range (pairVec l x y) = {x, y} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val = 0
    · left
      simp [pairVec, hi]
    · right
      simp [pairVec, hi]
  · rintro (hz | hz)
    · exact ⟨0, by simp [pairVec, hz]⟩
    · exact ⟨⟨1, by omega⟩, by simp [pairVec, hz]⟩

/-- Block two-value $(l + 1)$-tuple $(x, \dots, x, y, \dots, y)$ with $x$ on indices $< s$ and $y$
on indices $\ge s$. -/
@[expose] def twoValVec (l s : ℕ) (x y : X) : Fin (l + 1) → X :=
  fun i ↦ if i.val < s then x else y

/-- Definitional unfolding of `PaperLib.GMetric.twoValVec`. -/
lemma twoValVec_def (l s : ℕ) (x y : X) :
    twoValVec l s x y = fun i ↦ if i.val < s then x else y := rfl

/-- Coordinate formula for `PaperLib.GMetric.twoValVec`. -/
lemma twoValVec_apply (l s : ℕ) (x y : X) (i : Fin (l + 1)) :
    twoValVec l s x y i = if i.val < s then x else y := rfl

@[simp, grind =]
lemma twoValVec_zero (l : ℕ) (x y : X) : twoValVec l 0 x y = constVec l y := by
  ext i
  simp [twoValVec]

@[simp, grind =]
lemma twoValVec_one (l : ℕ) (x y : X) : twoValVec l 1 x y = pairVec l x y := by
  ext i
  simp [twoValVec, pairVec]

@[simp, grind =]
lemma twoValVec_add_one (l : ℕ) (x y : X) : twoValVec l (l + 1) x y = constVec l x := by
  ext i
  simp [twoValVec, i.isLt]

/-- When $l + 1 \le s$, `PaperLib.GMetric.twoValVec` reduces to
`PaperLib.GMetric.constVec l x`. -/
@[grind =]
lemma twoValVec_ge {l s : ℕ} (hs : l + 1 ≤ s) (x y : X) :
    twoValVec l s x y = constVec l x := by
  ext i
  simp [twoValVec, lt_of_lt_of_le i.isLt hs]

/-- Coordinate evaluation of `PaperLib.GMetric.twoValVec` below the cut $s$. -/
lemma twoValVec_lt {l s : ℕ} (x y : X) {i : Fin (l + 1)} (hi : i.val < s) :
    twoValVec l s x y i = x := by
  simp [twoValVec, hi]

/-- Coordinate evaluation of `PaperLib.GMetric.twoValVec` at or above the cut $s$. -/
lemma twoValVec_of_le {l s : ℕ} (x y : X) {i : Fin (l + 1)} (hi : s ≤ i.val) :
    twoValVec l s x y i = y := by
  simp [twoValVec, not_lt_of_ge hi]

@[simp, grind =]
lemma twoValVec_self (l s : ℕ) (x : X) : twoValVec l s x x = constVec l x := by
  ext i
  simp [twoValVec]

/-- Reversing indices swaps the two blocks of `PaperLib.GMetric.twoValVec`. -/
lemma twoValVec_comp_rev (l s : ℕ) (x y : X) :
    twoValVec l s x y ∘ Fin.rev = twoValVec l (l + 1 - s) y x := by
  ext i
  simp only [Function.comp_apply, twoValVec, Fin.val_rev]
  by_cases h : l - i.val < s
  · have hnot : ¬ i.val < l + 1 - s := by omega
    simp [h, hnot]
  · have hlt : i.val < l + 1 - s := by omega
    simp [h, hlt]

/-- The image of `PaperLib.GMetric.twoValVec l s x y` is $\{x, y\}$ whenever $1 \le s \le l$. -/
lemma range_twoValVec {l s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ l) (x y : X) :
    Set.range (twoValVec l s x y) = {x, y} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < s
    · left
      exact twoValVec_lt x y hi
    · right
      exact twoValVec_of_le x y (not_lt.mp hi)
  · rintro (hz | hz)
    · exact ⟨0, by rw [hz]; exact twoValVec_lt x y (by change 0 < s; omega)⟩
    · exact ⟨⟨s, by omega⟩, by rw [hz]; exact twoValVec_of_le x y le_rfl⟩

/-- Prepending $x \in X$ to an $l$-tuple `xs : Fin l → X` (a thin alias for `Fin.cons`). -/
@[expose] def consVec {l : ℕ} (x : X) (xs : Fin l → X) : Fin (l + 1) → X :=
  Fin.cons x xs

/-- Definitional unfolding of `PaperLib.GMetric.consVec`. -/
lemma consVec_def {l : ℕ} (x : X) (xs : Fin l → X) : consVec x xs = Fin.cons x xs := rfl

@[simp, grind =]
lemma consVec_zero {l : ℕ} (x : X) (xs : Fin l → X) : consVec x xs 0 = x := rfl

@[simp, grind =]
lemma consVec_succ {l : ℕ} (x : X) (xs : Fin l → X) (i : Fin l) :
    consVec x xs i.succ = xs i := rfl

/-- The image of `PaperLib.GMetric.consVec x xs` is `insert x (Set.range xs)`. -/
lemma range_consVec {l : ℕ} (x : X) (xs : Fin l → X) :
    Set.range (consVec x xs) = insert x (Set.range xs) :=
  Fin.range_cons x xs

/-- Concatenation of `u : Fin (s + 1) → X` and `v : Fin (t + 1) → X` along $s + t + 1 = l$ into an
$(l + 1)$-tuple. -/
@[expose] def splitVec {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) : Fin (l + 1) → X :=
  fun i ↦
    if hi : i.val < s + 1 then u ⟨i.val, hi⟩
    else v ⟨i.val - (s + 1), by omega⟩

/-- Definitional unfolding of `PaperLib.GMetric.splitVec`. -/
lemma splitVec_def {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) :
    splitVec h u v = fun i ↦
      if hi : i.val < s + 1 then u ⟨i.val, hi⟩
      else v ⟨i.val - (s + 1), by omega⟩ := rfl

/-- Coordinate evaluation of `PaperLib.GMetric.splitVec` on the left block. -/
lemma splitVec_lt {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) {i : Fin (l + 1)} (hi : i.val < s + 1) :
    splitVec h u v i = u ⟨i.val, hi⟩ := by
  simp [splitVec, hi]

/-- Coordinate evaluation of `PaperLib.GMetric.splitVec` on the right block. -/
lemma splitVec_ge {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) {i : Fin (l + 1)} (hi : s + 1 ≤ i.val) :
    splitVec h u v i = v ⟨i.val - (s + 1), by omega⟩ := by
  simp [splitVec, not_lt_of_ge hi]

/-- Left-block evaluation of `PaperLib.GMetric.splitVec` at index `j : Fin (s + 1)`. -/
lemma splitVec_left {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (j : Fin (s + 1)) :
    splitVec h u v ⟨j.val, by omega⟩ = u j := by
  simp [splitVec, j.isLt]

/-- Right-block evaluation of `PaperLib.GMetric.splitVec` at index `k : Fin (t + 1)`. -/
lemma splitVec_right {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (k : Fin (t + 1)) :
    splitVec h u v ⟨s + 1 + k.val, by omega⟩ = v k := by
  have hnot : ¬ s + 1 + k.val < s + 1 := by omega
  simp [splitVec, hnot]

/-- The image of `PaperLib.GMetric.splitVec h u v` is `Set.range u ∪ Set.range v`. -/
lemma range_splitVec {l s t : ℕ} (h : s + t + 1 = l)
    (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) :
    Set.range (splitVec h u v) = Set.range u ∪ Set.range v := by
  ext z
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < s + 1
    · left
      exact ⟨⟨i.val, hi⟩, (splitVec_lt h u v hi).symm⟩
    · right
      exact ⟨⟨i.val - (s + 1), by omega⟩, (splitVec_ge h u v (not_lt.mp hi)).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨⟨j.val, by omega⟩, splitVec_left h u v j⟩
    · exact ⟨⟨s + 1 + k.val, by omega⟩, splitVec_right h u v k⟩

/-- Padding a $k$-tuple `u : Fin k → X` ($k \le l + 1$) on the right by $w \in X$ to obtain an
$(l + 1)$-tuple. -/
@[expose] def padConst (l k : ℕ) (hk : k ≤ l + 1) (u : Fin k → X) (w : X) : Fin (l + 1) → X :=
  Fin.append u (fun _ : Fin (l + 1 - k) ↦ w) ∘ Fin.cast (Nat.add_sub_of_le hk).symm

/-- Definitional unfolding of `PaperLib.GMetric.padConst`. -/
lemma padConst_def (l k : ℕ) (hk : k ≤ l + 1) (u : Fin k → X) (w : X) :
    padConst l k hk u w =
      Fin.append u (fun _ : Fin (l + 1 - k) ↦ w) ∘ Fin.cast (Nat.add_sub_of_le hk).symm := rfl

/-- Coordinate evaluation of `PaperLib.GMetric.padConst` on the prefix of length $k$. -/
lemma padConst_lt {l k : ℕ} (hk : k ≤ l + 1) (u : Fin k → X) (w : X)
    {i : Fin (l + 1)} (hi : i.val < k) :
    padConst l k hk u w i = u ⟨i.val, hi⟩ := by
  have hcast :
      Fin.cast (Nat.add_sub_of_le hk).symm i =
        Fin.castAdd (l + 1 - k) ⟨i.val, hi⟩ := by
    ext
    rfl
  rw [padConst, Function.comp_apply, hcast, Fin.append_left]

/-- Coordinate evaluation of `PaperLib.GMetric.padConst` on the constant tail ($k \le i$). -/
lemma padConst_ge {l k : ℕ} (hk : k ≤ l + 1) (u : Fin k → X) (w : X)
    {i : Fin (l + 1)} (hi : k ≤ i.val) :
    padConst l k hk u w i = w := by
  have hcast :
      Fin.cast (Nat.add_sub_of_le hk).symm i =
        Fin.natAdd k ⟨i.val - k, by omega⟩ := by
    ext
    simp [Nat.add_sub_cancel' hi]
  rw [padConst, Function.comp_apply, hcast, Fin.append_right]

/-- Prefix evaluation of `PaperLib.GMetric.padConst` at index `j : Fin k`. -/
lemma padConst_left {l k : ℕ} (hk : k ≤ l + 1) (u : Fin k → X) (w : X) (j : Fin k) :
    padConst l k hk u w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = u j :=
  padConst_lt hk u w j.isLt

@[simp, grind =]
lemma padConst_add_one (l : ℕ) (hk : l + 1 ≤ l + 1) (u : Fin (l + 1) → X) (w : X) :
    padConst l (l + 1) hk u w = u := by
  ext i
  exact padConst_lt hk u w i.isLt

/-- Padding a $1$-tuple by $w$ yields `PaperLib.GMetric.pairVec`. -/
lemma padConst_one (l : ℕ) (hk : 1 ≤ l + 1) (u : Fin 1 → X) (w : X) :
    padConst l 1 hk u w = pairVec l (u 0) w := by
  ext i
  by_cases hi : i.val < 1
  · have hi0 : i.val = 0 := by omega
    rw [padConst_lt hk u w hi]
    simp [pairVec, hi0]
  · have hge : 1 ≤ i.val := by omega
    rw [padConst_ge hk u w hge]
    have hne : i.val ≠ 0 := by omega
    simp [pairVec, hne]

/-- Padding a constant $k$-tuple by $w$ yields `PaperLib.GMetric.twoValVec`. -/
lemma padConst_const (l k : ℕ) (hk : k ≤ l + 1) (x w : X) :
    padConst l k hk (fun _ ↦ x) w = twoValVec l k x w := by
  ext i
  by_cases hi : i.val < k
  · simp [padConst_lt hk _ w hi, twoValVec_lt x w hi]
  · have hge : k ≤ i.val := not_lt.mp hi
    simp [padConst_ge hk _ w hge, twoValVec_of_le x w hge]

/-- When $k < l + 1$, the image of `PaperLib.GMetric.padConst l k hk u w` is
`insert w (Set.range u)`. -/
lemma range_padConst {l k : ℕ} (hk : k < l + 1) (u : Fin k → X) (w : X) :
    Set.range (padConst l k hk.le u w) = insert w (Set.range u) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < k
    · right
      exact ⟨⟨i.val, hi⟩, (padConst_lt hk.le u w hi).symm⟩
    · left
      exact padConst_ge hk.le u w (not_lt.mp hi)
  · rintro (hz | ⟨j, rfl⟩)
    · exact ⟨⟨k, hk⟩, by rw [hz]; exact padConst_ge hk.le u w le_rfl⟩
    · exact ⟨⟨j.val, lt_trans j.isLt hk⟩, padConst_left hk.le u w j⟩

end Vectors

/-! ### Mustafa–Sims $G$-Metrics and Choi–Kim–Yang Order-$l$ $g$-Metrics -/

section Definitions

variable {X : Type*}

/-- A function $G : X \times X \times X \to \mathbb{R}$ is a *Mustafa–Sims $G$-metric* if it is
nonnegative, satisfies $G(x, x, x) = 0$, $G(x, x, y) > 0$ for $x \ne y$, $G(x, x, y) \le
G(x, y, z)$ for $z \ne y$, full permutation symmetry in all three arguments, and the rectangle
inequality $G(x, y, z) \le G(x, a, a) + G(a, y, z)$. -/
@[expose] def IsMustafaSimsGMetric (G : X → X → X → ℝ) : Prop :=
  (∀ x y z, 0 ≤ G x y z) ∧
  (∀ x, G x x x = 0) ∧
  (∀ x y, x ≠ y → 0 < G x x y) ∧
  (∀ x y z, z ≠ y → G x x y ≤ G x y z) ∧
  (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
  (∀ x y z a, G x y z ≤ G x a a + G a y z)

/-- Definitional unfolding of `PaperLib.GMetric.IsMustafaSimsGMetric`. -/
lemma isMustafaSimsGMetric_def (G : X → X → X → ℝ) :
    IsMustafaSimsGMetric G =
      ((∀ x y z, 0 ≤ G x y z) ∧
      (∀ x, G x x x = 0) ∧
      (∀ x y, x ≠ y → 0 < G x x y) ∧
      (∀ x y z, z ≠ y → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
      (∀ x y z a, G x y z ≤ G x a a + G a y z)) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsMustafaSimsGMetric`. -/
lemma isMustafaSimsGMetric_iff {G : X → X → X → ℝ} :
    IsMustafaSimsGMetric G ↔
      (∀ x y z, 0 ≤ G x y z) ∧
      (∀ x, G x x x = 0) ∧
      (∀ x y, x ≠ y → 0 < G x x y) ∧
      (∀ x y z, z ≠ y → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
      (∀ x y z a, G x y z ≤ G x a a + G a y z) := Iff.rfl

/-- Every Mustafa–Sims $G$-metric is nonnegative. -/
lemma IsMustafaSimsGMetric.nonneg {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : 0 ≤ G x y z :=
  hG.1 x y z

/-- Diagonal vanishing for a Mustafa–Sims $G$-metric. -/
lemma IsMustafaSimsGMetric.self {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) (x : X) :
    G x x x = 0 :=
  hG.2.1 x

/-- Strict positivity for distinct pairs $(x, x, y)$ in a Mustafa–Sims $G$-metric. -/
lemma IsMustafaSimsGMetric.pos_of_ne {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {x y : X} (hxy : x ≠ y) : 0 < G x x y :=
  hG.2.2.1 x y hxy

/-- Monotonicity $G(x, x, y) \le G(x, y, z)$ for $z \ne y$ in a Mustafa–Sims $G$-metric. -/
lemma IsMustafaSimsGMetric.le_of_ne {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {x y z : X} (hzy : z ≠ y) : G x x y ≤ G x y z :=
  hG.2.2.2.1 x y z hzy

/-- Symmetry of a Mustafa–Sims $G$-metric under swapping the last two arguments. -/
lemma IsMustafaSimsGMetric.symm_xzy {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : G x y z = G x z y :=
  (hG.2.2.2.2.1 x y z).1

/-- Symmetry of a Mustafa–Sims $G$-metric under swapping the first two arguments. -/
lemma IsMustafaSimsGMetric.symm_yxz {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : G x y z = G y x z :=
  (hG.2.2.2.2.1 x y z).2

/-- Symmetry of a Mustafa–Sims $G$-metric under cyclic permutation $(x, y, z) \mapsto (y, z, x)$. -/
lemma IsMustafaSimsGMetric.symm_yzx {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : G x y z = G y z x :=
  (hG.symm_yxz x y z).trans (hG.symm_xzy y x z)

/-- Symmetry of a Mustafa–Sims $G$-metric under cyclic permutation $(x, y, z) \mapsto (z, x, y)$. -/
lemma IsMustafaSimsGMetric.symm_zxy {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : G x y z = G z x y :=
  (hG.symm_xzy x y z).trans (hG.symm_yxz x z y)

/-- Symmetry of a Mustafa–Sims $G$-metric under reversing $(x, y, z) \mapsto (z, y, x)$. -/
lemma IsMustafaSimsGMetric.symm_zyx {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z : X) : G x y z = G z y x :=
  (hG.symm_zxy x y z).trans (hG.symm_xzy z x y)

/-- Full $S_3$ permutation invariance of a Mustafa–Sims $G$-metric. -/
lemma IsMustafaSimsGMetric.symm_perm {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → X) :
    G (v (σ 0)) (v (σ 1)) (v (σ 2)) = G (v 0) (v 1) (v 2) := by
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  generalize ha : σ 0 = a
  generalize hb : σ 1 = b
  generalize hc : σ 2 = c
  have hab : a ≠ b := by subst ha hb; exact h01
  have hac : a ≠ c := by subst ha hc; exact h02
  have hbc : b ≠ c := by subst hb hc; exact h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [ne_eq, not_true_eq_false, Fin.isValue]
  · rfl
  · exact (hG.symm_xzy (v 0) (v 1) (v 2)).symm
  · exact (hG.symm_yxz (v 0) (v 1) (v 2)).symm
  · exact (hG.symm_yzx (v 0) (v 1) (v 2)).symm
  · exact (hG.symm_zxy (v 0) (v 1) (v 2)).symm
  · exact (hG.symm_zyx (v 0) (v 1) (v 2)).symm

/-- Rectangle inequality of a Mustafa–Sims $G$-metric. -/
lemma IsMustafaSimsGMetric.rect_ineq {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (x y z a : X) : G x y z ≤ G x a a + G a y z :=
  hG.2.2.2.2.2 x y z a

/-- A Mustafa–Sims $G$-metric vanishes at $(x, y, z)$ if and only if $x = y = z$. -/
theorem IsMustafaSimsGMetric.eq_zero_iff {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {x y z : X} : G x y z = 0 ↔ x = y ∧ y = z := by
  constructor
  · intro h0
    have hxy : x = y := by
      by_contra hne
      by_cases hzy : z = y
      · have hpos : 0 < G y y x := hG.pos_of_ne (Ne.symm hne)
        rw [hzy] at h0
        rw [← hG.symm_zyx x y y, h0] at hpos
        exact lt_irrefl 0 hpos
      · have hpos : 0 < G x x y := hG.pos_of_ne hne
        have hle : G x x y ≤ G x y z := hG.le_of_ne hzy
        linarith
    subst hxy
    refine ⟨rfl, ?_⟩
    by_contra hyz
    have hpos : 0 < G x x z := hG.pos_of_ne hyz
    linarith
  · rintro ⟨rfl, rfl⟩
    exact hG.self x

/-- A function $g : X^{l+1} \to \mathbb{R}$ is a *Choi–Kim–Yang $g$-metric of order $l$* if
$1 \le l$, $g$ is nonnegative, $g(v) = 0$ if and only if all entries of $v$ are equal, $g$ is
invariant under permutations of indices, $g$ is monotone with respect to strict inclusion of the
value sets $\mathrm{range}(u) \subsetneq \mathrm{range}(v)$, and $g$ satisfies the splitting
rectangle inequality. -/
@[expose] def IsGMetric (l : ℕ) (g : (Fin (l + 1) → X) → ℝ) : Prop :=
  1 ≤ l ∧
  (∀ v, 0 ≤ g v) ∧
  (∀ v, g v = 0 ↔ ∀ i j, v i = v j) ∧
  (∀ (σ : Equiv.Perm (Fin (l + 1))) v, g (v ∘ σ) = g v) ∧
  (∀ u v, Set.range u ⊂ Set.range v → g u ≤ g v) ∧
  (∀ (s t : ℕ) (h : s + t + 1 = l) (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (w : X),
    g (splitVec h u v) ≤
      g (padConst l (s + 1) (by omega) u w) + g (padConst l (t + 1) (by omega) v w))

/-- Definitional unfolding of `PaperLib.GMetric.IsGMetric`. -/
lemma isGMetric_def (l : ℕ) (g : (Fin (l + 1) → X) → ℝ) :
    IsGMetric l g =
      (1 ≤ l ∧
      (∀ v, 0 ≤ g v) ∧
      (∀ v, g v = 0 ↔ ∀ i j, v i = v j) ∧
      (∀ (σ : Equiv.Perm (Fin (l + 1))) v, g (v ∘ σ) = g v) ∧
      (∀ u v, Set.range u ⊂ Set.range v → g u ≤ g v) ∧
      (∀ (s t : ℕ) (h : s + t + 1 = l) (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (w : X),
        g (splitVec h u v) ≤
          g (padConst l (s + 1) (by omega) u w) + g (padConst l (t + 1) (by omega) v w))) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsGMetric`. -/
lemma isGMetric_iff {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} :
    IsGMetric l g ↔
      1 ≤ l ∧
      (∀ v, 0 ≤ g v) ∧
      (∀ v, g v = 0 ↔ ∀ i j, v i = v j) ∧
      (∀ (σ : Equiv.Perm (Fin (l + 1))) v, g (v ∘ σ) = g v) ∧
      (∀ u v, Set.range u ⊂ Set.range v → g u ≤ g v) ∧
      (∀ (s t : ℕ) (h : s + t + 1 = l) (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (w : X),
        g (splitVec h u v) ≤
          g (padConst l (s + 1) (by omega) u w) + g (padConst l (t + 1) (by omega) v w)) := Iff.rfl

/-- Every order-$l$ $g$-metric satisfies $1 \le l$. -/
lemma IsGMetric.one_le {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g) : 1 ≤ l :=
  hg.1

/-- Every order-$l$ $g$-metric takes nonnegative values. -/
lemma IsGMetric.nonneg {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (v : Fin (l + 1) → X) : 0 ≤ g v :=
  hg.2.1 v

/-- An order-$l$ $g$-metric vanishes on $v$ if and only if all coordinates of $v$ coincide. -/
lemma IsGMetric.eq_zero_iff {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {v : Fin (l + 1) → X} : g v = 0 ↔ ∀ i j, v i = v j :=
  hg.2.2.1 v

/-- Any $(l + 1)$-tuple with two distinct coordinates has strictly positive $g$-value. -/
lemma IsGMetric.pos {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {v : Fin (l + 1) → X} {i j : Fin (l + 1)} (hij : v i ≠ v j) : 0 < g v :=
  lt_of_le_of_ne (hg.nonneg v) (Ne.symm fun h0 ↦ hij (hg.eq_zero_iff.mp h0 i j))

/-- An order-$l$ $g$-metric vanishes on constant tuples. -/
lemma IsGMetric.eq_zero_const {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x : X) : g (constVec l x) = 0 :=
  hg.eq_zero_iff.mpr fun _ _ ↦ rfl

/-- An order-$l$ $g$-metric vanishes on diagonal pairs `pairVec l x x`. -/
lemma IsGMetric.self {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g) (x : X) :
    g (pairVec l x x) = 0 := by
  rw [pairVec_self]
  exact hg.eq_zero_const x

/-- Permutation invariance of an order-$l$ $g$-metric. -/
lemma IsGMetric.perm {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (σ : Equiv.Perm (Fin (l + 1))) (v : Fin (l + 1) → X) : g (v ∘ σ) = g v :=
  hg.2.2.2.1 σ v

/-- Monotonicity of an order-$l$ $g$-metric under strict inclusion of coordinate images. -/
lemma IsGMetric.mono_range {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {u v : Fin (l + 1) → X} (hsub : Set.range u ⊂ Set.range v) : g u ≤ g v :=
  hg.2.2.2.2.1 u v hsub

/-- Generalized rectangle inequality for an order-$l$ $g$-metric. -/
lemma IsGMetric.rect_ineq {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {s t : ℕ} (h : s + t + 1 = l) (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (w : X) :
    g (splitVec h u v) ≤
      g (padConst l (s + 1) (by omega) u w) + g (padConst l (t + 1) (by omega) v w) :=
  hg.2.2.2.2.2 s t h u v w

end Definitions

/-! ### Structural Inequalities for Order-$l$ $g$-Metrics -/

section StructuralInequalities

variable {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}

/-- Reversing indices in `twoValVec l s x y` swaps $x$ and $y$ and replaces $s$ by $l + 1 - s$. -/
theorem IsGMetric.twoVal_rev (hg : IsGMetric l g) (s : ℕ) (x y : X) :
    g (twoValVec l s x y) = g (twoValVec l (l + 1 - s) y x) := by
  let σ : Equiv.Perm (Fin (l + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  rw [← twoValVec_comp_rev]
  exact (hg.perm σ (twoValVec l s x y)).symm

/-- Subadditivity of `g (twoValVec l · x w)` in the block length for $a + b \le l + 1$. -/
theorem IsGMetric.twoVal_add_le (hg : IsGMetric l g) {a b : ℕ} (hab : a + b ≤ l + 1) (x w : X) :
    g (twoValVec l (a + b) x w) ≤ g (twoValVec l a x w) + g (twoValVec l b x w) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [hg.eq_zero_const]
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp [hg.eq_zero_const]
    · rcases lt_or_eq_of_le hab with hab_lt | hab_eq
      · let s : ℕ := a - 1
        let t : ℕ := l - a
        have hst : s + t + 1 = l := by omega
        let u : Fin (s + 1) → X := fun _ ↦ x
        let v : Fin (t + 1) → X := fun j ↦ if j.val < b then x else w
        have hsplit : splitVec hst u v = twoValVec l (a + b) x w := by
          ext i
          by_cases hi : i.val < s + 1
          · rw [splitVec_lt hst u v hi, twoValVec_lt x w (by omega)]
          · rw [splitVec_ge hst u v (not_lt.mp hi)]
            by_cases hib : i.val < a + b
            · have hj : i.val - (s + 1) < b := by omega
              rw [twoValVec_lt x w hib]
              simp [v, hj]
            · have hj : ¬ i.val - (s + 1) < b := by omega
              rw [twoValVec_of_le x w (not_lt.mp hib)]
              simp [v, hj]
        have hpad₁ : padConst l (s + 1) (by omega) u w = twoValVec l a x w := by
          rw [padConst_const]
          congr 1
          omega
        have hpad₂ : padConst l (t + 1) (by omega) v w = twoValVec l b x w := by
          ext i
          by_cases hi : i.val < t + 1
          · rw [padConst_lt (by omega) v w hi]
            by_cases hib : i.val < b
            · rw [twoValVec_lt x w hib]; simp [v, hib]
            · rw [twoValVec_of_le x w (not_lt.mp hib)]; simp [v, hib]
          · rw [padConst_ge (by omega) v w (not_lt.mp hi), twoValVec_of_le x w (by omega)]
        have hrect := hg.rect_ineq hst u v w
        rwa [hsplit, hpad₁, hpad₂] at hrect
      · rw [hab_eq, twoValVec_add_one, hg.eq_zero_const]
        exact add_nonneg (hg.nonneg _) (hg.nonneg _)

/-- Wrap-around subadditivity of `g (twoValVec l · x w)` when $a, b \le l + 1$ and
$l + 1 \le a + b$. -/
private lemma IsGMetric.twoVal_add_sub_le (hg : IsGMetric l g) {a b : ℕ}
    (ha : a ≤ l + 1) (hb : b ≤ l + 1) (hab : l + 1 ≤ a + b) (x w : X) :
    g (twoValVec l (a + b - (l + 1)) x w) ≤ g (twoValVec l a x w) + g (twoValVec l b x w) := by
  rw [hg.twoVal_rev (a + b - (l + 1)) x w, hg.twoVal_rev a x w, hg.twoVal_rev b x w]
  have heq : l + 1 - (a + b - (l + 1)) = (l + 1 - a) + (l + 1 - b) := by omega
  rw [heq]
  exact hg.twoVal_add_le (by omega) w x

/-- Modular subadditivity of `g (twoValVec l (· % (l + 1)) x w)` on
$\mathbb{Z}/(l + 1)\mathbb{Z}$. -/
private lemma IsGMetric.twoVal_mod_add_le (hg : IsGMetric l g) (a b : ℕ) (x w : X) :
    g (twoValVec l ((a + b) % (l + 1)) x w) ≤
      g (twoValVec l (a % (l + 1)) x w) + g (twoValVec l (b % (l + 1)) x w) := by
  have hm : 0 < l + 1 := Nat.succ_pos l
  have ha : a % (l + 1) < l + 1 := Nat.mod_lt a hm
  have hb : b % (l + 1) < l + 1 := Nat.mod_lt b hm
  have hmod : (a + b) % (l + 1) = (a % (l + 1) + b % (l + 1)) % (l + 1) := Nat.add_mod a b (l + 1)
  rw [hmod]
  by_cases hlt : a % (l + 1) + b % (l + 1) < l + 1
  · rw [Nat.mod_eq_of_lt hlt]
    exact hg.twoVal_add_le hlt.le x w
  · have hge : l + 1 ≤ a % (l + 1) + b % (l + 1) := not_lt.mp hlt
    have hsub : (a % (l + 1) + b % (l + 1)) % (l + 1) = a % (l + 1) + b % (l + 1) - (l + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    exact hg.twoVal_add_sub_le ha.le hb.le hge x w

/-- Iterated modular scaling bound for `g (twoValVec l ((k * s) % (l + 1)) x w)`. -/
private lemma IsGMetric.twoVal_mul_mod_le (hg : IsGMetric l g) (k s : ℕ) (x w : X) :
    g (twoValVec l ((k * s) % (l + 1)) x w) ≤
      (k : ℝ) * g (twoValVec l (s % (l + 1)) x w) := by
  induction k with
  | zero => simp [hg.eq_zero_const]
  | succ k ih =>
    have hmul : (k + 1) * s = k * s + s := by ring
    rw [hmul]
    have hstep := hg.twoVal_mod_add_le (k * s) s x w
    push_cast
    linarith

/-- Triangle inequality for block two-value tuples `twoValVec l s` ($s \le l + 1$). -/
theorem IsGMetric.twoVal_triangle (hg : IsGMetric l g) {s : ℕ} (hs : s ≤ l + 1) (x y w : X) :
    g (twoValVec l s x y) ≤ g (twoValVec l s x w) + g (twoValVec l s w y) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp [hg.eq_zero_const]
  · rcases lt_or_eq_of_le hs with hs_lt | rfl
    · let s' : ℕ := s - 1
      let t' : ℕ := l - s
      have hst : s' + t' + 1 = l := by omega
      let u : Fin (s' + 1) → X := fun _ ↦ x
      let v : Fin (t' + 1) → X := fun _ ↦ y
      have hsplit : splitVec hst u v = twoValVec l s x y := by
        ext i
        by_cases hi : i.val < s' + 1
        · have his : i.val < s := by omega
          simp [splitVec_lt hst u v hi, twoValVec_lt x y his, u]
        · have his : s ≤ i.val := by omega
          simp [splitVec_ge hst u v (not_lt.mp hi), twoValVec_of_le x y his, v]
      have hpad₁ : padConst l (s' + 1) (by omega) u w = twoValVec l s x w := by
        rw [padConst_const]
        congr 1
        omega
      have hpad₂ : padConst l (t' + 1) (by omega) v w = twoValVec l (l + 1 - s) y w := by
        rw [padConst_const]
        congr 1
        omega
      have hrev : g (twoValVec l (l + 1 - s) y w) = g (twoValVec l s w y) := by
        rw [hg.twoVal_rev (l + 1 - s) y w]
        congr 2
        omega
      have hrect := hg.rect_ineq hst u v w
      rwa [hsplit, hpad₁, hpad₂, hrev] at hrect
    · simp [hg.eq_zero_const]

/-- Triangle inequality for `pairVec l`. -/
theorem IsGMetric.pair_triangle (hg : IsGMetric l g) (x y w : X) :
    g (pairVec l x y) ≤ g (pairVec l x w) + g (pairVec l w y) := by
  simpa [twoValVec_one] using hg.twoVal_triangle (s := 1) (by omega) x y w

/-- Linear left scaling bound $g(x, \dots, x, w, \dots, w) \le s \, g(x, w, \dots, w)$ for
$s \le l + 1$. -/
theorem IsGMetric.twoVal_le_mul_left (hg : IsGMetric l g) {s : ℕ} (hs : s ≤ l + 1) (x w : X) :
    g (twoValVec l s x w) ≤ (s : ℝ) * g (pairVec l x w) := by
  induction s with
  | zero => simp [hg.eq_zero_const]
  | succ s ih =>
    have hstep : g (twoValVec l (s + 1) x w) ≤
        g (twoValVec l s x w) + g (pairVec l x w) := by
      simpa [twoValVec_one] using hg.twoVal_add_le (a := s) (b := 1) hs x w
    have ih' := ih (by omega)
    push_cast
    linarith

/-- Linear right scaling bound $g(x, \dots, x, w, \dots, w) \le (l + 1 - s) \, g(w, x, \dots, x)$
for $s \le l + 1$. -/
theorem IsGMetric.twoVal_le_mul_right (hg : IsGMetric l g) {s : ℕ} (hs : s ≤ l + 1) (x w : X) :
    g (twoValVec l s x w) ≤ ((l + 1 - s : ℕ) : ℝ) * g (pairVec l w x) := by
  rw [hg.twoVal_rev s x w]
  exact hg.twoVal_le_mul_left (by omega) w x

/-- Factor-$l$ asymmetry bound $g(y, x, \dots, x) \le l \, g(x, y, \dots, y)$ in any order-$l$
$g$-metric space. -/
theorem IsGMetric.pair_swap_le_mul (hg : IsGMetric l g) (x y : X) :
    g (pairVec l y x) ≤ (l : ℝ) * g (pairVec l x y) := by
  have hrev : g (pairVec l y x) = g (twoValVec l l x y) := by
    rw [← twoValVec_one, hg.twoVal_rev 1 y x]
    simp
  rw [hrev]
  exact hg.twoVal_le_mul_left (by omega) x y

/-- Prefix sum bound used to prove `IsGMetric.le_sum_pair`. -/
private lemma IsGMetric.padConst_le_sum_pair (hg : IsGMetric l g) (w : X) :
    ∀ k, 1 ≤ k → ∀ (hk₂ : k ≤ l + 1) (u : Fin k → X),
      g (padConst l k hk₂ u w) ≤ ∑ j : Fin k, g (pairVec l (u j) w)
  | 0, hk₁, _, _ => absurd hk₁ (by omega)
  | 1, _, hk₂, u => by
    rw [padConst_one l hk₂ u w, Fin.sum_univ_one]
  | k + 2, _, hk₂, u => by
    let s : ℕ := k
    let t : ℕ := l - (k + 1)
    have hst : s + t + 1 = l := by omega
    let u₁ : Fin (s + 1) → X := fun j ↦ u ⟨j.val, by omega⟩
    let v₁ : Fin (t + 1) → X := fun j ↦ if j.val = 0 then u ⟨k + 1, by omega⟩ else w
    have hsplit : splitVec hst u₁ v₁ = padConst l (k + 2) hk₂ u w := by
      ext i
      by_cases hi₁ : i.val < k + 1
      · rw [splitVec_lt hst u₁ v₁ hi₁, padConst_lt hk₂ u w (by omega)]
      · by_cases hi₂ : i.val < k + 2
        · have hieq : i.val = k + 1 := by omega
          rw [splitVec_ge hst u₁ v₁ (by omega), padConst_lt hk₂ u w hi₂]
          simp [v₁, hieq, s]
        · have hne : i.val - (s + 1) ≠ 0 := by omega
          rw [splitVec_ge hst u₁ v₁ (by omega), padConst_ge hk₂ u w (by omega)]
          simp [v₁, hne]
    have hpad₁ : padConst l (s + 1) (by omega) u₁ w = padConst l (k + 1) (by omega) u₁ w := rfl
    have hpad₂ : padConst l (t + 1) (by omega) v₁ w =
        pairVec l (u ⟨k + 1, by omega⟩) w := by
      ext i
      by_cases hi0 : i.val = 0
      · rw [padConst_lt (by omega) v₁ w (by omega)]
        simp [v₁, pairVec, hi0]
      · by_cases hit : i.val < t + 1
        · rw [padConst_lt (by omega) v₁ w hit]
          simp [v₁, pairVec, hi0]
        · rw [padConst_ge (by omega) v₁ w (not_lt.mp hit)]
          simp [pairVec, hi0]
    have hrect := hg.rect_ineq hst u₁ v₁ w
    rw [hsplit, hpad₁, hpad₂] at hrect
    have ih := hg.padConst_le_sum_pair w (k + 1) (by omega) (by omega) u₁
    have hsum : (∑ j : Fin (k + 2), g (pairVec l (u j) w)) =
        (∑ j : Fin (k + 1), g (pairVec l (u₁ j) w)) +
          g (pairVec l (u ⟨k + 1, by omega⟩) w) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    linarith

/-- Every tuple $v : \mathrm{Fin}\,(l + 1) \to X$ is bounded by the sum of `pairVec` terms
toward an arbitrary reference point $w \in X$. -/
theorem IsGMetric.le_sum_pair (hg : IsGMetric l g) (v : Fin (l + 1) → X) (w : X) :
    g v ≤ ∑ i : Fin (l + 1), g (pairVec l (v i) w) := by
  simpa using hg.padConst_le_sum_pair w (l + 1) (by omega) le_rfl v

private lemma IsGMetric.cons_le_pair_add_cons (hg : IsGMetric l g) (y w : X) (v : Fin l → X) :
    g (Fin.cons y v) ≤ g (pairVec l y w) + g (Fin.cons w v) := by
  let t : ℕ := l - 1
  have hl : 1 ≤ l := hg.one_le
  have hst : 0 + t + 1 = l := by omega
  let u : Fin 1 → X := fun _ ↦ y
  let v' : Fin (t + 1) → X := fun j ↦ v ⟨j.val, by omega⟩
  have hsplit : splitVec hst u v' = Fin.cons y v := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [splitVec_lt hst u v' (by simp : (0 : Fin (l + 1)).val < 0 + 1), u]
    · have hge : 0 + 1 ≤ (j.succ : Fin (l + 1)).val := by simp
      simp [splitVec_ge hst u v' hge, v']
  have hpad₁ : padConst l 1 (by omega) u w = pairVec l y w := by
    rw [padConst_one]
  let σ : Equiv.Perm (Fin (l + 1)) :=
    { toFun := fun i ↦ if hi : i.val < l then ⟨i.val + 1, by omega⟩ else 0
      invFun := fun i ↦ if hi : i.val = 0 then ⟨l, by omega⟩ else ⟨i.val - 1, by omega⟩
      left_inv := fun i ↦ by
        ext
        by_cases hi : i.val < l
        · simp [hi]
        · have heq : i.val = l := by omega
          simp [heq]
      right_inv := fun i ↦ by
        ext
        by_cases hi : i.val = 0
        · simp [hi]
        · have hlt : i.val - 1 < l := by omega
          simp [hi, hlt]
          omega }
  have hpad₂ : padConst l (t + 1) (by omega) v' w = Fin.cons w v ∘ σ := by
    ext i
    by_cases hi : i.val < l
    · have hit : i.val < t + 1 := by omega
      rw [padConst_lt (by omega) v' w hit]
      have hσ : σ i = (⟨i.val, hi⟩ : Fin l).succ := by
        ext
        simp [σ, hi]
      rw [Function.comp_apply, hσ, Fin.cons_succ]
    · have hge : t + 1 ≤ i.val := by omega
      rw [padConst_ge (by omega) v' w hge]
      have hσ : σ i = 0 := by
        ext
        simp [σ, hi]
      rw [Function.comp_apply, hσ, Fin.cons_zero]
  have hrect := hg.rect_ineq hst u v' w
  rw [hsplit, hpad₁, hpad₂, hg.perm σ (Fin.cons w v)] at hrect
  exact hrect

/-- Single-coordinate perturbation bound in an order-$l$ $g$-metric space. -/
theorem IsGMetric.abs_sub_cons_le_max (hg : IsGMetric l g) (y w : X) (v : Fin l → X) :
    |g (Fin.cons y v) - g (Fin.cons w v)| ≤ max (g (pairVec l y w)) (g (pairVec l w y)) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := hg.cons_le_pair_add_cons y w v
    linarith [le_max_left (g (pairVec l y w)) (g (pairVec l w y))]
  · have h2 := hg.cons_le_pair_add_cons w y v
    linarith [le_max_right (g (pairVec l y w)) (g (pairVec l w y))]

/-- Directed Lipschitz bound for `g (twoValVec l s x w)` when $s' \le s \le l + 1$:
$g(b_{l, s}(x, w)) - g(b_{l, s'}(x, w)) \le (s - s') \, g(x, w, \dots, w)$. -/
theorem IsGMetric.twoVal_sub_le (hg : IsGMetric l g) {s s' : ℕ}
    (hss' : s' ≤ s) (hs : s ≤ l + 1) (x w : X) :
    g (twoValVec l s x w) - g (twoValVec l s' x w) ≤
      ((s - s' : ℕ) : ℝ) * g (pairVec l x w) := by
  have hadd : g (twoValVec l (s' + (s - s')) x w) ≤
      g (twoValVec l s' x w) + g (twoValVec l (s - s') x w) :=
    hg.twoVal_add_le (by omega) x w
  rw [Nat.add_sub_of_le hss'] at hadd
  have hmul := hg.twoVal_le_mul_left (s := s - s') (by omega) x w
  linarith

/-- Symmetric Lipschitz dependence of `g (twoValVec l s x w)` on the block length $s \le l + 1$:
$|g(b_{l, s}(x, w)) - g(b_{l, s'}(x, w))|$ is bounded by
$|s - s'| \max\{g(x, w, \dots, w),\, g(w, x, \dots, x)\}$. -/
theorem IsGMetric.abs_sub_twoVal_le (hg : IsGMetric l g) {s s' : ℕ}
    (hs : s ≤ l + 1) (hs' : s' ≤ l + 1) (x w : X) :
    |g (twoValVec l s x w) - g (twoValVec l s' x w)| ≤
      |(s : ℝ) - (s' : ℝ)| * max (g (pairVec l x w)) (g (pairVec l w x)) := by
  have hbound : ∀ {a b : ℕ}, b ≤ a → a ≤ l + 1 →
      |g (twoValVec l a x w) - g (twoValVec l b x w)| ≤
        ((a - b : ℕ) : ℝ) * max (g (pairVec l x w)) (g (pairVec l w x)) := by
    intro a b hba ha
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := hg.twoVal_sub_le hba ha x w
      have hmax : g (pairVec l x w) ≤ max (g (pairVec l x w)) (g (pairVec l w x)) :=
        le_max_left _ _
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _))
    · have h2 := hg.twoVal_sub_le (s := l + 1 - b) (s' := l + 1 - a) (by omega) (by omega) w x
      rw [← hg.twoVal_rev b x w, ← hg.twoVal_rev a x w] at h2
      have hdiff : l + 1 - b - (l + 1 - a) = a - b := by omega
      rw [hdiff] at h2
      have hmax : g (pairVec l w x) ≤ max (g (pairVec l x w)) (g (pairVec l w x)) :=
        le_max_right _ _
      exact h2.trans (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _))
  rcases le_total s' s with hle | hle
  · have habs : |(s : ℝ) - (s' : ℝ)| = ((s - s' : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle]
    rw [habs]
    exact hbound hle hs
  · have habs : |(s : ℝ) - (s' : ℝ)| = ((s' - s : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle]
    rw [abs_sub_comm, habs]
    exact hbound hle hs'

/-- Sharp linear reverse comparison between `pairVec l` and `twoValVec l s` whenever
$s \le l$ and $\gcd(s, l + 1) = 1$: $g(x, w, \dots, w) \le l \, g(b_{l, s}(x, w))$. -/
theorem IsGMetric.pair_le_order_mul_twoVal (hg : IsGMetric l g) {s : ℕ}
    (hs : s ≤ l) (hcop : Nat.Coprime s (l + 1)) (x w : X) :
    g (pairVec l x w) ≤ (l : ℝ) * g (twoValVec l s x w) := by
  have hm_pos : (0 : ℤ) < (l + 1 : ℤ) := by omega
  let m : ℤ := (l + 1 : ℤ)
  let r : ℤ := Nat.gcdA s (l + 1) % m
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hm_pos.ne'
  have hr_lt : r < m := Int.emod_lt_of_pos _ hm_pos
  let k : ℕ := r.toNat
  have hk_cast : (k : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hk_le : k ≤ l := by omega
  have hbez : (1 : ℤ) = (s : ℤ) * Nat.gcdA s (l + 1) + m * Nat.gcdB s (l + 1) := by
    have h := Nat.gcd_eq_gcd_ab s (l + 1)
    rw [hcop.gcd_eq_one] at h
    simpa [m, Nat.cast_add, Nat.cast_one] using h
  have hmod_int : ((k * s : ℕ) : ℤ) % m = 1 := by
    have h1 : ((k * s : ℕ) : ℤ) % m = (r * (s : ℤ)) % m := by
      rw [Nat.cast_mul, hk_cast]
    have h1' : (r * (s : ℤ)) % m = (Nat.gcdA s (l + 1) * (s : ℤ)) % m := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1, h1']
    have h2 : (Nat.gcdA s (l + 1) * (s : ℤ)) % m =
        ((s : ℤ) * Nat.gcdA s (l + 1) + m * Nat.gcdB s (l + 1)) % m := by
      rw [mul_comm (Nat.gcdA s (l + 1)) (s : ℤ), Int.add_mul_emod_self_left]
    rw [h2, ← hbez, Int.emod_eq_of_lt zero_le_one (by have := hg.one_le; omega)]
  have hmod : (k * s) % (l + 1) = 1 := by
    have hcast : (((k * s) % (l + 1) : ℕ) : ℤ) = 1 := by
      simpa [m, Int.natCast_emod, Nat.cast_add, Nat.cast_one] using hmod_int
    exact_mod_cast hcast
  have hs_mod : s % (l + 1) = s := Nat.mod_eq_of_lt (by omega)
  have hmul := hg.twoVal_mul_mod_le k s x w
  rw [hmod, hs_mod, twoValVec_one] at hmul
  have hkl : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hk_le
  exact hmul.trans (mul_le_mul_of_nonneg_right hkl (hg.nonneg _))

/-- Reverse polynomial comparison between `pairVec l` and `twoValVec l s` for $1 \le s \le l$
with $\gcd(s, l + 1) = 1$. -/
theorem IsGMetric.pair_le_mul_twoVal (hg : IsGMetric l g) {s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ l) (hcop : Nat.Coprime s (l + 1)) (x w : X) :
    g (pairVec l x w) ≤
      (1 + ((s : ℝ) - 1) * ((l + 1 : ℝ) - (s : ℝ))) * g (twoValVec l s x w) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [twoValVec_one]
  · have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast show 2 ≤ s by omega
    have hsl : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs₂
    have hpoly : (l : ℝ) ≤ 1 + ((s : ℝ) - 1) * ((l + 1 : ℝ) - (s : ℝ)) := by nlinarith
    exact (hg.pair_le_order_mul_twoVal hs₂ hcop x w).trans
      (mul_le_mul_of_nonneg_right hpoly (hg.nonneg _))

end StructuralInequalities

/-! ### Metric Bridges and Concrete Examples -/

section Bridges

variable {X : Type*}

/-- The symmetrized induced distance
$d_g(x, y) \coloneqq \max\{g(x, y, \dots, y),\, g(y, x, \dots, x)\}$ associated to a function
$g : X^{l+1} \to \mathbb{R}$. -/
@[expose] def inducedDist {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) (x y : X) : ℝ :=
  max (g (pairVec l x y)) (g (pairVec l y x))

/-- Definitional unfolding of `PaperLib.GMetric.inducedDist`. -/
lemma inducedDist_def {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) (x y : X) :
    inducedDist g x y = max (g (pairVec l x y)) (g (pairVec l y x)) := rfl

@[grind =]
lemma inducedDist_apply {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) (x y : X) :
    inducedDist g x y = max (g (pairVec l x y)) (g (pairVec l y x)) := rfl

/-- Lower sandwich bound $g(x, y, \dots, y) \le d_g(x, y)$ for `PaperLib.GMetric.inducedDist`. -/
theorem pair_le_inducedDist {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) (x y : X) :
    g (pairVec l x y) ≤ inducedDist g x y :=
  le_max_left _ _

/-- Swapped lower sandwich bound $g(y, x, \dots, x) \le d_g(x, y)$ for
`PaperLib.GMetric.inducedDist`. -/
theorem pair_swap_le_inducedDist {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) (x y : X) :
    g (pairVec l y x) ≤ inducedDist g x y :=
  le_max_right _ _

/-- Upper sandwich bound $d_g(x, y) \le l \, g(x, y, \dots, y)$ for an order-$l$ $g$-metric. -/
theorem IsGMetric.inducedDist_le_mul_pair {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) (x y : X) :
    inducedDist g x y ≤ (l : ℝ) * g (pairVec l x y) := by
  rw [inducedDist_apply]
  refine max_le ?_ (hg.pair_swap_le_mul x y)
  have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hg.one_le
  simpa using mul_le_mul_of_nonneg_right hl (hg.nonneg (pairVec l x y))

/-- Nonnegativity of `PaperLib.GMetric.inducedDist`. -/
lemma IsGMetric.inducedDist_nonneg {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x y : X) : 0 ≤ inducedDist g x y :=
  le_max_of_le_left (hg.nonneg (pairVec l x y))

/-- Self-distance vanishes for `PaperLib.GMetric.inducedDist`. -/
lemma IsGMetric.inducedDist_self {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x : X) : inducedDist g x x = 0 := by
  rw [inducedDist_apply, hg.self x, max_self]

/-- Separation of points for `PaperLib.GMetric.inducedDist`. -/
lemma IsGMetric.inducedDist_eq_zero {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {x y : X} : inducedDist g x y = 0 ↔ x = y := by
  constructor
  · intro h0
    have hle : g (pairVec l x y) ≤ 0 := h0 ▸ pair_le_inducedDist g x y
    have hp0 : g (pairVec l x y) = 0 := le_antisymm hle (hg.nonneg _)
    have h01 := hg.eq_zero_iff.mp hp0 0 ⟨1, Nat.succ_le_succ hg.one_le⟩
    simpa [pairVec] using h01
  · rintro rfl
    exact hg.inducedDist_self x

/-- Symmetry of `PaperLib.GMetric.inducedDist`. -/
lemma IsGMetric.inducedDist_comm {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (_hg : IsGMetric l g)
    (x y : X) : inducedDist g x y = inducedDist g y x :=
  max_comm _ _

/-- Triangle inequality for `PaperLib.GMetric.inducedDist`. -/
lemma IsGMetric.inducedDist_triangle {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x y z : X) : inducedDist g x z ≤ inducedDist g x y + inducedDist g y z := by
  rw [inducedDist_apply, inducedDist_apply, inducedDist_apply]
  refine max_le ?_ ?_
  · exact (hg.pair_triangle x z y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have h := hg.pair_triangle z x y
    have h1 := le_max_right (g (pairVec l y z)) (g (pairVec l z y))
    have h2 := le_max_right (g (pairVec l x y)) (g (pairVec l y x))
    linarith

/-- Canonical `MetricSpace` structure on $X$ induced by an order-$l$ $g$-metric via
`PaperLib.GMetric.inducedDist`. -/
@[expose, instance_reducible]
noncomputable def IsGMetric.toMetricSpace {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) : MetricSpace X where
  dist := inducedDist g
  dist_self := hg.inducedDist_self
  dist_comm := hg.inducedDist_comm
  dist_triangle := hg.inducedDist_triangle
  eq_of_dist_eq_zero := hg.inducedDist_eq_zero.mp

lemma IsGMetric.toMetricSpace_dist {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x y : X) : @Dist.dist X hg.toMetricSpace.toDist x y = inducedDist g x y := rfl

/-- An order-$1$ function `(v : Fin 2 → X) ↦ d (v 0) (v 1)` is a $g$-metric if and only if $d$
satisfies the ordinary metric space axioms. -/
theorem isGMetric_one_iff {d : X → X → ℝ} :
    IsGMetric 1 (fun v ↦ d (v 0) (v 1)) ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y := by
  constructor
  · intro hg
    have hpair1 : ∀ x y : X, pairVec 1 x y 1 = y := fun x y ↦ pairVec_succ 1 x y 0
    have hsymm : ∀ x y : X, d x y = d y x := fun x y ↦ by
      have hp := hg.perm (Equiv.swap (0 : Fin 2) 1) (pairVec 1 x y)
      simpa [pairVec_zero, hpair1] using hp.symm
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, hsymm, fun x y z ↦ ?_⟩
    · simpa [pairVec_zero, hpair1] using hg.nonneg (pairVec 1 x y)
    · simpa [inducedDist_apply, pairVec_zero, hpair1, hsymm] using
        hg.inducedDist_eq_zero (x := x) (y := y)
    · simpa [pairVec_zero, hpair1] using hg.pair_triangle x y z
  · rintro ⟨hnonneg, heq, hsymm, htri⟩
    refine ⟨le_rfl, fun v ↦ hnonneg (v 0) (v 1), fun v ↦ ?_, fun σ v ↦ ?_,
      fun u v huv ↦ ?_, fun s t hst u v w ↦ ?_⟩
    · rw [heq]
      constructor
      · intro h i j
        fin_cases i <;> fin_cases j <;> simp [h]
      · intro h
        exact h 0 1
    · have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      generalize ha : σ 0 = a
      generalize hb : σ 1 = b
      have hab : a ≠ b := by subst ha hb; exact hne
      fin_cases a <;> fin_cases b <;> simp_all
    · have hu0 : u 0 ∈ Set.range v := huv.subset ⟨0, rfl⟩
      have hu1 : u 1 ∈ Set.range v := huv.subset ⟨1, rfl⟩
      rcases hu0 with ⟨i, hi⟩
      rcases hu1 with ⟨j, hj⟩
      dsimp only
      rw [← hi, ← hj]
      fin_cases i <;> fin_cases j
      · rw [(heq _ _).mpr rfl]
        exact hnonneg (v 0) (v 1)
      · simp
      · simp [hsymm]
      · rw [(heq _ _).mpr rfl]
        exact hnonneg (v 0) (v 1)
    · obtain rfl : s = 0 := by omega
      obtain rfl : t = 0 := by omega
      have h0 : splitVec hst u v 0 = u 0 := splitVec_left hst u v 0
      have h1 : splitVec hst u v 1 = v 0 := splitVec_right hst u v 0
      have hp10 : padConst 1 1 (by omega) u w 0 = u 0 := padConst_left (by omega) u w 0
      have hp11 : padConst 1 1 (by omega) u w 1 = w := padConst_ge (by omega) u w le_rfl
      have hp20 : padConst 1 1 (by omega) v w 0 = v 0 := padConst_left (by omega) v w 0
      have hp21 : padConst 1 1 (by omega) v w 1 = w := padConst_ge (by omega) v w le_rfl
      dsimp only
      rw [h0, h1, hp10, hp11, hp20, hp21, hsymm (v 0) w]
      exact htri (u 0) (v 0) w

/-- Every order-$2$ $g$-metric induces a Mustafa–Sims $G$-metric via $(x, y, z) \mapsto
g(x, y, z)$. -/
theorem IsGMetric.isMustafaSimsGMetric {g : (Fin 3 → X) → ℝ} (hg : IsGMetric 2 g) :
    IsMustafaSimsGMetric (fun x y z ↦ g ![x, y, z]) := by
  refine ⟨fun x y z ↦ hg.nonneg ![x, y, z], fun x ↦ ?_, fun x y hxy ↦ ?_,
    fun x y z hzy ↦ ?_, fun x y z ↦ ⟨?_, ?_⟩, fun x y z a ↦ ?_⟩
  · have heq : ![x, x, x] = constVec 2 x := by
      ext i
      fin_cases i <;> rfl
    dsimp only
    rw [heq]
    exact hg.eq_zero_const x
  · exact hg.pos (v := ![x, x, y]) (i := 0) (j := 2) (by simpa using hxy)
  · classical
    by_cases hxy : x = y
    · subst hxy
      have heq : ![x, x, x] = constVec 2 x := by
        ext i; fin_cases i <;> rfl
      dsimp only
      rw [heq, hg.eq_zero_const x]
      exact hg.nonneg _
    · by_cases hzx : z = x
      · rw [hzx]
        have hcomp : ![x, y, x] = ![x, x, y] ∘ Equiv.swap (1 : Fin 3) 2 := by
          ext i; fin_cases i <;> rfl
        dsimp only
        rw [hcomp, hg.perm]
      · apply hg.mono_range
        refine ⟨?_, ?_⟩
        · rintro w ⟨i, rfl⟩
          fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · intro hsub
          rcases hsub ⟨2, rfl⟩ with ⟨i, hi⟩
          fin_cases i
          · exact hzx hi.symm
          · exact hzx hi.symm
          · exact hzy hi.symm
  · have hcomp : ![x, z, y] = ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [hcomp, hg.perm]
  · have hcomp : ![y, x, z] = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [hcomp, hg.perm]
  · have hst : 0 + 1 + 1 = 2 := rfl
    have hsplit : splitVec hst ![x] ![y, z] = ![x, y, z] := by
      ext i
      fin_cases i <;> rfl
    have hpad₁ : padConst 2 1 (by omega) ![x] a = ![x, a, a] := by
      ext i
      fin_cases i <;> rfl
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hpad₂ : padConst 2 2 (by omega) ![y, z] a = ![a, y, z] ∘ σ := by
      ext i
      fin_cases i <;> rfl
    have hrect := hg.rect_ineq hst ![x] ![y, z] a
    dsimp only
    rw [hsplit, hpad₁, hpad₂, hg.perm σ ![a, y, z]] at hrect
    exact hrect

/-- The diameter/supremum $g$-metric of order $l$ on a pseudometric space:
`supDist l v = max_{i, j} dist (v i) (v j)`. -/
@[expose] def supDist (l : ℕ) [PseudoMetricSpace X] (v : Fin (l + 1) → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (l + 1) × Fin (l + 1) ↦ dist (v p.1) (v p.2))

/-- Definitional unfolding of `PaperLib.GMetric.supDist`. -/
lemma supDist_def (l : ℕ) [PseudoMetricSpace X] (v : Fin (l + 1) → X) :
    supDist l v =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (l + 1) × Fin (l + 1) ↦ dist (v p.1) (v p.2)) := rfl

/-- Nonnegativity of `PaperLib.GMetric.supDist`. -/
lemma supDist_nonneg (l : ℕ) [PseudoMetricSpace X] (v : Fin (l + 1) → X) :
    0 ≤ supDist l v := by
  have h0 : dist (v 0) (v 0) ≤ supDist l v :=
    Finset.le_sup' (fun p : Fin (l + 1) × Fin (l + 1) ↦ dist (v p.1) (v p.2))
      (Finset.mem_univ (0, 0))
  simpa using h0

/-- Every pairwise distance is bounded by `PaperLib.GMetric.supDist`. -/
lemma dist_le_supDist (l : ℕ) [PseudoMetricSpace X] (v : Fin (l + 1) → X) (i j : Fin (l + 1)) :
    dist (v i) (v j) ≤ supDist l v :=
  Finset.le_sup' (fun p : Fin (l + 1) × Fin (l + 1) ↦ dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

/-- Upper bound characterization of `PaperLib.GMetric.supDist`. -/
lemma supDist_le_iff (l : ℕ) [PseudoMetricSpace X] (v : Fin (l + 1) → X) (r : ℝ) :
    supDist l v ≤ r ↔ ∀ i j, dist (v i) (v j) ≤ r := by
  simp only [supDist, Finset.sup'_le_iff, Finset.mem_univ, Prod.forall, forall_true_left]

/-- On any metric space and any $l \ge 1$, `PaperLib.GMetric.supDist l` is an order-$l$
$g$-metric. -/
theorem isGMetric_supDist [MetricSpace X] {l : ℕ} (hl : 1 ≤ l) :
    IsGMetric l (supDist (X := X) l) := by
  refine ⟨hl, fun v ↦ supDist_nonneg l v, fun v ↦ ?_, fun σ v ↦ ?_,
    fun u v huv ↦ ?_, fun s t hst u v w ↦ ?_⟩
  · rw [le_antisymm_iff]
    refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
    · intro i j
      exact dist_le_zero.mp ((dist_le_supDist l v i j).trans h0.1)
    · refine ⟨(supDist_le_iff l v 0).mpr fun i j ↦ ?_, supDist_nonneg l v⟩
      rw [heq i j, dist_self]
  · refine le_antisymm ?_ ?_
    · exact (supDist_le_iff l (v ∘ σ) (supDist l v)).mpr fun i j ↦ dist_le_supDist l v (σ i) (σ j)
    · refine (supDist_le_iff l v (supDist l (v ∘ σ))).mpr fun i j ↦ ?_
      simpa using dist_le_supDist l (v ∘ σ) (σ.symm i) (σ.symm j)
  · refine (supDist_le_iff l u (supDist l v)).mpr fun i j ↦ ?_
    rcases huv.subset ⟨i, rfl⟩ with ⟨i', hi'⟩
    rcases huv.subset ⟨j, rfl⟩ with ⟨j', hj'⟩
    rw [← hi', ← hj']
    exact dist_le_supDist l v i' j'
  · refine (supDist_le_iff l (splitVec hst u v) _).mpr fun i j ↦ ?_
    have h1_nonneg : 0 ≤ supDist l (padConst l (s + 1) (by omega) u w) := supDist_nonneg l _
    have h2_nonneg : 0 ≤ supDist l (padConst l (t + 1) (by omega) v w) := supDist_nonneg l _
    by_cases hi : i.val < s + 1 <;> by_cases hj : j.val < s + 1
    · rw [splitVec_lt hst u v hi, splitVec_lt hst u v hj]
      have hle : dist (padConst l (s + 1) (by omega) u w i)
          (padConst l (s + 1) (by omega) u w j) ≤
          supDist l (padConst l (s + 1) (by omega) u w) := dist_le_supDist l _ i j
      rw [padConst_lt (by omega) u w hi, padConst_lt (by omega) u w hj] at hle
      linarith
    · rw [splitVec_lt hst u v hi, splitVec_ge hst u v (not_lt.mp hj)]
      have h1 : dist (u ⟨i.val, hi⟩) w ≤ supDist l (padConst l (s + 1) (by omega) u w) := by
        have hle := dist_le_supDist l (padConst l (s + 1) (by omega) u w) i ⟨l, Nat.lt_succ_self l⟩
        rw [padConst_lt (by omega) u w hi, padConst_ge (by omega) u w (by dsimp; omega)] at hle
        exact hle
      have h2 : dist w (v ⟨j.val - (s + 1), by omega⟩) ≤
          supDist l (padConst l (t + 1) (by omega) v w) := by
        have hle := dist_le_supDist l (padConst l (t + 1) (by omega) v w)
          ⟨l, Nat.lt_succ_self l⟩ ⟨j.val - (s + 1), by omega⟩
        rw [padConst_ge (by omega) v w (by dsimp; omega),
          padConst_lt (by omega) v w (by dsimp; omega)] at hle
        exact hle
      exact (dist_triangle _ w _).trans (add_le_add h1 h2)
    · rw [splitVec_ge hst u v (not_lt.mp hi), splitVec_lt hst u v hj]
      have h1 : dist (v ⟨i.val - (s + 1), by omega⟩) w ≤
          supDist l (padConst l (t + 1) (by omega) v w) := by
        have hle := dist_le_supDist l (padConst l (t + 1) (by omega) v w)
          ⟨i.val - (s + 1), by omega⟩ ⟨l, Nat.lt_succ_self l⟩
        rw [padConst_lt (by omega) v w (by dsimp; omega),
          padConst_ge (by omega) v w (by dsimp; omega)] at hle
        exact hle
      have h2 : dist w (u ⟨j.val, hj⟩) ≤ supDist l (padConst l (s + 1) (by omega) u w) := by
        have hle := dist_le_supDist l (padConst l (s + 1) (by omega) u w) ⟨l, Nat.lt_succ_self l⟩ j
        rw [padConst_ge (by omega) u w (by dsimp; omega), padConst_lt (by omega) u w hj] at hle
        exact hle
      have htri := dist_triangle (v ⟨i.val - (s + 1), by omega⟩) w (u ⟨j.val, hj⟩)
      linarith
    · rw [splitVec_ge hst u v (not_lt.mp hi), splitVec_ge hst u v (not_lt.mp hj)]
      have hle := dist_le_supDist l (padConst l (t + 1) (by omega) v w)
        ⟨i.val - (s + 1), by omega⟩ ⟨j.val - (s + 1), by omega⟩
      rw [padConst_lt (by omega) v w (by dsimp; omega),
        padConst_lt (by omega) v w (by dsimp; omega)] at hle
      linarith

/-- At order $l = 1$, `PaperLib.GMetric.supDist 1 v` coincides with `dist (v 0) (v 1)`. -/
theorem supDist_one_eq [PseudoMetricSpace X] (v : Fin 2 → X) :
    supDist 1 v = dist (v 0) (v 1) := by
  refine le_antisymm ((supDist_le_iff 1 v _).mpr fun i j ↦ ?_) (dist_le_supDist 1 v 0 1)
  fin_cases i <;> fin_cases j <;> simp [dist_self, dist_comm, dist_nonneg]

/-- At order $l = 2$, `PaperLib.GMetric.supDist 2 ![x, y, z]` equals the maximum of pairwise
distances. -/
theorem supDist_two_eq [PseudoMetricSpace X] (x y z : X) :
    supDist 2 ![x, y, z] = max (dist x y) (max (dist x z) (dist y z)) := by
  refine le_antisymm ((supDist_le_iff 2 ![x, y, z] _).mpr fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;>
      simp [dist_self, dist_comm, dist_nonneg, le_max_iff]
  · refine max_le ?_ (max_le ?_ ?_)
    · simpa using dist_le_supDist 2 ![x, y, z] 0 1
    · simpa using dist_le_supDist 2 ![x, y, z] 0 2
    · simpa using dist_le_supDist 2 ![x, y, z] 1 2

/-- Evaluating `PaperLib.GMetric.supDist l` on `PaperLib.GMetric.pairVec l x y` recovers
`dist x y` whenever $1 \le l$. -/
theorem supDist_pairVec [PseudoMetricSpace X] {l : ℕ} (hl : 1 ≤ l) (x y : X) :
    supDist l (pairVec l x y) = dist x y := by
  refine le_antisymm ((supDist_le_iff l (pairVec l x y) _).mpr fun i j ↦ ?_) ?_
  · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp [pairVec, hi, hj, dist_self, dist_comm, dist_nonneg]
  · have hle := dist_le_supDist l (pairVec l x y) 0 ⟨1, Nat.succ_le_succ hl⟩
    simpa [pairVec] using hle

/-- On $\mathbb{R}$, `PaperLib.GMetric.supDist l` is an order-$l$ $g$-metric for every
$l \ge 1$. -/
theorem isGMetric_supDist_real {l : ℕ} (hl : 1 ≤ l) :
    IsGMetric l (supDist (X := ℝ) l) :=
  isGMetric_supDist hl

/-- Multiplicity-dependent order-$3$ $g$-metric family on `Bool`: assigns `0` to constant
$4$-tuples, `ε` to $(2, 2)$-splits (two `true` and two `false`), and `1` to $(3, 1)$-splits.
For $0 < \varepsilon \le 1$, this is an order-$3$ Choi–Kim–Yang $g$-metric witnessing both
multiplicity dependence and the necessity of $\gcd(s, l + 1) = 1$ in
`PaperLib.GMetric.IsGMetric.pair_le_mul_twoVal`. -/
@[expose] def twoTwoGMetric (ε : ℝ) (v : Fin 4 → Bool) : ℝ :=
  let c := (Finset.univ.filter fun i : Fin 4 ↦ v i = true).card
  if c = 0 ∨ c = 4 then 0 else if c = 2 then ε else 1

/-- Definitional unfolding of `PaperLib.GMetric.twoTwoGMetric`. -/
lemma twoTwoGMetric_def (ε : ℝ) (v : Fin 4 → Bool) :
    twoTwoGMetric ε v =
      let c := (Finset.univ.filter fun i : Fin 4 ↦ v i = true).card
      if c = 0 ∨ c = 4 then 0 else if c = 2 then ε else 1 := rfl

/-- Evaluation of `PaperLib.GMetric.twoTwoGMetric ε` on `pairVec 3 true false`. -/
lemma twoTwoGMetric_pairVec (ε : ℝ) : twoTwoGMetric ε (pairVec 3 true false) = 1 := by
  have hcard : (Finset.univ.filter fun i : Fin 4 ↦ pairVec 3 true false i = true).card = 1 := by
    decide
  simp [twoTwoGMetric_def, hcard]

/-- Evaluation of `PaperLib.GMetric.twoTwoGMetric ε` on `twoValVec 3 2 true false`. -/
lemma twoTwoGMetric_twoValVec (ε : ℝ) : twoTwoGMetric ε (twoValVec 3 2 true false) = ε := by
  have hcard : (Finset.univ.filter fun i : Fin 4 ↦ twoValVec 3 2 true false i = true).card = 2 := by
    decide
  simp [twoTwoGMetric_def, hcard]

/-- For every $0 < \varepsilon \le 1$, `PaperLib.GMetric.twoTwoGMetric ε` is an order-$3$
Choi–Kim–Yang $g$-metric on `Bool`. -/
theorem isGMetric_twoTwoGMetric {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    IsGMetric 3 (twoTwoGMetric ε) := by
  let val : ℕ → ℝ := fun c ↦ if c = 0 ∨ c = 4 then 0 else if c = 2 then ε else 1
  have hcount : ∀ v : Fin 4 → Bool,
      (Finset.univ.filter fun i : Fin 4 ↦ v i = true).card =
        (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat := by
    intro v
    rw [Finset.card_filter, Fin.sum_univ_four]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide
  have heval : ∀ v : Fin 4 → Bool,
      twoTwoGMetric ε v = val ((v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat) := by
    intro v
    simp only [twoTwoGMetric, val, hcount v]
  have hval_nonneg : ∀ c, 0 ≤ val c := fun c ↦ by dsimp [val]; split_ifs <;> linarith
  have hconst_zero : ∀ v : Fin 4 → Bool, (∀ i j, v i = v j) → twoTwoGMetric ε v = 0 := by
    intro v hall
    rw [heval]
    cases h0' : v 0
    · rw [(hall 1 0).trans h0', (hall 2 0).trans h0', (hall 3 0).trans h0']; simp [val]
    · rw [(hall 1 0).trans h0', (hall 2 0).trans h0', (hall 3 0).trans h0']; simp [val]
  have htri13 : ∀ a b c d w : Bool,
      val (a.toNat + b.toNat + c.toNat + d.toNat) ≤
        val (a.toNat + w.toNat + w.toNat + w.toNat) +
          val (b.toNat + c.toNat + d.toNat + w.toNat) := by
    intro a b c d w
    cases a <;> cases b <;> cases c <;> cases d <;> cases w
    all_goals simp [val]
    all_goals linarith
  have htri22 : ∀ a b c d w : Bool,
      val (a.toNat + b.toNat + c.toNat + d.toNat) ≤
        val (a.toNat + b.toNat + w.toNat + w.toNat) +
          val (c.toNat + d.toNat + w.toNat + w.toNat) := by
    intro a b c d w
    cases a <;> cases b <;> cases c <;> cases d <;> cases w
    all_goals simp [val]
    all_goals linarith
  refine ⟨by decide, fun v ↦ heval v ▸ hval_nonneg _, fun v ↦ ?_, fun σ v ↦ ?_,
    fun u v huv ↦ ?_, fun s t hst u v w ↦ ?_⟩
  · constructor
    · intro h0
      rw [heval] at h0
      have hc04 : (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat = 0 ∨
          (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat = 4 := by
        dsimp only [val] at h0; split_ifs at h0 <;> first | assumption | linarith
      cases h0' : v 0 <;> cases h1' : v 1 <;> cases h2' : v 2 <;> cases h3' : v 3 <;>
        simp [h0', h1', h2', h3'] at hc04
      · intro i j; fin_cases i <;> fin_cases j <;> simp [h0', h1', h2', h3']
      · intro i j; fin_cases i <;> fin_cases j <;> simp [h0', h1', h2', h3']
    · exact hconst_zero v
  · unfold twoTwoGMetric
    have hcard_perm :
        (Finset.univ.filter fun i : Fin 4 ↦ (v ∘ σ) i = true).card =
          (Finset.univ.filter fun i : Fin 4 ↦ v i = true).card := by
      refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩
    simp only [hcard_perm]
  · have hconst : ∀ i j : Fin 4, u i = u j := by
      rcases Set.exists_of_ssubset huv with ⟨b, _, hb_not⟩
      intro i j
      have hi : u i ≠ b := fun h ↦ hb_not ⟨i, h⟩
      have hj : u j ≠ b := fun h ↦ hb_not ⟨j, h⟩
      cases b <;> cases h1 : u i <;> cases h2 : u j <;> simp_all
    rw [hconst_zero u hconst, heval]
    exact hval_nonneg _
  · rw [heval, heval, heval]
    have hst_cases : (s = 0 ∧ t = 2) ∨ (s = 1 ∧ t = 1) ∨ (s = 2 ∧ t = 0) := by omega
    rcases hst_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [splitVec_def, padConst_def]; exact htri13 (u 0) (v 0) (v 1) (v 2) w
    · simp only [splitVec_def, padConst_def]; exact htri22 (u 0) (u 1) (v 0) (v 1) w
    · simp only [splitVec_def, padConst_def]
      have h := htri13 (v 0) (u 0) (u 1) (u 2) w
      have hsum : (u 0).toNat + (u 1).toNat + (u 2).toNat + (v 0).toNat =
          (v 0).toNat + (u 0).toNat + (u 1).toNat + (u 2).toNat := by omega
      change val ((u 0).toNat + (u 1).toNat + (u 2).toNat + (v 0).toNat) ≤
        val ((u 0).toNat + (u 1).toNat + (u 2).toNat + w.toNat) +
          val ((v 0).toNat + w.toNat + w.toNat + w.toNat)
      rw [hsum, add_comm (val _)]
      exact h

/-- On any nontrivial carrier (in particular $\mathbb{R}$), the identically zero function is not
an order-$l$ $g$-metric for any $l \in \mathbb{N}$. -/
theorem not_isGMetric_const_zero [Nontrivial X] (l : ℕ) :
    ¬ IsGMetric l (fun _ : Fin (l + 1) → X ↦ (0 : ℝ)) := by
  intro hg
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  have hpos := hg.pos (v := pairVec l x y) (i := 0) (j := ⟨1, Nat.succ_le_succ hg.one_le⟩)
    (by simpa [pairVec] using hxy)
  exact lt_irrefl 0 hpos

end Bridges

end PaperLib.GMetric
