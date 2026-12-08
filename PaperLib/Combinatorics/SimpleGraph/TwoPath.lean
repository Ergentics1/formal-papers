module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# `2`-Paths, Active-Edge Span, and Squares of Path Graphs

This module defines **`2`-path graphs** (`SimpleGraph.twoPathGraph`) and the property
`SimpleGraph.IsTwoPath` on simple graphs (`SimpleGraph V`), develops the active-edge and
triangle-decomposition API (`SimpleGraph.twoPathActiveEdge`, `SimpleGraph.twoPathActivePairSym2`,
`SimpleGraph.twoPathThirdEdge`, `SimpleGraph.twoPathEdgeEquiv`, `SimpleGraph.twoPathEdgeColor`),
proves the active-edge interval characterization for every vertex, identifies squares of paths
`(pathGraph n).graphPower 2` as `2`-paths, and shows every `2`-path on at least `3` vertices is
a `2`-tree.

## Main declarations

* **Active edges and `2`-path graphs**: `SimpleGraph.twoPathActiveEdge`,
  `SimpleGraph.twoPathActiveEdge_zero`, `SimpleGraph.twoPathActiveEdge_succ_of_lt`,
  `SimpleGraph.twoPathActiveEdge_snd_val`, `SimpleGraph.twoPathActiveEdge_fst_lt_snd`,
  `SimpleGraph.twoPathActiveEdge_fst_ne_snd`, `SimpleGraph.twoPathActiveEdge_lt_add_two`,
  `SimpleGraph.twoPathActiveEdge_all_true`, `SimpleGraph.twoPathActivePairSym2`,
  `SimpleGraph.twoPathThirdEdge`, `SimpleGraph.twoPathGraph`, `SimpleGraph.twoPathGraph_adj`,
  `SimpleGraph.instDecidableRelTwoPathGraph`, `SimpleGraph.twoPathEdgeEquiv`,
  `SimpleGraph.card_edgeFinset_twoPathGraph`, `SimpleGraph.twoPathEdgeColor`.
* **Active-edge interval characterization**:
  `SimpleGraph.exists_activeEdge_interval_of_twoPathGraph`.
* **`IsTwoPath`, path powers, and `2`-trees**: `SimpleGraph.IsTwoPath`,
  `SimpleGraph.isTwoPath_def`, `SimpleGraph.isTwoPath_iff`, `SimpleGraph.isTwoPath_twoPathGraph`,
  `SimpleGraph.Iso.isTwoPath_iff`, `SimpleGraph.twoPathGraphAllTrueIsoGraphPower`,
  `SimpleGraph.isTwoPath_pathGraph_graphPower_two`, `SimpleGraph.isKTree_two_twoPathGraph`,
  `SimpleGraph.isTwoTree_twoPathGraph`, `SimpleGraph.twoPathGraphZeroIsoTopFinTwo`,
  `SimpleGraph.IsTwoPath.isTwoTree`.
-/

public section

open scoped Finset

universe u v

namespace SimpleGraph

/-! ### 1. Active Edges and `2`-Path Graphs -/

section ActiveEdge

/-- Recursively constructs the sequence of active directed pairs `(p_i, q_i)` of a `2`-path
on `Fin (n + 2)` specified by orientation choices `d : Fin n → Bool`. At step `0`, the active
pair is `(0, 1)`; at step `i < n`, `d i = true` keeps `p.2` with `i + 2` while `d i = false`
keeps `p.1` with `i + 2`. -/
def twoPathActiveEdge {n : ℕ} (d : Fin n → Bool) :
    ℕ → Fin (n + 2) × Fin (n + 2)
  | 0 => (0, 1)
  | i + 1 =>
      if hi : i < n then
        let p := twoPathActiveEdge d i
        if d ⟨i, hi⟩ then (p.2, ⟨i + 2, by omega⟩) else (p.1, ⟨i + 2, by omega⟩)
      else
        twoPathActiveEdge d i

/-- Active edge at step `0`. -/
@[simp, grind =]
theorem twoPathActiveEdge_zero {n : ℕ} (d : Fin n → Bool) :
    twoPathActiveEdge d 0 = (0, 1) := (rfl)

/-- Recursive step of `SimpleGraph.twoPathActiveEdge` for `i < n`. -/
theorem twoPathActiveEdge_succ_of_lt {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i < n) :
    twoPathActiveEdge d (i + 1) =
      if d ⟨i, hi⟩ then ((twoPathActiveEdge d i).2, ⟨i + 2, by omega⟩)
      else ((twoPathActiveEdge d i).1, ⟨i + 2, by omega⟩) := by
  change (if h : i < n then _ else _) = _
  split_ifs <;> rfl

/-- Step of `SimpleGraph.twoPathActiveEdge` when `d ⟨i, hi⟩ = true`. -/
theorem twoPathActiveEdge_succ_true {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i < n)
    (hd : d ⟨i, hi⟩ = true) :
    twoPathActiveEdge d (i + 1) = ((twoPathActiveEdge d i).2, ⟨i + 2, by omega⟩) := by
  rw [twoPathActiveEdge_succ_of_lt d hi, hd]
  rfl

/-- Step of `SimpleGraph.twoPathActiveEdge` when `d ⟨i, hi⟩ = false`. -/
theorem twoPathActiveEdge_succ_false {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i < n)
    (hd : d ⟨i, hi⟩ = false) :
    twoPathActiveEdge d (i + 1) = ((twoPathActiveEdge d i).1, ⟨i + 2, by omega⟩) := by
  rw [twoPathActiveEdge_succ_of_lt d hi, hd]
  rfl

/-- For every `i ≤ n`, the second endpoint of `twoPathActiveEdge d i` has value `i + 1`. -/
theorem twoPathActiveEdge_snd_val {n : ℕ} (d : Fin n → Bool) :
    ∀ {i : ℕ}, i ≤ n → (twoPathActiveEdge d i).2.val = i + 1
  | 0, _ => by simp
  | i + 1, hi => by
    rw [twoPathActiveEdge_succ_of_lt d (by omega)]
    cases d ⟨i, by omega⟩ <;> rfl

/-- For every `i ≤ n`, the first endpoint of `twoPathActiveEdge d i` is strictly less than the
second. -/
theorem twoPathActiveEdge_fst_lt_snd {n : ℕ} (d : Fin n → Bool) :
    ∀ {i : ℕ}, i ≤ n → (twoPathActiveEdge d i).1 < (twoPathActiveEdge d i).2
  | 0, _ => by
    change (0 : Fin (n + 2)) < 1
    rw [Fin.lt_def]
    simp
  | i + 1, hi => by
    have ih := twoPathActiveEdge_fst_lt_snd d (by omega : i ≤ n)
    have hsnd := twoPathActiveEdge_snd_val d (by omega : i ≤ n)
    rw [twoPathActiveEdge_succ_of_lt d (by omega)]
    cases d ⟨i, by omega⟩
    · change (twoPathActiveEdge d i).1 < ⟨i + 2, _⟩
      rw [Fin.lt_def]
      have h1 : (twoPathActiveEdge d i).1.val < (twoPathActiveEdge d i).2.val := ih
      dsimp
      omega
    · change (twoPathActiveEdge d i).2 < ⟨i + 2, _⟩
      rw [Fin.lt_def]
      dsimp
      omega

/-- For every `i ≤ n`, the two endpoints of `twoPathActiveEdge d i` are distinct. -/
theorem twoPathActiveEdge_fst_ne_snd {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    (twoPathActiveEdge d i).1 ≠ (twoPathActiveEdge d i).2 :=
  (twoPathActiveEdge_fst_lt_snd d hi).ne

/-- For every `i ≤ n`, the first endpoint of `twoPathActiveEdge d i` has value at most `i`. -/
theorem twoPathActiveEdge_fst_val_le {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    (twoPathActiveEdge d i).1.val ≤ i := by
  have hlt : (twoPathActiveEdge d i).1.val < (twoPathActiveEdge d i).2.val :=
    twoPathActiveEdge_fst_lt_snd d hi
  have hsnd := twoPathActiveEdge_snd_val d hi
  omega

/-- For every `i < n`, both endpoints of `twoPathActiveEdge d i` are strictly less than
`i + 2`. -/
theorem twoPathActiveEdge_lt_add_two {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i < n) :
    (twoPathActiveEdge d i).1.val < i + 2 ∧ (twoPathActiveEdge d i).2.val < i + 2 := by
  have h1 := twoPathActiveEdge_fst_val_le d (by omega : i ≤ n)
  have h2 := twoPathActiveEdge_snd_val d (by omega : i ≤ n)
  omega

/-- Along the constant `true` orientation `d = fun _ ↦ true`, the active edge at step `i ≤ n`
is `(i, i + 1)`. -/
theorem twoPathActiveEdge_all_true {n : ℕ} :
    ∀ {i : ℕ} (hi : i ≤ n),
      twoPathActiveEdge (fun _ : Fin n ↦ true) i = (⟨i, by omega⟩, ⟨i + 1, by omega⟩)
  | 0, _ => by simp
  | i + 1, hi => by
    rw [twoPathActiveEdge_succ_true _ (by omega) rfl,
      twoPathActiveEdge_all_true (by omega : i ≤ n)]

/-- Along the constant `false` orientation `d = fun _ ↦ false`, the active edge at step `i ≤ n`
is `(0, i + 1)`. -/
theorem twoPathActiveEdge_all_false {n : ℕ} :
    ∀ {i : ℕ} (hi : i ≤ n),
      twoPathActiveEdge (fun _ : Fin n ↦ false) i = (0, ⟨i + 1, by omega⟩)
  | 0, _ => by simp
  | i + 1, hi => by
    rw [twoPathActiveEdge_succ_false _ (by omega) rfl,
      twoPathActiveEdge_all_false (by omega : i ≤ n)]

/-- The unordered active edge `s(p_i, q_i)` at step `i`. -/
def twoPathActivePairSym2 {n : ℕ} (d : Fin n → Bool) (i : ℕ) : Sym2 (Fin (n + 2)) :=
  s((twoPathActiveEdge d i).1, (twoPathActiveEdge d i).2)

/-- Definitional expansion of `SimpleGraph.twoPathActivePairSym2`. -/
theorem twoPathActivePairSym2_def {n : ℕ} (d : Fin n → Bool) (i : ℕ) :
    twoPathActivePairSym2 d i = s((twoPathActiveEdge d i).1, (twoPathActiveEdge d i).2) := (rfl)

/-- The active pair at step `0` is `s(0, 1)`. -/
@[simp, grind =]
theorem twoPathActivePairSym2_zero {n : ℕ} (d : Fin n → Bool) :
    twoPathActivePairSym2 d 0 = s(0, 1) := by
  simp [twoPathActivePairSym2_def]

/-- The non-active ("third") edge of triangle `t_{i+1}` (`i : Fin n`), i.e., the edge of
`t_{i+1}` incident to `i + 2` that is not carried forward as `twoPathActiveEdge d (i + 1)`. -/
def twoPathThirdEdge {n : ℕ} (d : Fin n → Bool) (i : Fin n) : Sym2 (Fin (n + 2)) :=
  if d i then s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩)
  else s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩)

/-- Definitional expansion of `SimpleGraph.twoPathThirdEdge`. -/
theorem twoPathThirdEdge_def {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    twoPathThirdEdge d i =
      if d i then s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩)
      else s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩) := (rfl)

/-- The **`2`-path graph** `twoPathGraph d` on `Fin (n + 2)` built from the base edge `s(0, 1)`
by successively attaching vertex `i + 2` (`i : Fin n`) to both endpoints of
`twoPathActiveEdge d i`. -/
def twoPathGraph {n : ℕ} (d : Fin n → Bool) : SimpleGraph (Fin (n + 2)) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨
      ∃ i : Fin n,
        s(u, v) = s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩) ∨
          s(u, v) = s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h01 | ⟨i, h1 | h2⟩
    · rcases Sym2.eq_iff.mp h01 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd (congrArg Fin.val h) (by simp)
    · have hlt := (twoPathActiveEdge_lt_add_two d i.isLt).1
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hlt := (twoPathActiveEdge_lt_add_two d i.isLt).2
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · have hv := congrArg Fin.val h; dsimp at hv; omega⟩

/-- Adjacency characterization of `SimpleGraph.twoPathGraph`. -/
theorem twoPathGraph_adj {n : ℕ} (d : Fin n → Bool) {u v : Fin (n + 2)} :
    (twoPathGraph d).Adj u v ↔
      s(u, v) = s(0, 1) ∨
        ∃ i : Fin n,
          s(u, v) = s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩) ∨
            s(u, v) = s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩) :=
  Iff.rfl

/-- Definitional expansion of adjacency in `SimpleGraph.twoPathGraph`. -/
theorem twoPathGraph_def {n : ℕ} (d : Fin n → Bool) :
    (twoPathGraph d).Adj = fun u v ↦
      s(u, v) = s(0, 1) ∨
        ∃ i : Fin n,
          s(u, v) = s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩) ∨
            s(u, v) = s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩) :=
  (rfl)

/-- Decidable adjacency instance for `SimpleGraph.twoPathGraph`. -/
instance instDecidableRelTwoPathGraph {n : ℕ} (d : Fin n → Bool) :
    DecidableRel (twoPathGraph d).Adj := fun u v ↦
  decidable_of_iff' _ (twoPathGraph_adj d (u := u) (v := v))

end ActiveEdge

/-! ### 2. Edge Decomposition, Partition, and Coloring -/

section EdgeDecomposition

private def sym2MaxVal {n : ℕ} : Sym2 (Fin (n + 2)) → ℕ :=
  Sym2.lift ⟨fun u v ↦ max u.val v.val, fun _ _ ↦ max_comm _ _⟩

private lemma sym2MaxVal_mk {n : ℕ} (u v : Fin (n + 2)) :
    sym2MaxVal s(u, v) = max u.val v.val := rfl

private lemma sym2MaxVal_activePair {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    sym2MaxVal (twoPathActivePairSym2 d i) = i + 1 := by
  rw [twoPathActivePairSym2_def, sym2MaxVal_mk]
  have hlt := twoPathActiveEdge_fst_lt_snd d hi
  have hsnd := twoPathActiveEdge_snd_val d hi
  rw [max_eq_right (Fin.lt_def.mp hlt).le, hsnd]

private lemma sym2MaxVal_thirdEdge {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    sym2MaxVal (twoPathThirdEdge d i) = i.val + 2 := by
  rw [twoPathThirdEdge_def]
  have hlt := twoPathActiveEdge_lt_add_two d i.isLt
  cases d i
  · simp only [Bool.false_eq_true, ↓reduceIte, sym2MaxVal_mk]
    exact max_eq_right hlt.2.le
  · simp only [↓reduceIte, sym2MaxVal_mk]
    exact max_eq_right hlt.1.le

/-- Every active pair `twoPathActivePairSym2 d i` (`i ≤ n`) is an edge of `twoPathGraph d`. -/
theorem twoPathActivePairSym2_mem_edgeSet {n : ℕ} (d : Fin n → Bool) :
    ∀ {i : ℕ}, i ≤ n → twoPathActivePairSym2 d i ∈ (twoPathGraph d).edgeSet
  | 0, _ => by
    rw [twoPathActivePairSym2_zero]
    exact (twoPathGraph_adj d).mpr (.inl rfl)
  | i + 1, hi => by
    rw [twoPathActivePairSym2_def, twoPathActiveEdge_succ_of_lt d (by omega)]
    cases hd : d ⟨i, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (twoPathGraph_adj d).mpr (.inr ⟨⟨i, by omega⟩, .inl rfl⟩)
    · simp only [↓reduceIte]
      exact (twoPathGraph_adj d).mpr (.inr ⟨⟨i, by omega⟩, .inr rfl⟩)

/-- Every active edge `twoPathActiveEdge d i` (`i ≤ n`) gives an adjacent pair in
`twoPathGraph d`. -/
theorem twoPathGraph_adj_activeEdge {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    (twoPathGraph d).Adj (twoPathActiveEdge d i).1 (twoPathActiveEdge d i).2 :=
  twoPathActivePairSym2_mem_edgeSet d hi

/-- Every third edge `twoPathThirdEdge d i` (`i : Fin n`) is an edge of `twoPathGraph d`. -/
theorem twoPathThirdEdge_mem_edgeSet {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    twoPathThirdEdge d i ∈ (twoPathGraph d).edgeSet := by
  rw [twoPathThirdEdge_def]
  cases hd : d i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (twoPathGraph_adj d).mpr (.inr ⟨i, .inr rfl⟩)
  · simp only [↓reduceIte]
    exact (twoPathGraph_adj d).mpr (.inr ⟨i, .inl rfl⟩)

/-- The three vertices of triangle `t_{i+1}` (`(twoPathActiveEdge d i.val).1`,
`(twoPathActiveEdge d i.val).2`, `⟨i.val + 2, _⟩`) are pairwise adjacent in `twoPathGraph d`. -/
theorem twoPathGraph_triangle_adj {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    (twoPathGraph d).Adj (twoPathActiveEdge d i.val).1 (twoPathActiveEdge d i.val).2 ∧
      (twoPathGraph d).Adj (twoPathActiveEdge d i.val).1 ⟨i.val + 2, by omega⟩ ∧
      (twoPathGraph d).Adj (twoPathActiveEdge d i.val).2 ⟨i.val + 2, by omega⟩ := by
  refine ⟨twoPathGraph_adj_activeEdge d i.isLt.le, ?_, ?_⟩
  · exact (twoPathGraph_adj d).mpr (.inr ⟨i, .inl rfl⟩)
  · exact (twoPathGraph_adj d).mpr (.inr ⟨i, .inr rfl⟩)

/-- The two new edges added at step `i : Fin n` coincide (as a `Sym2` pair) with
`twoPathActivePairSym2 d (i.val + 1)` and `twoPathThirdEdge d i`, and these two edges are
distinct. -/
theorem twoPathGraph_step_edges {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    twoPathActivePairSym2 d (i.val + 1) ≠ twoPathThirdEdge d i ∧
      (({twoPathActivePairSym2 d (i.val + 1), twoPathThirdEdge d i} :
          Set (Sym2 (Fin (n + 2)))) =
        {s((twoPathActiveEdge d i.val).1, ⟨i.val + 2, by omega⟩),
          s((twoPathActiveEdge d i.val).2, ⟨i.val + 2, by omega⟩)}) := by
  have hne := twoPathActiveEdge_fst_ne_snd d i.isLt.le
  have hlt := twoPathActiveEdge_lt_add_two d i.isLt
  rw [twoPathActivePairSym2_def, twoPathActiveEdge_succ_of_lt d i.isLt, twoPathThirdEdge_def]
  cases d i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h ↦ ?_, trivial⟩
    rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hne heq
    · have hv := congrArg Fin.val heq
      dsimp at hv
      omega
  · simp only [↓reduceIte]
    refine ⟨fun h ↦ ?_, Set.pair_comm _ _⟩
    rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hne heq.symm
    · have hv := congrArg Fin.val heq
      dsimp at hv
      omega

private def twoPathEdgeFun {n : ℕ} (d : Fin n → Bool) :
    Fin (n + 1) ⊕ Fin n → (twoPathGraph d).edgeSet
  | .inl j => ⟨twoPathActivePairSym2 d j.val, twoPathActivePairSym2_mem_edgeSet d (by omega)⟩
  | .inr i => ⟨twoPathThirdEdge d i, twoPathThirdEdge_mem_edgeSet d i⟩

private lemma twoPathEdgeFun_injective {n : ℕ} (d : Fin n → Bool) :
    Function.Injective (twoPathEdgeFun d) := by
  rintro (j₁ | i₁) (j₂ | i₂) h
  · have hm := congrArg (fun x ↦ sym2MaxVal x.1) h
    simp only [twoPathEdgeFun] at hm
    rw [sym2MaxVal_activePair d (by omega), sym2MaxVal_activePair d (by omega)] at hm
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have hm := congrArg (fun x ↦ sym2MaxVal x.1) h
    simp only [twoPathEdgeFun] at hm
    rw [sym2MaxVal_activePair d (by omega), sym2MaxVal_thirdEdge d i₂] at hm
    have hj : j₁.val = i₂.val + 1 := by omega
    have hEq : twoPathActivePairSym2 d (i₂.val + 1) = twoPathThirdEdge d i₂ := by
      simpa [twoPathEdgeFun, hj] using congrArg Subtype.val h
    exact False.elim ((twoPathGraph_step_edges d i₂).1 hEq)
  · have hm := congrArg (fun x ↦ sym2MaxVal x.1) h
    simp only [twoPathEdgeFun] at hm
    rw [sym2MaxVal_thirdEdge d i₁, sym2MaxVal_activePair d (by omega)] at hm
    have hj : j₂.val = i₁.val + 1 := by omega
    have hEq : twoPathActivePairSym2 d (i₁.val + 1) = twoPathThirdEdge d i₁ := by
      simpa [twoPathEdgeFun, hj] using (congrArg Subtype.val h).symm
    exact False.elim ((twoPathGraph_step_edges d i₁).1 hEq)
  · have hm := congrArg (fun x ↦ sym2MaxVal x.1) h
    simp only [twoPathEdgeFun] at hm
    rw [sym2MaxVal_thirdEdge d i₁, sym2MaxVal_thirdEdge d i₂] at hm
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma twoPathEdgeFun_surjective {n : ℕ} (d : Fin n → Bool) :
    Function.Surjective (twoPathEdgeFun d) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, twoPathGraph_adj] at he
  rcases he with h01 | ⟨i, h1 | h2⟩
  · refine ⟨.inl 0, Subtype.ext ?_⟩
    simp [twoPathEdgeFun, h01]
  · have hmem :
        s(u, v) ∈ ({twoPathActivePairSym2 d (i.val + 1), twoPathThirdEdge d i} :
          Set (Sym2 (Fin (n + 2)))) := by
      rw [(twoPathGraph_step_edges d i).2, h1]
      exact Set.mem_insert _ _
    rcases hmem with hact | hthird
    · exact ⟨.inl ⟨i.val + 1, by omega⟩, Subtype.ext hact.symm⟩
    · exact ⟨.inr i, Subtype.ext hthird.symm⟩
  · have hmem :
        s(u, v) ∈ ({twoPathActivePairSym2 d (i.val + 1), twoPathThirdEdge d i} :
          Set (Sym2 (Fin (n + 2)))) := by
      rw [(twoPathGraph_step_edges d i).2]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h2)
    rcases hmem with hact | hthird
    · exact ⟨.inl ⟨i.val + 1, by omega⟩, Subtype.ext hact.symm⟩
    · exact ⟨.inr i, Subtype.ext hthird.symm⟩

/-- Explicit edge partition of `twoPathGraph d`: every edge of `twoPathGraph d` is uniquely
either an active edge `twoPathActivePairSym2 d j` (`j : Fin (n + 1)`) or a third edge
`twoPathThirdEdge d i` (`i : Fin n`). -/
noncomputable def twoPathEdgeEquiv {n : ℕ} (d : Fin n → Bool) :
    Fin (n + 1) ⊕ Fin n ≃ (twoPathGraph d).edgeSet :=
  Equiv.ofBijective (twoPathEdgeFun d)
    ⟨twoPathEdgeFun_injective d, twoPathEdgeFun_surjective d⟩

/-- Forward evaluation of `SimpleGraph.twoPathEdgeEquiv` on `.inl j`. -/
@[simp, grind =]
theorem twoPathEdgeEquiv_apply_inl {n : ℕ} (d : Fin n → Bool) (j : Fin (n + 1)) :
    (twoPathEdgeEquiv d (.inl j)).1 = twoPathActivePairSym2 d j.val := (rfl)

/-- Forward evaluation of `SimpleGraph.twoPathEdgeEquiv` on `.inr i`. -/
@[simp, grind =]
theorem twoPathEdgeEquiv_apply_inr {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    (twoPathEdgeEquiv d (.inr i)).1 = twoPathThirdEdge d i := (rfl)

/-- Every `2`-path graph `twoPathGraph d` on `n + 2` vertices has exactly `2 * n + 1` edges. -/
theorem card_edgeFinset_twoPathGraph {n : ℕ} (d : Fin n → Bool) :
    #(twoPathGraph d).edgeFinset = 2 * n + 1 := by
  rw [edgeFinset, Set.toFinset_card, Fintype.card_congr (twoPathEdgeEquiv d).symm]
  simp
  omega

/-- Canonical triangle-step edge coloring `s(u, v) ↦ max u v - 1` on `Sym2 (Fin (n + 2))`,
assigning `0` to `s(0, 1)` and `i + 1` to the two new edges of triangle `t_{i+1}`. -/
def twoPathEdgeColor {n : ℕ} : Sym2 (Fin (n + 2)) → ℕ :=
  Sym2.lift ⟨fun u v ↦ max u.val v.val - 1, fun _ _ ↦ by dsimp; rw [max_comm]⟩

/-- Evaluation of `SimpleGraph.twoPathEdgeColor` on a pair `s(u, v)`. -/
@[simp, grind =]
theorem twoPathEdgeColor_mk {n : ℕ} (u v : Fin (n + 2)) :
    twoPathEdgeColor s(u, v) = max u.val v.val - 1 := (rfl)

/-- `twoPathEdgeColor` maps `twoPathActivePairSym2 d i` (`i ≤ n`) to `i`. -/
@[simp]
theorem twoPathEdgeColor_activePairSym2 {n : ℕ} (d : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    twoPathEdgeColor (twoPathActivePairSym2 d i) = i := by
  have h := sym2MaxVal_activePair d hi
  rw [twoPathActivePairSym2_def, sym2MaxVal_mk] at h
  rw [twoPathActivePairSym2_def, twoPathEdgeColor_mk, h, Nat.add_sub_cancel]

/-- `twoPathEdgeColor` maps `twoPathThirdEdge d i` (`i : Fin n`) to `i.val + 1`. -/
@[simp]
theorem twoPathEdgeColor_thirdEdge {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    twoPathEdgeColor (twoPathThirdEdge d i) = i.val + 1 := by
  have hlt := twoPathActiveEdge_lt_add_two d i.isLt
  rw [twoPathThirdEdge_def]
  cases d i
  · simp only [Bool.false_eq_true, ↓reduceIte, twoPathEdgeColor_mk]
    omega
  · simp only [↓reduceIte, twoPathEdgeColor_mk]
    omega

/-- Fiber characterization of `SimpleGraph.twoPathEdgeColor` at color `0`: an edge of
`twoPathGraph d` has color `0` if and only if it is the base edge `s(0, 1)`. -/
theorem twoPathEdgeColor_eq_zero_iff {n : ℕ} (d : Fin n → Bool) {e : Sym2 (Fin (n + 2))}
    (he : e ∈ (twoPathGraph d).edgeSet) :
    twoPathEdgeColor e = 0 ↔ e = s(0, 1) := by
  obtain ⟨x, hx⟩ := (twoPathEdgeEquiv d).surjective ⟨e, he⟩
  have heq : e = (twoPathEdgeEquiv d x).1 := congrArg Subtype.val hx.symm
  subst heq
  rcases x with j | i
  · rw [twoPathEdgeEquiv_apply_inl, twoPathEdgeColor_activePairSym2 d (by omega)]
    constructor
    · intro hj
      have hj0 : j = 0 := Fin.ext hj
      subst hj0
      exact twoPathActivePairSym2_zero d
    · intro hs
      have hm := congrArg sym2MaxVal hs
      rw [sym2MaxVal_activePair d (by omega), sym2MaxVal_mk] at hm
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, max_eq_right] at hm
      omega
  · rw [twoPathEdgeEquiv_apply_inr, twoPathEdgeColor_thirdEdge]
    refine ⟨fun h ↦ by omega, fun hs ↦ ?_⟩
    have hm := congrArg sym2MaxVal hs
    rw [sym2MaxVal_thirdEdge d i, sym2MaxVal_mk] at hm
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, max_eq_right] at hm
    omega

/-- Fiber characterization of `SimpleGraph.twoPathEdgeColor` at positive colors `i.val + 1`. -/
theorem twoPathEdgeColor_eq_succ_iff {n : ℕ} (d : Fin n → Bool) {e : Sym2 (Fin (n + 2))}
    (he : e ∈ (twoPathGraph d).edgeSet) (i : Fin n) :
    twoPathEdgeColor e = i.val + 1 ↔
      e = twoPathActivePairSym2 d (i.val + 1) ∨ e = twoPathThirdEdge d i := by
  obtain ⟨x, hx⟩ := (twoPathEdgeEquiv d).surjective ⟨e, he⟩
  have heq : e = (twoPathEdgeEquiv d x).1 := congrArg Subtype.val hx.symm
  subst heq
  rcases x with j | k
  · rw [twoPathEdgeEquiv_apply_inl, twoPathEdgeColor_activePairSym2 d (by omega)]
    constructor
    · intro hj
      left
      rw [hj]
    · rintro (hact | hthird)
      · have hm := congrArg sym2MaxVal hact
        rw [sym2MaxVal_activePair d (by omega), sym2MaxVal_activePair d (by omega)] at hm
        omega
      · have hm := congrArg sym2MaxVal hthird
        rw [sym2MaxVal_activePair d (by omega), sym2MaxVal_thirdEdge d i] at hm
        have hj : j.val = i.val + 1 := by omega
        have hEq : twoPathActivePairSym2 d (i.val + 1) = twoPathThirdEdge d i := by
          simpa [hj] using hthird
        exact False.elim ((twoPathGraph_step_edges d i).1 hEq)
  · rw [twoPathEdgeEquiv_apply_inr, twoPathEdgeColor_thirdEdge]
    constructor
    · intro hk
      right
      congr 1
      exact Fin.ext (by omega)
    · rintro (hact | hthird)
      · have hm := congrArg sym2MaxVal hact
        rw [sym2MaxVal_thirdEdge d k, sym2MaxVal_activePair d (by omega)] at hm
        have hk : k = i := Fin.ext (by omega)
        subst hk
        exact False.elim ((twoPathGraph_step_edges d k).1 hact.symm)
      · have hm := congrArg sym2MaxVal hthird
        rw [sym2MaxVal_thirdEdge d k, sym2MaxVal_thirdEdge d i] at hm
        omega

end EdgeDecomposition

/-! ### 3. Active-Edge Interval Characterization -/

section ActiveInterval

private lemma not_active_of_lt_sub_one {n : ℕ} (d : Fin n → Bool) (v : Fin (n + 2))
    {i : ℕ} (hi : i < v.val - 1) :
    ¬ (v = (twoPathActiveEdge d i).1 ∨ v = (twoPathActiveEdge d i).2) := by
  have hin : i ≤ n := by omega
  have h1 := twoPathActiveEdge_fst_val_le d hin
  have h2 := twoPathActiveEdge_snd_val d hin
  rintro (rfl | rfl) <;> omega

private lemma not_active_mono {n : ℕ} (d : Fin n → Bool) (v : Fin (n + 2)) {i : ℕ}
    (hai : v.val - 1 ≤ i)
    (hnot : ¬ (v = (twoPathActiveEdge d i).1 ∨ v = (twoPathActiveEdge d i).2)) :
    ∀ j : ℕ, i ≤ j → j ≤ n →
      ¬ (v = (twoPathActiveEdge d j).1 ∨ v = (twoPathActiveEdge d j).2)
  | 0, hij, _, hact => by
    obtain rfl : i = 0 := by omega
    exact hnot hact
  | j + 1, hij, hjn, hact => by
    by_cases hiej : i = j + 1
    · subst hiej
      exact hnot hact
    · have ih := not_active_mono d v hai hnot j (by omega) (by omega)
      rw [twoPathActiveEdge_succ_of_lt d (by omega)] at hact
      cases hd : d ⟨j, by omega⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hact
        rcases hact with h1 | h2
        · exact ih (.inl h1)
        · have hv := congrArg Fin.val h2
          dsimp at hv
          omega
      · simp only [hd, ↓reduceIte] at hact
        rcases hact with h1 | h2
        · exact ih (.inr h1)
        · have hv := congrArg Fin.val h2
          dsimp at hv
          omega

/-- **Triangle-span (active-edge interval) property**: for every vertex `v` of `twoPathGraph d`,
the indices `i ≤ n` at which `v` is an endpoint of the active edge `twoPathActiveEdge d i` form a
nonempty contiguous interval `[a, b] ⊆ [0, n]` (with `a = v.val - 1`). -/
theorem exists_activeEdge_interval_of_twoPathGraph {n : ℕ} (d : Fin n → Bool)
    (v : Fin (n + 2)) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧
      ∀ i : ℕ, i ≤ n →
        ((v = (twoPathActiveEdge d i).1 ∨ v = (twoPathActiveEdge d i).2) ↔ a ≤ i ∧ i ≤ b) := by
  let a : ℕ := v.val - 1
  have han : a ≤ n := by omega
  have haActive : v = (twoPathActiveEdge d a).1 ∨ v = (twoPathActiveEdge d a).2 := by
    rcases Nat.lt_trichotomy v.val 1 with hv0 | hv1 | hv2
    · have hvz : v = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have haz : a = 0 := by dsimp [a]; omega
      left
      simp [hvz, haz]
    · have hvo : v = 1 := Fin.ext (by rw [Fin.val_one, hv1])
      have haz : a = 0 := by dsimp [a]; omega
      right
      simp [hvo, haz]
    · right
      have hsnd := twoPathActiveEdge_snd_val d han
      apply Fin.ext
      rw [hsnd]
      dsimp [a]
      omega
  let S : Finset ℕ :=
    (Finset.range (n + 1)).filter fun i ↦
      v = (twoPathActiveEdge d i).1 ∨ v = (twoPathActiveEdge d i).2
  have haMem : a ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haActive⟩
  have hSne : S.Nonempty := ⟨a, haMem⟩
  let b : ℕ := S.max' hSne
  have hbMem : b ∈ S := Finset.max'_mem S hSne
  have hbn : b ≤ n := by
    have hbRange := (Finset.mem_filter.mp hbMem).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hbRange)
  have hbActive : v = (twoPathActiveEdge d b).1 ∨ v = (twoPathActiveEdge d b).2 :=
    (Finset.mem_filter.mp hbMem).2
  refine ⟨a, b, Finset.le_max' S a haMem, hbn, fun i hin ↦ ?_⟩
  constructor
  · intro hi
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      exact not_active_of_lt_sub_one d v hlt hi
    · exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩)
  · rintro ⟨hai, hib⟩
    by_contra hnot
    exact not_active_mono d v hai hnot b hib hbn hbActive

end ActiveInterval

/-! ### 4. `IsTwoPath`, Path Squares, and `2`-Trees -/

section IsTwoPathAndKTree

/-- A simple graph `G` is a **`2`-path** (`SimpleGraph.IsTwoPath`) if it is isomorphic to
`twoPathGraph d` for some `n : ℕ` and orientation vector `d : Fin n → Bool`. -/
def IsTwoPath {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (d : Fin n → Bool), Nonempty (G ≃g twoPathGraph d)

/-- Characterization of `SimpleGraph.IsTwoPath`. -/
theorem isTwoPath_iff {V : Type*} (G : SimpleGraph V) :
    G.IsTwoPath ↔ ∃ (n : ℕ) (d : Fin n → Bool), Nonempty (G ≃g twoPathGraph d) :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsTwoPath`. -/
theorem isTwoPath_def {V : Type*} (G : SimpleGraph V) :
    G.IsTwoPath = (∃ (n : ℕ) (d : Fin n → Bool), Nonempty (G ≃g twoPathGraph d)) :=
  propext (isTwoPath_iff G)

/-- Every `twoPathGraph d` is a `2`-path. -/
theorem isTwoPath_twoPathGraph {n : ℕ} (d : Fin n → Bool) :
    (twoPathGraph d).IsTwoPath :=
  ⟨n, d, ⟨Iso.refl⟩⟩

/-- Being a `2`-path is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isTwoPath_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTwoPath ↔ H.IsTwoPath := by
  constructor
  · rintro ⟨n, d, ⟨f⟩⟩
    exact ⟨n, d, ⟨e.symm.trans f⟩⟩
  · rintro ⟨n, d, ⟨f⟩⟩
    exact ⟨n, d, ⟨e.trans f⟩⟩

private lemma twoPathGraph_all_true_adj_iff {m : ℕ} {u v : Fin (m + 2)} :
    (twoPathGraph (fun _ : Fin m ↦ true)).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 2 := by
  constructor
  · intro hadj
    rw [twoPathGraph_adj] at hadj
    rcases hadj with h01 | ⟨i, h1 | h2⟩
    · rcases Sym2.eq_iff.mp h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Fin.ne_of_val_ne (by simp), by simp⟩
      · refine ⟨Fin.ne_of_val_ne (by simp), by simp⟩
    · rw [twoPathActiveEdge_all_true i.isLt.le] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), by dsimp; omega⟩
    · rw [twoPathActiveEdge_all_true i.isLt.le] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), by dsimp; omega⟩
  · rintro ⟨hne, hdist⟩
    have hval : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
    have aux {x y : Fin (m + 2)} (hxy : x.val < y.val) (hd : y.val - x.val ≤ 2) :
        (twoPathGraph (fun _ : Fin m ↦ true)).Adj x y := by
      rw [twoPathGraph_adj]
      by_cases hy1 : y.val = 1
      · have hx0 : x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        have hy1' : y = 1 := Fin.ext (by rw [Fin.val_one, hy1])
        exact .inl (by simp [hx0, hy1'])
      · have hy2 : 2 ≤ y.val := by omega
        let i : Fin m := ⟨y.val - 2, by omega⟩
        have hyEq : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) = y := Fin.ext (by dsimp [i]; omega)
        refine .inr ⟨i, ?_⟩
        rw [twoPathActiveEdge_all_true i.isLt.le]
        rcases show x.val = i.val ∨ x.val = i.val + 1 by dsimp [i]; omega with hxi | hxi
        · left
          rw [hyEq]
          exact congrArg (fun z ↦ s(z, y)) (Fin.ext hxi)
        · right
          rw [hyEq]
          exact congrArg (fun z ↦ s(z, y)) (Fin.ext hxi)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact aux hlt (by omega)
    · exact (aux hgt (by omega)).symm

/-- For every `n ≥ 2`, the `2`-nd distance power `(pathGraph n).graphPower 2` is explicitly
isomorphic to `twoPathGraph (fun _ : Fin (n - 2) ↦ true)`. -/
def twoPathGraphAllTrueIsoGraphPower (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).graphPower 2 ≃g twoPathGraph (fun _ : Fin (n - 2) ↦ true) where
  toEquiv := finCongr (by omega)
  map_rel_iff' {u v} := by
    rw [twoPathGraph_all_true_adj_iff, graphPower_adj, edist_pathGraph]
    simp only [finCongr_apply, Fin.val_cast, ne_eq, Fin.ext_iff]
    exact and_congr Iff.rfl (by rw [Nat.cast_le]; omega)

/-- Forward evaluation of `SimpleGraph.twoPathGraphAllTrueIsoGraphPower`. -/
@[simp, grind =]
theorem twoPathGraphAllTrueIsoGraphPower_apply (n : ℕ) (hn : 2 ≤ n) (u : Fin n) :
    (twoPathGraphAllTrueIsoGraphPower n hn u).val = u.val := (rfl)

/-- Inverse evaluation of `SimpleGraph.twoPathGraphAllTrueIsoGraphPower`. -/
@[simp, grind =]
theorem twoPathGraphAllTrueIsoGraphPower_symm_apply (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n - 2 + 2)) :
    ((twoPathGraphAllTrueIsoGraphPower n hn).symm u).val = u.val := (rfl)

/-- For every `n ≥ 2`, the square of the path graph `(pathGraph n).graphPower 2` is a
`2`-path. -/
theorem isTwoPath_pathGraph_graphPower_two {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).graphPower 2).IsTwoPath :=
  ⟨n - 2, fun _ ↦ true, ⟨twoPathGraphAllTrueIsoGraphPower n hn⟩⟩

/-- For `n = 0`, `twoPathGraph d` is isomorphic to `⊤ : SimpleGraph (Fin 2)` (`K₂`). -/
def twoPathGraphZeroIsoTopFinTwo (d : Fin 0 → Bool) :
    twoPathGraph d ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [twoPathGraph_adj]

/-- Forward evaluation of `SimpleGraph.twoPathGraphZeroIsoTopFinTwo`. -/
@[simp, grind =]
theorem twoPathGraphZeroIsoTopFinTwo_apply (d : Fin 0 → Bool) (u : Fin 2) :
    twoPathGraphZeroIsoTopFinTwo d u = u := (rfl)

/-- Inverse evaluation of `SimpleGraph.twoPathGraphZeroIsoTopFinTwo`. -/
@[simp, grind =]
theorem twoPathGraphZeroIsoTopFinTwo_symm_apply (d : Fin 0 → Bool) (u : Fin 2) :
    (twoPathGraphZeroIsoTopFinTwo d).symm u = u := (rfl)

private lemma twoPathActiveEdge_restrict_val {m : ℕ} (d : Fin (m + 1) → Bool) :
    ∀ {i : ℕ}, i ≤ m →
      (twoPathActiveEdge (fun j : Fin m ↦ d ⟨j.val, by omega⟩) i).1.val =
          (twoPathActiveEdge d i).1.val ∧
        (twoPathActiveEdge (fun j : Fin m ↦ d ⟨j.val, by omega⟩) i).2.val =
          (twoPathActiveEdge d i).2.val
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := twoPathActiveEdge_restrict_val d (by omega : i ≤ m)
    rw [twoPathActiveEdge_succ_of_lt _ (by omega : i < m),
      twoPathActiveEdge_succ_of_lt d (by omega : i < m + 1)]
    cases hd : d ⟨i, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih.1, and_self]
    · simp only [↓reduceIte, ih.2, and_self]

private def twoPathGraph_induce_last_iso {m : ℕ} (d : Fin (m + 2) → Bool) :
    twoPathGraph (fun j : Fin (m + 1) ↦ d ⟨j.val, by omega⟩) ≃g
      (twoPathGraph d).induce {x : Fin (m + 4) | x ≠ ⟨m + 3, by omega⟩} where
  toEquiv :=
    { toFun := fun x ↦ ⟨⟨x.val, by omega⟩, by
        simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]
        omega⟩
      invFun := fun y ↦ ⟨y.1.val, by
        have hy := y.2
        simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hy
        omega⟩
      left_inv := fun x ↦ Fin.ext rfl
      right_inv := fun y ↦ Subtype.ext (Fin.ext rfl) }
  map_rel_iff' {u v} := by
    let d' : Fin (m + 1) → Bool := fun j ↦ d ⟨j.val, by omega⟩
    have h01 :
        s((⟨u.val, by omega⟩ : Fin (m + 4)), ⟨v.val, by omega⟩) = s(0, 1) ↔
          s(u, v) = s(0, 1) := by
      rw [Sym2.eq_iff, Sym2.eq_iff]
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    constructor
    · intro hadj
      rw [induce_adj, twoPathGraph_adj] at hadj
      dsimp only [Equiv.coe_fn_mk] at hadj
      rw [twoPathGraph_adj]
      rcases hadj with h0 | ⟨i, h1 | h2⟩
      · exact .inl (h01.mp h0)
      · have hil : i.val ≤ m := by
          have hm1 : sym2MaxVal s((⟨u.val, by omega⟩ : Fin (m + 4)), ⟨v.val, by omega⟩) =
              i.val + 2 := by
            rw [h1, sym2MaxVal_mk, max_eq_right (twoPathActiveEdge_lt_add_two d i.isLt).1.le]
          rw [sym2MaxVal_mk] at hm1
          dsimp at hm1
          omega
        let i' : Fin (m + 1) := ⟨i.val, by omega⟩
        have hres := (twoPathActiveEdge_restrict_val d (by omega : i.val ≤ m + 1)).1
        refine .inr ⟨i', .inl ?_⟩
        rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : u = (twoPathActiveEdge d' i'.val).1 := Fin.ext (by
            have := congrArg Fin.val ha; dsimp at this; rw [hres]; exact this)
          have hb' : v = ⟨i'.val + 2, by omega⟩ := Fin.ext (by
            have := congrArg Fin.val hb; exact this)
          rw [ha', hb']
        · have ha' : u = ⟨i'.val + 2, by omega⟩ := Fin.ext (by
            have := congrArg Fin.val ha; exact this)
          have hb' : v = (twoPathActiveEdge d' i'.val).1 := Fin.ext (by
            have := congrArg Fin.val hb; dsimp at this; rw [hres]; exact this)
          rw [ha', hb', Sym2.eq_swap]
      · have hil : i.val ≤ m := by
          have hm1 : sym2MaxVal s((⟨u.val, by omega⟩ : Fin (m + 4)), ⟨v.val, by omega⟩) =
              i.val + 2 := by
            rw [h2, sym2MaxVal_mk, max_eq_right (twoPathActiveEdge_lt_add_two d i.isLt).2.le]
          rw [sym2MaxVal_mk] at hm1
          dsimp at hm1
          omega
        let i' : Fin (m + 1) := ⟨i.val, by omega⟩
        have hres := (twoPathActiveEdge_restrict_val d (by omega : i.val ≤ m + 1)).2
        refine .inr ⟨i', .inr ?_⟩
        rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : u = (twoPathActiveEdge d' i'.val).2 := Fin.ext (by
            have := congrArg Fin.val ha; dsimp at this; rw [hres]; exact this)
          have hb' : v = ⟨i'.val + 2, by omega⟩ := Fin.ext (by
            have := congrArg Fin.val hb; exact this)
          rw [ha', hb']
        · have ha' : u = ⟨i'.val + 2, by omega⟩ := Fin.ext (by
            have := congrArg Fin.val ha; exact this)
          have hb' : v = (twoPathActiveEdge d' i'.val).2 := Fin.ext (by
            have := congrArg Fin.val hb; dsimp at this; rw [hres]; exact this)
          rw [ha', hb', Sym2.eq_swap]
    · intro hadj
      rw [induce_adj, twoPathGraph_adj]
      dsimp only [Equiv.coe_fn_mk]
      rw [twoPathGraph_adj] at hadj
      rcases hadj with h0 | ⟨i', h1 | h2⟩
      · exact .inl (h01.mpr h0)
      · let i : Fin (m + 2) := ⟨i'.val, by omega⟩
        have hres := (twoPathActiveEdge_restrict_val d (by omega : i'.val ≤ m + 1)).1
        refine .inr ⟨i, .inl ?_⟩
        rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : (⟨u.val, by omega⟩ : Fin (m + 4)) = (twoPathActiveEdge d i.val).1 :=
            Fin.ext (by have := congrArg Fin.val ha; rw [← hres]; exact this)
          have hb' : (⟨v.val, by omega⟩ : Fin (m + 4)) = ⟨i.val + 2, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hb; exact this)
          rw [ha', hb']
        · have ha' : (⟨u.val, by omega⟩ : Fin (m + 4)) = ⟨i.val + 2, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val ha; exact this)
          have hb' : (⟨v.val, by omega⟩ : Fin (m + 4)) = (twoPathActiveEdge d i.val).1 :=
            Fin.ext (by have := congrArg Fin.val hb; rw [← hres]; exact this)
          rw [ha', hb', Sym2.eq_swap]
      · let i : Fin (m + 2) := ⟨i'.val, by omega⟩
        have hres := (twoPathActiveEdge_restrict_val d (by omega : i'.val ≤ m + 1)).2
        refine .inr ⟨i, .inr ?_⟩
        rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : (⟨u.val, by omega⟩ : Fin (m + 4)) = (twoPathActiveEdge d i.val).2 :=
            Fin.ext (by have := congrArg Fin.val ha; rw [← hres]; exact this)
          have hb' : (⟨v.val, by omega⟩ : Fin (m + 4)) = ⟨i.val + 2, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hb; exact this)
          rw [ha', hb']
        · have ha' : (⟨u.val, by omega⟩ : Fin (m + 4)) = ⟨i.val + 2, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val ha; exact this)
          have hb' : (⟨v.val, by omega⟩ : Fin (m + 4)) = (twoPathActiveEdge d i.val).2 :=
            Fin.ext (by have := congrArg Fin.val hb; rw [← hres]; exact this)
          rw [ha', hb', Sym2.eq_swap]

private lemma isKTree_two_twoPathGraph_succ :
    ∀ (m : ℕ) (d : Fin (m + 1) → Bool), (twoPathGraph d).IsKTree 2
  | 0, d => by
    have htop : twoPathGraph d = ⊤ := by
      ext u v
      simp only [twoPathGraph_adj, top_adj]
      fin_cases u <;> fin_cases v
      · simp
      · simp
      · exact iff_of_true (.inr ⟨0, .inl (by simp)⟩) (by decide)
      · simp
      · simp
      · exact iff_of_true (.inr ⟨0, .inr (by simp)⟩) (by decide)
      · exact iff_of_true (.inr ⟨0, .inl (by simp [Sym2.eq_swap])⟩) (by decide)
      · exact iff_of_true (.inr ⟨0, .inr (by simp [Sym2.eq_swap])⟩) (by decide)
      · simp
    rw [htop]
    exact isKTree_top_of_card (by simp)
  | m + 1, d => by
    rw [isKTree_iff]
    let v : Fin (m + 4) := ⟨m + 3, by omega⟩
    let iLast : Fin (m + 2) := ⟨m + 1, by omega⟩
    let p := (twoPathActiveEdge d iLast.val).1
    let q := (twoPathActiveEdge d iLast.val).2
    have hne : p ≠ q := twoPathActiveEdge_fst_ne_snd d iLast.isLt.le
    refine .inr ⟨by simp, v, {p, q}, ?_, Finset.card_pair hne, ?_, ?_⟩
    · intro u
      rw [twoPathGraph_adj, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h01 | ⟨i, h1 | h2⟩)
        · have hm := congrArg sym2MaxVal h01
          rw [sym2MaxVal_mk, sym2MaxVal_mk] at hm
          simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, max_eq_right] at hm
          dsimp [v] at hm
          omega
        · have hlt1 := (twoPathActiveEdge_lt_add_two d i.isLt).1
          have hm := congrArg sym2MaxVal h1
          rw [sym2MaxVal_mk, sym2MaxVal_mk, max_eq_right hlt1.le] at hm
          dsimp [v] at hm
          have hiEq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
          subst hiEq
          rcases Sym2.eq_iff.mp h1 with ⟨hvp, hu⟩ | ⟨hvLast, hup⟩
          · have hv := congrArg Fin.val hvp
            dsimp [v] at hv
            omega
          · exact .inl hup
        · have hlt2 := (twoPathActiveEdge_lt_add_two d i.isLt).2
          have hm := congrArg sym2MaxVal h2
          rw [sym2MaxVal_mk, sym2MaxVal_mk, max_eq_right hlt2.le] at hm
          dsimp [v] at hm
          have hiEq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
          subst hiEq
          rcases Sym2.eq_iff.mp h2 with ⟨hvq, hu⟩ | ⟨hvLast, huq⟩
          · have hv := congrArg Fin.val hvq
            dsimp [v] at hv
            omega
          · exact .inr huq
      · rintro (rfl | rfl)
        · exact .inr ⟨iLast, .inl (by simp [v, iLast, p, Sym2.eq_swap])⟩
        · exact .inr ⟨iLast, .inr (by simp [v, iLast, q, Sym2.eq_swap])⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact twoPathGraph_adj_activeEdge d iLast.isLt.le
      · exact (twoPathGraph_adj_activeEdge d iLast.isLt.le).symm
      · exact False.elim (hxy rfl)
    · have ih := isKTree_two_twoPathGraph_succ m (fun j ↦ d ⟨j.val, by omega⟩)
      exact (twoPathGraph_induce_last_iso d).isKTree_iff.mp ih

/-- Every `2`-path graph `twoPathGraph d` with `1 ≤ n` (equivalently at least `3` vertices) is a
`2`-tree. -/
theorem isKTree_two_twoPathGraph {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Bool) :
    (twoPathGraph d).IsKTree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isKTree_two_twoPathGraph_succ m d

/-- Every `2`-path graph `twoPathGraph d` with `1 ≤ n` satisfies `IsTwoTree`. -/
theorem isTwoTree_twoPathGraph {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Bool) :
    (twoPathGraph d).IsTwoTree :=
  (isTwoTree_iff _).mpr (isKTree_two_twoPathGraph hn d)

/-- Every finite `2`-path graph on at least `3` vertices is a `2`-tree. -/
theorem IsTwoPath.isTwoTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTwoPath) (hcard : 3 ≤ Nat.card V) : G.IsTwoTree := by
  obtain ⟨n, d, ⟨e⟩⟩ := hG
  have hn : 1 ≤ n := by
    have hcardEq := Nat.card_congr e.toEquiv
    simp at hcardEq
    omega
  exact e.isTwoTree_iff.mpr (isTwoTree_twoPathGraph hn d)

end IsTwoPathAndKTree

end SimpleGraph
