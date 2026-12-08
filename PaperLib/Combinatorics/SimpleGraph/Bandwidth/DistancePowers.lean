module

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distances and Vertex Degrees in Path and Cycle Powers

This module develops exact distance and degree formulas for the $k$-th distance powers of path
graphs `(pathGraph n).graphPower k` and cycle graphs `(cycleGraph n).graphPower k`:

* `SimpleGraph.edist_cycleGraph_eq_min`, `SimpleGraph.dist_cycleGraph_eq_min`: exact extended and
  natural-number graph distances on `cycleGraph n`.
* `SimpleGraph.graphPower_pathGraph_adj`, `SimpleGraph.graphPower_cycleGraph_adj`: explicit
  arithmetic adjacency characterizations for distance powers of `pathGraph n` and `cycleGraph n`.
* `SimpleGraph.graphPower_pathGraph_le_cycleGraph`: spanning subgraph containment of
  `(pathGraph n).graphPower k` inside `(cycleGraph n).graphPower k`.
* `SimpleGraph.ncard_neighborSet_graphPower_pathGraph`, `SimpleGraph.degree_graphPower_pathGraph`,
  `SimpleGraph.ncard_neighborSet_graphPower_pathGraph_eq_iff`: exact degree formulas in path powers
  and endpoint uniqueness of degree-`k` vertices when `k + 2 ≤ n`.
* `SimpleGraph.ncard_neighborSet_graphPower_cycleGraph`,
  `SimpleGraph.degree_graphPower_cycleGraph`: `2 * k`-regularity of `(cycleGraph n).graphPower k`
  when `2 * k < n`.
-/

@[expose] public section

namespace SimpleGraph

private lemma circVal_add_one_le {m : ℕ} (x : Fin (m + 2)) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 := by
  have h1 : (1 : Fin (m + 2)).val = 1 := Fin.val_one _
  have hadd : (x + 1).val ≤ x.val + 1 := by
    rw [Fin.val_add, h1]; exact Nat.mod_le _ _
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add, h1]; omega
  · have hnx0 : (-x).val ≠ 0 := Fin.val_ne_of_ne (neg_ne_zero.mpr hx0)
    have hle : (1 : Fin (m + 2)) ≤ -x := by
      rw [Fin.le_iff_val_le_val, h1]; omega
    have hsub : (-(x + 1)).val = (-x).val - 1 := by
      rw [neg_add, ← sub_eq_add_neg, Fin.sub_val_of_le hle, h1]
    omega

private lemma circVal_le_of_walk_cycleGraph {m : ℕ} {u v : Fin (m + 2)}
    (w : (cycleGraph (m + 2)).Walk u v) :
    min (u - v).val (v - u).val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep : a - c = (b - c) + 1 ∨ a - c = (b - c) - 1 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · right; rw [h]; abel
      · left; rw [h]; abel
    have hneg : ∀ y : Fin (m + 2), -(y - c) = c - y := fun y ↦ by abel
    rcases hstep with h | h
    · have hle := circVal_add_one_le (b - c)
      rw [← h, hneg a, hneg b] at hle
      rw [Walk.length_cons]; omega
    · have hle := circVal_add_one_le (-(b - c))
      have heq : -(b - c) + 1 = -(a - c) := by rw [h]; abel
      rw [heq, min_comm (-(a - c)).val _, neg_neg, neg_neg, hneg a, hneg b] at hle
      rw [Walk.length_cons]; omega

private lemma exists_walk_cycleGraph_of_sub {m : ℕ} :
    ∀ (d : ℕ) (x y : Fin (m + 2)), (y - x).val = d →
      ∃ w : (cycleGraph (m + 2)).Walk x y, w.length = d
  | 0, x, y, h => by
    have hyx : y - x = 0 := Fin.ext (by simp [h])
    obtain rfl : x = y := (sub_eq_zero.mp hyx).symm
    exact ⟨.nil, rfl⟩
  | d + 1, x, y, h => by
    have hadj : (cycleGraph (m + 2)).Adj x (x + 1) := by
      rw [← mem_neighborSet, cycleGraph_neighborSet]
      exact Set.mem_insert_of_mem _ rfl
    have hv1 : (1 : Fin (m + 2)).val = 1 := Fin.val_one _
    have h1 : (1 : Fin (m + 2)) ≤ y - x := by
      rw [Fin.le_iff_val_le_val, hv1]; omega
    have hdiff : y - (x + 1) = (y - x) - 1 := by abel
    have hd' : (y - (x + 1)).val = d := by
      rw [hdiff, Fin.sub_val_of_le h1, hv1]; omega
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_of_sub d (x + 1) y hd'
    exact ⟨.cons hadj w', by simp [hw']⟩

/-- Exact extended distance on `cycleGraph n`: for all `n : ℕ` and `u v : Fin n`,
`(cycleGraph n).edist u v = min (u - v).val (v - u).val`. -/
theorem edist_cycleGraph_eq_min {n : ℕ} (u v : Fin n) :
    (cycleGraph n).edist u v = ((min (u - v).val (v - u).val : ℕ) : ℕ∞) := by
  match n with
  | 0 => exact u.elim0
  | 1 => obtain rfl : u = 0 := Fin.eq_zero u; obtain rfl : v = 0 := Fin.eq_zero v; simp
  | m + 2 =>
    refine le_antisymm ?_ ?_
    · obtain ⟨w₁, hw₁⟩ := exists_walk_cycleGraph_of_sub (v - u).val u v rfl
      obtain ⟨w₂, hw₂⟩ := exists_walk_cycleGraph_of_sub (u - v).val v u rfl
      have h1 : (cycleGraph (m + 2)).edist u v ≤ (v - u).val :=
        (edist_le w₁).trans_eq (by simp [hw₁])
      have h2 : (cycleGraph (m + 2)).edist u v ≤ (u - v).val := by
        rw [edist_comm]; exact (edist_le w₂).trans_eq (by simp [hw₂])
      exact le_min h2 h1
    · rw [edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      exact Nat.cast_le.mpr (circVal_le_of_walk_cycleGraph w)

/-- Exact graph distance on `cycleGraph n`. -/
theorem dist_cycleGraph_eq_min {n : ℕ} (u v : Fin n) :
    (cycleGraph n).dist u v = min (u - v).val (v - u).val := by
  rw [dist, edist_cycleGraph_eq_min, ENat.toNat_natCast]

/-- Explicit adjacency condition in the $k$-th distance power of `pathGraph n`. -/
theorem graphPower_pathGraph_adj {n k : ℕ} {u v : Fin n} :
    ((pathGraph n).graphPower k).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k := by
  rw [graphPower_adj, edist_pathGraph, Nat.cast_le]
  omega

/-- Explicit adjacency condition in the $k$-th distance power of `cycleGraph n`. -/
theorem graphPower_cycleGraph_adj {n k : ℕ} {u v : Fin n} :
    ((cycleGraph n).graphPower k).Adj u v ↔
      u ≠ v ∧ min (u - v).val (v - u).val ≤ k := by
  rw [graphPower_adj, edist_cycleGraph_eq_min, Nat.cast_le]

/-- The $k$-th power of `pathGraph n` is a spanning subgraph of the $k$-th power of
`cycleGraph n`. -/
theorem graphPower_pathGraph_le_cycleGraph (n k : ℕ) :
    (pathGraph n).graphPower k ≤ (cycleGraph n).graphPower k :=
  graphPower_mono pathGraph_le_cycleGraph le_rfl

/-- Exact open-neighborhood cardinality in `(pathGraph n).graphPower k`: every `v : Fin n` has
`min v.val k + min (n - 1 - v.val) k` neighbors. -/
theorem ncard_neighborSet_graphPower_pathGraph (n k : ℕ) (v : Fin n) :
    (((pathGraph n).graphPower k).neighborSet v).ncard =
      min v.val k + min (n - 1 - v.val) k := by
  classical
  let s := (((pathGraph n).graphPower k).neighborFinset v)
  have hcard : (((pathGraph n).graphPower k).neighborSet v).ncard = s.card := by
    rw [ncard_neighborSet, card_neighborFinset_eq_degree]
  rw [hcard]
  have heq : s.card = Fintype.card (Fin (min v.val k) ⊕ Fin (min (n - 1 - v.val) k)) := by
    refine Finset.card_bij
      (fun w hw ↦ if hlt : w.val < v.val then
          Sum.inl ⟨v.val - w.val - 1, by
            rw [mem_neighborFinset, graphPower_pathGraph_adj] at hw; omega⟩
        else
          Sum.inr ⟨w.val - v.val - 1, by
            rw [mem_neighborFinset, graphPower_pathGraph_adj] at hw; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
      (fun x _ ↦ ?_)
    · rw [mem_neighborFinset, graphPower_pathGraph_adj] at hw₁ hw₂
      have hv1 : v.val ≠ w₁.val := Fin.val_injective.ne hw₁.1
      have hv2 : v.val ≠ w₂.val := Fin.val_injective.ne hw₂.1
      split_ifs at h with h₁ h₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    · rcases x with i | i
      · refine ⟨⟨v.val - (i.val + 1), by omega⟩, ?_, ?_⟩
        · rw [mem_neighborFinset, graphPower_pathGraph_adj]
          exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩
        · have hi : v.val - (i.val + 1) < v.val := by omega
          simp [hi, Fin.ext_iff]; omega
      · refine ⟨⟨v.val + (i.val + 1), by omega⟩, ?_, ?_⟩
        · rw [mem_neighborFinset, graphPower_pathGraph_adj]
          exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩
        · have hi : ¬ (v.val + (i.val + 1) < v.val) := by omega
          simp [hi]
  simpa using heq

/-- Exact degree formula in `(pathGraph n).graphPower k`. -/
theorem degree_graphPower_pathGraph (n k : ℕ) (v : Fin n)
    [Fintype (((pathGraph n).graphPower k).neighborSet v)] :
    ((pathGraph n).graphPower k).degree v = min v.val k + min (n - 1 - v.val) k := by
  rw [← ncard_neighborSet, ncard_neighborSet_graphPower_pathGraph]

/-- When `1 ≤ k` and `k + 2 ≤ n`, the vertices of `(pathGraph n).graphPower k` of degree `k` are
precisely the two endpoints `0` and `n - 1`; every interior vertex has degree at least `k + 1`. -/
theorem ncard_neighborSet_graphPower_pathGraph_eq_iff {n k : ℕ} (hk : 1 ≤ k) (hnk : k + 2 ≤ n)
    (v : Fin n) :
    (((pathGraph n).graphPower k).neighborSet v).ncard = k ↔ v.val = 0 ∨ v.val = n - 1 := by
  rw [ncard_neighborSet_graphPower_pathGraph]
  have hv : v.val < n := v.isLt
  rcases le_total v.val k with h1 | h1 <;> rcases le_total (n - 1 - v.val) k with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; omega
  · rw [min_eq_left h1, min_eq_right h2]; omega
  · rw [min_eq_right h1, min_eq_left h2]; omega
  · rw [min_eq_right h1, min_eq_right h2]; omega

/-- Exact open-neighborhood cardinality in `(cycleGraph n).graphPower k` when `2 * k < n`. -/
theorem ncard_neighborSet_graphPower_cycleGraph {n k : ℕ} (hk : 2 * k < n) (v : Fin n) :
    (((cycleGraph n).graphPower k).neighborSet v).ncard = 2 * k := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  let s := (((cycleGraph (m + 1)).graphPower k).neighborFinset v)
  have hcard : (((cycleGraph (m + 1)).graphPower k).neighborSet v).ncard = s.card := by
    rw [ncard_neighborSet, card_neighborFinset_eq_degree]
  rw [hcard]
  have hfin : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
  rw [← hfin]
  refine (Finset.card_bij (s := Finset.univ)
    (fun x _ ↦ match x with
      | Sum.inl i => v + ⟨i.val + 1, by omega⟩
      | Sum.inr i => v - ⟨i.val + 1, by omega⟩)
    (fun x _ ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun w hw ↦ ?_)).symm
  · rw [mem_neighborFinset, graphPower_cycleGraph_adj]
    rcases x with i | i
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := Fin.ext_iff.ne.mpr (by simp)
      have hne : v ≠ v + ⟨i.val + 1, by omega⟩ := fun h ↦ by
        apply h1; have := congrArg (· - v) h; abel_nf at this; simpa using this.symm
      have hdiff : ((v + ⟨i.val + 1, by omega⟩) - v).val = i.val + 1 := by
        simp only [add_sub_cancel_left]
      exact ⟨hne, (min_le_right _ _).trans (by rw [hdiff]; omega)⟩
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := Fin.ext_iff.ne.mpr (by simp)
      have hne : v ≠ v - ⟨i.val + 1, by omega⟩ := fun h ↦ by
        apply h1; have := congrArg (v - ·) h; abel_nf at this; simpa using this.symm
      have hdiff : (v - (v - ⟨i.val + 1, by omega⟩)).val = i.val + 1 := by
        simp only [sub_sub_cancel]
      exact ⟨hne, (min_le_left _ _).trans (by rw [hdiff]; omega)⟩
  · have hsum_ne : ∀ (a b : Fin k),
        v + ⟨a.val + 1, by omega⟩ ≠ v - ⟨b.val + 1, by omega⟩ := by
      intro a b h
      have h0 : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) + ⟨b.val + 1, by omega⟩ = 0 := by
        calc (⟨a.val + 1, by omega⟩ : Fin (m + 1)) + ⟨b.val + 1, by omega⟩
            = (v + ⟨a.val + 1, by omega⟩) - (v - ⟨b.val + 1, by omega⟩) := by abel
          _ = 0 := sub_eq_zero.mpr h
      have hv0 := congrArg Fin.val h0
      rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp; omega)] at hv0
      dsimp at hv0; omega
    rcases x₁ with a | a <;> rcases x₂ with b | b
    · have hab : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) = ⟨b.val + 1, by omega⟩ :=
        add_left_cancel h
      exact congrArg Sum.inl (Fin.ext (by simpa [Fin.ext_iff] using hab))
    · exact absurd h (hsum_ne a b)
    · exact absurd h.symm (hsum_ne b a)
    · have hneg : -(⟨a.val + 1, by omega⟩ : Fin (m + 1)) = -⟨b.val + 1, by omega⟩ :=
        add_left_cancel (by
          calc v + -⟨a.val + 1, by omega⟩ = v - ⟨a.val + 1, by omega⟩ :=
                (sub_eq_add_neg _ _).symm
            _ = v - ⟨b.val + 1, by omega⟩ := h
            _ = v + -⟨b.val + 1, by omega⟩ := sub_eq_add_neg _ _)
      have hab : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) = ⟨b.val + 1, by omega⟩ := neg_inj.mp hneg
      exact congrArg Sum.inr (Fin.ext (by simpa [Fin.ext_iff] using hab))
  · rw [mem_neighborFinset, graphPower_cycleGraph_adj] at hw
    have h1 : (w - v).val ≤ k ∨ (v - w).val ≤ k := min_le_iff.mp hw.2 |>.symm
    rcases h1 with hle | hle
    · have hpos : 0 < (w - v).val :=
        Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hw.1.symm))
      refine ⟨Sum.inl ⟨(w - v).val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have heq : (⟨(w - v).val - 1 + 1, by omega⟩ : Fin (m + 1)) = w - v :=
        Fin.ext (by dsimp; omega)
      simp [heq]
    · have hpos : 0 < (v - w).val :=
        Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hw.1))
      refine ⟨Sum.inr ⟨(v - w).val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have heq : (⟨(v - w).val - 1 + 1, by omega⟩ : Fin (m + 1)) = v - w :=
        Fin.ext (by dsimp; omega)
      simp [heq]

/-- Exact degree formula in `(cycleGraph n).graphPower k` when `2 * k < n`. -/
theorem degree_graphPower_cycleGraph {n k : ℕ} (hk : 2 * k < n) (v : Fin n)
    [Fintype (((cycleGraph n).graphPower k).neighborSet v)] :
    ((cycleGraph n).graphPower k).degree v = 2 * k := by
  rw [← ncard_neighborSet, ncard_neighborSet_graphPower_cycleGraph hk]

end SimpleGraph
