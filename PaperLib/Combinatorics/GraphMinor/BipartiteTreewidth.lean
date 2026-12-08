module

public import PaperLib.Combinatorics.GraphMinor.TTree

import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Clique Minors and Treewidth Bounds for Complete Bipartite Graphs

This module establishes explicit path-tree decompositions, clique minor models, and `Fintype.card`
and `HasTreewidthLe` characterizations for finite complete bipartite graphs
`completeBipartiteGraph (Fin n) (Fin r)` and `completeBipartiteGraph V W` under standard Lean
axioms:

1. **Upper bound (`hasTreewidthLe_completeBipartiteGraph_fin`)**: reducing to `n ≤ r` via bipartite
   symmetry (`Equiv.sumComm`), decomposing the empty case directly via
   `hasTreewidthLe_natCard_sub_one`, and for `r ≥ 1` constructing a path-tree decomposition over
   `pathGraph r` with bags `insert (Sum.inr j) (Set.range Sum.inl)` of cardinality at most `n + 1`.
2. **Clique minor lower bound (`isMinor_completeGraph_completeBipartiteGraph_fin`)**: for `1 ≤ n`
   and `1 ≤ r`, constructing an explicit minor model of $K_{\min(n, r) + 1}$ in
   `completeBipartiteGraph (Fin n) (Fin r)` using `min n r - 1` adjacent left-right pairs and two
   singleton branch sets for the last index on each side.
3. **Finite-type and `HasTreewidthLe` characterizations**: establishing
   `le_treewidth_completeBipartiteGraph_fin`, `treewidth_completeBipartiteGraph_eq_min_card` (for
   arbitrary `[Fintype V] [Fintype W]`), and `hasTreewidthLe_completeBipartiteGraph_iff`, together
   with concrete witnesses on $K_{2, 3}$ and empty-part bipartite graphs.

## Main declarations

* `SimpleGraph.hasTreewidthLe_completeBipartiteGraph_fin`
* `SimpleGraph.isMinor_completeGraph_completeBipartiteGraph_fin`
* `SimpleGraph.le_treewidth_completeBipartiteGraph_fin`
* `SimpleGraph.treewidth_completeBipartiteGraph_eq_min_card`
* `SimpleGraph.hasTreewidthLe_completeBipartiteGraph_iff`
* `SimpleGraph.treewidth_completeBipartiteGraph_fin_two_three`
* `SimpleGraph.treewidth_completeBipartiteGraph_fin_zero_left`
* `SimpleGraph.treewidth_completeBipartiteGraph_fin_zero_right`
* `SimpleGraph.not_hasTreewidthLe_completeBipartiteGraph_fin_two_three_one`
-/

namespace SimpleGraph

section BipartiteTreewidth

private def completeBipartiteGraphSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]

private lemma hasTreewidthLe_completeBipartiteGraph_fin_of_le {n r : ℕ} (hnr : n ≤ r) :
    (completeBipartiteGraph (Fin n) (Fin r)).HasTreewidthLe n := by
  classical
  rcases r with _ | m
  · obtain rfl : n = 0 := by omega
    simpa using (completeBipartiteGraph (Fin 0) (Fin 0)).hasTreewidthLe_natCard_sub_one
  · let T := pathGraph (m + 1)
    let X : Fin (m + 1) → Set (Fin n ⊕ Fin (m + 1)) :=
      fun j ↦ insert (Sum.inr j) (Set.range Sum.inl)
    refine ⟨m + 1, T, X, ⟨isTree_pathGraph_add_one m, ?_, ?_, ?_⟩, fun j ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases v with i | j
      · exact ⟨0, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩
      · exact ⟨j, Set.mem_insert _ _⟩
    · rintro (i | j) (i' | j') hadj
      · simp [completeBipartiteGraph_adj] at hadj
      · exact ⟨j', Set.mem_insert_of_mem _ ⟨i, rfl⟩, Set.mem_insert _ _⟩
      · exact ⟨j, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨i', rfl⟩⟩
      · simp [completeBipartiteGraph_adj] at hadj
    · rintro (i | j)
      · have hset : {t : Fin (m + 1) | Sum.inl i ∈ X t} = Set.univ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X]
          exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
        change (T.induce {t : Fin (m + 1) | Sum.inl i ∈ X t}).Preconnected
        rw [hset]
        intro ⟨a, _⟩ ⟨b, _⟩
        obtain ⟨p⟩ := preconnected_pathGraph (m + 1) a b
        exact ⟨p.induce _ fun _ _ ↦ trivial⟩
      · have hset : {t : Fin (m + 1) | Sum.inr j ∈ X t} = {j} := by
          ext t
          simp [X, eq_comm]
        change (T.induce {t : Fin (m + 1) | Sum.inr j ∈ X t}).Preconnected
        rw [hset]
        exact Preconnected.of_subsingleton
    · refine ⟨Set.toFinite _, ?_⟩
      have hle := Set.ncard_insert_le (Sum.inr j)
        (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin (m + 1)))
      have hcard : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin (m + 1))).ncard = n := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
      change (X j).ncard ≤ n + 1
      dsimp only [X]
      omega

/-- Every complete bipartite graph `completeBipartiteGraph (Fin n) (Fin r)` admits a tree
decomposition of width at most `min n r`. -/
public theorem hasTreewidthLe_completeBipartiteGraph_fin (n r : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin r)).HasTreewidthLe (min n r) := by
  rcases le_total n r with hnr | hrn
  · simpa [min_eq_left hnr] using hasTreewidthLe_completeBipartiteGraph_fin_of_le hnr
  · simpa [min_eq_right hrn] using
      (completeBipartiteGraphSwapIso (Fin r) (Fin n)).hasTreewidthLe_iff.mp
        (hasTreewidthLe_completeBipartiteGraph_fin_of_le hrn)

/-- When `1 ≤ n` and `1 ≤ r`, the complete graph `completeGraph (Fin (min n r + 1))` is a minor
of `completeBipartiteGraph (Fin n) (Fin r)`. -/
public theorem isMinor_completeGraph_completeBipartiteGraph_fin
    {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    IsMinor (completeGraph (Fin (min n r + 1))) (completeBipartiteGraph (Fin n) (Fin r)) := by
  let k : ℕ := min n r
  have hkn : k ≤ n := min_le_left n r
  have hkr : k ≤ r := min_le_right n r
  have hk1 : 1 ≤ k := le_min hn hr
  let G := completeBipartiteGraph (Fin n) (Fin r)
  let B : Fin (k + 1) → Set (Fin n ⊕ Fin r) := fun i ↦
    if h1 : i.val + 1 < k then
      {Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨i.val, by omega⟩}
    else if h2 : i.val + 1 = k then
      {Sum.inl ⟨k - 1, by omega⟩}
    else
      {Sum.inr ⟨k - 1, by omega⟩}
  have hmem_inl {i : Fin (k + 1)} (hi : i.val < k) :
      Sum.inl ⟨i.val, by omega⟩ ∈ B i := by
    dsimp only [B]
    split_ifs with h1 h2
    · exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff, Sum.inl.injEq]
      refine Fin.ext ?_
      dsimp
      omega
    · omega
  have hmem_inr_lt {i : Fin (k + 1)} (hi : i.val + 1 < k) :
      Sum.inr ⟨i.val, by omega⟩ ∈ B i := by
    dsimp only [B]
    split_ifs
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmem_inr_last {i : Fin (k + 1)} (hi : i.val = k) :
      Sum.inr ⟨k - 1, by omega⟩ ∈ B i := by
    dsimp only [B]
    split_ifs
    · omega
    · omega
    · exact Set.mem_singleton _
  have hinl_mem {i : Fin (k + 1)} {a : Fin n} (ha : Sum.inl a ∈ B i) :
      i.val < k ∧ a.val = i.val := by
    dsimp only [B] at ha
    split_ifs at ha with h1 h2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
        or_false] at ha
      exact ⟨by omega, congrArg Fin.val ha⟩
    · simp only [Set.mem_singleton_iff, Sum.inl.injEq] at ha
      refine ⟨by omega, ?_⟩
      rw [ha]
      dsimp
      omega
    · simp at ha
  have hinr_mem {i : Fin (k + 1)} {b : Fin r} (hb : Sum.inr b ∈ B i) :
      (i.val + 1 < k ∧ b.val = i.val) ∨ (i.val = k ∧ b.val = k - 1) := by
    dsimp only [B] at hb
    split_ifs at hb with h1 h2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq,
        false_or] at hb
      exact .inl ⟨h1, congrArg Fin.val hb⟩
    · simp at hb
    · simp only [Set.mem_singleton_iff, Sum.inr.injEq] at hb
      exact .inr ⟨by omega, congrArg Fin.val hb⟩
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    dsimp only [B]
    split_ifs
    · exact Set.insert_nonempty _ _
    · exact Set.singleton_nonempty _
    · exact Set.singleton_nonempty _
  · intro i
    by_cases h1 : i.val + 1 < k
    · let S : Set (Fin n ⊕ Fin r) := {Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨i.val, by omega⟩}
      have hBi : B i = S := by
        dsimp only [B, S]
        rw [dite_eq_left h1]
      rw [hBi, connected_iff]
      let base : S := ⟨Sum.inl ⟨i.val, by omega⟩, Set.mem_insert _ _⟩
      have to_base (z : S) : (G.induce S).Reachable base z := by
        rcases z.2 with hz | hz
        · exact (Subtype.ext hz.symm : base = z) ▸ .refl base
        · rw [Set.mem_singleton_iff] at hz
          have hadj : (G.induce S).Adj base z := by
            change G.Adj base.1 z.1
            simp [G, base, hz, completeBipartiteGraph_adj]
          exact Adj.reachable hadj
      exact ⟨fun a b ↦ (to_base a).symm.trans (to_base b), ⟨base⟩⟩
    · by_cases h2 : i.val + 1 = k
      · have hBi : B i = {Sum.inl ⟨k - 1, by omega⟩} := by
          dsimp only [B]
          rw [dite_eq_right h1, dite_eq_left h2]
        rw [hBi]
        exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨_, Set.mem_singleton _⟩⟩⟩
      · have hBi : B i = {Sum.inr ⟨k - 1, by omega⟩} := by
          dsimp only [B]
          rw [dite_eq_right h1, dite_eq_right h2]
        rw [hBi]
        exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨_, Set.mem_singleton _⟩⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro (a | b) hxi hxj
    · have hi := hinl_mem hxi
      have hj := hinl_mem hxj
      exact hij (Fin.ext (by omega))
    · rcases hinr_mem hxi with ⟨h1i, hbi⟩ | ⟨hki, hbi⟩
      · rcases hinr_mem hxj with ⟨h1j, hbj⟩ | ⟨hkj, hbj⟩
        · exact hij (Fin.ext (by omega))
        · omega
      · rcases hinr_mem hxj with ⟨h1j, hbj⟩ | ⟨hkj, hbj⟩
        · omega
        · exact hij (Fin.ext (by omega))
  · intro i j hij
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    by_cases hi1 : i.val + 1 < k
    · by_cases hjk : j.val < k
      · exact ⟨Sum.inr ⟨i.val, by omega⟩, hmem_inr_lt hi1,
          Sum.inl ⟨j.val, by omega⟩, hmem_inl hjk, by simp [completeBipartiteGraph_adj]⟩
      · exact ⟨Sum.inl ⟨i.val, by omega⟩, hmem_inl (by omega),
          Sum.inr ⟨k - 1, by omega⟩, hmem_inr_last (by omega),
          by simp [completeBipartiteGraph_adj]⟩
    · by_cases hi2 : i.val + 1 = k
      · by_cases hj1 : j.val + 1 < k
        · exact ⟨Sum.inl ⟨i.val, by omega⟩, hmem_inl (by omega),
            Sum.inr ⟨j.val, by omega⟩, hmem_inr_lt hj1,
            by simp [completeBipartiteGraph_adj]⟩
        · exact ⟨Sum.inl ⟨i.val, by omega⟩, hmem_inl (by omega),
            Sum.inr ⟨k - 1, by omega⟩, hmem_inr_last (by omega),
            by simp [completeBipartiteGraph_adj]⟩
      · exact ⟨Sum.inr ⟨k - 1, by omega⟩, hmem_inr_last (by omega),
          Sum.inl ⟨j.val, by omega⟩, hmem_inl (by omega),
          by simp [completeBipartiteGraph_adj]⟩

/-- The treewidth of `completeBipartiteGraph (Fin n) (Fin r)` is at least `min n r`. -/
public theorem le_treewidth_completeBipartiteGraph_fin (n r : ℕ) :
    min n r ≤ (completeBipartiteGraph (Fin n) (Fin r)).treewidth := by
  by_cases hn : 1 ≤ n
  · by_cases hr : 1 ≤ r
    · have hle := (isMinor_completeGraph_completeBipartiteGraph_fin hn hr).treewidth_le
      rw [treewidth_completeGraph_fin] at hle
      omega
    · rw [show r = 0 by omega, min_zero]
      exact Nat.zero_le _
  · rw [show n = 0 by omega, zero_min]
    exact Nat.zero_le _

/-- For arbitrary finite vertex types `V` and `W` with `[Fintype V] [Fintype W]`, the treewidth of
`completeBipartiteGraph V W` equals `min (Fintype.card V) (Fintype.card W)`. -/
public theorem treewidth_completeBipartiteGraph_eq_min_card
    (V W : Type*) [Fintype V] [Fintype W] :
    (completeBipartiteGraph V W).treewidth = min (Fintype.card V) (Fintype.card W) := by
  rw [(completeBipartiteGraphCongr (Fintype.equivFin V) (Fintype.equivFin W)).treewidth_eq,
    treewidth_completeBipartiteGraph_fin]

/-- `completeBipartiteGraph (Fin n) (Fin r)` has treewidth at most `k` if and only if
`min n r ≤ k`. -/
public theorem hasTreewidthLe_completeBipartiteGraph_iff {n r k : ℕ} :
    (completeBipartiteGraph (Fin n) (Fin r)).HasTreewidthLe k ↔ min n r ≤ k := by
  rw [← treewidth_le_iff_hasTreewidthLe, treewidth_completeBipartiteGraph_fin]

end BipartiteTreewidth

section Witnesses

/-- Concrete witness: the utility graph $K_{2, 3}$ has treewidth `2`. -/
public theorem treewidth_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).treewidth = 2 := by
  simp

/-- Empty left part: `completeBipartiteGraph (Fin 0) (Fin r)` has treewidth `0`. -/
public theorem treewidth_completeBipartiteGraph_fin_zero_left (r : ℕ) :
    (completeBipartiteGraph (Fin 0) (Fin r)).treewidth = 0 := by
  simp

/-- Empty right part: `completeBipartiteGraph (Fin n) (Fin 0)` has treewidth `0`. -/
public theorem treewidth_completeBipartiteGraph_fin_zero_right (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin 0)).treewidth = 0 := by
  simp

/-- Sharpness witness: $K_{2, 3}$ does not have treewidth at most `1`. -/
public theorem not_hasTreewidthLe_completeBipartiteGraph_fin_two_three_one :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).HasTreewidthLe 1 := by
  rw [hasTreewidthLe_completeBipartiteGraph_iff]
  decide

end Witnesses

end SimpleGraph
