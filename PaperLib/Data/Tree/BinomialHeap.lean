module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log

/-!
# Binomial Trees, Binomial Heaps, and Amortized Insertion

This module formalizes purely functional binomial trees and sparse-binary binomial forests
(binomial heaps), together with their structural rank, cardinality, and min-heap invariants,
logarithmic worst-case insertion cost, constant amortized insertion cost via the root-count
potential function, and rank- and binary-indexed correct-by-construction variants. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.BinomialTree`: rose-tree representation of binomial trees, with `root`, `children`,
  `singleton`, `toList`, `toMultiset`, `size`, `merge`, `IsRank`, `IsDescRanks`, and `IsMinHeap`.
* `PaperLib.BinomialForest`: sparse little-endian binary forest of binomial trees (`fEnd`, `f0`,
  `f1`), with `trees`, `insertTree`, `insert`, `treeCount`, `insertTreeCost`, `toMultiset`, `size`,
  `IsValidFrom`, `IsMinHeap`, `insertMany`, and `insertManyCost`.
* `PaperLib.BinomialBinary`: little-endian binary representation (`b0`, `b1`, `bEnd`) with
  successor `inc`, numerical evaluation `toNat`, and one-bit count `ones`.
* `PaperLib.DecrList`: rank-decreasing heterogeneous list indexed by natural-number rank.
* `PaperLib.IndexedBinomialTree` and `PaperLib.IndexedBinomialChildren`: dependently
  rank-indexed binomial trees and descending child lists, with `merge` and erasure
  `toBinomialTree`.
* `PaperLib.IndexedBinomialForest` and `PaperLib.IndexedBinomialHeap`: dependently rank- and
  binary-indexed binomial forests and heaps, with `insertTree`, `insertTreeCost`, `treeCount`,
  and erasure `toBinomialForest`.

## Main results

* `PaperLib.BinomialTree.IsRank.merge`, `PaperLib.BinomialTree.IsRank.size_eq`,
  `PaperLib.BinomialTree.IsMinHeap.merge`, `PaperLib.BinomialTree.IsMinHeap.root_le_of_mem`:
  linking two rank-`k` min-heap binomial trees yields a rank-`(k + 1)` min-heap binomial tree,
  and every rank-`k` binomial tree contains exactly `2 ^ k` elements with minimum at its root.
* `PaperLib.BinomialForest.IsValidFrom.insertTree`,
  `PaperLib.BinomialForest.IsMinHeap.insertTree`,
  `PaperLib.BinomialForest.insertTreeCost_le_log`: insertion preserves rank validity, min-heap
  order, and element multiset, with worst-case cost bounded by `Nat.log 2 (f.size + 1) + 1`.
* `PaperLib.BinomialForest.insertTreeCost_add_treeCount`,
  `PaperLib.BinomialForest.insertTree_amortized_eq`,
  `PaperLib.BinomialForest.insertTree_amortized_le`,
  `PaperLib.BinomialForest.insertManyCost_fEnd_le`: inserting a tree has exact amortized cost `2`
  with respect to the root-count potential `treeCount`, so any sequence of `m` insertions into
  the empty heap takes at most `2 * m` steps.
* `PaperLib.IndexedBinomialForest.toBinomialForest_insertTree`,
  `PaperLib.IndexedBinomialForest.size_toBinomialForest`,
  `PaperLib.IndexedBinomialForest.insertTree_amortized_le`: indexed insertion commutes with
  erasure to `BinomialForest`, enforces exact cardinality `2 ^ k * b.toNat`, and satisfies the
  constant amortized cost bound `2`.

## References

* Jean Vuillemin (1978), *A data structure for manipulating priority queues*, Communications of
  the ACM 21(4), 309–315, `doi:10.1145/359460.359478`.
* Chris Okasaki (1998), *Purely Functional Data Structures*, Cambridge University Press,
  `ISBN 978-0-521-66350-2`, Section 3.2.
* Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein (2009),
  *Introduction to Algorithms*, 3rd ed., MIT Press, `ISBN 978-0-262-03384-8`, Chapters 17 and 19.

## Tags

binomial tree, binomial heap, priority queue, amortized complexity, potential method
-/

public section

namespace PaperLib

universe u

/-- A rose-tree node storing a root key and a list of child binomial trees in descending rank
order. -/
inductive BinomialTree (α : Type u) : Type u where
  /-- Construct a binomial tree from its root element and list of child subtrees. -/
  | mkTree (root : α) (children : List (BinomialTree α)) : BinomialTree α
  deriving Repr

namespace BinomialTree

section Basic

variable {α : Type u}

instance instInhabited [Inhabited α] : Inhabited (BinomialTree α) :=
  ⟨.mkTree default []⟩

/-- A rank-zero binomial tree containing a single element. -/
@[expose] def singleton (x : α) : BinomialTree α :=
  .mkTree x []

/-- The root element of a binomial tree. -/
@[expose] def root : BinomialTree α → α
  | .mkTree r _ => r

/-- The list of immediate child subtrees of a binomial tree. -/
@[expose] def children : BinomialTree α → List (BinomialTree α)
  | .mkTree _ cs => cs

@[simp]
theorem root_mkTree (r : α) (cs : List (BinomialTree α)) :
    (mkTree r cs).root = r := rfl

@[simp]
theorem children_mkTree (r : α) (cs : List (BinomialTree α)) :
    (mkTree r cs).children = cs := rfl

@[simp]
theorem root_singleton (x : α) : (singleton x).root = x := rfl

@[simp]
theorem children_singleton (x : α) : (singleton x).children = [] := rfl

/-- Preorder traversal listing all elements stored in a binomial tree. -/
@[expose] def toList : BinomialTree α → List α
  | .mkTree x cs => x :: childrenToList cs
where
  /-- Concatenate the preorder element lists of a list of binomial trees. -/
  childrenToList : List (BinomialTree α) → List α
    | [] => []
    | t :: ts => toList t ++ childrenToList ts

@[simp]
theorem childrenToList_nil : toList.childrenToList ([] : List (BinomialTree α)) = [] := rfl

@[simp]
theorem childrenToList_cons (t : BinomialTree α) (ts : List (BinomialTree α)) :
    toList.childrenToList (t :: ts) = t.toList ++ toList.childrenToList ts := rfl

@[simp]
theorem toList_mkTree (x : α) (cs : List (BinomialTree α)) :
    (mkTree x cs).toList = x :: toList.childrenToList cs := rfl

@[simp]
theorem toList_singleton (x : α) : (singleton x).toList = [x] := rfl

/-- The multiset of elements stored in a binomial tree. -/
@[expose] def toMultiset (t : BinomialTree α) : Multiset α :=
  ↑t.toList

@[simp]
theorem toMultiset_mkTree (x : α) (cs : List (BinomialTree α)) :
    (mkTree x cs).toMultiset = x ::ₘ ↑(toList.childrenToList cs) := rfl

@[simp]
theorem toMultiset_singleton (x : α) : (singleton x).toMultiset = {x} := rfl

/-- Root membership in the element multiset of a binomial tree. -/
theorem root_mem_toMultiset (t : BinomialTree α) : t.root ∈ t.toMultiset := by
  cases t with
  | mkTree x cs => simp

/-- The number of elements stored in a binomial tree. -/
@[expose] def size (t : BinomialTree α) : ℕ :=
  t.toList.length

@[simp]
theorem size_mkTree (x : α) (cs : List (BinomialTree α)) :
    (mkTree x cs).size = 1 + (toList.childrenToList cs).length := by
  simp [size, Nat.add_comm]

@[simp]
theorem size_singleton (x : α) : (singleton x).size = 1 := rfl

/-- Every binomial tree contains at least one element (its root). -/
theorem size_pos (t : BinomialTree α) : 0 < t.size := by
  cases t with
  | mkTree x cs =>
    rw [size_mkTree]
    omega

/-- Structural induction principle for `BinomialTree` accounting for nested child lists. -/
theorem recOnChildren {motive : BinomialTree α → Prop}
    (mk : ∀ (r : α) (cs : List (BinomialTree α)), (∀ c ∈ cs, motive c) → motive (.mkTree r cs)) :
    ∀ (t : BinomialTree α), motive t
  | .mkTree r cs =>
    let rec go : ∀ (xs : List (BinomialTree α)) (c : BinomialTree α), c ∈ xs → motive c
      | [], _, h => nomatch h
      | t' :: ts, c, h =>
        match List.mem_cons.mp h with
        | Or.inl heq => heq ▸ recOnChildren mk t'
        | Or.inr hmem => go ts c hmem
    mk r cs (go cs)

end Basic

section Merge

variable {α : Type u} [LinearOrder α]

/-- Link two binomial trees by attaching the tree with the larger root as the first child of
the tree with the smaller (or equal) root. -/
@[expose] def merge : BinomialTree α → BinomialTree α → BinomialTree α
  | .mkTree lr lc, .mkTree rr rc =>
    if lr ≤ rr then .mkTree lr (.mkTree rr rc :: lc)
    else .mkTree rr (.mkTree lr lc :: rc)

/-- When `lr ≤ rr`, `merge` keeps `lr` as root and prepends the right tree to its children. -/
theorem merge_of_le {lr rr : α} (lc rc : List (BinomialTree α)) (h : lr ≤ rr) :
    merge (.mkTree lr lc) (.mkTree rr rc) = .mkTree lr (.mkTree rr rc :: lc) := by
  simp [merge, h]

/-- When `¬ lr ≤ rr`, `merge` keeps `rr` as root and prepends the left tree to its children. -/
theorem merge_of_not_le {lr rr : α} (lc rc : List (BinomialTree α)) (h : ¬ lr ≤ rr) :
    merge (.mkTree lr lc) (.mkTree rr rc) = .mkTree rr (.mkTree lr lc :: rc) := by
  simp [merge, h]

@[simp]
theorem root_merge (l r : BinomialTree α) : (l.merge r).root = min l.root r.root := by
  cases l with
  | mkTree lr lc =>
    cases r with
    | mkTree rr rc =>
      by_cases h : lr ≤ rr
      · rw [merge_of_le lc rc h, root_mkTree, root_mkTree, root_mkTree, min_eq_left h]
      · have hle : rr ≤ lr := le_of_not_ge h
        rw [merge_of_not_le lc rc h, root_mkTree, root_mkTree, root_mkTree, min_eq_right hle]

@[simp]
theorem toMultiset_merge (l r : BinomialTree α) :
    (l.merge r).toMultiset = l.toMultiset + r.toMultiset := by
  cases l with
  | mkTree lr lc =>
    cases r with
    | mkTree rr rc =>
      by_cases h : lr ≤ rr
      · simp only [merge_of_le lc rc h, toMultiset_mkTree, childrenToList_cons, toList_mkTree,
          ← Multiset.coe_add, ← Multiset.cons_coe]
        rw [Multiset.add_comm (rr ::ₘ ↑(toList.childrenToList rc)) ↑(toList.childrenToList lc),
          ← Multiset.cons_add]
      · simp only [merge_of_not_le lc rc h, toMultiset_mkTree, childrenToList_cons, toList_mkTree,
          ← Multiset.coe_add, ← Multiset.cons_coe]
        rw [Multiset.add_comm (lr ::ₘ ↑(toList.childrenToList lc)) ↑(toList.childrenToList rc),
          ← Multiset.cons_add, Multiset.add_comm]

@[simp]
theorem size_merge (l r : BinomialTree α) : (l.merge r).size = l.size + r.size := by
  have h := congrArg Multiset.card (toMultiset_merge l r)
  simpa [toMultiset, size] using h

end Merge

section Invariants

mutual

/-- `IsRank k t` holds when `t` is a structurally valid binomial tree of rank `k`, i.e., its
children form a list of binomial trees of strictly descending ranks `k - 1, ..., 0`. -/
inductive IsRank {α : Type u} : ℕ → BinomialTree α → Prop where
  /-- A node whose children have exact descending ranks below `k` is a binomial tree of rank
  `k`. -/
  | mk {k : ℕ} {x : α} {cs : List (BinomialTree α)} :
      IsDescRanks k cs → IsRank k (.mkTree x cs)

/-- `IsDescRanks k cs` holds when `cs` consists of `k` binomial trees of exact descending ranks
`k - 1, k - 2, ..., 0`. -/
inductive IsDescRanks {α : Type u} : ℕ → List (BinomialTree α) → Prop where
  /-- The empty child list has descending ranks below `0`. -/
  | nil : IsDescRanks 0 []
  /-- Prepending a rank-`k` tree to children below `k` yields children below `k + 1`. -/
  | cons {k : ℕ} {t : BinomialTree α} {ts : List (BinomialTree α)} :
      IsRank k t → IsDescRanks k ts → IsDescRanks (k + 1) (t :: ts)

end

variable {α : Type u}

/-- A singleton tree is a valid binomial tree of rank `0`. -/
theorem IsRank.singleton (x : α) : IsRank 0 (BinomialTree.singleton x) :=
  .mk .nil

/-- Linking two binomial trees of rank `k` produces a binomial tree of rank `k + 1`. -/
theorem IsRank.merge [LinearOrder α] {k : ℕ} {l r : BinomialTree α}
    (hl : IsRank k l) (hr : IsRank k r) : IsRank (k + 1) (l.merge r) := by
  cases hl with
  | @mk _ lr lc hlc =>
    cases hr with
    | @mk _ rr rc hrc =>
      by_cases h : lr ≤ rr
      · rw [merge_of_le lc rc h]
        exact .mk (.cons (.mk hrc) hlc)
      · rw [merge_of_not_le lc rc h]
        exact .mk (.cons (.mk hlc) hrc)

/-- The children below rank `k` have exact length `k`. -/
theorem IsDescRanks.length_eq : ∀ {k : ℕ} {cs : List (BinomialTree α)},
    IsDescRanks k cs → cs.length = k
  | 0, [], .nil => rfl
  | k + 1, _ :: _, .cons _ hts => by simp [hts.length_eq]

/-- A binomial tree of rank `k` has exactly `k` immediate children. -/
theorem IsRank.length_children {k : ℕ} {t : BinomialTree α} (ht : IsRank k t) :
    t.children.length = k := by
  rcases ht with ⟨hcs⟩
  exact hcs.length_eq

private theorem size_and_children_eq :
    ∀ (k : ℕ),
      (∀ (t : BinomialTree α), IsRank k t → t.size = 2 ^ k) ∧
      (∀ (cs : List (BinomialTree α)), IsDescRanks k cs →
        (toList.childrenToList cs).length = 2 ^ k - 1)
  | 0 =>
    ⟨fun t ht ↦ by
      cases ht with
      | mk hcs =>
        cases hcs
        simp,
     fun cs hcs ↦ by
      cases hcs
      simp⟩
  | k + 1 => by
    obtain ⟨ihT, ihC⟩ := size_and_children_eq k
    have hC : ∀ (cs : List (BinomialTree α)), IsDescRanks (k + 1) cs →
        (toList.childrenToList cs).length = 2 ^ (k + 1) - 1 := by
      intro cs hcs
      cases hcs with
      | cons ht hts =>
        have h1 : _ = 2 ^ k := ihT _ ht
        have h2 : _ = 2 ^ k - 1 := ihC _ hts
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        simp only [childrenToList_cons, List.length_append]
        change _ + _ = 2 ^ (k + 1) - 1
        rw [show (List.length _) = _ from h1, h2, Nat.pow_succ]
        omega
    refine ⟨fun t ht ↦ ?_, hC⟩
    cases ht with
    | mk hcs =>
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      rw [size_mkTree, hC _ hcs]
      omega

/-- The children of a rank-`k` binomial tree contain `2 ^ k - 1` elements in total. -/
theorem IsDescRanks.length_childrenToList {k : ℕ} {cs : List (BinomialTree α)}
    (hcs : IsDescRanks k cs) : (toList.childrenToList cs).length = 2 ^ k - 1 :=
  (size_and_children_eq k).2 cs hcs

/-- Every valid binomial tree of rank `k` contains exactly `2 ^ k` elements. -/
theorem IsRank.size_eq {k : ℕ} {t : BinomialTree α} (ht : IsRank k t) :
    t.size = 2 ^ k :=
  (size_and_children_eq k).1 t ht

/-- Heap-order predicate: the root of each node is less than or equal to the root of every
child, and every child recursively satisfies `IsMinHeap`. -/
inductive IsMinHeap [Preorder α] : BinomialTree α → Prop where
  /-- Construct a min-heap proof from root dominance over children and child heap-order. -/
  | mk {r : α} {cs : List (BinomialTree α)}
      (root_le : ∀ c ∈ cs, r ≤ c.root)
      (children_heap : ∀ c ∈ cs, IsMinHeap c) :
      IsMinHeap (.mkTree r cs)

/-- Every singleton binomial tree satisfies the min-heap invariant. -/
theorem IsMinHeap.singleton [Preorder α] (x : α) : IsMinHeap (BinomialTree.singleton x) :=
  .mk (by simp) (by simp)

private theorem mem_childrenToList_iff :
    ∀ {cs : List (BinomialTree α)} {y : α},
      y ∈ toList.childrenToList cs ↔ ∃ c ∈ cs, y ∈ c.toList
  | [], _ => by simp
  | c :: cs, y => by
    simp only [childrenToList_cons, List.mem_append, mem_childrenToList_iff, List.mem_cons]
    constructor
    · rintro (hy | ⟨c', hc', hy⟩)
      · exact ⟨c, Or.inl rfl, hy⟩
      · exact ⟨c', Or.inr hc', hy⟩
    · rintro ⟨c', rfl | hc', hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨c', hc', hy⟩

/-- The root of a min-heap binomial tree is a minimum among all elements in the tree. -/
theorem IsMinHeap.root_le_of_mem [Preorder α] {t : BinomialTree α} (ht : t.IsMinHeap)
    {y : α} (hy : y ∈ t.toMultiset) : t.root ≤ y := by
  induction t using recOnChildren with
  | mk r cs ih =>
    cases ht with
    | mk hroot hch =>
      simp only [toMultiset_mkTree, Multiset.mem_cons, Multiset.mem_coe,
        mem_childrenToList_iff, root_mkTree] at hy ⊢
      rcases hy with rfl | ⟨c, hcs, hyc⟩
      · exact le_rfl
      · exact (hroot c hcs).trans (ih c hcs (hch c hcs) (Multiset.mem_coe.mpr hyc))

/-- Linking two min-heap binomial trees preserves the min-heap invariant. -/
theorem IsMinHeap.merge [LinearOrder α] {l r : BinomialTree α}
    (hl : l.IsMinHeap) (hr : r.IsMinHeap) : (l.merge r).IsMinHeap := by
  cases hl with
  | @mk lr lc hlr hlc =>
    cases hr with
    | @mk rr rc hrr hrc =>
      by_cases h : lr ≤ rr
      · rw [merge_of_le lc rc h]
        refine .mk ?_ ?_
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h
          · exact hlr c hc
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact .mk hrr hrc
          · exact hlc c hc
      · rw [merge_of_not_le lc rc h]
        have hle := le_of_not_ge h
        refine .mk ?_ ?_
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hle
          · exact hrr c hc
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact .mk hlr hlc
          · exact hrc c hc

end Invariants

end BinomialTree

/-- A binomial forest (binomial heap) represented as a little-endian binary positional sequence
of optional binomial trees. -/
inductive BinomialForest (α : Type u) : Type u where
  /-- The empty binomial forest. -/
  | fEnd : BinomialForest α
  /-- An empty slot at the current rank, followed by higher-rank slots. -/
  | f0 (rest : BinomialForest α) : BinomialForest α
  /-- A present binomial tree at the current rank, followed by higher-rank slots. -/
  | f1 (tree : BinomialTree α) (rest : BinomialForest α) : BinomialForest α
  deriving Repr

namespace BinomialForest

section Basic

variable {α : Type u}

instance instInhabited : Inhabited (BinomialForest α) := ⟨.fEnd⟩

/-- The root-count potential of a binomial forest: the number of occupied (`f1`) tree slots. -/
@[expose] def treeCount : BinomialForest α → ℕ
  | .fEnd => 0
  | .f0 rest => treeCount rest
  | .f1 _ rest => 1 + treeCount rest

@[simp]
theorem treeCount_fEnd : treeCount (.fEnd : BinomialForest α) = 0 := rfl

@[simp]
theorem treeCount_f0 (rest : BinomialForest α) : treeCount (.f0 rest) = treeCount rest := rfl

@[simp]
theorem treeCount_f1 (t : BinomialTree α) (rest : BinomialForest α) :
    treeCount (.f1 t rest) = 1 + treeCount rest := rfl

/-- The list of binomial trees stored in the occupied (`f1`) slots of a binomial forest, in
ascending rank order. -/
@[expose] def trees : BinomialForest α → List (BinomialTree α)
  | .fEnd => []
  | .f0 rest => trees rest
  | .f1 t rest => t :: trees rest

@[simp]
theorem trees_fEnd : trees (.fEnd : BinomialForest α) = [] := rfl

@[simp]
theorem trees_f0 (rest : BinomialForest α) : trees (.f0 rest) = trees rest := rfl

@[simp]
theorem trees_f1 (t : BinomialTree α) (rest : BinomialForest α) :
    trees (.f1 t rest) = t :: trees rest := rfl

@[simp]
theorem length_trees (f : BinomialForest α) : f.trees.length = f.treeCount := by
  induction f with
  | fEnd => rfl
  | f0 _ ih => exact ih
  | f1 _ _ ih => simp [ih, Nat.add_comm]

/-- The multiset of all elements stored across all trees of a binomial forest. -/
@[expose] def toMultiset : BinomialForest α → Multiset α
  | .fEnd => 0
  | .f0 rest => toMultiset rest
  | .f1 t rest => t.toMultiset + toMultiset rest

@[simp]
theorem toMultiset_fEnd : toMultiset (.fEnd : BinomialForest α) = 0 := rfl

@[simp]
theorem toMultiset_f0 (rest : BinomialForest α) :
    toMultiset (.f0 rest) = toMultiset rest := rfl

@[simp]
theorem toMultiset_f1 (t : BinomialTree α) (rest : BinomialForest α) :
    toMultiset (.f1 t rest) = t.toMultiset + toMultiset rest := rfl

/-- An element belongs to a binomial forest's multiset iff it belongs to some tree in the
forest. -/
theorem mem_toMultiset_iff {f : BinomialForest α} {x : α} :
    x ∈ f.toMultiset ↔ ∃ t ∈ f.trees, x ∈ t.toMultiset := by
  induction f with
  | fEnd => simp
  | f0 _ ih => exact ih
  | f1 t rest ih =>
    simp only [toMultiset_f1, Multiset.mem_add, trees_f1, List.mem_cons, ih]
    constructor
    · rintro (hx | ⟨t', ht', hx⟩)
      · exact ⟨t, Or.inl rfl, hx⟩
      · exact ⟨t', Or.inr ht', hx⟩
    · rintro ⟨t', rfl | ht', hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨t', ht', hx⟩

/-- The total number of elements stored in a binomial forest. -/
@[expose] def size : BinomialForest α → ℕ
  | .fEnd => 0
  | .f0 rest => size rest
  | .f1 t rest => t.size + size rest

@[simp]
theorem size_fEnd : size (.fEnd : BinomialForest α) = 0 := rfl

@[simp]
theorem size_f0 (rest : BinomialForest α) : size (.f0 rest) = size rest := rfl

@[simp]
theorem size_f1 (t : BinomialTree α) (rest : BinomialForest α) :
    size (.f1 t rest) = t.size + size rest := rfl

@[simp]
theorem card_toMultiset (f : BinomialForest α) : f.toMultiset.card = f.size := by
  induction f with
  | fEnd => rfl
  | f0 _ ih => exact ih
  | f1 t _ ih => simp [BinomialTree.toMultiset, BinomialTree.size, ih]

/-- Structural rank validity of a binomial forest starting at rank `k`: each `f1` slot at
offset `i` holds a valid binomial tree of rank `k + i`. -/
inductive IsValidFrom : ℕ → BinomialForest α → Prop where
  /-- The empty forest is valid starting at any rank `k`. -/
  | fEnd (k : ℕ) : IsValidFrom k .fEnd
  /-- An empty slot at rank `k` shifts the required rank of the tail to `k + 1`. -/
  | f0 {k : ℕ} {rest : BinomialForest α} :
      IsValidFrom (k + 1) rest → IsValidFrom k (.f0 rest)
  /-- An occupied slot at rank `k` requires a rank-`k` tree and a valid tail at rank `k + 1`. -/
  | f1 {k : ℕ} {t : BinomialTree α} {rest : BinomialForest α} :
      t.IsRank k → IsValidFrom (k + 1) rest → IsValidFrom k (.f1 t rest)

/-- Min-heap validity of a binomial forest: every tree in an `f1` slot satisfies
`BinomialTree.IsMinHeap`. -/
@[expose] def IsMinHeap [Preorder α] : BinomialForest α → Prop
  | .fEnd => True
  | .f0 rest => IsMinHeap rest
  | .f1 t rest => t.IsMinHeap ∧ IsMinHeap rest

@[simp]
theorem isMinHeap_fEnd [Preorder α] : IsMinHeap (.fEnd : BinomialForest α) := trivial

@[simp]
theorem isMinHeap_f0 [Preorder α] (rest : BinomialForest α) :
    IsMinHeap (.f0 rest) ↔ IsMinHeap rest := Iff.rfl

/-- A binomial forest satisfies `IsMinHeap` iff every tree in the forest satisfies
`BinomialTree.IsMinHeap`. -/
theorem isMinHeap_iff_forall_mem_trees [Preorder α] {f : BinomialForest α} :
    f.IsMinHeap ↔ ∀ t ∈ f.trees, t.IsMinHeap := by
  induction f with
  | fEnd => simp [IsMinHeap]
  | f0 _ ih => exact ih
  | f1 t rest ih => simp [IsMinHeap, ih]

/-- Every element of a valid min-heap binomial forest is bounded below by the root of some tree
in the forest. -/
theorem IsMinHeap.exists_root_le [Preorder α] {f : BinomialForest α} (hf : f.IsMinHeap)
    {y : α} (hy : y ∈ f.toMultiset) :
    ∃ t ∈ f.trees, t.root ≤ y := by
  obtain ⟨t, ht, hyt⟩ := mem_toMultiset_iff.mp hy
  exact ⟨t, ht, (isMinHeap_iff_forall_mem_trees.mp hf t ht).root_le_of_mem hyt⟩

end Basic

section Insert

variable {α : Type u} [LinearOrder α]

/-- Insert a binomial tree at the head rank of a binomial forest, propagating carries via
`BinomialTree.merge` in analogy with binary increment. -/
@[expose] def insertTree (t : BinomialTree α) : BinomialForest α → BinomialForest α
  | .fEnd => .f1 t .fEnd
  | .f0 f => .f1 t f
  | .f1 t' f => .f0 (insertTree (t.merge t') f)

@[simp]
theorem insertTree_fEnd (t : BinomialTree α) :
    insertTree t .fEnd = .f1 t .fEnd := rfl

@[simp]
theorem insertTree_f0 (t : BinomialTree α) (f : BinomialForest α) :
    insertTree t (.f0 f) = .f1 t f := rfl

@[simp]
theorem insertTree_f1 (t t' : BinomialTree α) (f : BinomialForest α) :
    insertTree t (.f1 t' f) = .f0 (insertTree (t.merge t') f) := rfl

/-- Insert a single key into a rank-zero binomial heap by wrapping it in a singleton tree. -/
@[expose] def insert (x : α) (f : BinomialForest α) : BinomialForest α :=
  insertTree (.singleton x) f

/-- Recursive step cost of `insertTree`, charging `1` unit for the base insertion and `1` unit
per carry merge. -/
@[expose] def insertTreeCost (t : BinomialTree α) : BinomialForest α → ℕ
  | .fEnd => 1
  | .f0 _ => 1
  | .f1 t' f => 1 + insertTreeCost (t.merge t') f

@[simp]
theorem insertTreeCost_fEnd (t : BinomialTree α) : insertTreeCost t .fEnd = 1 := rfl

@[simp]
theorem insertTreeCost_f0 (t : BinomialTree α) (f : BinomialForest α) :
    insertTreeCost t (.f0 f) = 1 := rfl

@[simp]
theorem insertTreeCost_f1 (t t' : BinomialTree α) (f : BinomialForest α) :
    insertTreeCost t (.f1 t' f) = 1 + insertTreeCost (t.merge t') f := rfl

/-- Every call to `insertTree` incurs actual time cost at least `1`. -/
theorem one_le_insertTreeCost (t : BinomialTree α) (f : BinomialForest α) :
    1 ≤ insertTreeCost t f := by
  cases f <;> simp

@[simp]
theorem toMultiset_insertTree (t : BinomialTree α) (f : BinomialForest α) :
    (insertTree t f).toMultiset = t.toMultiset + f.toMultiset := by
  induction f generalizing t with
  | fEnd => simp
  | f0 _ => rfl
  | f1 t' rest ih =>
    simp [ih, Multiset.add_assoc]

@[simp]
theorem toMultiset_insert (x : α) (f : BinomialForest α) :
    (insert x f).toMultiset = x ::ₘ f.toMultiset := by
  simp [insert]

@[simp]
theorem size_insertTree (t : BinomialTree α) (f : BinomialForest α) :
    (insertTree t f).size = t.size + f.size := by
  induction f generalizing t with
  | fEnd => simp
  | f0 _ => rfl
  | f1 t' rest ih =>
    simp only [insertTree_f1, size_f0, ih, BinomialTree.size_merge, size_f1]
    omega

@[simp]
theorem size_insert (x : α) (f : BinomialForest α) :
    (insert x f).size = f.size + 1 := by
  simp [insert, Nat.add_comm]

/-- Inserting a rank-`k` binomial tree preserves structural rank validity from rank `k`. -/
theorem IsValidFrom.insertTree {k : ℕ} {t : BinomialTree α} {f : BinomialForest α}
    (ht : t.IsRank k) (hf : f.IsValidFrom k) : (insertTree t f).IsValidFrom k := by
  induction hf generalizing t with
  | fEnd k => exact .f1 ht (.fEnd (k + 1))
  | f0 hrest => exact .f1 ht hrest
  | f1 ht' _ ih => exact .f0 (ih (ht.merge ht'))

/-- Inserting a single element preserves rank-zero binomial heap validity. -/
theorem IsValidFrom.insert (x : α) {f : BinomialForest α} (hf : f.IsValidFrom 0) :
    (insert x f).IsValidFrom 0 :=
  hf.insertTree (.singleton x)

/-- Inserting a min-heap tree preserves the min-heap invariant across the forest. -/
theorem IsMinHeap.insertTree {t : BinomialTree α} {f : BinomialForest α}
    (ht : t.IsMinHeap) (hf : f.IsMinHeap) : (insertTree t f).IsMinHeap := by
  induction f generalizing t with
  | fEnd => exact ⟨ht, trivial⟩
  | f0 _ => exact ⟨ht, hf⟩
  | f1 t' _ ih => exact ih (ht.merge hf.1) hf.2

/-- Inserting a single key preserves the min-heap invariant across the forest. -/
theorem IsMinHeap.insert (x : α) {f : BinomialForest α} (hf : f.IsMinHeap) :
    (insert x f).IsMinHeap :=
  hf.insertTree (.singleton x)

/-- Exponential size lower bound witnessing carry depth: if inserting into a forest valid from
rank `k` takes `c` steps, then `2 ^ k * 2 ^ (c - 1) ≤ f.size + 2 ^ k`. -/
theorem IsValidFrom.pow_insertTreeCost_le {k : ℕ} {f : BinomialForest α}
    (hf : f.IsValidFrom k) (t : BinomialTree α) :
    2 ^ k * 2 ^ (insertTreeCost t f - 1) ≤ f.size + 2 ^ k := by
  induction hf generalizing t with
  | fEnd k => simp
  | f0 _ => simp
  | @f1 k t' rest ht' _ ih =>
    have hcost : 1 ≤ insertTreeCost (t.merge t') rest := one_le_insertTreeCost _ _
    have hstep := ih (t.merge t')
    simp only [insertTreeCost_f1, Nat.add_sub_cancel_left, size_f1, ht'.size_eq]
    calc
      2 ^ k * 2 ^ insertTreeCost (t.merge t') rest
          = 2 ^ (k + 1) * 2 ^ (insertTreeCost (t.merge t') rest - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hcost]
            rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc,
              Nat.mul_comm 2 (2 ^ (insertTreeCost (t.merge t') rest - 1)), ← Nat.mul_assoc]
      _ ≤ rest.size + 2 ^ (k + 1) := hstep
      _ = 2 ^ k + rest.size + 2 ^ k := by rw [Nat.pow_succ]; omega

/-- Logarithmic worst-case bound on `insertTreeCost` for any valid rank-zero binomial heap:
inserting into an `n`-element heap takes at most `⌊log₂(n + 1)⌋ + 1` steps. -/
theorem insertTreeCost_le_log {f : BinomialForest α} (hf : f.IsValidFrom 0)
    (t : BinomialTree α) :
    insertTreeCost t f ≤ Nat.log 2 (f.size + 1) + 1 := by
  have hpow : 2 ^ (insertTreeCost t f - 1) ≤ f.size + 1 := by
    simpa using hf.pow_insertTreeCost_le t
  have hlog : insertTreeCost t f - 1 ≤ Nat.log 2 (f.size + 1) :=
    Nat.le_log_of_pow_le (by decide) hpow
  omega

/-- Exact natural-number potential identity for binomial-heap insertion: actual step cost plus
new root count equals `2` plus the old root count. -/
theorem insertTreeCost_add_treeCount (t : BinomialTree α) (f : BinomialForest α) :
    insertTreeCost t f + (insertTree t f).treeCount = 2 + f.treeCount := by
  induction f generalizing t with
  | fEnd => rfl
  | f0 rest =>
    simp only [insertTreeCost_f0, insertTree_f0, treeCount_f1, treeCount_f0]
    omega
  | f1 t' rest ih =>
    have h := ih (t.merge t')
    simp only [insertTreeCost_f1, insertTree_f1, treeCount_f0, treeCount_f1]
    omega

/-- Exact physicist's-method amortized cost of `insertTree`: every insertion has amortized cost
exactly `2` with respect to `treeCount`. -/
theorem insertTree_amortized_eq (t : BinomialTree α) (f : BinomialForest α) :
    (insertTreeCost t f : ℤ) + (insertTree t f).treeCount - f.treeCount = 2 := by
  have h := insertTreeCost_add_treeCount t f
  omega

/-- Constant `O(1)` amortized complexity upper bound for `insertTree`. -/
theorem insertTree_amortized_le (t : BinomialTree α) (f : BinomialForest α) :
    (insertTreeCost t f : ℤ) + (insertTree t f).treeCount - f.treeCount ≤ 2 := by
  rw [insertTree_amortized_eq]

/-- Sequentially insert a list of keys into a binomial forest. -/
@[expose] def insertMany (f : BinomialForest α) (xs : List α) : BinomialForest α :=
  xs.foldl (fun h x ↦ insert x h) f

/-- Total actual step cost of sequentially inserting a list of keys into a binomial forest. -/
@[expose] def insertManyCost (f : BinomialForest α) : List α → ℕ
  | [] => 0
  | x :: xs => insertTreeCost (.singleton x) f + insertManyCost (insert x f) xs

@[simp]
theorem insertMany_nil (f : BinomialForest α) : insertMany f [] = f := rfl

@[simp]
theorem insertMany_cons (f : BinomialForest α) (x : α) (xs : List α) :
    insertMany f (x :: xs) = insertMany (insert x f) xs := rfl

@[simp]
theorem insertManyCost_nil (f : BinomialForest α) : insertManyCost f [] = 0 := rfl

@[simp]
theorem insertManyCost_cons (f : BinomialForest α) (x : α) (xs : List α) :
    insertManyCost f (x :: xs) =
      insertTreeCost (.singleton x) f + insertManyCost (insert x f) xs := rfl

/-- Telescoping potential identity across an arbitrary sequence of element insertions. -/
theorem insertManyCost_add_treeCount (f : BinomialForest α) (xs : List α) :
    insertManyCost f xs + (insertMany f xs).treeCount = 2 * xs.length + f.treeCount := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    have hstep := insertTreeCost_add_treeCount (.singleton x) f
    have htail := ih (insert x f)
    simp only [insertManyCost_cons, insertMany_cons, List.length_cons, insert] at htail ⊢
    omega

/-- Any sequence of `m` insertions starting from the empty binomial heap incurs total actual
cost at most `2 * m`. -/
theorem insertManyCost_fEnd_le (xs : List α) :
    insertManyCost (.fEnd : BinomialForest α) xs ≤ 2 * xs.length := by
  have h := insertManyCost_add_treeCount (.fEnd : BinomialForest α) xs
  rw [treeCount_fEnd, Nat.add_zero] at h
  omega

end Insert

end BinomialForest

/-- Little-endian formal binary numerals indexing the occupied rank slots of a dependently
typed binomial forest. -/
inductive BinomialBinary : Type where
  /-- A zero bit followed by more-significant bits. -/
  | b0 (rest : BinomialBinary) : BinomialBinary
  /-- A one bit followed by more-significant bits. -/
  | b1 (rest : BinomialBinary) : BinomialBinary
  /-- End of the binary numeral (value zero). -/
  | bEnd : BinomialBinary
  deriving DecidableEq, Repr

namespace BinomialBinary

instance instInhabited : Inhabited BinomialBinary := ⟨.bEnd⟩

/-- Binary increment with carry propagation, mirroring `BinomialForest.insertTree`. -/
@[expose] def inc : BinomialBinary → BinomialBinary
  | .bEnd => .b1 .bEnd
  | .b0 rest => .b1 rest
  | .b1 rest => .b0 (inc rest)

@[simp]
theorem inc_bEnd : inc .bEnd = .b1 .bEnd := rfl

@[simp]
theorem inc_b0 (rest : BinomialBinary) : inc (.b0 rest) = .b1 rest := rfl

@[simp]
theorem inc_b1 (rest : BinomialBinary) : inc (.b1 rest) = .b0 (inc rest) := rfl

/-- Numerical evaluation of a little-endian `BinomialBinary` numeral. -/
@[expose] def toNat : BinomialBinary → ℕ
  | .bEnd => 0
  | .b0 rest => 2 * toNat rest
  | .b1 rest => 1 + 2 * toNat rest

@[simp]
theorem toNat_bEnd : toNat .bEnd = 0 := rfl

@[simp]
theorem toNat_b0 (rest : BinomialBinary) : toNat (.b0 rest) = 2 * toNat rest := rfl

@[simp]
theorem toNat_b1 (rest : BinomialBinary) : toNat (.b1 rest) = 1 + 2 * toNat rest := rfl

@[simp]
theorem toNat_inc (b : BinomialBinary) : b.inc.toNat = b.toNat + 1 := by
  induction b with
  | bEnd => rfl
  | b0 _ => simp [Nat.add_comm]
  | b1 rest ih =>
    simp only [inc_b1, toNat_b0, ih, toNat_b1]
    omega

/-- Population count (number of `b1` bits) of a `BinomialBinary` numeral. -/
@[expose] def ones : BinomialBinary → ℕ
  | .bEnd => 0
  | .b0 rest => ones rest
  | .b1 rest => 1 + ones rest

@[simp]
theorem ones_bEnd : ones .bEnd = 0 := rfl

@[simp]
theorem ones_b0 (rest : BinomialBinary) : ones (.b0 rest) = ones rest := rfl

@[simp]
theorem ones_b1 (rest : BinomialBinary) : ones (.b1 rest) = 1 + ones rest := rfl

/-- Number of carries plus one performed by `inc b`. -/
@[expose] def incCost : BinomialBinary → ℕ
  | .bEnd => 1
  | .b0 _ => 1
  | .b1 rest => 1 + incCost rest

/-- Binary increment satisfies the potential identity `incCost b + b.inc.ones = 2 + b.ones`. -/
theorem incCost_add_ones (b : BinomialBinary) : b.incCost + b.inc.ones = 2 + b.ones := by
  induction b with
  | bEnd => rfl
  | b0 _ =>
    simp only [incCost, inc_b0, ones_b1, ones_b0]
    omega
  | b1 rest ih =>
    simp only [incCost, inc_b1, ones_b0, ones_b1]
    omega

end BinomialBinary

/-- Heterogeneous list indexed by a natural-number rank `k`, storing one value of type `F j`
for each rank `j` in descending order `k - 1, ..., 0`. -/
inductive DecrList (F : ℕ → Type u) : ℕ → Type u where
  /-- Empty rank-decreasing list at rank `0`. -/
  | dNil : DecrList F 0
  /-- Prepend an element of rank `k` to a list below rank `k`, producing a list below `k + 1`. -/
  | dCons {k : ℕ} (head : F k) (tail : DecrList F k) : DecrList F (k + 1)

mutual

/-- Correct-by-construction binomial tree indexed by its exact rank `k`. -/
inductive IndexedBinomialTree (α : Type u) : ℕ → Type u where
  /-- Construct a rank-`k` binomial tree from a root key and descending children of ranks
  `k - 1, ..., 0`. -/
  | mkTree {k : ℕ} (root : α) (children : IndexedBinomialChildren α k) :
      IndexedBinomialTree α k

/-- Descending list of child binomial trees of exact ranks `k - 1, ..., 0`. -/
inductive IndexedBinomialChildren (α : Type u) : ℕ → Type u where
  /-- Empty child list for a rank-`0` binomial tree. -/
  | dNil : IndexedBinomialChildren α 0
  /-- Prepend a rank-`k` child to children of ranks `k - 1, ..., 0`. -/
  | dCons {k : ℕ} (head : IndexedBinomialTree α k) (tail : IndexedBinomialChildren α k) :
      IndexedBinomialChildren α (k + 1)

end

namespace IndexedBinomialChildren

variable {α : Type u}

/-- Convert `IndexedBinomialChildren α k` to `DecrList (IndexedBinomialTree α) k`. -/
@[expose] def toDecrList : {k : ℕ} → IndexedBinomialChildren α k →
    DecrList (IndexedBinomialTree α) k
  | 0, .dNil => .dNil
  | _ + 1, .dCons t ts => .dCons t (toDecrList ts)

/-- Convert `DecrList (IndexedBinomialTree α) k` to `IndexedBinomialChildren α k`. -/
@[expose] def ofDecrList : {k : ℕ} → DecrList (IndexedBinomialTree α) k →
    IndexedBinomialChildren α k
  | 0, .dNil => .dNil
  | _ + 1, .dCons t ts => .dCons t (ofDecrList ts)

/-- Canonical equivalence between `IndexedBinomialChildren α k` and
`DecrList (IndexedBinomialTree α) k`. -/
def equivDecrList (k : ℕ) :
    IndexedBinomialChildren α k ≃ DecrList (IndexedBinomialTree α) k where
  toFun := toDecrList
  invFun := ofDecrList
  left_inv :=
    let rec goL : ∀ {j : ℕ} (cs : IndexedBinomialChildren α j), ofDecrList (toDecrList cs) = cs
      | 0, .dNil => rfl
      | _ + 1, .dCons t ts => congrArg (IndexedBinomialChildren.dCons t) (goL ts)
    goL
  right_inv :=
    let rec goR : ∀ {j : ℕ} (cs : DecrList (IndexedBinomialTree α) j),
        toDecrList (ofDecrList cs) = cs
      | 0, .dNil => rfl
      | _ + 1, .dCons t ts => congrArg (DecrList.dCons t) (goR ts)
    goR

@[simp]
theorem equivDecrList_apply (k : ℕ) (cs : IndexedBinomialChildren α k) :
    equivDecrList k cs = cs.toDecrList := by
  rfl

@[simp]
theorem equivDecrList_symm_apply (k : ℕ) (cs : DecrList (IndexedBinomialTree α) k) :
    (equivDecrList k).symm cs = ofDecrList cs := by
  rfl

end IndexedBinomialChildren

namespace IndexedBinomialTree

variable {α : Type u}

/-- Construct a rank-`k` binomial tree directly from a root key and a
`DecrList (IndexedBinomialTree α) k` of children. -/
@[expose] def ofDecrList {k : ℕ} (r : α) (cs : DecrList (IndexedBinomialTree α) k) :
    IndexedBinomialTree α k :=
  .mkTree r (.ofDecrList cs)

/-- A rank-`0` indexed binomial tree storing a single key. -/
@[expose] def singleton (x : α) : IndexedBinomialTree α 0 :=
  .mkTree x .dNil

instance instInhabitedZero [Inhabited α] : Inhabited (IndexedBinomialTree α 0) :=
  ⟨.singleton default⟩

/-- Link two rank-`k` indexed binomial trees into a rank-`(k + 1)` indexed binomial tree. -/
@[expose] def merge [LinearOrder α] {k : ℕ} :
    IndexedBinomialTree α k → IndexedBinomialTree α k → IndexedBinomialTree α (k + 1)
  | .mkTree lr lc, .mkTree rr rc =>
    if lr ≤ rr then .mkTree lr (.dCons (.mkTree rr rc) lc)
    else .mkTree rr (.dCons (.mkTree lr lc) rc)

mutual

/-- Erase rank indices from an `IndexedBinomialTree` to obtain the underlying `BinomialTree`. -/
@[expose] def toBinomialTree : {k : ℕ} → IndexedBinomialTree α k → BinomialTree α
  | _, .mkTree r cs => .mkTree r (childrenToList cs)

/-- Erase rank indices from `IndexedBinomialChildren` to a list of `BinomialTree`s. -/
@[expose] def childrenToList : {k : ℕ} → IndexedBinomialChildren α k → List (BinomialTree α)
  | 0, .dNil => []
  | _ + 1, .dCons t ts => toBinomialTree t :: childrenToList ts

end

@[simp]
theorem toBinomialTree_merge [LinearOrder α] {k : ℕ} (l r : IndexedBinomialTree α k) :
    (l.merge r).toBinomialTree = l.toBinomialTree.merge r.toBinomialTree := by
  cases l with
  | mkTree lr lc =>
    cases r with
    | mkTree rr rc =>
      by_cases h : lr ≤ rr
      · simp [merge, h, toBinomialTree, childrenToList, BinomialTree.merge_of_le]
      · simp [merge, h, toBinomialTree, childrenToList, BinomialTree.merge_of_not_le]

private theorem isRank_and_isDescRanks :
    ∀ (k : ℕ),
      (∀ (t : IndexedBinomialTree α k), t.toBinomialTree.IsRank k) ∧
      (∀ (cs : IndexedBinomialChildren α k), BinomialTree.IsDescRanks k (childrenToList cs))
  | 0 =>
    ⟨fun t ↦ by
      cases t with
      | mkTree r cs =>
        cases cs
        exact .mk .nil,
     fun cs ↦ by
      cases cs
      exact .nil⟩
  | k + 1 => by
    obtain ⟨ihT, ihC⟩ := isRank_and_isDescRanks k
    have hC : ∀ (cs : IndexedBinomialChildren α (k + 1)),
        BinomialTree.IsDescRanks (k + 1) (childrenToList cs) := by
      intro cs
      cases cs with
      | dCons t ts => exact .cons (ihT t) (ihC ts)
    exact ⟨fun t ↦ by cases t with | mkTree r cs => exact .mk (hC cs), hC⟩

/-- The erasure of any `IndexedBinomialTree α k` satisfies `BinomialTree.IsRank k`. -/
theorem isRank_toBinomialTree {k : ℕ} (t : IndexedBinomialTree α k) :
    t.toBinomialTree.IsRank k :=
  (isRank_and_isDescRanks k).1 t

/-- Every `IndexedBinomialTree α k` stores exactly `2 ^ k` elements. -/
theorem size_toBinomialTree {k : ℕ} (t : IndexedBinomialTree α k) :
    t.toBinomialTree.size = 2 ^ k :=
  t.isRank_toBinomialTree.size_eq

end IndexedBinomialTree

/-- Correct-by-construction binomial forest starting at rank `k` with occupancy pattern
`b : BinomialBinary`. -/
inductive IndexedBinomialForest (α : Type u) : ℕ → BinomialBinary → Type u where
  /-- Empty forest with binary pattern `bEnd`. -/
  | fEnd {k : ℕ} : IndexedBinomialForest α k .bEnd
  /-- Empty slot at rank `k`, shifting to rank `k + 1` with pattern `b0 b`. -/
  | f0 {k : ℕ} {b : BinomialBinary} (rest : IndexedBinomialForest α (k + 1) b) :
      IndexedBinomialForest α k (.b0 b)
  /-- Occupied slot holding a rank-`k` binomial tree, followed by a forest at rank `k + 1`. -/
  | f1 {k : ℕ} {b : BinomialBinary} (tree : IndexedBinomialTree α k)
      (rest : IndexedBinomialForest α (k + 1) b) : IndexedBinomialForest α k (.b1 b)

/-- Correct-by-construction binomial heap indexed by its binary shape `b`, wrapping a rank-zero
`IndexedBinomialForest`. -/
@[ext]
structure IndexedBinomialHeap (b : BinomialBinary) (α : Type u) : Type u where
  /-- Wrap a rank-zero indexed binomial forest as an indexed binomial heap. -/
  mkHeap ::
  /-- The underlying rank-zero indexed binomial forest. -/
  forest : IndexedBinomialForest α 0 b

namespace IndexedBinomialHeap

instance instInhabitedEmpty (α : Type u) : Inhabited (IndexedBinomialHeap .bEnd α) :=
  ⟨⟨.fEnd⟩⟩

end IndexedBinomialHeap

namespace IndexedBinomialForest

variable {α : Type u}

instance instInhabitedEnd (k : ℕ) : Inhabited (IndexedBinomialForest α k .bEnd) :=
  ⟨.fEnd⟩

/-- Insert a rank-`k` indexed binomial tree into a forest of shape `b`, producing a forest of
incremented binary shape `b.inc`. -/
@[expose] def insertTree [LinearOrder α] {k : ℕ} {b : BinomialBinary}
    (t : IndexedBinomialTree α k) :
    IndexedBinomialForest α k b → IndexedBinomialForest α k b.inc
  | .fEnd => .f1 t .fEnd
  | .f0 f => .f1 t f
  | .f1 t' f => .f0 (insertTree (t.merge t') f)

/-- Erase rank and binary indices to recover the underlying `BinomialForest`. -/
@[expose] def toBinomialForest : {k : ℕ} → {b : BinomialBinary} →
    IndexedBinomialForest α k b → BinomialForest α
  | _, _, .fEnd => .fEnd
  | _, _, .f0 rest => .f0 (toBinomialForest rest)
  | _, _, .f1 t rest => .f1 t.toBinomialTree (toBinomialForest rest)

/-- Root-count potential of an indexed binomial forest. -/
@[expose] def treeCount {k : ℕ} {b : BinomialBinary} (f : IndexedBinomialForest α k b) : ℕ :=
  f.toBinomialForest.treeCount

/-- Step cost of `insertTree` on an indexed binomial forest. -/
@[expose] def insertTreeCost [LinearOrder α] {k : ℕ} {b : BinomialBinary}
    (t : IndexedBinomialTree α k) : IndexedBinomialForest α k b → ℕ
  | .fEnd => 1
  | .f0 _ => 1
  | .f1 t' f => 1 + insertTreeCost (t.merge t') f

/-- Indexed insertion commutes with erasure to `BinomialForest`. -/
@[simp]
theorem toBinomialForest_insertTree [LinearOrder α] {k : ℕ} {b : BinomialBinary}
    (t : IndexedBinomialTree α k) (f : IndexedBinomialForest α k b) :
    (f.insertTree t).toBinomialForest =
      BinomialForest.insertTree t.toBinomialTree f.toBinomialForest := by
  induction f with
  | fEnd => rfl
  | f0 _ => rfl
  | f1 t' _ ih =>
    simp [insertTree, toBinomialForest, ih]

@[simp]
theorem insertTreeCost_eq [LinearOrder α] {k : ℕ} {b : BinomialBinary}
    (t : IndexedBinomialTree α k) (f : IndexedBinomialForest α k b) :
    f.insertTreeCost t = BinomialForest.insertTreeCost t.toBinomialTree f.toBinomialForest := by
  induction f with
  | fEnd => rfl
  | f0 _ => rfl
  | f1 t' _ ih =>
    simp [insertTreeCost, toBinomialForest, ih]

/-- The erasure of every `IndexedBinomialForest α k b` satisfies `IsValidFrom k`. -/
theorem isValidFrom_toBinomialForest {k : ℕ} {b : BinomialBinary}
    (f : IndexedBinomialForest α k b) : f.toBinomialForest.IsValidFrom k := by
  induction f with
  | @fEnd k => exact .fEnd k
  | f0 _ ih => exact .f0 ih
  | f1 t _ ih => exact .f1 t.isRank_toBinomialTree ih

/-- The root-count potential of `IndexedBinomialForest α k b` equals the one-bit count `b.ones`. -/
@[simp]
theorem treeCount_eq_ones {k : ℕ} {b : BinomialBinary} (f : IndexedBinomialForest α k b) :
    f.treeCount = b.ones := by
  induction f with
  | fEnd => rfl
  | f0 _ ih => exact ih
  | f1 _ _ ih =>
    simp only [treeCount, toBinomialForest, BinomialForest.treeCount_f1, BinomialBinary.ones_b1]
    exact congrArg (1 + ·) ih

/-- An `IndexedBinomialForest α k b` contains exactly `2 ^ k * b.toNat` elements; in particular,
an `IndexedBinomialHeap b α` contains exactly `b.toNat` elements. -/
theorem size_toBinomialForest {k : ℕ} {b : BinomialBinary} (f : IndexedBinomialForest α k b) :
    f.toBinomialForest.size = 2 ^ k * b.toNat := by
  induction f with
  | fEnd => simp [toBinomialForest]
  | @f0 k b _ ih =>
    simp only [toBinomialForest, BinomialForest.size_f0, ih, BinomialBinary.toNat_b0,
      Nat.pow_succ, Nat.mul_assoc]
  | @f1 k b t _ ih =>
    simp only [toBinomialForest, BinomialForest.size_f1, t.size_toBinomialTree, ih,
      BinomialBinary.toNat_b1, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

/-- Constant amortized complexity `≤ 2` for dependently typed binomial-forest insertion. -/
theorem insertTree_amortized_le [LinearOrder α] {k : ℕ} {b : BinomialBinary}
    (t : IndexedBinomialTree α k) (f : IndexedBinomialForest α k b) :
    (f.insertTreeCost t : ℤ) + (f.insertTree t).treeCount - f.treeCount ≤ 2 := by
  simpa [treeCount] using
    BinomialForest.insertTree_amortized_le t.toBinomialTree f.toBinomialForest

end IndexedBinomialForest

-- Sanity check: a non-degenerate 5-element binomial heap retains exact binary structure and cost.
example :
    let h := BinomialForest.insertMany (.fEnd : BinomialForest ℕ) [4, 1, 7, 2, 5]
    h.IsValidFrom 0 ∧ h.IsMinHeap ∧ h.size = 5 ∧ h.treeCount = 2 ∧
      BinomialForest.insertManyCost (.fEnd : BinomialForest ℕ) [4, 1, 7, 2, 5] = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (((((BinomialForest.IsValidFrom.fEnd 0).insert 4).insert 1).insert 7).insert
      2).insert 5
  · exact (((((BinomialForest.isMinHeap_fEnd).insert 4).insert 1).insert 7).insert 2).insert 5
  · decide
  · decide
  · decide

end PaperLib
