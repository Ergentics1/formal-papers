module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Hierarchical Tucker Dimension Trees

Dimension trees for Hierarchical Tucker (HT) tensor decompositions on a finite mode set `ι`
(Grasedyck 2010, Definition 3.1; Hackbusch 2012, Definition 11.1), together with bottom-up
post-order traversals, balanced binary dimension trees on `Fin n`, and HT parameter storage
counts.

## Main declarations

- `HierarchicalTucker.DimensionTree`: laminar finite tree of nonempty mode subsets containing the
  full mode set `Finset.univ` and every singleton `{i}`.
- `HierarchicalTucker.DimensionTree.nonRootNodes`, `HierarchicalTucker.DimensionTree.nonLeafNodes`,
  `HierarchicalTucker.DimensionTree.children`: structural node subsets and immediate children, with
  `card_nodes_le` (`T.nodes.card ≤ 2 * |ι| - 1`), `card_nonLeafNodes_le`
  (`T.nonLeafNodes.card ≤ |ι| - 1`), and `DimensionTree.IsBinary`.
- `HierarchicalTucker.DimensionTree.bottomUpList`: cardinality-nondecreasing traversal of
  `T.nonRootNodes` ensuring every proper descendant precedes its ancestors.
- `HierarchicalTucker.DimensionTree.balancedBinary`: canonical balanced binary dimension tree on
  `Fin n` (`0 < n`), proved binary via `isBinary_balancedBinary`.
- `HierarchicalTucker.htStorageCount`, `HierarchicalTucker.htStorageCount_le_of_card_children_le`,
  `HierarchicalTucker.htStorageCount_le_uniform`: exact HT parameter count
  `∑ i, d i * r {i} + ∑ t ∈ T.nonLeafNodes, r t * ∏ s ∈ T.children t, r s`, together with
  arity-dependent and binary uniform-rank scaling bounds.
-/

namespace HierarchicalTucker

public section

section DimensionTree

/-- A *dimension tree* on a finite mode index set `ι` (Grasedyck 2010, Definition 3.1): a finite
laminar collection of nonempty subsets of `ι` containing the root `Finset.univ` and every leaf
singleton `{i}`. -/
@[ext]
structure DimensionTree (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The finite set of mode clusters (nodes) in the dimension tree. -/
  nodes : Finset (Finset ι)
  /-- The root node is the full set of all modes. -/
  root_mem : Finset.univ ∈ nodes
  /-- Every single mode forms a leaf node. -/
  leaf_mem : ∀ i : ι, {i} ∈ nodes
  /-- Every node is a nonempty subset of modes. -/
  nonempty_of_mem : ∀ t ∈ nodes, t.Nonempty
  /-- Any two nodes are either nested or disjoint (laminar tree condition). -/
  laminar : ∀ s ∈ nodes, ∀ t ∈ nodes, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `𝒯°` of non-root nodes of a dimension tree `T`. -/
@[expose]
def DimensionTree.nonRootNodes (T : DimensionTree ι) : Finset (Finset ι) :=
  T.nodes.erase Finset.univ

/-- Definitional formula for `DimensionTree.nonRootNodes`. -/
theorem DimensionTree.nonRootNodes_def (T : DimensionTree ι) :
    T.nonRootNodes = T.nodes.erase Finset.univ := rfl

@[simp]
theorem DimensionTree.mem_nonRootNodes_iff {T : DimensionTree ι} {t : Finset ι} :
    t ∈ T.nonRootNodes ↔ t ∈ T.nodes ∧ t ≠ Finset.univ :=
  Finset.mem_erase.trans and_comm

/-- Every non-root node of a dimension tree is nonempty. -/
theorem DimensionTree.nonempty_of_mem_nonRootNodes {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonRootNodes) : t.Nonempty :=
  T.nonempty_of_mem t (T.mem_nonRootNodes_iff.mp ht).1

/-- Any two non-root nodes of a dimension tree are either nested or disjoint. -/
theorem DimensionTree.laminar_nonRootNodes {T : DimensionTree ι} {s t : Finset ι}
    (hs : s ∈ T.nonRootNodes) (ht : t ∈ T.nonRootNodes) :
    s ⊆ t ∨ t ⊆ s ∨ Disjoint s t :=
  T.laminar s (T.mem_nonRootNodes_iff.mp hs).1 t (T.mem_nonRootNodes_iff.mp ht).1

/-- Every non-root node has cardinality strictly smaller than `Fintype.card ι`. -/
theorem DimensionTree.card_lt_card_of_mem_nonRootNodes {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonRootNodes) : t.card < Fintype.card ι := by
  rw [DimensionTree.mem_nonRootNodes_iff] at ht
  refine lt_of_le_of_ne (Finset.card_le_univ t) ?_
  intro hcard
  exact ht.2 (Finset.eq_univ_of_card t hcard)

/-- A bottom-up (cardinality-nondecreasing) traversal of the non-root nodes `T.nonRootNodes`. -/
@[expose]
noncomputable def DimensionTree.bottomUpList (T : DimensionTree ι) : List (Finset ι) :=
  T.nonRootNodes.toList.mergeSort (fun s t ↦ decide (s.card ≤ t.card))

/-- Definitional formula for `DimensionTree.bottomUpList`. -/
theorem DimensionTree.bottomUpList_def (T : DimensionTree ι) :
    T.bottomUpList = T.nonRootNodes.toList.mergeSort (fun s t ↦ decide (s.card ≤ t.card)) := rfl

/-- `T.bottomUpList` contains no duplicate nodes. -/
theorem DimensionTree.nodup_bottomUpList (T : DimensionTree ι) :
    T.bottomUpList.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

@[simp]
theorem DimensionTree.mem_bottomUpList_iff {T : DimensionTree ι} {t : Finset ι} :
    t ∈ T.bottomUpList ↔ t ∈ T.nonRootNodes := by
  rw [DimensionTree.bottomUpList_def, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

/-- `T.bottomUpList` is pairwise sorted in nondecreasing order of node cardinality. -/
theorem DimensionTree.pairwise_card_bottomUpList (T : DimensionTree ι) :
    T.bottomUpList.Pairwise (fun s t ↦ s.card ≤ t.card) := by
  have hp := List.pairwise_mergeSort (le := fun s t : Finset ι ↦ decide (s.card ≤ t.card))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by
      by_cases h : a.card ≤ b.card
      · simp [h]
      · simp [Nat.le_of_not_ge h])
    T.nonRootNodes.toList
  exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- Any proper subset `s ⊂ t` of non-root nodes appears strictly earlier in `T.bottomUpList`. -/
theorem DimensionTree.idxOf_lt_of_ssubset {T : DimensionTree ι} {s t : Finset ι}
    (hs : s ∈ T.nonRootNodes) (ht : t ∈ T.nonRootNodes) (hst : s ⊂ t) :
    T.bottomUpList.idxOf s < T.bottomUpList.idxOf t := by
  have hsL : s ∈ T.bottomUpList := T.mem_bottomUpList_iff.mpr hs
  have htL : t ∈ T.bottomUpList := T.mem_bottomUpList_iff.mpr ht
  have hne : s ≠ t := ne_of_lt hst
  have hcard : s.card < t.card := Finset.card_lt_card hst
  by_contra hnot
  have hge : T.bottomUpList.idxOf t ≤ T.bottomUpList.idxOf s := Nat.le_of_not_gt hnot
  have hgt : T.bottomUpList.idxOf t < T.bottomUpList.idxOf s :=
    lt_of_le_of_ne hge (fun heq ↦ hne ((List.idxOf_inj hsL).mp heq.symm))
  have hp := List.pairwise_iff_getElem.mp T.pairwise_card_bottomUpList
    (T.bottomUpList.idxOf t) (T.bottomUpList.idxOf s)
    (List.idxOf_lt_length_iff.mpr htL) (List.idxOf_lt_length_iff.mpr hsL) hgt
  rw [List.getElem_idxOf, List.getElem_idxOf] at hp
  omega

/-- The mode index set `ι` of any dimension tree is nonempty. -/
theorem DimensionTree.card_pos (T : DimensionTree ι) : 0 < Fintype.card ι :=
  Finset.card_pos.mpr (T.nonempty_of_mem Finset.univ T.root_mem)

/-- The set of non-leaf nodes of a dimension tree `T` (nodes of cardinality greater than `1`). -/
@[expose]
def DimensionTree.nonLeafNodes (T : DimensionTree ι) : Finset (Finset ι) :=
  T.nodes.filter (fun t ↦ 1 < t.card)

/-- Definitional formula for `DimensionTree.nonLeafNodes`. -/
theorem DimensionTree.nonLeafNodes_def (T : DimensionTree ι) :
    T.nonLeafNodes = T.nodes.filter (fun t ↦ 1 < t.card) := rfl

@[simp]
theorem DimensionTree.mem_nonLeafNodes_iff {T : DimensionTree ι} {t : Finset ι} :
    t ∈ T.nonLeafNodes ↔ t ∈ T.nodes ∧ 1 < t.card :=
  Finset.mem_filter

/-- The set of immediate children of a node `t` in a dimension tree `T`: maximal proper subsets
of `t` belonging to `T.nodes`. -/
@[expose]
def DimensionTree.children (T : DimensionTree ι) (t : Finset ι) : Finset (Finset ι) :=
  T.nodes.filter (fun s ↦ s ⊂ t ∧ ∀ u ∈ T.nodes, s ⊂ u → ¬ u ⊂ t)

/-- Definitional formula for `DimensionTree.children`. -/
theorem DimensionTree.children_def (T : DimensionTree ι) (t : Finset ι) :
    T.children t =
      T.nodes.filter (fun s ↦ s ⊂ t ∧ ∀ u ∈ T.nodes, s ⊂ u → ¬ u ⊂ t) := rfl

@[simp]
theorem DimensionTree.mem_children_iff {T : DimensionTree ι} {s t : Finset ι} :
    s ∈ T.children t ↔
      s ∈ T.nodes ∧ s ⊂ t ∧ ∀ u ∈ T.nodes, s ⊂ u → ¬ u ⊂ t :=
  Finset.mem_filter

/-- Distinct immediate children of a node `t` are pairwise disjoint. -/
theorem DimensionTree.children_pairwiseDisjoint (T : DimensionTree ι) (t : Finset ι) :
    (T.children t : Set (Finset ι)).PairwiseDisjoint id := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Finset.mem_coe, DimensionTree.mem_children_iff] at hs₁ hs₂
  rcases T.laminar s₁ hs₁.1 s₂ hs₂.1 with h12 | h21 | hdisj
  · exact absurd hs₂.2.1 (hs₁.2.2 s₂ hs₂.1 (lt_of_le_of_ne h12 hne))
  · exact absurd hs₁.2.1 (hs₂.2.2 s₁ hs₁.1 (lt_of_le_of_ne h21 hne.symm))
  · exact hdisj

private theorem exists_child_superset_of_ssubset (T : DimensionTree ι) {s t : Finset ι}
    (hs : s ∈ T.nodes) (hst : s ⊂ t) :
    ∃ c ∈ T.children t, s ⊆ c := by
  let S := T.nodes.filter (fun u ↦ s ⊆ u ∧ u ⊂ t)
  have hS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl s, hst⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := S.exists_max_image Finset.card hS
  have hc := Finset.mem_filter.mp hcS
  refine ⟨c, DimensionTree.mem_children_iff.mpr
    ⟨hc.1, hc.2.2, fun u hu hcu hut ↦ ?_⟩, hc.2.1⟩
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, Finset.Subset.trans hc.2.1 hcu.1, hut⟩
  have hle : u.card ≤ c.card := hcmax u huS
  have hlt : c.card < u.card := Finset.card_lt_card hcu
  omega

/-- The immediate children of any non-leaf node `t ∈ T.nonLeafNodes` partition `t`. -/
theorem DimensionTree.biUnion_children {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonLeafNodes) :
    (T.children t).biUnion id = t := by
  rw [DimensionTree.mem_nonLeafNodes_iff] at ht
  ext i
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨c, hc, hi⟩
    exact (DimensionTree.mem_children_iff.mp hc).2.1.1 hi
  · intro hi
    have hss : ({i} : Finset ι) ⊂ t := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hi, fun heq ↦ ?_⟩
      have hcard : ({i} : Finset ι).card = t.card := congrArg Finset.card heq
      simp at hcard
      omega
    obtain ⟨c, hc, hsub⟩ := exists_child_superset_of_ssubset T (T.leaf_mem i) hss
    exact ⟨c, hc, hsub (Finset.mem_singleton_self i)⟩

/-- The sum of cardinalities of the immediate children of a non-leaf node equals its
cardinality. -/
theorem DimensionTree.sum_card_children {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonLeafNodes) :
    Finset.sum (T.children t) Finset.card = t.card := by
  have hbi := DimensionTree.biUnion_children ht
  have hcard := Finset.card_biUnion (T.children_pairwiseDisjoint t)
  simpa [hbi] using hcard.symm

/-- Every non-leaf node of a dimension tree has at least two immediate children. -/
theorem DimensionTree.two_le_card_children {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonLeafNodes) :
    2 ≤ (T.children t).card := by
  have hbi := DimensionTree.biUnion_children ht
  have hne_t : t.Nonempty := T.nonempty_of_mem t (DimensionTree.mem_nonLeafNodes_iff.mp ht).1
  have hne_ch : (T.children t).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.biUnion_empty] at hbi
    exact hne_t.ne_empty hbi.symm
  obtain ⟨c₁, hc₁⟩ := hne_ch
  have hss₁ : c₁ ⊂ t := (DimensionTree.mem_children_iff.mp hc₁).2.1
  obtain ⟨j, hjt, hjc₁⟩ := Finset.exists_of_ssubset hss₁
  have hj_bi : j ∈ (T.children t).biUnion id := hbi.symm ▸ hjt
  rw [Finset.mem_biUnion] at hj_bi
  obtain ⟨c₂, hc₂, hjc₂⟩ := hj_bi
  have hne : c₁ ≠ c₂ := fun heq ↦ hjc₁ (heq ▸ hjc₂)
  exact Finset.one_lt_card.mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩

private theorem card_subtreeNodes_le (T : DimensionTree ι) :
    ∀ (m : ℕ) (t : Finset ι), t ∈ T.nodes → t.card ≤ m →
      (T.nodes.filter (fun s ↦ s ⊆ t)).card + 1 ≤ 2 * t.card
  | 0, t, ht, hm => by
    have hpos : 0 < t.card := Finset.card_pos.mpr (T.nonempty_of_mem t ht)
    omega
  | m + 1, t, ht, hm => by
    by_cases hcard : 1 < t.card
    · have ht_nl : t ∈ T.nonLeafNodes := DimensionTree.mem_nonLeafNodes_iff.mpr ⟨ht, hcard⟩
      have hdecomp : T.nodes.filter (fun s ↦ s ⊆ t) =
          insert t ((T.children t).biUnion (fun c ↦ T.nodes.filter (fun s ↦ s ⊆ c))) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro ⟨hs, hst⟩
          by_cases heq : s = t
          · exact Or.inl heq
          · have hss : s ⊂ t := lt_of_le_of_ne hst heq
            obtain ⟨c, hc, hsc⟩ := exists_child_superset_of_ssubset T hs hss
            exact Or.inr ⟨c, hc, hs, hsc⟩
        · rintro (rfl | ⟨c, hc, hs, hsc⟩)
          · exact ⟨ht, Finset.Subset.refl _⟩
          · exact ⟨hs, Finset.Subset.trans hsc (DimensionTree.mem_children_iff.mp hc).2.1.1⟩
      have ht_not_mem :
          t ∉ (T.children t).biUnion (fun c ↦ T.nodes.filter (fun s ↦ s ⊆ c)) := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
        intro c hc _ htc
        exact (DimensionTree.mem_children_iff.mp hc).2.1.2 htc
      have hdisj :
          (T.children t : Set (Finset ι)).PairwiseDisjoint
            (fun c ↦ T.nodes.filter (fun s ↦ s ⊆ c)) := by
        intro c₁ hc₁ c₂ hc₂ hne
        have hcd : Disjoint c₁ c₂ := T.children_pairwiseDisjoint t hc₁ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        rw [Finset.mem_filter] at hs₁ hs₂
        obtain ⟨x, hx⟩ := T.nonempty_of_mem s hs₁.1
        exact Finset.disjoint_left.mp hcd (hs₁.2 hx) (hs₂.2 hx)
      have hcard_eq :
          (T.nodes.filter (fun s ↦ s ⊆ t)).card =
            Finset.sum (T.children t)
              (fun c ↦ (T.nodes.filter (fun s ↦ s ⊆ c)).card) + 1 := by
        rw [hdecomp, Finset.card_insert_of_notMem ht_not_mem, Finset.card_biUnion hdisj]
      have hsum_ih :
          Finset.sum (T.children t) (fun c ↦ (T.nodes.filter (fun s ↦ s ⊆ c)).card + 1) ≤
            Finset.sum (T.children t) (fun c ↦ c.card + c.card) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hc' := DimensionTree.mem_children_iff.mp hc
        have hcm : c.card ≤ m := by
          have hlt : c.card < t.card := Finset.card_lt_card hc'.2.1
          omega
        have hih := card_subtreeNodes_le T m c hc'.1 hcm
        omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_eq_sum_ones,
        DimensionTree.sum_card_children ht_nl] at hsum_ih
      have htwo : 2 ≤ (T.children t).card := DimensionTree.two_le_card_children ht_nl
      omega
    · have hpos : 0 < t.card := Finset.card_pos.mpr (T.nonempty_of_mem t ht)
      have hsub : T.nodes.filter (fun s ↦ s ⊆ t) ⊆ {t} := by
        intro s hs
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_singleton]
        have hs_pos : 0 < s.card := Finset.card_pos.mpr (T.nonempty_of_mem s hs.1)
        have hscard : s.card ≤ t.card := Finset.card_le_card hs.2
        exact Finset.eq_of_subset_of_card_le hs.2 (by omega)
      have hle : (T.nodes.filter (fun s ↦ s ⊆ t)).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      omega

/-- Any dimension tree on `ι` has at most `2 * Fintype.card ι - 1` nodes. -/
theorem DimensionTree.card_nodes_le (T : DimensionTree ι) :
    T.nodes.card ≤ 2 * Fintype.card ι - 1 := by
  have h := card_subtreeNodes_le T (Fintype.card ι) Finset.univ T.root_mem (by simp)
  have hfilt : T.nodes.filter (fun s ↦ s ⊆ Finset.univ) = T.nodes := by
    ext s
    simp
  rw [hfilt, Finset.card_univ] at h
  omega

/-- Any dimension tree on `ι` has at most `Fintype.card ι - 1` non-leaf nodes. -/
theorem DimensionTree.card_nonLeafNodes_le (T : DimensionTree ι) :
    T.nonLeafNodes.card ≤ Fintype.card ι - 1 := by
  let leaves : Finset (Finset ι) := Finset.univ.image (fun i : ι ↦ ({i} : Finset ι))
  have hleaves_sub : leaves ⊆ T.nodes := by
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨i, _, rfl⟩
    exact T.leaf_mem i
  have hdisj : Disjoint T.nonLeafNodes leaves := by
    rw [Finset.disjoint_left]
    intro s hs_nl hs_l
    rw [DimensionTree.mem_nonLeafNodes_iff] at hs_nl
    rw [Finset.mem_image] at hs_l
    rcases hs_l with ⟨i, _, rfl⟩
    simp at hs_nl
  have hunion_sub : T.nonLeafNodes ∪ leaves ⊆ T.nodes :=
    Finset.union_subset (Finset.filter_subset _ _) hleaves_sub
  have hleaves_card : leaves.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
      Finset.card_univ]
  have hcard_union : T.nonLeafNodes.card + Fintype.card ι ≤ T.nodes.card := by
    rw [← hleaves_card, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  have hnodes := T.card_nodes_le
  omega

/-- A dimension tree `T` is *binary* if every non-leaf node has exactly two immediate children
(Grasedyck 2010, Definition 3.1). -/
def DimensionTree.IsBinary (T : DimensionTree ι) : Prop :=
  ∀ t ∈ T.nonLeafNodes, (T.children t).card = 2

end DimensionTree

section BalancedBinary

/-- The contiguous interval subset `{i : Fin n | a ≤ i.1 ∧ i.1 < b}` of mode indices. -/
@[expose]
def DimensionTree.intervalSet (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b)

@[simp]
theorem DimensionTree.mem_intervalSet_iff {n a b : ℕ} {i : Fin n} :
    i ∈ DimensionTree.intervalSet n a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [DimensionTree.intervalSet]

private theorem intervalSet_nonempty {n a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    (DimensionTree.intervalSet n a b).Nonempty :=
  ⟨⟨a, lt_of_lt_of_le hab hbn⟩, DimensionTree.mem_intervalSet_iff.mpr ⟨le_rfl, hab⟩⟩

private theorem intervalSet_zero_full (n : ℕ) :
    DimensionTree.intervalSet n 0 n = Finset.univ := by
  ext i
  simp [i.2]

private theorem intervalSet_singleton {n : ℕ} (i : Fin n) :
    DimensionTree.intervalSet n i.1 (i.1 + 1) = {i} := by
  ext j
  simp only [DimensionTree.mem_intervalSet_iff, Finset.mem_singleton, Fin.ext_iff]
  omega

private def binaryNodesFuel (n : ℕ) : ℕ → ℕ → ℕ → Finset (Finset (Fin n))
  | 0, _, _ => ∅
  | fuel + 1, a, b =>
    if b ≤ a + 1 then
      if a < b then {DimensionTree.intervalSet n a b} else ∅
    else
      let m := (a + b) / 2
      insert (DimensionTree.intervalSet n a b)
        (binaryNodesFuel n fuel a m ∪ binaryNodesFuel n fuel m b)

/-- Recursive midpoint-splitting construction of nodes on `[a, b)` in `Fin n`. -/
def DimensionTree.binaryIntervalNodes (n a b : ℕ) : Finset (Finset (Fin n)) :=
  binaryNodesFuel n (b - a) a b

private theorem mem_binaryNodesFuel_imp (n : ℕ) :
    ∀ (fuel a b : ℕ) {t : Finset (Fin n)}, t ∈ binaryNodesFuel n fuel a b →
      ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ t = DimensionTree.intervalSet n a' b'
  | 0, _, _, _, ht => by simp [binaryNodesFuel] at ht
  | fuel + 1, a, b, t, ht => by
    simp only [binaryNodesFuel] at ht
    split_ifs at ht with h hab
    · rw [Finset.mem_singleton] at ht
      exact ⟨a, b, le_rfl, hab, le_rfl, ht⟩
    · simp at ht
    · rw [Finset.mem_insert, Finset.mem_union] at ht
      have hm1 : a < (a + b) / 2 := by omega
      have hm2 : (a + b) / 2 < b := by omega
      rcases ht with rfl | htL | htR
      · exact ⟨a, b, le_rfl, by omega, le_rfl, rfl⟩
      · obtain ⟨a', b', ha', hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
        exact ⟨a', b', ha', hab', le_trans hb' (le_of_lt hm2), rfl⟩
      · obtain ⟨a', b', ha', hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
        exact ⟨a', b', le_trans (le_of_lt hm1) ha', hab', hb', rfl⟩

private theorem intervalSet_mem_binaryNodesFuel_of_lt (n : ℕ) :
    ∀ (fuel a b : ℕ), b - a ≤ fuel → a < b →
      DimensionTree.intervalSet n a b ∈ binaryNodesFuel n fuel a b
  | 0, a, b, hfuel, hab => by omega
  | fuel + 1, a, b, _, hab => by
    simp only [binaryNodesFuel]
    split_ifs with h
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_insert_self _ _

private theorem singleton_intervalSet_mem_binaryNodesFuel (n : ℕ) :
    ∀ (fuel a b k : ℕ), b - a ≤ fuel → a ≤ k → k < b →
      DimensionTree.intervalSet n k (k + 1) ∈ binaryNodesFuel n fuel a b
  | 0, a, b, k, hfuel, hak, hkb => by omega
  | fuel + 1, a, b, k, hfuel, hak, hkb => by
    simp only [binaryNodesFuel]
    split_ifs with h hab
    · have hkeq : k = a := by omega
      have hbeq : b = a + 1 := by omega
      subst hkeq hbeq
      exact Finset.mem_singleton_self _
    · omega
    · rw [Finset.mem_insert, Finset.mem_union]
      by_cases hkm : k < (a + b) / 2
      · exact Or.inr (Or.inl
          (singleton_intervalSet_mem_binaryNodesFuel n fuel a ((a + b) / 2) k (by omega) hak hkm))
      · exact Or.inr (Or.inr
          (singleton_intervalSet_mem_binaryNodesFuel n fuel ((a + b) / 2) b k
            (by omega) (Nat.le_of_not_gt hkm) hkb))

private theorem binaryNodesFuel_laminar (n : ℕ) :
    ∀ (fuel a b : ℕ) {s t : Finset (Fin n)},
      s ∈ binaryNodesFuel n fuel a b → t ∈ binaryNodesFuel n fuel a b →
      s ⊆ t ∨ t ⊆ s ∨ Disjoint s t
  | 0, _, _, _, _, hs, _ => by simp [binaryNodesFuel] at hs
  | fuel + 1, a, b, s, t, hs, ht => by
    simp only [binaryNodesFuel] at hs ht
    split_ifs at hs ht with h hab
    · rw [Finset.mem_singleton] at hs ht
      rw [hs, ht]
      exact Or.inl (Finset.Subset.refl _)
    · simp at hs
    · rw [Finset.mem_insert, Finset.mem_union] at hs ht
      rcases hs with rfl | hsL | hsR
      · rcases ht with rfl | htL | htR
        · exact Or.inl (Finset.Subset.refl _)
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
          refine Or.inr (Or.inl fun i hi ↦ ?_)
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
          refine Or.inr (Or.inl fun i hi ↦ ?_)
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
      · rcases ht with rfl | htL | htR
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) hsL
          refine Or.inl fun i hi ↦ ?_
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · exact binaryNodesFuel_laminar n fuel a ((a + b) / 2) hsL htL
        · obtain ⟨a₁, b₁, _, _, hb₁, rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) hsL
          obtain ⟨a₂, b₂, ha₂, _, _, rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_))
          rw [DimensionTree.mem_intervalSet_iff] at hi₁ hi₂
          omega
      · rcases ht with rfl | htL | htR
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b hsR
          refine Or.inl fun i hi ↦ ?_
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · obtain ⟨a₁, b₁, ha₁, _, _, rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b hsR
          obtain ⟨a₂, b₂, _, _, hb₂, rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_))
          rw [DimensionTree.mem_intervalSet_iff] at hi₁ hi₂
          omega
        · exact binaryNodesFuel_laminar n fuel ((a + b) / 2) b hsR htR

private theorem card_binaryNodesFuel_le (n : ℕ) :
    ∀ (fuel a b : ℕ), b - a ≤ fuel →
      (binaryNodesFuel n fuel a b).card ≤ 2 * (b - a) - 1
  | 0, a, b, hfuel => by simp [binaryNodesFuel]
  | fuel + 1, a, b, hfuel => by
    simp only [binaryNodesFuel]
    split_ifs with h hab
    · rw [Finset.card_singleton]
      omega
    · simp
    · have h1 := card_binaryNodesFuel_le n fuel a ((a + b) / 2) (by omega)
      have h2 := card_binaryNodesFuel_le n fuel ((a + b) / 2) b (by omega)
      calc
        (insert (DimensionTree.intervalSet n a b)
            (binaryNodesFuel n fuel a ((a + b) / 2) ∪
              binaryNodesFuel n fuel ((a + b) / 2) b)).card
          ≤ (binaryNodesFuel n fuel a ((a + b) / 2) ∪
              binaryNodesFuel n fuel ((a + b) / 2) b).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (binaryNodesFuel n fuel a ((a + b) / 2)).card +
              (binaryNodesFuel n fuel ((a + b) / 2) b).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ (2 * ((a + b) / 2 - a) - 1) + (2 * (b - (a + b) / 2) - 1) + 1 := by omega
        _ ≤ 2 * (b - a) - 1 := by omega

/-- Canonical balanced binary dimension tree on `Fin n` (`0 < n`) constructed by recursive
midpoint partitioning of mode intervals `[0, n)`. -/
def DimensionTree.balancedBinary (n : ℕ) (hn : 0 < n) : DimensionTree (Fin n) where
  nodes := DimensionTree.binaryIntervalNodes n 0 n
  root_mem := by
    rw [← intervalSet_zero_full n]
    exact intervalSet_mem_binaryNodesFuel_of_lt n (n - 0) 0 n le_rfl hn
  leaf_mem i := by
    rw [← intervalSet_singleton i]
    exact singleton_intervalSet_mem_binaryNodesFuel n (n - 0) 0 n i.1 le_rfl (Nat.zero_le _) i.2
  nonempty_of_mem t ht := by
    obtain ⟨a', b', _, hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n (n - 0) 0 n ht
    exact intervalSet_nonempty hab' hb'
  laminar _ hs _ ht := binaryNodesFuel_laminar n (n - 0) 0 n hs ht

/-- A balanced binary dimension tree on `Fin n` has at most `2 * n` nodes. -/
theorem DimensionTree.card_balancedBinary_nodes_le (n : ℕ) (hn : 0 < n) :
    (DimensionTree.balancedBinary n hn).nodes.card ≤ 2 * n := by
  have h := card_binaryNodesFuel_le n (n - 0) 0 n le_rfl
  change (binaryNodesFuel n (n - 0) 0 n).card ≤ 2 * n
  omega

/-- A balanced binary dimension tree on `Fin n` has strictly fewer than `2 * n` non-root nodes. -/
theorem DimensionTree.card_balancedBinary_nonRootNodes_lt (n : ℕ) (hn : 0 < n) :
    (DimensionTree.balancedBinary n hn).nonRootNodes.card < 2 * n := by
  have hmem := (DimensionTree.balancedBinary n hn).root_mem
  have hcard : (DimensionTree.balancedBinary n hn).nonRootNodes.card + 1 =
      (DimensionTree.balancedBinary n hn).nodes.card :=
    Finset.card_erase_add_one hmem
  have hle := DimensionTree.card_balancedBinary_nodes_le n hn
  omega

private theorem children_binaryNodesFuel (n : ℕ) :
    ∀ (fuel a b : ℕ) {t : Finset (Fin n)},
      b ≤ n → b - a ≤ fuel →
      t ∈ binaryNodesFuel n fuel a b → 1 < t.card →
      ∃ a' b', a ≤ a' ∧ a' + 1 < b' ∧ b' ≤ b ∧
        t = DimensionTree.intervalSet n a' b' ∧
        DimensionTree.intervalSet n a' ((a' + b') / 2) ∈ binaryNodesFuel n fuel a b ∧
        DimensionTree.intervalSet n ((a' + b') / 2) b' ∈ binaryNodesFuel n fuel a b ∧
        ∀ s ∈ binaryNodesFuel n fuel a b, s ⊂ t →
          s ⊆ DimensionTree.intervalSet n a' ((a' + b') / 2) ∨
            s ⊆ DimensionTree.intervalSet n ((a' + b') / 2) b'
  | 0, _, _, _, _, _, ht, _ => by simp [binaryNodesFuel] at ht
  | fuel + 1, a, b, t, hbn, hfuel, ht, htcard => by
    simp only [binaryNodesFuel] at ht
    split_ifs at ht with h hab
    · rw [Finset.mem_singleton] at ht
      have hbeq : b = a + 1 := by omega
      have hsub : t ⊆ {⟨a, by omega⟩} := by
        intro i hi
        rw [ht, DimensionTree.mem_intervalSet_iff] at hi
        rw [Finset.mem_singleton, Fin.ext_iff]
        dsimp only
        omega
      have hle : t.card ≤ 1 := by simpa using Finset.card_le_card hsub
      omega
    · simp at ht
    · rw [Finset.mem_insert, Finset.mem_union] at ht
      let m := (a + b) / 2
      have hm1 : a < m := by omega
      have hm2 : m < b := by omega
      have hmem_L :
          ∀ u ∈ binaryNodesFuel n fuel a m, u ∈ binaryNodesFuel n (fuel + 1) a b := by
        intro u hu
        simp only [binaryNodesFuel, h, ↓reduceIte, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hu)
      have hmem_R :
          ∀ u ∈ binaryNodesFuel n fuel m b, u ∈ binaryNodesFuel n (fuel + 1) a b := by
        intro u hu
        simp only [binaryNodesFuel, h, ↓reduceIte, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hu)
      rcases ht with rfl | htL | htR
      · refine ⟨a, b, le_rfl, by omega, le_rfl, rfl, ?_, ?_, ?_⟩
        · exact hmem_L _ (intervalSet_mem_binaryNodesFuel_of_lt n fuel a m (by omega) hm1)
        · exact hmem_R _ (intervalSet_mem_binaryNodesFuel_of_lt n fuel m b (by omega) hm2)
        · intro s hs hst
          simp only [binaryNodesFuel, h, ↓reduceIte, Finset.mem_insert, Finset.mem_union] at hs
          rcases hs with rfl | hsL | hsR
          · exact absurd rfl (ne_of_lt hst)
          · obtain ⟨c, d, hc, _, hd, rfl⟩ := mem_binaryNodesFuel_imp n fuel a m hsL
            refine Or.inl fun i hi ↦ ?_
            rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
            omega
          · obtain ⟨c, d, hc, _, hd, rfl⟩ := mem_binaryNodesFuel_imp n fuel m b hsR
            refine Or.inr fun i hi ↦ ?_
            rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
            omega
      · obtain ⟨a', b', ha', hab', hb', rfl, hL, hR, hcov⟩ :=
          children_binaryNodesFuel n fuel a m (by omega) (by omega) htL htcard
        refine ⟨a', b', ha', hab', le_trans hb' (le_of_lt hm2), rfl,
          hmem_L _ hL, hmem_L _ hR, ?_⟩
        intro s hs hst
        simp only [binaryNodesFuel, h, ↓reduceIte, Finset.mem_insert, Finset.mem_union] at hs
        rcases hs with rfl | hsL | hsR
        · exfalso
          have hsub : DimensionTree.intervalSet n a' b' ⊆ DimensionTree.intervalSet n a b := by
            intro i hi
            rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
            omega
          exact hst.2 hsub
        · exact hcov s hsL hst
        · exfalso
          obtain ⟨c, d, hc, hcd, hd, rfl⟩ := mem_binaryNodesFuel_imp n fuel m b hsR
          obtain ⟨i, hi⟩ := intervalSet_nonempty (n := n) hcd (le_trans hd hbn)
          have hi' := hst.1 hi
          rw [DimensionTree.mem_intervalSet_iff] at hi hi'
          omega
      · obtain ⟨a', b', ha', hab', hb', rfl, hL, hR, hcov⟩ :=
          children_binaryNodesFuel n fuel m b hbn (by omega) htR htcard
        refine ⟨a', b', le_trans (le_of_lt hm1) ha', hab', hb', rfl,
          hmem_R _ hL, hmem_R _ hR, ?_⟩
        intro s hs hst
        simp only [binaryNodesFuel, h, ↓reduceIte, Finset.mem_insert, Finset.mem_union] at hs
        rcases hs with rfl | hsL | hsR
        · exfalso
          have hsub : DimensionTree.intervalSet n a' b' ⊆ DimensionTree.intervalSet n a b := by
            intro i hi
            rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
            omega
          exact hst.2 hsub
        · exfalso
          obtain ⟨c, d, hc, hcd, hd, rfl⟩ := mem_binaryNodesFuel_imp n fuel a m hsL
          obtain ⟨i, hi⟩ := intervalSet_nonempty (n := n) hcd (by omega)
          have hi' := hst.1 hi
          rw [DimensionTree.mem_intervalSet_iff] at hi hi'
          omega
        · exact hcov s hsR hst

/-- The canonical balanced binary dimension tree on `Fin n` is binary. -/
theorem DimensionTree.isBinary_balancedBinary (n : ℕ) (hn : 0 < n) :
    (DimensionTree.balancedBinary n hn).IsBinary := by
  intro t ht
  have ht' := DimensionTree.mem_nonLeafNodes_iff.mp ht
  obtain ⟨a', b', _, hab', hb', hteq, hLmem, hRmem, hcov⟩ :=
    children_binaryNodesFuel n (n - 0) 0 n le_rfl le_rfl ht'.1 ht'.2
  let m' := (a' + b') / 2
  let L := DimensionTree.intervalSet n a' m'
  let R := DimensionTree.intervalSet n m' b'
  have hLss : L ⊂ t := by
    rw [hteq, Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
    · rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
      omega
    · have hmem : (⟨m', by omega⟩ : Fin n) ∈ DimensionTree.intervalSet n a' b' := by
        rw [DimensionTree.mem_intervalSet_iff]
        dsimp only
        omega
      rw [← heq, DimensionTree.mem_intervalSet_iff] at hmem
      dsimp only at hmem
      omega
  have hRss : R ⊂ t := by
    rw [hteq, Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
    · rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
      omega
    · have hmem : (⟨a', by omega⟩ : Fin n) ∈ DimensionTree.intervalSet n a' b' := by
        rw [DimensionTree.mem_intervalSet_iff]
        dsimp only
        omega
      rw [← heq, DimensionTree.mem_intervalSet_iff] at hmem
      dsimp only at hmem
      omega
  have hsub : (DimensionTree.balancedBinary n hn).children t ⊆ {L, R} := by
    intro s hs
    have hs' := DimensionTree.mem_children_iff.mp hs
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hcov s hs'.1 hs'.2.1 with hsL | hsR
    · left
      by_contra hne
      exact hs'.2.2 L hLmem (lt_of_le_of_ne hsL hne) hLss
    · right
      by_contra hne
      exact hs'.2.2 R hRmem (lt_of_le_of_ne hsR hne) hRss
  have hle : ((DimensionTree.balancedBinary n hn).children t).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hge : 2 ≤ ((DimensionTree.balancedBinary n hn).children t).card :=
    DimensionTree.two_le_card_children ht
  omega

end BalancedBinary

section StorageCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical parameter count of a Hierarchical Tucker representation on dimension tree `T` with
mode dimensions `d : ι → ℕ` and node rank assignment `r : Finset ι → ℕ` (Grasedyck 2010,
§3.2; Hackbusch 2012, §11.2.4): each leaf frame `{i}` contributes `d i * r {i}` parameters, and
each non-leaf node `t ∈ T.nonLeafNodes` contributes a transfer tensor of size
`r t * ∏ s ∈ T.children t, r s`. -/
@[expose]
def htStorageCount (T : DimensionTree ι) (d : ι → ℕ) (r : Finset ι → ℕ) : ℕ :=
  Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) +
    Finset.sum T.nonLeafNodes (fun t ↦ r t * Finset.prod (T.children t) r)

/-- Definitional formula for `htStorageCount`. -/
theorem htStorageCount_def (T : DimensionTree ι) (d : ι → ℕ) (r : Finset ι → ℕ) :
    htStorageCount T d r =
      Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) +
        Finset.sum T.nonLeafNodes (fun t ↦ r t * Finset.prod (T.children t) r) := rfl

/-- Under mode dimension bound `d i ≤ D`, node rank bound `r t ≤ R`, and branching-factor bound
`(T.children t).card ≤ k` for every non-leaf node `t`, `htStorageCount` is bounded by
`Fintype.card ι * D * R + (Fintype.card ι - 1) * R ^ (k + 1)`. -/
theorem htStorageCount_le_of_card_children_le (T : DimensionTree ι) (d : ι → ℕ)
    (r : Finset ι → ℕ) {D R k : ℕ}
    (hd : ∀ i, d i ≤ D) (hr : ∀ t ∈ T.nodes, r t ≤ R)
    (hk : ∀ t ∈ T.nonLeafNodes, (T.children t).card ≤ k) :
    htStorageCount T d r ≤ Fintype.card ι * D * R + (Fintype.card ι - 1) * R ^ (k + 1) := by
  rw [htStorageCount_def]
  have hleaf : Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) ≤ Fintype.card ι * D * R := by
    calc
      Finset.sum Finset.univ (fun i : ι ↦ d i * r {i})
        ≤ Finset.sum Finset.univ (fun _i : ι ↦ D * R) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Nat.mul_le_mul (hd i) (hr {i} (T.leaf_mem i))
      _ = Fintype.card ι * D * R := by
          simp [Finset.sum_const, mul_assoc]
  have htransfer :
      Finset.sum T.nonLeafNodes (fun t ↦ r t * Finset.prod (T.children t) r) ≤
        (Fintype.card ι - 1) * R ^ (k + 1) := by
    calc
      Finset.sum T.nonLeafNodes (fun t ↦ r t * Finset.prod (T.children t) r)
        ≤ Finset.sum T.nonLeafNodes (fun _t ↦ R ^ (k + 1)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_mem : t ∈ T.nodes := (DimensionTree.mem_nonLeafNodes_iff.mp ht).1
          rcases Nat.eq_zero_or_pos R with rfl | hRpos
          · have hrt : r t = 0 := Nat.eq_zero_of_le_zero (hr t ht_mem)
            simp [hrt]
          · have hprod : Finset.prod (T.children t) r ≤ R ^ k := by
              calc
                Finset.prod (T.children t) r
                  ≤ Finset.prod (T.children t) (fun _s ↦ R) := by
                    refine Finset.prod_le_prod fun s hs ↦ ?_
                    exact hr s (DimensionTree.mem_children_iff.mp hs).1
                _ = R ^ (T.children t).card := by simp
                _ ≤ R ^ k := Nat.pow_le_pow_right hRpos (hk t ht)
            calc
              r t * Finset.prod (T.children t) r
                ≤ R * R ^ k := Nat.mul_le_mul (hr t ht_mem) hprod
              _ = R ^ (k + 1) := (pow_succ' R k).symm
      _ = T.nonLeafNodes.card * R ^ (k + 1) := by
          simp [Finset.sum_const]
      _ ≤ (Fintype.card ι - 1) * R ^ (k + 1) :=
          Nat.mul_le_mul_right _ T.card_nonLeafNodes_le
  exact Nat.add_le_add hleaf htransfer

/-- For a binary dimension tree `T`, under uniform mode dimension bound `d i ≤ D` and node rank
bound `r t ≤ R`, `htStorageCount` scales at most linearly in `Fintype.card ι` and cubically in
`R`: `htStorageCount T d r ≤ Fintype.card ι * D * R + (Fintype.card ι - 1) * R ^ 3`. -/
theorem htStorageCount_le_uniform (T : DimensionTree ι) (hbin : T.IsBinary)
    (d : ι → ℕ) (r : Finset ι → ℕ) {D R : ℕ}
    (hd : ∀ i, d i ≤ D) (hr : ∀ t ∈ T.nodes, r t ≤ R) :
    htStorageCount T d r ≤ Fintype.card ι * D * R + (Fintype.card ι - 1) * R ^ 3 :=
  htStorageCount_le_of_card_children_le T d r hd hr (fun t ht ↦ (hbin t ht).le)

/-- Under uniform mode dimension bound `d i ≤ D` and node rank bound `r t ≤ R`, the HT storage
count on `DimensionTree.balancedBinary n hn` is at most `n * D * R + (n - 1) * R ^ 3`. -/
theorem htStorageCount_balancedBinary_le_uniform (n : ℕ) (hn : 0 < n)
    (d : Fin n → ℕ) (r : Finset (Fin n) → ℕ) {D R : ℕ}
    (hd : ∀ i, d i ≤ D)
    (hr : ∀ t ∈ (DimensionTree.balancedBinary n hn).nodes, r t ≤ R) :
    htStorageCount (DimensionTree.balancedBinary n hn) d r ≤
      n * D * R + (n - 1) * R ^ 3 := by
  simpa using htStorageCount_le_uniform (DimensionTree.balancedBinary n hn)
    (DimensionTree.isBinary_balancedBinary n hn) d r hd hr

end StorageCount

end

end HierarchicalTucker
