module

public import PaperLib.Combinatorics.PermutationPattern.SeparableInflate

import Mathlib.Tactic.Ring

/-!
# Signed Increasing Binary Trees and Separable Permutations

Tree-theoretic encoding of separable permutations via signed increasing binary trees:

1. **Raw signed binary trees (`SignedBinTree`)**: finite complete binary trees whose internal nodes
   carry natural-number labels and Boolean decorations (`true` for `⊕`, `false` for `⊖`), with
   node/leaf counts, `⊕`/`⊖` counts (`plusCount`, `minusCount`), pre-order `labels`, heap-ordering
   (`IsHeapOrdered`), permutation evaluation (`evalPerm`) with `des_evalPerm`, leaf inflation
   (`inflateLeaf`), and maximum-label extraction (`extractMax`).
2. **Signed increasing binary trees (`SignedIncBinTree n`)**: complete binary trees with `n`
   internal nodes bijectively labeled `{0, ..., n - 1}` increasing from root to leaves (`n + 1`
   leaves), computable bijection `SignedIncBinTree.inflateLeafEquiv` of type
   `SignedIncBinTree n × Bool × Fin (n + 1) ≃ SignedIncBinTree (n + 1)`, exact cardinality
   `2^n * n!`, evaluation compatibility `evalPerm_inflateLeaf`, and canonical tree joining
   `SignedIncBinTree.join` / `SignedBinTree.toIncTree`.
3. **Characterization of separability (`PatternPerm.incBinTreeCount`)**: every separable permutation
   arises from a signed increasing binary tree (`exists_signedIncBinTree_of_isSeparablePerm`),
   yielding `0 < π.incBinTreeCount ↔ π.IsSeparablePerm` and the fiber sum identity
   `∑ π ∈ permsOfSize (n + 1), π.incBinTreeCount = 2^n * n!`.

## Main declarations

- `SignedBinTree`, `SignedBinTree.internalCount`, `SignedBinTree.leafCount`,
  `SignedBinTree.plusCount`, `SignedBinTree.minusCount`, `SignedBinTree.labels`,
  `SignedBinTree.IsHeapOrdered`, `SignedBinTree.IsIncTree`, `SignedBinTree.evalPerm`,
  `SignedBinTree.des_evalPerm`, `SignedBinTree.inflateLeaf`, `SignedBinTree.extractMax`,
  `SignedBinTree.mapLabels`, `SignedBinTree.toIncTree`.
- `SignedIncBinTree`, `SignedIncBinTree.toTree`, `SignedIncBinTree.leaf`, `SignedIncBinTree.cast`,
  `SignedIncBinTree.inflateLeaf`, `SignedIncBinTree.inflateLeafEquiv`,
  `SignedIncBinTree.card_signedIncBinTree`, `SignedIncBinTree.evalPerm`,
  `SignedIncBinTree.evalPerm_inflateLeaf`, `SignedIncBinTree.des_evalPerm`,
  `SignedIncBinTree.isSeparablePerm_evalPerm`, `SignedIncBinTree.join`.
- `PatternPerm.exists_directSum_or_skewSum_of_isSeparablePerm`,
  `PatternPerm.exists_signedIncBinTree_of_isSeparablePerm`, `PatternPerm.incBinTreeCount`,
  `PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm`, `PatternPerm.sum_incBinTreeCount`.
-/

@[expose] public section

/-- A raw finite complete binary tree whose internal nodes carry a natural-number label and a
Boolean decoration (`true` for `⊕`, `false` for `⊖`). -/
inductive SignedBinTree : Type where
  | leaf : SignedBinTree
  | node (label : ℕ) (sign : Bool) (left right : SignedBinTree) : SignedBinTree
  deriving DecidableEq, Repr

namespace SignedBinTree

section Structural

/-- Default leaf inhabitant of `SignedBinTree`. -/
instance instInhabited : Inhabited SignedBinTree := ⟨.leaf⟩

/-- `SignedBinTree` has at least two distinct elements. -/
instance instNontrivial : Nontrivial SignedBinTree :=
  ⟨⟨.leaf, .node 0 true .leaf .leaf, fun h ↦ by cases h⟩⟩

/-- Number of internal nodes in a signed binary tree. -/
def internalCount : SignedBinTree → ℕ
  | .leaf => 0
  | .node _ _ l r => 1 + l.internalCount + r.internalCount

/-- Number of leaves in a signed binary tree. -/
def leafCount : SignedBinTree → ℕ
  | .leaf => 1
  | .node _ _ l r => l.leafCount + r.leafCount

/-- Number of `⊕` (`true`) internal nodes in a signed binary tree. -/
def plusCount : SignedBinTree → ℕ
  | .leaf => 0
  | .node _ s l r => (if s then 1 else 0) + l.plusCount + r.plusCount

/-- Number of `⊖` (`false`) internal nodes in a signed binary tree. -/
def minusCount : SignedBinTree → ℕ
  | .leaf => 0
  | .node _ s l r => (if s then 0 else 1) + l.minusCount + r.minusCount

/-- Pre-order list of internal-node labels of a signed binary tree. -/
def labels : SignedBinTree → List ℕ
  | .leaf => []
  | .node lab _ l r => lab :: (l.labels ++ r.labels)

@[simp, grind =] theorem internalCount_leaf : leaf.internalCount = 0 := rfl

@[simp, grind =] theorem internalCount_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).internalCount = 1 + l.internalCount + r.internalCount := rfl

@[simp, grind =] theorem leafCount_leaf : leaf.leafCount = 1 := rfl

@[simp, grind =] theorem leafCount_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).leafCount = l.leafCount + r.leafCount := rfl

@[simp, grind =] theorem plusCount_leaf : leaf.plusCount = 0 := rfl

@[simp, grind =] theorem plusCount_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).plusCount = (if s then 1 else 0) + l.plusCount + r.plusCount := rfl

@[simp, grind =] theorem minusCount_leaf : leaf.minusCount = 0 := rfl

@[simp, grind =] theorem minusCount_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).minusCount = (if s then 0 else 1) + l.minusCount + r.minusCount := rfl

@[simp, grind =] theorem labels_leaf : leaf.labels = [] := rfl

@[simp, grind =] theorem labels_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).labels = lab :: (l.labels ++ r.labels) := rfl

/-- Every signed binary tree has one more leaf than internal nodes. -/
theorem leafCount_eq_internalCount_add_one (t : SignedBinTree) :
    t.leafCount = t.internalCount + 1 := by
  induction t with
  | leaf => rfl
  | node _ _ l r ihl ihr => simp only [leafCount_node, internalCount_node]; omega

/-- Every signed binary tree has at least one leaf. -/
theorem leafCount_pos (t : SignedBinTree) : 0 < t.leafCount := by
  rw [leafCount_eq_internalCount_add_one]; omega

/-- The length of `t.labels` equals `t.internalCount`. -/
theorem length_labels (t : SignedBinTree) : t.labels.length = t.internalCount := by
  induction t with
  | leaf => rfl
  | node _ _ l r ihl ihr =>
    simp only [labels_node, List.length_cons, List.length_append, internalCount_node, ihl, ihr]
    omega

/-- A signed binary tree has zero internal nodes if and only if it is `leaf`. -/
theorem labels_eq_nil_iff (t : SignedBinTree) : t.labels = [] ↔ t = .leaf := by
  cases t <;> simp

/-- Sum of `⊕` and `⊖` node counts equals `internalCount`. -/
theorem plusCount_add_minusCount (t : SignedBinTree) :
    t.plusCount + t.minusCount = t.internalCount := by
  induction t with
  | leaf => rfl
  | node _ s l r ihl ihr =>
    cases s <;> simp only [plusCount_node, minusCount_node, internalCount_node,
      Bool.false_eq_true, ↓reduceIte] at ihl ihr ⊢ <;> omega

/-- Heap-order predicate: every internal node label is strictly smaller than all descendant
internal node labels. -/
def IsHeapOrdered : SignedBinTree → Prop
  | .leaf => True
  | .node lab _ l r =>
      l.IsHeapOrdered ∧ r.IsHeapOrdered ∧ (∀ x ∈ l.labels, lab < x) ∧ (∀ x ∈ r.labels, lab < x)

@[simp, grind =] theorem isHeapOrdered_leaf : leaf.IsHeapOrdered ↔ True := Iff.rfl

@[simp, grind =] theorem isHeapOrdered_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).IsHeapOrdered ↔
      l.IsHeapOrdered ∧ r.IsHeapOrdered ∧
      (∀ x ∈ l.labels, lab < x) ∧ (∀ x ∈ r.labels, lab < x) := Iff.rfl

/-- Validity predicate for an `n`-node signed increasing binary tree: heap-ordered with internal
labels forming a permutation of `{0, ..., n - 1}`. -/
def IsIncTree (n : ℕ) (t : SignedBinTree) : Prop :=
  t.IsHeapOrdered ∧ t.labels.Perm (List.range n)

theorem isIncTree_def (n : ℕ) (t : SignedBinTree) :
    t.IsIncTree n ↔ t.IsHeapOrdered ∧ t.labels.Perm (List.range n) := Iff.rfl

/-- Evaluate a signed binary tree to a separable permutation by interpreting `true` as `directSum`
and `false` as `skewSum`. -/
def evalPerm : SignedBinTree → PatternPerm
  | .leaf => PatternPerm.perm1
  | .node _ true l r => l.evalPerm.directSum r.evalPerm
  | .node _ false l r => l.evalPerm.skewSum r.evalPerm

@[simp, grind =] theorem evalPerm_leaf : leaf.evalPerm = PatternPerm.perm1 := rfl

@[simp, grind =] theorem evalPerm_node_true (lab : ℕ) (l r : SignedBinTree) :
    (node lab true l r).evalPerm = l.evalPerm.directSum r.evalPerm := rfl

@[simp, grind =] theorem evalPerm_node_false (lab : ℕ) (l r : SignedBinTree) :
    (node lab false l r).evalPerm = l.evalPerm.skewSum r.evalPerm := rfl

/-- The permutation evaluated from `t` has size equal to `t.leafCount`. -/
@[simp, grind =] theorem size_evalPerm (t : SignedBinTree) :
    t.evalPerm.size = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ s l r ihl ihr => cases s <;> simp [ihl, ihr]

/-- Every permutation evaluated from a `SignedBinTree` is separable. -/
theorem isSeparablePerm_evalPerm (t : SignedBinTree) : t.evalPerm.IsSeparablePerm := by
  induction t with
  | leaf =>
    rw [evalPerm_leaf]
    exact (PatternPerm.isSeparablePerm_iff_perm _).mpr
      (Equiv.Perm.isSeparablePerm_of_lt_four PatternPerm.perm1.perm (by decide))
  | node _ s l r ihl ihr =>
    cases s
    · exact PatternPerm.isSeparablePerm_skewSum ihl ihr
    · exact PatternPerm.isSeparablePerm_directSum ihl ihr

/-- The descent count of `t.evalPerm` equals the number of `⊖` (`false`) nodes of `t`. -/
theorem des_evalPerm (t : SignedBinTree) : t.evalPerm.des = t.minusCount := by
  induction t with
  | leaf => simp
  | node _ s l r ihl ihr =>
    cases s
    · simp [PaperLib.PatternPerm.des_skewSum, ihl, ihr]; omega
    · simp [PatternPerm.des_directSum, ihl, ihr]

/-- Replace the `j`-th leaf (0-indexed left-to-right) of `t` with `node k s leaf leaf`. -/
def inflateLeaf (k : ℕ) (s : Bool) (j : ℕ) : SignedBinTree → SignedBinTree
  | .leaf => .node k s .leaf .leaf
  | .node lab sig l r =>
    if j < l.leafCount then .node lab sig (l.inflateLeaf k s j) r
    else .node lab sig l (r.inflateLeaf k s (j - l.leafCount))

/-- Leaf inflation increases `leafCount` by `1`. -/
@[simp, grind =] theorem leafCount_inflateLeaf (k : ℕ) (s : Bool) (j : ℕ)
    (t : SignedBinTree) : (t.inflateLeaf k s j).leafCount = t.leafCount + 1 := by
  induction t generalizing j with
  | leaf => rfl
  | node lab sig l r ihl ihr =>
    dsimp only [inflateLeaf]
    split_ifs <;> simp only [leafCount_node, ihl, ihr] <;> omega

/-- Leaf inflation inserts `k` into the label list up to permutation. -/
theorem labels_inflateLeaf_perm (k : ℕ) (s : Bool) (j : ℕ) (t : SignedBinTree) :
    (t.inflateLeaf k s j).labels.Perm (k :: t.labels) := by
  induction t generalizing j with
  | leaf => simp [inflateLeaf]
  | node lab sig l r ihl ihr =>
    dsimp only [inflateLeaf]
    split_ifs
    · exact (List.Perm.cons lab (List.Perm.append_right r.labels (ihl j))).trans
        (List.Perm.swap k lab _)
    · exact (List.Perm.cons lab
        ((List.Perm.append_left l.labels (ihr (j - l.leafCount))).trans
          List.perm_middle)).trans (List.Perm.swap k lab _)

/-- Leaf inflation preserves heap ordering when `k` exceeds all existing labels of `t`. -/
theorem isHeapOrdered_inflateLeaf {k : ℕ} (s : Bool) (j : ℕ) {t : SignedBinTree}
    (ht : t.IsHeapOrdered) (hlt : ∀ x ∈ t.labels, x < k) :
    (t.inflateLeaf k s j).IsHeapOrdered := by
  induction t generalizing j with
  | leaf => simp [inflateLeaf]
  | node lab sig l r ihl ihr =>
    simp only [isHeapOrdered_node, labels_node, List.mem_cons, List.mem_append] at ht hlt
    have hkl : ∀ x ∈ l.labels, x < k := fun x hx ↦ hlt x (Or.inr (Or.inl hx))
    have hkr : ∀ x ∈ r.labels, x < k := fun x hx ↦ hlt x (Or.inr (Or.inr hx))
    have hlabk : lab < k := hlt lab (Or.inl rfl)
    dsimp only [inflateLeaf]
    split_ifs
    · refine ⟨ihl j ht.1 hkl, ht.2.1, fun x hx ↦ ?_, ht.2.2.2⟩
      have hx' := (labels_inflateLeaf_perm k s j l).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hxl
      · exact hlabk
      · exact ht.2.2.1 x hxl
    · refine ⟨ht.1, ihr (j - l.leafCount) ht.2.1 hkr, ht.2.2.1, fun x hx ↦ ?_⟩
      have hx' := (labels_inflateLeaf_perm k s (j - l.leafCount) r).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hxr
      · exact hlabk
      · exact ht.2.2.2 x hxr

/-- Leaf inflation preserves `IsIncTree`: `IsIncTree n t → IsIncTree (n + 1)`. -/
theorem isIncTree_inflateLeaf {n : ℕ} (s : Bool) (j : ℕ) {t : SignedBinTree}
    (ht : t.IsIncTree n) : (t.inflateLeaf n s j).IsIncTree (n + 1) := by
  refine ⟨isHeapOrdered_inflateLeaf s j ht.1 fun x hx ↦ ?_, ?_⟩
  · exact List.mem_range.mp (ht.2.mem_iff.mp hx)
  · refine (labels_inflateLeaf_perm n s j t).trans ?_
    refine (List.Perm.cons n ht.2).trans ?_
    rw [List.range_succ]
    exact (List.perm_append_singleton n (List.range n)).symm

/-- Evaluating `t.inflateLeaf k s j` equals inflating `t.evalPerm` at position `j`. -/
theorem evalPerm_inflateLeaf (k : ℕ) (s : Bool) {j : ℕ} (t : SignedBinTree)
    (hj : j < t.leafCount) :
    (t.inflateLeaf k s j).evalPerm =
      t.evalPerm.pointInflate s ⟨j, by rw [size_evalPerm]; exact hj⟩ := by
  induction t generalizing j with
  | leaf =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    cases s
    · change PatternPerm.perm1.skewSum PatternPerm.perm1 =
        PatternPerm.perm1.pointInflate false ⟨0, by decide⟩
      decide
    · change PatternPerm.perm1.directSum PatternPerm.perm1 =
        PatternPerm.perm1.pointInflate true ⟨0, by decide⟩
      decide
  | node lab sig l r ihl ihr =>
    dsimp only [inflateLeaf]
    split_ifs with hjl
    · cases sig
      · simp only [evalPerm_node_false, ihl hjl]
        exact PatternPerm.inflate_skewSum_left l.evalPerm r.evalPerm s
          (by rw [size_evalPerm]; exact hjl)
      · simp only [evalPerm_node_true, ihl hjl]
        exact PatternPerm.inflate_directSum_left l.evalPerm r.evalPerm s
          (by rw [size_evalPerm]; exact hjl)
    · have hjr : j - l.leafCount < r.leafCount := by simp at hj; omega
      have hsub : l.evalPerm.size + (j - l.leafCount) = j := by
        rw [size_evalPerm]; omega
      cases sig
      · simp only [evalPerm_node_false, ihr hjr]
        rw [PatternPerm.inflate_skewSum_right]
        congr 1; exact Fin.ext hsub
      · simp only [evalPerm_node_true, ihr hjr]
        rw [PatternPerm.inflate_directSum_right]
        congr 1; exact Fin.ext hsub

/-- Extract the cherry `node n s leaf leaf` labeled `n` from a signed binary tree, returning the
reduced tree, its decoration `s`, and its 0-indexed leaf position. -/
def extractMax (n : ℕ) : SignedBinTree → Option (SignedBinTree × Bool × ℕ)
  | .leaf => none
  | .node lab sig l r =>
    if lab = n then
      match l, r with
      | .leaf, .leaf => some (.leaf, sig, 0)
      | _, _ => none
    else
      match extractMax n l with
      | some (l', s', j) => some (.node lab sig l' r, s', j)
      | none =>
        match extractMax n r with
        | some (r', s', j) => some (.node lab sig l r', s', l.leafCount + j)
        | none => none

private lemma extractMax_eq_none_of_notMem {n : ℕ} {t : SignedBinTree} (h : n ∉ t.labels) :
    t.extractMax n = none := by
  induction t with
  | leaf => rfl
  | node lab sig l r ihl ihr =>
    simp only [labels_node, List.mem_cons, List.mem_append, not_or] at h
    simp only [extractMax, ite_eq_right (Ne.symm h.1), ihl h.2.1, ihr h.2.2]

/-- `extractMax n` inverts `inflateLeaf n s j` whenever `n ∉ t.labels` and `j < t.leafCount`. -/
theorem extractMax_inflateLeaf {n : ℕ} (s : Bool) {j : ℕ} {t : SignedBinTree}
    (hn : n ∉ t.labels) (hj : j < t.leafCount) :
    (t.inflateLeaf n s j).extractMax n = some (t, s, j) := by
  induction t generalizing j with
  | leaf =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [inflateLeaf, extractMax]
  | node lab sig l r ihl ihr =>
    simp only [labels_node, List.mem_cons, List.mem_append, not_or] at hn
    dsimp only [inflateLeaf]
    split_ifs with hjl
    · simp only [extractMax, ite_eq_right (Ne.symm hn.1), ihl hn.2.1 hjl]
    · have hjr : j - l.leafCount < r.leafCount := by simp at hj; omega
      simp only [extractMax, ite_eq_right (Ne.symm hn.1), extractMax_eq_none_of_notMem hn.2.1,
        ihr hn.2.2 hjr]
      have hj_eq : l.leafCount + (j - l.leafCount) = j := by omega
      rw [hj_eq]

private lemma exists_extractMax_aux (n : ℕ) (t : SignedBinTree)
    (hh : t.IsHeapOrdered) (hnd : t.labels.Nodup) (hlt : ∀ x ∈ t.labels, x < n + 1)
    (hmem : n ∈ t.labels) :
    ∃ t' s j, t.extractMax n = some (t', s, j) ∧ t'.IsHeapOrdered ∧
      j < t'.leafCount ∧ t'.inflateLeaf n s j = t ∧ t.labels.Perm (n :: t'.labels) := by
  induction t with
  | leaf => simp at hmem
  | node lab sig l r ihl ihr =>
    simp only [isHeapOrdered_node, labels_node, List.nodup_cons, List.mem_append,
      List.nodup_append, List.mem_cons] at hh hnd hlt hmem
    by_cases hlab : lab = n
    · subst hlab
      have hl_nil : l.labels = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
        have h1 := hh.2.2.1 x hx; have h2 := hlt x (Or.inr (Or.inl hx)); omega
      have hr_nil : r.labels = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
        have h1 := hh.2.2.2 x hx; have h2 := hlt x (Or.inr (Or.inr hx)); omega
      have hl : l = .leaf := (labels_eq_nil_iff l).mp hl_nil
      have hr : r = .leaf := (labels_eq_nil_iff r).mp hr_nil
      subst hl hr
      exact ⟨.leaf, sig, 0, by simp [extractMax], trivial, by decide, by simp [inflateLeaf],
        by simp⟩
    · have hlt_l : ∀ x ∈ l.labels, x < n + 1 := fun x hx ↦ hlt x (Or.inr (Or.inl hx))
      have hlt_r : ∀ x ∈ r.labels, x < n + 1 := fun x hx ↦ hlt x (Or.inr (Or.inr hx))
      rcases hmem with hlab' | hml | hmr
      · exact (hlab hlab'.symm).elim
      · obtain ⟨l', s, j, hex, hl'h, hjlt, hinf, hperm⟩ := ihl hh.1 hnd.2.1 hlt_l hml
        refine ⟨.node lab sig l' r, s, j, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [extractMax, ite_eq_right hlab, hex]
        · refine ⟨hl'h, hh.2.1, fun x hx ↦ hh.2.2.1 x ?_, hh.2.2.2⟩
          exact hperm.mem_iff.mpr (List.mem_cons_of_mem n hx)
        · simp only [leafCount_node]; omega
        · simp only [inflateLeaf, ite_eq_left hjlt, hinf]
        · exact (List.Perm.cons lab (List.Perm.append_right r.labels hperm)).trans
            (List.Perm.swap n lab _)
      · have hn_not_l : n ∉ l.labels := fun hl ↦ hnd.2.2.2 n hl n hmr rfl
        obtain ⟨r', s, j, hex, hr'h, hjlt, hinf, hperm⟩ := ihr hh.2.1 hnd.2.2.1 hlt_r hmr
        refine ⟨.node lab sig l r', s, l.leafCount + j, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [extractMax, ite_eq_right hlab, extractMax_eq_none_of_notMem hn_not_l, hex]
        · refine ⟨hh.1, hr'h, hh.2.2.1, fun x hx ↦ hh.2.2.2 x ?_⟩
          exact hperm.mem_iff.mpr (List.mem_cons_of_mem n hx)
        · simp only [leafCount_node]; omega
        · simp only [inflateLeaf, ite_eq_right (by omega : ¬ (l.leafCount + j < l.leafCount)),
            Nat.add_sub_cancel_left, hinf]
        · exact (List.Perm.cons lab
            ((List.Perm.append_left l.labels hperm).trans List.perm_middle)).trans
            (List.Perm.swap n lab _)

/-- Any valid `(n + 1)`-node signed increasing tree extracts at label `n` into a valid `n`-node
tree, a Boolean sign, and a leaf index `< n + 1` inverting `inflateLeaf`. -/
theorem exists_extractMax_of_isIncTree {n : ℕ} {t : SignedBinTree} (ht : t.IsIncTree (n + 1)) :
    ∃ t' s j, t.extractMax n = some (t', s, j) ∧ t'.IsIncTree n ∧
      j < n + 1 ∧ t'.inflateLeaf n s j = t := by
  have hnd : t.labels.Nodup := (List.nodup_range (n := n + 1)).perm ht.2.symm
  have hlt : ∀ x ∈ t.labels, x < n + 1 := fun x hx ↦ List.mem_range.mp (ht.2.mem_iff.mp hx)
  have hmem : n ∈ t.labels := ht.2.symm.mem_iff.mp (List.mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨t', s, j, hex, ht'h, hjlt, hinf, hperm⟩ := exists_extractMax_aux n t ht.1 hnd hlt hmem
  have ht'p : t'.labels.Perm (List.range n) := by
    have h1 : (n :: t'.labels).Perm (n :: List.range n) := by
      refine hperm.symm.trans (ht.2.trans ?_)
      rw [List.range_succ]
      exact List.perm_append_singleton n (List.range n)
    exact List.Perm.cons_inv h1
  have hlcnt : t'.leafCount = n + 1 := by
    rw [leafCount_eq_internalCount_add_one, ← length_labels, ht'p.length_eq, List.length_range]
  exact ⟨t', s, j, hex, ⟨ht'h, ht'p⟩, hlcnt ▸ hjlt, hinf⟩

/-- Relabel every internal node of a signed binary tree using `f : ℕ → ℕ`. -/
def mapLabels (f : ℕ → ℕ) : SignedBinTree → SignedBinTree
  | .leaf => .leaf
  | .node lab s l r => .node (f lab) s (l.mapLabels f) (r.mapLabels f)

@[simp, grind =] theorem leafCount_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).leafCount = t.leafCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [mapLabels, ihl, ihr]

@[simp, grind =] theorem internalCount_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).internalCount = t.internalCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [mapLabels, ihl, ihr]

@[simp, grind =] theorem plusCount_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).plusCount = t.plusCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [mapLabels, ihl, ihr]

@[simp, grind =] theorem minusCount_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).minusCount = t.minusCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [mapLabels, ihl, ihr]

@[simp, grind =] theorem evalPerm_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).evalPerm = t.evalPerm := by
  induction t with
  | leaf => rfl
  | node _ s _ _ ihl ihr => cases s <;> simp [mapLabels, ihl, ihr]

@[simp, grind =] theorem labels_mapLabels (f : ℕ → ℕ) (t : SignedBinTree) :
    (t.mapLabels f).labels = t.labels.map f := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [mapLabels, ihl, ihr]

/-- Strictly monotone label maps preserve heap ordering. -/
theorem isHeapOrdered_mapLabels {f : ℕ → ℕ} (hf : StrictMono f) {t : SignedBinTree}
    (ht : t.IsHeapOrdered) : (t.mapLabels f).IsHeapOrdered := by
  induction t with
  | leaf => simp [mapLabels]
  | node lab s l r ihl ihr =>
    simp only [isHeapOrdered_node] at ht
    simp only [mapLabels, isHeapOrdered_node, labels_mapLabels, List.mem_map]
    refine ⟨ihl ht.1, ihr ht.2.1, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hf (ht.2.2.1 x hx)
    · rintro _ ⟨x, hx, rfl⟩; exact hf (ht.2.2.2 x hx)

end Structural

end SignedBinTree

/-- A signed increasing binary tree with `n` internal nodes (labeled `0..n-1` increasing from root
to leaves, decorated by `Bool` = `⊕`/`⊖`) and `n + 1` leaves. -/
def SignedIncBinTree (n : ℕ) : Type := { t : SignedBinTree // t.IsIncTree n }

namespace SignedIncBinTree

section Basic

/-- The underlying raw signed binary tree of a `SignedIncBinTree n`. -/
def toTree {n : ℕ} (T : SignedIncBinTree n) : SignedBinTree := T.1

/-- Extensionality for `SignedIncBinTree n`: equality is determined by `toTree`. -/
@[ext] theorem ext {n : ℕ} {T₁ T₂ : SignedIncBinTree n} (h : T₁.toTree = T₂.toTree) :
    T₁ = T₂ := Subtype.ext h

/-- Computable decidable equality on `SignedIncBinTree n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (SignedIncBinTree n) :=
  inferInstanceAs (DecidableEq { t : SignedBinTree // t.IsIncTree n })

/-- The leaf count of a `SignedIncBinTree n` is `n + 1`. -/
@[simp, grind =] theorem leafCount_toTree {n : ℕ} (T : SignedIncBinTree n) :
    T.toTree.leafCount = n + 1 := by
  unfold toTree
  rw [SignedBinTree.leafCount_eq_internalCount_add_one, ← SignedBinTree.length_labels,
    T.2.2.length_eq, List.length_range]

/-- The internal-node count of a `SignedIncBinTree n` is `n`. -/
@[simp, grind =] theorem internalCount_toTree {n : ℕ} (T : SignedIncBinTree n) :
    T.toTree.internalCount = n := by
  unfold toTree
  rw [← SignedBinTree.length_labels, T.2.2.length_eq, List.length_range]

/-- The unique `0`-internal-node signed increasing binary tree consisting of a single leaf. -/
def leaf : SignedIncBinTree 0 := ⟨.leaf, trivial, List.Perm.refl []⟩

@[simp, grind =] theorem toTree_leaf : leaf.toTree = .leaf := rfl

/-- `SignedIncBinTree 0` is uniquely inhabited by `leaf`. -/
instance instUniqueZero : Unique (SignedIncBinTree 0) where
  default := leaf
  uniq T := ext ((SignedBinTree.labels_eq_nil_iff T.toTree).mp (List.Perm.eq_nil T.2.2))

/-- Cast a `SignedIncBinTree m` across an equality `m = n`. -/
def cast {m n : ℕ} (h : m = n) (T : SignedIncBinTree m) : SignedIncBinTree n :=
  ⟨T.toTree, h ▸ T.2⟩

@[simp, grind =] theorem toTree_cast {m n : ℕ} (h : m = n) (T : SignedIncBinTree m) :
    (T.cast h).toTree = T.toTree := rfl

/-- Replace the `j`-th leaf from the left of `T : SignedIncBinTree n` by an internal node labeled
`n` with decoration `s` and two leaf children. -/
def inflateLeaf {n : ℕ} (T : SignedIncBinTree n) (s : Bool) (j : Fin (n + 1)) :
    SignedIncBinTree (n + 1) :=
  ⟨T.toTree.inflateLeaf n s j.val, SignedBinTree.isIncTree_inflateLeaf s j.val T.2⟩

/-- Number of `⊕` (`true`) internal nodes of `T`. -/
def plusCount {n : ℕ} (T : SignedIncBinTree n) : ℕ := T.toTree.plusCount

/-- Number of `⊖` (`false`) internal nodes of `T`. -/
def minusCount {n : ℕ} (T : SignedIncBinTree n) : ℕ := T.toTree.minusCount

@[simp, grind =] theorem plusCount_cast {m n : ℕ} (h : m = n) (T : SignedIncBinTree m) :
    (T.cast h).plusCount = T.plusCount := rfl

@[simp, grind =] theorem minusCount_cast {m n : ℕ} (h : m = n) (T : SignedIncBinTree m) :
    (T.cast h).minusCount = T.minusCount := rfl

/-- Sum of `⊕` and `⊖` counts equals `n`. -/
theorem plusCount_add_minusCount {n : ℕ} (T : SignedIncBinTree n) :
    T.plusCount + T.minusCount = n :=
  (T.toTree.plusCount_add_minusCount).trans T.internalCount_toTree

/-- Evaluate a signed increasing binary tree to its separable permutation of size `n + 1`. -/
def evalPerm {n : ℕ} (T : SignedIncBinTree n) : PatternPerm := T.toTree.evalPerm

/-- The permutation associated with `T : SignedIncBinTree n` has size `n + 1`. -/
@[simp, grind =] theorem size_evalPerm {n : ℕ} (T : SignedIncBinTree n) :
    T.evalPerm.size = n + 1 := by
  simp [evalPerm]

@[simp, grind =] theorem evalPerm_cast {m n : ℕ} (h : m = n) (T : SignedIncBinTree m) :
    (T.cast h).evalPerm = T.evalPerm := rfl

@[simp, grind =] theorem evalPerm_leaf : leaf.evalPerm = PatternPerm.perm1 := rfl

/-- Every permutation evaluated from a `SignedIncBinTree n` is separable. -/
theorem isSeparablePerm_evalPerm {n : ℕ} (T : SignedIncBinTree n) :
    T.evalPerm.IsSeparablePerm :=
  T.toTree.isSeparablePerm_evalPerm

/-- Evaluating `T.inflateLeaf s j` equals inflating `T.evalPerm` at position `j`. -/
theorem evalPerm_inflateLeaf {n : ℕ} (T : SignedIncBinTree n) (s : Bool) (j : Fin (n + 1)) :
    (T.inflateLeaf s j).evalPerm =
      T.evalPerm.pointInflate s (j.cast T.size_evalPerm.symm) := by
  have hlt : j.val < T.toTree.leafCount := by rw [T.leafCount_toTree]; exact j.isLt
  change (T.toTree.inflateLeaf n s j.val).evalPerm = _
  rw [SignedBinTree.evalPerm_inflateLeaf n s T.toTree hlt]
  exact PatternPerm.inflate_congr rfl s rfl

/-- The descent count of `T.evalPerm` equals the number of `⊖` nodes of `T`. -/
theorem des_evalPerm {n : ℕ} (T : SignedIncBinTree n) : T.evalPerm.des = T.minusCount :=
  T.toTree.des_evalPerm

/-- Every `SignedIncBinTree (n + 1)` extracts a maximum-label cherry at label `n`. -/
theorem extractMax_isSome {n : ℕ} (T : SignedIncBinTree (n + 1)) :
    (T.toTree.extractMax n).isSome := by
  obtain ⟨_, _, _, hex, _⟩ := SignedBinTree.exists_extractMax_of_isIncTree T.2
  dsimp only [toTree]; rw [hex]; rfl

/-- Computable bijection `SignedIncBinTree n × Bool × Fin (n + 1) ≃ SignedIncBinTree (n + 1)`
realized by `inflateLeaf`. -/
def inflateLeafEquiv (n : ℕ) :
    SignedIncBinTree n × Bool × Fin (n + 1) ≃ SignedIncBinTree (n + 1) where
  toFun p := p.1.inflateLeaf p.2.1 p.2.2
  invFun T :=
    let res := (T.toTree.extractMax n).get (extractMax_isSome T)
    have hspec : T.toTree.extractMax n = some res := (Option.some_get (extractMax_isSome T)).symm
    have hvalid : res.1.IsIncTree n ∧ res.2.2 < n + 1 := by
      obtain ⟨t', s, j, hex, hinc, hlt, _⟩ := SignedBinTree.exists_extractMax_of_isIncTree T.2
      dsimp only [toTree] at hspec
      have hres : res = (t', s, j) := Option.some.inj (hspec.symm.trans hex)
      rw [hres]
      exact ⟨hinc, hlt⟩
    (⟨res.1, hvalid.1⟩, res.2.1, ⟨res.2.2, hvalid.2⟩)
  left_inv := fun ⟨T, s, j⟩ ↦ by
    have hn : n ∉ T.toTree.labels := fun hm ↦
      (lt_irrefl n) (List.mem_range.mp (T.2.2.mem_iff.mp hm))
    have hlt : j.val < T.toTree.leafCount := by rw [T.leafCount_toTree]; exact j.isLt
    have hinv : (T.inflateLeaf s j).toTree.extractMax n = some (T.toTree, s, j.val) :=
      SignedBinTree.extractMax_inflateLeaf s hn hlt
    dsimp only
    have hget : ((T.inflateLeaf s j).toTree.extractMax n).get
        (extractMax_isSome (T.inflateLeaf s j)) = (T.toTree, s, j.val) :=
      Option.some.inj ((Option.some_get _).trans hinv)
    simp only [hget]
    exact Prod.ext (ext rfl) (Prod.ext rfl (Fin.ext rfl))
  right_inv T := by
    dsimp only
    obtain ⟨t', s, j, hex, _, _, hinf⟩ := SignedBinTree.exists_extractMax_of_isIncTree T.2
    have hget : (T.toTree.extractMax n).get (extractMax_isSome T) = (t', s, j) :=
      Option.some.inj ((Option.some_get _).trans hex)
    simp only [hget]
    exact ext hinf

@[simp, grind =] theorem inflateLeafEquiv_apply {n : ℕ}
    (p : SignedIncBinTree n × Bool × Fin (n + 1)) :
    inflateLeafEquiv n p = p.1.inflateLeaf p.2.1 p.2.2 := rfl

/-- Computable `Fintype` instance on `SignedIncBinTree n`. -/
instance instFintype (n : ℕ) : Fintype (SignedIncBinTree n) :=
  match n with
  | 0 => Unique.fintype
  | n + 1 =>
    let _ := instFintype n
    Fintype.ofEquiv _ (inflateLeafEquiv n)

/-- Cardinality of `SignedIncBinTree n`: there are `2^n * n!` signed increasing binary trees
with `n` internal nodes (`n + 1` leaves). -/
@[simp] theorem card_signedIncBinTree (n : ℕ) :
    Fintype.card (SignedIncBinTree n) = 2 ^ n * n.factorial := by
  induction n with
  | zero => simp [Fintype.card_unique]
  | succ n ih =>
    rw [Fintype.card_congr (inflateLeafEquiv n).symm, Fintype.card_prod, Fintype.card_prod, ih,
      Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.factorial_succ]
    ring

/-- Every `SignedIncBinTree n` is nonempty. -/
instance instNonempty (n : ℕ) : Nonempty (SignedIncBinTree n) :=
  Fintype.card_pos_iff.mp (by rw [card_signedIncBinTree]; positivity)

/-- For `n + 1`, `SignedIncBinTree (n + 1)` has at least two elements. -/
instance instNontrivial (n : ℕ) : Nontrivial (SignedIncBinTree (n + 1)) :=
  Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_signedIncBinTree]
    have h1 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
    have h2 : 1 ≤ (n + 1).factorial := Nat.factorial_pos (n + 1)
    nlinarith)

/-- Join two signed increasing binary trees `T₁ : SignedIncBinTree m₁` and
`T₂ : SignedIncBinTree m₂` under a new root labeled `0` with decoration `s`. -/
def join {m₁ m₂ : ℕ} (s : Bool) (T₁ : SignedIncBinTree m₁) (T₂ : SignedIncBinTree m₂) :
    SignedIncBinTree (1 + m₁ + m₂) :=
  ⟨.node 0 s (T₁.toTree.mapLabels (· + 1)) (T₂.toTree.mapLabels (· + (1 + m₁))), by
    have h1 : (T₁.toTree.mapLabels (· + 1)).IsHeapOrdered :=
      SignedBinTree.isHeapOrdered_mapLabels (fun _ _ h ↦ by omega) T₁.2.1
    have h2 : (T₂.toTree.mapLabels (· + (1 + m₁))).IsHeapOrdered :=
      SignedBinTree.isHeapOrdered_mapLabels (fun _ _ h ↦ by omega) T₂.2.1
    refine ⟨⟨h1, h2, ?_, ?_⟩, ?_⟩
    · simp only [SignedBinTree.labels_mapLabels, List.mem_map]; rintro _ ⟨_, _, rfl⟩; omega
    · simp only [SignedBinTree.labels_mapLabels, List.mem_map]; rintro _ ⟨_, _, rfl⟩; omega
    · simp only [SignedBinTree.labels_node, SignedBinTree.labels_mapLabels]
      have hp1 : (T₁.toTree.labels.map (· + 1)).Perm ((List.range m₁).map (· + 1)) :=
        T₁.2.2.map _
      have hp2 : (T₂.toTree.labels.map (· + (1 + m₁))).Perm
          ((List.range m₂).map (· + (1 + m₁))) := T₂.2.2.map _
      have heq : List.range (1 + m₁ + m₂) =
          0 :: ((List.range m₁).map (· + 1) ++ (List.range m₂).map (· + (1 + m₁))) := by
        rw [show 1 + m₁ + m₂ = (m₁ + m₂) + 1 by omega, List.range_succ_eq_map,
          List.range_add, List.map_append, List.map_map]
        congr 1; congr 1
        exact List.map_congr_left fun x _ ↦ by dsimp; omega
      exact heq ▸ List.Perm.cons 0 (List.Perm.append hp1 hp2)⟩

@[simp, grind =] theorem toTree_join {m₁ m₂ : ℕ} (s : Bool) (T₁ : SignedIncBinTree m₁)
    (T₂ : SignedIncBinTree m₂) :
    (join s T₁ T₂).toTree =
      .node 0 s (T₁.toTree.mapLabels (· + 1)) (T₂.toTree.mapLabels (· + (1 + m₁))) := rfl

@[simp, grind =] theorem evalPerm_join {m₁ m₂ : ℕ} (s : Bool) (T₁ : SignedIncBinTree m₁)
    (T₂ : SignedIncBinTree m₂) :
    (join s T₁ T₂).evalPerm =
      if s then T₁.evalPerm.directSum T₂.evalPerm else T₁.evalPerm.skewSum T₂.evalPerm := by
  cases s <;> simp [evalPerm, join, toTree]

@[simp, grind =] theorem plusCount_join {m₁ m₂ : ℕ} (s : Bool) (T₁ : SignedIncBinTree m₁)
    (T₂ : SignedIncBinTree m₂) :
    (join s T₁ T₂).plusCount = (if s then 1 else 0) + T₁.plusCount + T₂.plusCount := by
  cases s <;> simp [plusCount, join, toTree]

@[simp, grind =] theorem minusCount_join {m₁ m₂ : ℕ} (s : Bool) (T₁ : SignedIncBinTree m₁)
    (T₂ : SignedIncBinTree m₂) :
    (join s T₁ T₂).minusCount = (if s then 0 else 1) + T₁.minusCount + T₂.minusCount := by
  cases s <;> simp [minusCount, join, toTree]

end Basic

end SignedIncBinTree

namespace SignedBinTree

/-- Canonical relabeling of any raw signed binary tree `t` into a `SignedIncBinTree` of size
`t.internalCount`, preserving `evalPerm`, `plusCount`, and `minusCount`. -/
def toIncTree : (t : SignedBinTree) → SignedIncBinTree t.internalCount
  | .leaf => SignedIncBinTree.leaf
  | .node _ s l r =>
    (l.toIncTree.join s r.toIncTree).cast (internalCount_node _ s l r).symm

@[simp, grind =] theorem evalPerm_toIncTree (t : SignedBinTree) :
    t.toIncTree.evalPerm = t.evalPerm := by
  induction t with
  | leaf => rfl
  | node _ s l r ihl ihr =>
    dsimp only [toIncTree]
    rw [SignedIncBinTree.evalPerm_cast, SignedIncBinTree.evalPerm_join]
    cases s <;> simp [ihl, ihr]

@[simp, grind =] theorem plusCount_toIncTree (t : SignedBinTree) :
    t.toIncTree.plusCount = t.plusCount := by
  induction t with
  | leaf => rfl
  | node _ s l r ihl ihr =>
    dsimp only [toIncTree]
    rw [SignedIncBinTree.plusCount_cast, SignedIncBinTree.plusCount_join, ihl, ihr]; rfl

@[simp, grind =] theorem minusCount_toIncTree (t : SignedBinTree) :
    t.toIncTree.minusCount = t.minusCount := by
  induction t with
  | leaf => rfl
  | node _ s l r ihl ihr =>
    dsimp only [toIncTree]
    rw [SignedIncBinTree.minusCount_cast, SignedIncBinTree.minusCount_join, ihl, ihr]; rfl

@[simp, grind =] theorem toTree_toIncTree_leaf : leaf.toIncTree.toTree = .leaf := rfl

/-- Unfolding of `toIncTree` on an internal node. -/
theorem toTree_toIncTree_node (lab : ℕ) (s : Bool) (l r : SignedBinTree) :
    (node lab s l r).toIncTree.toTree =
      .node 0 s (l.toIncTree.toTree.mapLabels (· + 1))
        (r.toIncTree.toTree.mapLabels (· + (1 + l.internalCount))) := rfl

end SignedBinTree

namespace PatternPerm

section Decomposition

private lemma directSum_split_of_forall_lt {π : PatternPerm} {m : ℕ} (hm0 : 0 < m)
    (hm : m < π.size) (h : ∀ j : Fin π.size, j.val < m → (π.perm j).val < m) :
    ∃ σ τ : PatternPerm, σ.size < π.size ∧ τ.size < π.size ∧ σ.directSum τ = π := by
  have hge : ∀ k : Fin π.size, m ≤ k.val → m ≤ (π.perm k).val := by
    intro k hk
    by_contra! hlt
    let S : Finset (Fin π.size) := Finset.univ.filter (·.val < m)
    have himg : S.image π.perm = S := Finset.eq_of_subset_of_card_le
      (fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j (Finset.mem_filter.mp hj).2⟩)
      (by rw [Finset.card_image_of_injective _ π.perm.injective])
    have hmem : π.perm k ∈ S.image π.perm :=
      himg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjk⟩
    have := congrArg Fin.val (π.perm.injective hjk)
    have := (Finset.mem_filter.mp hj).2
    omega
  have hsymm_lt : ∀ v : Fin m, (π.perm.symm ⟨v.val, by omega⟩).val < m := by
    intro v; by_contra! hmle
    have := hge _ hmle; simp only [Equiv.apply_symm_apply] at this
    have := v.isLt; omega
  have hsymm_ge : ∀ w : Fin (π.size - m), m ≤ (π.perm.symm ⟨m + w.val, by omega⟩).val := by
    intro w; by_contra! hmlt
    have := h _ hmlt; simp only [Equiv.apply_symm_apply] at this; omega
  let σ : PatternPerm := ofPerm hm0
    { toFun := fun i ↦ ⟨(π.perm ⟨i.val, by omega⟩).val, h _ i.isLt⟩
      invFun := fun v ↦ ⟨(π.perm.symm ⟨v.val, by omega⟩).val, hsymm_lt v⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        exact congrArg Fin.val
          ((congrArg π.perm.symm (Fin.ext rfl)).trans (π.perm.symm_apply_apply _))
      right_inv := fun v ↦ Fin.ext <| by
        dsimp only
        exact congrArg Fin.val
          ((congrArg π.perm (Fin.ext rfl)).trans (π.perm.apply_symm_apply _)) }
  let τ : PatternPerm := ofPerm (by omega : 0 < π.size - m)
    { toFun := fun j ↦ ⟨(π.perm ⟨m + j.val, by omega⟩).val - m, by
        have := (π.perm ⟨m + j.val, by omega⟩).isLt; omega⟩
      invFun := fun w ↦ ⟨(π.perm.symm ⟨m + w.val, by omega⟩).val - m, by
        have := (π.perm.symm ⟨m + w.val, by omega⟩).isLt; omega⟩
      left_inv := fun j ↦ Fin.ext <| by
        have := hge ⟨m + j.val, by omega⟩ (by dsimp; omega)
        have heq : (⟨m + ((π.perm ⟨m + j.val, by omega⟩).val - m),
            by have := (π.perm ⟨m + j.val, by omega⟩).isLt; omega⟩ : Fin π.size) =
            π.perm ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [heq, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun w ↦ Fin.ext <| by
        have := hsymm_ge w
        have heq : (⟨m + ((π.perm.symm ⟨m + w.val, by omega⟩).val - m),
            by have := (π.perm.symm ⟨m + w.val, by omega⟩).isLt; omega⟩ : Fin π.size) =
            π.perm.symm ⟨m + w.val, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [heq, Equiv.apply_symm_apply]; dsimp; omega }
  refine ⟨σ, τ, by dsimp [σ]; omega, by dsimp [τ]; omega, ?_⟩
  have hsz : (σ.directSum τ).size = π.size := by dsimp [σ, τ]; omega
  refine eq_of_size_eq hsz fun x ↦ ?_
  have hσ : σ.size = m := rfl
  rw [val_perm_directSum]
  by_cases hx : x.val < σ.size
  · rw [dite_eq_left hx]
    change (π.perm ⟨x.val, by omega⟩).val = (π.perm (x.cast hsz)).val
    exact congrArg (fun t : Fin π.size ↦ (π.perm t).val) (Fin.ext rfl)
  · rw [dite_eq_right hx]
    have hxm : x.val < π.size := Nat.lt_of_lt_of_eq x.isLt hsz
    have hge' := hge (x.cast hsz) (by simp only [Fin.val_cast]; omega)
    have heq : (⟨m + (x.val - σ.size), by omega⟩ : Fin π.size) = x.cast hsz :=
      Fin.ext (by simp only [Fin.val_cast, hσ]; omega)
    change σ.size + ((π.perm ⟨m + (x.val - σ.size), by omega⟩).val - m) =
      (π.perm (x.cast hsz)).val
    rw [heq, hσ]; omega

private lemma directSum_split_of_head_lt_last {π : PatternPerm} (h2413 : π.Avoids perm2413)
    (hsz : 1 < π.size) (hhl : π.perm ⟨0, π.size_pos⟩ < π.perm ⟨π.size - 1, by omega⟩) :
    ∃ σ τ : PatternPerm, σ.size < π.size ∧ τ.size < π.size ∧ σ.directSum τ = π := by
  let p₀ : Fin π.size := ⟨0, π.size_pos⟩
  let S : Finset (Fin π.size) := Finset.univ.filter (fun j ↦ π.perm j < π.perm p₀)
  by_cases hS : S.Nonempty
  · let rFin : Fin π.size := S.max' hS
    let r : ℕ := rFin.val
    have hr_mem : rFin ∈ S := S.max'_mem hS
    have hr_val : π.perm rFin < π.perm p₀ := (Finset.mem_filter.mp hr_mem).2
    have hr_pos : 0 < r := by
      by_contra h0
      have : rFin = p₀ := Fin.ext (by dsimp [r, p₀] at *; omega)
      exact lt_irrefl _ (this ▸ hr_val)
    have hr_lt : r + 1 < π.size := by
      have hr_isLt := rFin.isLt
      by_contra hge
      have : rFin = ⟨π.size - 1, by omega⟩ := Fin.ext (by dsimp [r] at *; omega)
      exact lt_asymm hhl (this ▸ hr_val)
    have hgt0 : ∀ k : Fin π.size, r < k.val → π.perm p₀ < π.perm k := by
      intro k hk
      have hk_not : k ∉ S := fun hm ↦ not_le_of_gt (show rFin < k from hk) (S.le_max' k hm)
      have hle : π.perm p₀ ≤ π.perm k := not_lt.mp (fun h ↦ hk_not (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
      exact lt_of_le_of_ne hle fun he ↦ by
        have := congrArg Fin.val (π.perm.injective he); dsimp [p₀] at this; omega
    have hblock : ∀ j k : Fin π.size, j.val ≤ r → r < k.val → π.perm j < π.perm k := by
      intro j k hj hk
      by_contra! hle
      have hkj : π.perm k < π.perm j := lt_of_le_of_ne hle fun he ↦ by
        have := congrArg Fin.val (π.perm.injective he); omega
      have h0k := hgt0 k hk
      have h0j : π.perm p₀ < π.perm j := h0k.trans hkj
      have hj_pos : p₀ < j := by
        refine lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) fun he ↦ ?_
        rw [← he] at h0j; exact lt_irrefl _ h0j
      have hj_lt_r : j < rFin := lt_of_le_of_ne (Fin.le_def.mpr hj) fun he ↦
        lt_asymm (he ▸ hr_val) h0j
      exact (avoids_perm2413_iff π).mp h2413 p₀ j rFin k hj_pos hj_lt_r hk ⟨hr_val, h0k, hkj⟩
    have hcard_ge : ∀ m ≤ π.size,
        (Finset.univ.filter fun x : Fin π.size ↦ m ≤ x.val).card = π.size - m := fun m hm ↦ by
      rw [← Fintype.card_fin (π.size - m), ← Finset.card_univ]; symm
      refine Finset.card_bij
        (fun (i : Fin (π.size - m)) _ ↦ (⟨m + i.val, by omega⟩ : Fin π.size))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
        (fun _ _ _ _ he ↦ Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega))
        (fun x hx ↦ ⟨⟨x.val - m, by
            have := x.isLt; have hmx : m ≤ x.val := (Finset.mem_filter.mp hx).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by
            have hmx : m ≤ x.val := (Finset.mem_filter.mp hx).2
            change m + (x.val - m) = x.val; omega)⟩)
    have hall : ∀ j : Fin π.size, j.val < r + 1 → (π.perm j).val < r + 1 := by
      intro j hj
      by_contra! hge
      let B : Finset (Fin π.size) := Finset.univ.filter fun k ↦ r + 1 ≤ k.val
      let C : Finset (Fin π.size) := Finset.univ.filter fun v ↦ (π.perm j).val + 1 ≤ v.val
      have hsub : B.image π.perm ⊆ C := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hblock j k (by omega) (Finset.mem_filter.mp hk).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ π.perm.injective, hcard_ge (r + 1) (by omega),
        hcard_ge ((π.perm j).val + 1) (by have := (π.perm j).isLt; omega)] at hle
      omega
    exact directSum_split_of_forall_lt (by omega) hr_lt hall
  · have hmin : (π.perm p₀).val = 0 := by
      have hle : ∀ j : Fin π.size, π.perm p₀ ≤ π.perm j := fun j ↦
        not_lt.mp fun h ↦ hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      have h0 := hle (π.perm.symm p₀)
      rw [Equiv.apply_symm_apply] at h0
      exact Nat.eq_zero_of_le_zero h0
    refine directSum_split_of_forall_lt Nat.zero_lt_one hsz fun j hj ↦ ?_
    have hj0 : j = p₀ := Fin.ext (by dsimp [p₀]; omega)
    rw [hj0, hmin]; decide

/-- Every separable permutation of size `> 1` decomposes as a direct sum or a skew sum of two
strictly smaller permutations. -/
theorem exists_directSum_or_skewSum_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) (hsz : 1 < π.size) :
    (∃ σ τ : PatternPerm, σ.size < π.size ∧ τ.size < π.size ∧ σ.directSum τ = π) ∨
    (∃ σ τ : PatternPerm, σ.size < π.size ∧ τ.size < π.size ∧ σ.skewSum τ = π) := by
  have hne : (⟨0, π.size_pos⟩ : Fin π.size) ≠ ⟨π.size - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rcases lt_or_gt_of_ne (π.perm.injective.ne hne) with hlt | hgt
  · exact Or.inl (directSum_split_of_head_lt_last hsep.1 hsz hlt)
  · have h0 : π.complement.perm ⟨0, π.complement.size_pos⟩ = (π.perm ⟨0, π.size_pos⟩).rev :=
      perm_complement_apply π ⟨0, π.size_pos⟩
    have hlast : π.complement.perm ⟨π.complement.size - 1, by rw [size_complement]; omega⟩ =
        (π.perm ⟨π.size - 1, by omega⟩).rev := perm_complement_apply π ⟨π.size - 1, by omega⟩
    have hcomp_lt : π.complement.perm ⟨0, π.complement.size_pos⟩ <
        π.complement.perm ⟨π.complement.size - 1, by rw [size_complement]; omega⟩ := by
      rw [Fin.lt_def, h0, hlast, Fin.val_rev, Fin.val_rev]
      have h1 := (π.perm ⟨0, π.size_pos⟩).isLt
      have h2 := (π.perm ⟨π.size - 1, by omega⟩).isLt
      have hgtv : (π.perm ⟨π.size - 1, by omega⟩).val < (π.perm ⟨0, π.size_pos⟩).val := hgt
      omega
    obtain ⟨σ, τ, hσ, hτ, heq⟩ := directSum_split_of_head_lt_last
      ((isSeparablePerm_complement_iff π).mpr hsep).1 (by rw [size_complement]; exact hsz) hcomp_lt
    refine Or.inr ⟨σ.complement, τ.complement, by simpa using hσ, by simpa using hτ, ?_⟩
    rw [skewSum_eq_complement_directSum, complement_complement, complement_complement, heq,
      complement_complement]

end Decomposition

section SeparableTrees

/-- Every separable permutation arises as `T.evalPerm` for some signed increasing binary tree
`T : SignedIncBinTree (π.size - 1)`. -/
theorem exists_signedIncBinTree_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) :
    ∃ T : SignedIncBinTree (π.size - 1), T.evalPerm = π := by
  induction hn : π.size using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    by_cases h1 : π.size = 1
    · refine ⟨SignedIncBinTree.leaf.cast (by omega), ?_⟩
      rw [SignedIncBinTree.evalPerm_cast, SignedIncBinTree.evalPerm_leaf]
      exact (eq_perm1_of_size_eq_one h1).symm
    · have hsz : 1 < π.size := by have := π.size_pos; omega
      rcases exists_directSum_or_skewSum_of_isSeparablePerm hsep hsz with
        ⟨σ, τ, hσlt, hτlt, rfl⟩ | ⟨σ, τ, hσlt, hτlt, rfl⟩
      · obtain ⟨hσs, hτs⟩ := (isSeparablePerm_directSum_iff σ τ).mp hsep
        obtain ⟨T₁, hT₁⟩ := ih σ.size (hn ▸ hσlt) hσs rfl
        obtain ⟨T₂, hT₂⟩ := ih τ.size (hn ▸ hτlt) hτs rfl
        have hcast : 1 + (σ.size - 1) + (τ.size - 1) = n - 1 := by
          rw [← hn]; have := σ.size_pos; have := τ.size_pos; simp; omega
        refine ⟨(T₁.join true T₂).cast hcast, ?_⟩
        rw [SignedIncBinTree.evalPerm_cast, SignedIncBinTree.evalPerm_join, ite_eq_left rfl,
          hT₁, hT₂]
      · obtain ⟨hσs, hτs⟩ := (isSeparablePerm_skewSum_iff σ τ).mp hsep
        obtain ⟨T₁, hT₁⟩ := ih σ.size (hn ▸ hσlt) hσs rfl
        obtain ⟨T₂, hT₂⟩ := ih τ.size (hn ▸ hτlt) hτs rfl
        have hcast : 1 + (σ.size - 1) + (τ.size - 1) = n - 1 := by
          rw [← hn]; have := σ.size_pos; have := τ.size_pos; simp; omega
        refine ⟨(T₁.join false T₂).cast hcast, ?_⟩
        rw [SignedIncBinTree.evalPerm_cast, SignedIncBinTree.evalPerm_join,
          ite_eq_right Bool.false_ne_true, hT₁, hT₂]

/-- The number of signed increasing binary trees evaluating to `π`. -/
def incBinTreeCount (π : PatternPerm) : ℕ :=
  (Finset.univ.filter fun T : SignedIncBinTree (π.size - 1) ↦ T.evalPerm = π).card

theorem incBinTreeCount_def (π : PatternPerm) :
    π.incBinTreeCount =
      (Finset.univ.filter fun T : SignedIncBinTree (π.size - 1) ↦ T.evalPerm = π).card := rfl

/-- Rewrite `π.incBinTreeCount` over `SignedIncBinTree n` when `π.size = n + 1`. -/
theorem incBinTreeCount_eq_card_filter_of_size_eq {n : ℕ} {π : PatternPerm}
    (h : π.size = n + 1) :
    π.incBinTreeCount =
      (Finset.univ.filter fun T : SignedIncBinTree n ↦ T.evalPerm = π).card := by
  have h1 : π.size - 1 = n := by omega
  refine Finset.card_nbij' (SignedIncBinTree.cast h1) (SignedIncBinTree.cast h1.symm)
    (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩)
    (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩)
    (fun _ _ ↦ SignedIncBinTree.ext rfl) (fun _ _ ↦ SignedIncBinTree.ext rfl)

/-- A permutation has at least one signed increasing binary tree if and only if it is separable. -/
theorem incBinTreeCount_pos_iff_isSeparablePerm (π : PatternPerm) :
    0 < π.incBinTreeCount ↔ π.IsSeparablePerm := by
  rw [incBinTreeCount_def, Finset.card_pos]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨T, hT⟩
    rw [← (Finset.mem_filter.mp hT).2]
    exact T.isSeparablePerm_evalPerm
  · obtain ⟨T, hT⟩ := exists_signedIncBinTree_of_isSeparablePerm h
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩

/-- Total number of signed increasing binary trees summed over all permutations of size `n + 1`
equals `2^n * n!`. -/
theorem sum_incBinTreeCount (n : ℕ) :
    ∑ π ∈ permsOfSize (n + 1), π.incBinTreeCount = 2 ^ n * n.factorial := by
  rw [Finset.sum_congr rfl fun π hπ ↦
      incBinTreeCount_eq_card_filter_of_size_eq (mem_permsOfSize.mp hπ),
    ← Finset.card_eq_sum_card_fiberwise (f := SignedIncBinTree.evalPerm)
      (s := (Finset.univ : Finset (SignedIncBinTree n)))
      (t := permsOfSize (n + 1)) fun T _ ↦ mem_permsOfSize.mpr T.size_evalPerm]
  exact SignedIncBinTree.card_signedIncBinTree n

end SeparableTrees

end PatternPerm
