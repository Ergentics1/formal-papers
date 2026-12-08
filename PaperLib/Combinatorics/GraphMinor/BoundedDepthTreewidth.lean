module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bounded-Depth Treewidth and Rooted Path-Union Tree Decompositions

This module develops bounded-depth tree decompositions on canonical `SimpleGraph` carriers across
arbitrary and finite vertex types, refining Robertson and Seymour's treewidth with a simultaneous
root-to-node bag-union bound (related to treedepth in the sense of Nešetřil and Ossona de
Mendez):

1. **Finite-tree leaf and ancestor helpers**:
   - `SimpleGraph.IsTree.exists_leaf_mem_sector`: every vertex `t` in a finite rooted tree
     `(T, r)` has a leaf descendant `ℓ` (`hT.children r ℓ = ∅`).
   - `SimpleGraph.IsTree.finite_ancestorSet`: root-to-node ancestor sets are finite in any rooted
     tree, without assuming global finiteness of the tree index type.
2. **Bounded-depth tree decompositions (`SimpleGraph.IsTreeDecompositionOfDepthLe`)**:
   - Rooted tree decompositions `(T, r, X)` whose bags are finite of cardinality at most `k` and
     whose root-to-node bag unions `⋃ s ∈ {s | hT.IsAncestor r s t}, X s` have cardinality at most
     `q`.
   - Includes finiteness of path unions on arbitrary trees, bag capping by depth `q`, width/depth
     monotonicity, spanning-subgraph antitonicity, comparison with `IsTreeDecompositionOfWidthLe`,
     transport along tree isomorphisms, and the finite-tree reduction of the path-union bound to
     leaves (`ncard_path_le_of_leaf`, `of_isTreeDecomposition`).
3. **Bounded-depth treewidth (`SimpleGraph.HasBoundedDepthTreewidth`)**:
   - Existence of a `(k, q)`-bounded-depth tree decomposition on a finite tree `Fin n`,
     equivalence with arbitrary `[Finite I]` trees, isomorphism invariance, `HasTreewidthLe`
     bridge (`hasTreewidthLe_of_hasBoundedDepthTreewidth` and
     `hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth`), and finiteness bound
     `hasBoundedDepthTreewidth_natCard`.
4. **Degenerate, boundary characterizations, and witnesses**:
   - Exact characterizations of `k = 0` or `q = 0` (`IsEmpty V`) and `k = 1` or `q = 1` (`G = ⊥`
     for finite graphs).
   - Tight witnesses on `pathGraph 3` (`(2, 2)` positive and `(1, 2)`, `(2, 1)` obstructions) and
     `completeGraph (Fin 3)` (`(3, 3)` positive and `(2, 3)`, `(3, 2)` obstructions).

## Main declarations

* `SimpleGraph.IsTree.exists_leaf_mem_sector`, `SimpleGraph.IsTree.finite_ancestorSet`.
* `SimpleGraph.IsTreeDecompositionOfDepthLe`, `SimpleGraph.isTreeDecompositionOfDepthLe_def`,
  `SimpleGraph.isTreeDecompositionOfDepthLe_iff`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.finite_pathUnion`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.ncard_bag_le_depth`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.isTreeDecompositionOfWidthLe`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.comap_treeIso`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.ncard_path_le_of_leaf`,
  `SimpleGraph.IsTreeDecompositionOfDepthLe.of_isTreeDecomposition`,
  `SimpleGraph.IsTreeDecomposition.exists_isTreeDecompositionOfDepthLe`.
* `SimpleGraph.HasBoundedDepthTreewidth`, `SimpleGraph.hasBoundedDepthTreewidth_def`,
  `SimpleGraph.hasBoundedDepthTreewidth_iff`, `SimpleGraph.HasBoundedDepthTreewidth.of_finite`,
  `SimpleGraph.hasBoundedDepthTreewidth_iff_exists_finite`,
  `SimpleGraph.HasBoundedDepthTreewidth.isBoundedDepth_of_finite`,
  `SimpleGraph.Iso.hasBoundedDepthTreewidth_iff`,
  `SimpleGraph.hasTreewidthLe_of_hasBoundedDepthTreewidth`,
  `SimpleGraph.hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth`,
  `SimpleGraph.hasBoundedDepthTreewidth_natCard`.
* `SimpleGraph.hasBoundedDepthTreewidth_of_isEmpty`,
  `SimpleGraph.hasBoundedDepthTreewidth_empty_iff`,
  `SimpleGraph.hasBoundedDepthTreewidth_zero_left_iff`,
  `SimpleGraph.hasBoundedDepthTreewidth_zero_right_iff`,
  `SimpleGraph.hasBoundedDepthTreewidth_of_eq_bot`,
  `SimpleGraph.eq_bot_of_hasBoundedDepthTreewidth_one_left`,
  `SimpleGraph.eq_bot_of_hasBoundedDepthTreewidth_one_right`,
  `SimpleGraph.hasBoundedDepthTreewidth_one_left_iff`,
  `SimpleGraph.hasBoundedDepthTreewidth_one_right_iff`.
* `SimpleGraph.hasBoundedDepthTreewidth_pathGraph_three`,
  `SimpleGraph.not_hasBoundedDepthTreewidth_pathGraph_three_one_left`,
  `SimpleGraph.not_hasBoundedDepthTreewidth_pathGraph_three_one_right`,
  `SimpleGraph.not_hasBoundedDepthTreewidth_completeGraph_fin3_two`,
  `SimpleGraph.not_hasBoundedDepthTreewidth_completeGraph_fin3_depth_two`,
  `SimpleGraph.hasBoundedDepthTreewidth_completeGraph_fin3_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Finite-Tree Leaf and Ancestor Helpers -/

section FiniteTreeHelpers

variable {V W I J : Type*}

/-- In a finite rooted tree `(T, r)`, every vertex `t` has a descendant `ℓ` with no children. -/
theorem IsTree.exists_leaf_mem_sector [Finite I] {T : SimpleGraph I} (hT : T.IsTree)
    (r t : I) : ∃ ℓ : I, hT.children r ℓ = ∅ ∧ hT.IsAncestor r t ℓ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ.filter fun ℓ ↦ hT.IsAncestor r t ℓ
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hT.isAncestor_refl r t⟩
  obtain ⟨ℓ, hℓS, hℓmax⟩ := S.exists_max_image (T.vertexLength r) ⟨t, htS⟩
  have hℓanc : hT.IsAncestor r t ℓ := (Finset.mem_filter.mp hℓS).2
  refine ⟨ℓ, ?_, hℓanc⟩
  ext c
  simp only [Set.mem_empty_iff_false, iff_false, IsTree.mem_children_iff]
  intro hc
  have hcS : c ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, hT.isAncestor_trans hℓanc hc.isAncestor⟩
  have hle := hℓmax c hcS
  have hlen := hc.vertexLength_eq
  omega

/-- In any rooted tree `(T, r)`, the set of ancestors of any vertex `t` is finite (even when `I`
is infinite). -/
theorem IsTree.finite_ancestorSet {T : SimpleGraph I} (hT : T.IsTree) (r t : I) :
    {s : I | hT.IsAncestor r s t}.Finite := by
  classical
  have heq : {s : I | hT.IsAncestor r s t} = (hT.ancestorFinset r t : Set I) := by
    ext s
    simp [IsTree.mem_ancestorFinset_iff]
  rw [heq]
  exact (hT.ancestorFinset r t).finite_toSet

private lemma isAncestor_comap_iso {T : SimpleGraph I} {T' : SimpleGraph J} (hT : T.IsTree)
    (e : T' ≃g T) (r : I) (s' t' : J) :
    (e.isTree_iff.mpr hT).IsAncestor (e.symm r) s' t' ↔ hT.IsAncestor r (e s') (e t') := by
  let hT' := e.isTree_iff.mpr hT
  let p' := hT'.uniquePath (e.symm r) t'
  have hp'_path : ((p'.map (e : T' →g T)).copy (e.apply_symm_apply r) rfl).IsPath :=
    (Walk.isPath_copy _ _ _).mpr
      ((hT'.uniquePath_isPath (e.symm r) t').map (f := (e : T' →g T)) e.injective)
  have hpath_eq :
      (p'.map (e : T' →g T)).copy (e.apply_symm_apply r) rfl = hT.uniquePath r (e t') :=
    hT.uniquePath_eq_of_isPath hp'_path
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hpath_eq, Walk.support_copy,
    Walk.support_map, List.mem_map]
  exact ⟨fun hs ↦ ⟨s', hs, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ e.injective hxe ▸ hx⟩

end FiniteTreeHelpers

/-! ### 2. Bounded-Depth Tree Decompositions -/

section BoundedDepthTreeDecomposition

variable {V W I J : Type*}

/-- `(T, r, X)` is a *`(k, q)`-bounded-depth tree decomposition* of `G` if `(T, X)` is a tree
decomposition of `G`, every bag `X t` is finite with `(X t).ncard ≤ k`, and every root-to-node
bag union `⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s` has cardinality at most `q`. -/
def IsTreeDecompositionOfDepthLe (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (X : I → Set V) (k q : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
    (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q)

/-- Definitional expansion of `SimpleGraph.IsTreeDecompositionOfDepthLe`. -/
lemma isTreeDecompositionOfDepthLe_def (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (X : I → Set V) (k q : ℕ) :
    G.IsTreeDecompositionOfDepthLe hT r X k q =
      (G.IsTreeDecomposition T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
        (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q)) := (rfl)

/-- Characterization of `SimpleGraph.IsTreeDecompositionOfDepthLe` by tree decomposition, finite
bounded-cardinality bags, and bounded root-to-node path unions. -/
@[simp, grind =]
lemma isTreeDecompositionOfDepthLe_iff {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree}
    {r : I} {X : I → Set V} {k q : ℕ} :
    G.IsTreeDecompositionOfDepthLe hT r X k q ↔
      G.IsTreeDecomposition T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
        (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q) := Iff.rfl

/-- Underlying `SimpleGraph.IsTreeDecomposition` of a bounded-depth tree decomposition. -/
theorem IsTreeDecompositionOfDepthLe.isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) : G.IsTreeDecomposition T X :=
  h.1

/-- Every bag of a bounded-depth tree decomposition is finite. -/
theorem IsTreeDecompositionOfDepthLe.finite_bag {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (t : I) : (X t).Finite :=
  (h.2.1 t).1

/-- Every bag of a `(k, q)`-bounded-depth tree decomposition has cardinality at most `k`. -/
theorem IsTreeDecompositionOfDepthLe.ncard_bag_le {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (t : I) : (X t).ncard ≤ k :=
  (h.2.1 t).2

/-- Every root-to-node bag union in a bounded-depth tree decomposition is finite (even without
`[Finite I]`, since `hT.ancestorFinset r t` is finite). -/
theorem IsTreeDecompositionOfDepthLe.finite_pathUnion {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (t : I) :
    (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).Finite :=
  (hT.finite_ancestorSet r t).biUnion fun s _ ↦ h.finite_bag s

/-- Every root-to-node bag union in a `(k, q)`-bounded-depth tree decomposition has cardinality at
most `q`. -/
theorem IsTreeDecompositionOfDepthLe.ncard_path_le {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (t : I) :
    (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q :=
  h.2.2 t

/-- Every bag in a `(k, q)`-bounded-depth tree decomposition has cardinality at most `q`. -/
theorem IsTreeDecompositionOfDepthLe.ncard_bag_le_depth {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (t : I) : (X t).ncard ≤ q :=
  (Set.ncard_le_ncard (Set.subset_biUnion_of_mem (hT.isAncestor_refl r t))
    (h.finite_pathUnion t)).trans (h.ncard_path_le t)

/-- A `(k, q)`-bounded-depth tree decomposition is also a `(min k q, q)`-bounded-depth tree
decomposition. -/
theorem IsTreeDecompositionOfDepthLe.le_min_width_depth {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) :
    G.IsTreeDecompositionOfDepthLe hT r X (min k q) q :=
  ⟨h.isTreeDecomposition,
    fun t ↦ ⟨h.finite_bag t, le_min (h.ncard_bag_le t) (h.ncard_bag_le_depth t)⟩,
    h.ncard_path_le⟩

/-- Width monotonicity of `SimpleGraph.IsTreeDecompositionOfDepthLe`. -/
theorem IsTreeDecompositionOfDepthLe.mono_width {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q k' : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (hkk' : k ≤ k') :
    G.IsTreeDecompositionOfDepthLe hT r X k' q :=
  ⟨h.isTreeDecomposition, fun t ↦ ⟨h.finite_bag t, (h.ncard_bag_le t).trans hkk'⟩,
    h.ncard_path_le⟩

/-- Depth monotonicity of `SimpleGraph.IsTreeDecompositionOfDepthLe`. -/
theorem IsTreeDecompositionOfDepthLe.mono_depth {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q q' : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (hqq' : q ≤ q') :
    G.IsTreeDecompositionOfDepthLe hT r X k q' :=
  ⟨h.isTreeDecomposition, fun t ↦ ⟨h.finite_bag t, h.ncard_bag_le t⟩,
    fun t ↦ (h.ncard_path_le t).trans hqq'⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsTreeDecompositionOfDepthLe`. -/
theorem IsTreeDecompositionOfDepthLe.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.IsTreeDecompositionOfDepthLe hT r X k q) :
    G₁.IsTreeDecompositionOfDepthLe hT r X k q :=
  ⟨h.isTreeDecomposition.anti hle, h.2.1, h.2.2⟩

/-- When `1 ≤ k`, a `(k, q)`-bounded-depth tree decomposition has treewidth-style width at most
`k - 1`. -/
theorem IsTreeDecompositionOfDepthLe.isTreeDecompositionOfWidthLe {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ} (hk : 1 ≤ k)
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) :
    G.IsTreeDecompositionOfWidthLe T X (k - 1) :=
  ⟨h.isTreeDecomposition, fun t ↦ ⟨h.finite_bag t, (h.ncard_bag_le t).trans (by omega)⟩⟩

/-- Transporting a bounded-depth tree decomposition along a tree isomorphism `e : T' ≃g T` with
root `e.symm r`. -/
theorem IsTreeDecompositionOfDepthLe.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) (e : T' ≃g T) :
    G.IsTreeDecompositionOfDepthLe (e.isTree_iff.mpr hT) (e.symm r) (X ∘ e) k q := by
  refine ⟨h.isTreeDecomposition.comap_treeIso e, fun t' ↦ h.2.1 (e t'), fun t' ↦ ?_⟩
  have hEq :
      (⋃ s' ∈ {s' : J | (e.isTree_iff.mpr hT).IsAncestor (e.symm r) s' t'}, (X ∘ e) s') =
        ⋃ s ∈ {s : I | hT.IsAncestor r s (e t')}, X s := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨s', hs', hv⟩
      exact ⟨e s', (isAncestor_comap_iso hT e r s' t').mp hs', hv⟩
    · rintro ⟨s, hs, hv⟩
      refine ⟨e.symm s, (isAncestor_comap_iso hT e r (e.symm s) t').mpr ?_, ?_⟩
      · rw [e.apply_symm_apply]; exact hs
      · rw [e.apply_symm_apply]; exact hv
  rw [hEq]
  exact h.ncard_path_le (e t')

/-- On a finite rooted tree `(T, r)`, bounding all root-to-node bag unions by `q` is equivalent to
bounding the root-to-leaf bag unions by `q`. -/
theorem IsTreeDecompositionOfDepthLe.ncard_path_le_of_leaf [Finite I] {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} (hfin : ∀ t : I, (X t).Finite) {q : ℕ} :
    (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q) ↔
      ∀ ℓ : I, hT.children r ℓ = ∅ →
        (⋃ s ∈ {s : I | hT.IsAncestor r s ℓ}, X s).ncard ≤ q := by
  refine ⟨fun h ℓ _ ↦ h ℓ, fun hleaf t ↦ ?_⟩
  obtain ⟨ℓ, hchildren, htℓ⟩ := hT.exists_leaf_mem_sector r t
  have hsub :
      (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s) ⊆
        ⋃ s ∈ {s : I | hT.IsAncestor r s ℓ}, X s :=
    Set.biUnion_subset_biUnion_left fun s hs ↦ hT.isAncestor_trans hs htℓ
  have hfinℓ : (⋃ s ∈ {s : I | hT.IsAncestor r s ℓ}, X s).Finite :=
    (hT.finite_ancestorSet r ℓ).biUnion fun s _ ↦ hfin s
  exact (Set.ncard_le_ncard hsub hfinℓ).trans (hleaf ℓ hchildren)

/-- Constructing an `IsTreeDecompositionOfDepthLe` from a finite-tree `IsTreeDecomposition`
given bag-size bounds and root-to-leaf path-union bounds. -/
theorem IsTreeDecompositionOfDepthLe.of_isTreeDecomposition [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I) {k q : ℕ}
    (hbags : ∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k)
    (hleaf : ∀ ℓ : I, hTD.isTree.children r ℓ = ∅ →
      (⋃ s ∈ {s : I | hTD.isTree.IsAncestor r s ℓ}, X s).ncard ≤ q) :
    G.IsTreeDecompositionOfDepthLe hTD.isTree r X k q :=
  ⟨hTD, hbags,
    (IsTreeDecompositionOfDepthLe.ncard_path_le_of_leaf (hT := hTD.isTree)
      fun t ↦ (hbags t).1).mpr hleaf⟩

/-- Every finite-tree `IsTreeDecomposition` with finite bags admits finite width and depth bounds
`k` and `q` from any chosen root `r`. -/
theorem IsTreeDecomposition.exists_isTreeDecompositionOfDepthLe [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (hfin : ∀ t : I, (X t).Finite) :
    ∃ k q : ℕ, G.IsTreeDecompositionOfDepthLe hTD.isTree r X k q := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  refine ⟨Finset.univ.sup fun t ↦ (X t).ncard,
    Finset.univ.sup fun t ↦ (⋃ s ∈ {s : I | hTD.isTree.IsAncestor r s t}, X s).ncard,
    hTD, fun t ↦ ⟨hfin t, Finset.le_sup (f := fun t ↦ (X t).ncard) (Finset.mem_univ t)⟩,
    fun t ↦ Finset.le_sup
      (f := fun t ↦ (⋃ s ∈ {s : I | hTD.isTree.IsAncestor r s t}, X s).ncard)
      (Finset.mem_univ t)⟩

end BoundedDepthTreeDecomposition

/-! ### 3. Bounded-Depth Treewidth and Relation to Treewidth -/

section HasBoundedDepthTreewidth

universe u w
variable {V : Type u} {W : Type*} {I : Type*}

/-- `G` *has `(k, q)`-bounded-depth treewidth* if it admits a `(k, q)`-bounded-depth tree
decomposition on some finite tree `Fin n`. -/
def HasBoundedDepthTreewidth (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
    G.IsTreeDecompositionOfDepthLe hT r X k q

/-- Definitional expansion of `SimpleGraph.HasBoundedDepthTreewidth`. -/
lemma hasBoundedDepthTreewidth_def (G : SimpleGraph V) (k q : ℕ) :
    G.HasBoundedDepthTreewidth k q =
      (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
        G.IsTreeDecompositionOfDepthLe hT r X k q) := (rfl)

/-- Characterization of `SimpleGraph.HasBoundedDepthTreewidth` as existence of a
`(k, q)`-bounded-depth tree decomposition on `Fin n`. -/
@[simp, grind =]
lemma hasBoundedDepthTreewidth_iff {G : SimpleGraph V} {k q : ℕ} :
    G.HasBoundedDepthTreewidth k q ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
        G.IsTreeDecompositionOfDepthLe hT r X k q := Iff.rfl

/-- Any `(k, q)`-bounded-depth tree decomposition indexed by `[Finite I]` witnesses
`G.HasBoundedDepthTreewidth k q`. -/
theorem HasBoundedDepthTreewidth.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ}
    (h : G.IsTreeDecompositionOfDepthLe hT r X k q) : G.HasBoundedDepthTreewidth k q := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card I, T.comap e, iso.isTree_iff.mpr hT, e.symm r, X ∘ e,
    h.comap_treeIso iso⟩

/-- Equivalence characterizing `G.HasBoundedDepthTreewidth k q` over arbitrary finite index types
`I : Type w`. -/
theorem hasBoundedDepthTreewidth_iff_exists_finite (G : SimpleGraph V) (k q : ℕ) :
    G.HasBoundedDepthTreewidth k q ↔
      ∃ (I : Type w) (_ : Finite I) (T : SimpleGraph I) (hT : T.IsTree) (r : I) (X : I → Set V),
        G.IsTreeDecompositionOfDepthLe hT r X k q := by
  refine ⟨fun ⟨n, T, hT, r, X, h⟩ ↦ ?_, fun ⟨_, _, _, _, _, _, h⟩ ↦ .of_finite h⟩
  let e : ULift.{w} (Fin n) ≃ Fin n := Equiv.ulift
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨ULift.{w} (Fin n), inferInstance, T.comap e, iso.isTree_iff.mpr hT, e.symm r, X ∘ e,
    h.comap_treeIso iso⟩

/-- Any finite-tree `IsTreeDecomposition` with finite bags yields some finite
`(k, q)`-bounded-depth treewidth witness for `G`. -/
theorem HasBoundedDepthTreewidth.isBoundedDepth_of_finite [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (hfin : ∀ t : I, (X t).Finite) : ∃ k q : ℕ, G.HasBoundedDepthTreewidth k q := by
  obtain ⟨k, q, h⟩ := hTD.exists_isTreeDecompositionOfDepthLe r hfin
  exact ⟨k, q, .of_finite h⟩

/-- Depth bound `q` automatically caps the bag-size parameter at `min k q`. -/
theorem HasBoundedDepthTreewidth.min_width_depth {G : SimpleGraph V} {k q : ℕ}
    (h : G.HasBoundedDepthTreewidth k q) : G.HasBoundedDepthTreewidth (min k q) q :=
  let ⟨n, T, hT, r, X, hTD⟩ := h
  ⟨n, T, hT, r, X, hTD.le_min_width_depth⟩

/-- Width monotonicity of `SimpleGraph.HasBoundedDepthTreewidth`. -/
theorem HasBoundedDepthTreewidth.mono_width {G : SimpleGraph V} {k q k' : ℕ}
    (h : G.HasBoundedDepthTreewidth k q) (hkk' : k ≤ k') : G.HasBoundedDepthTreewidth k' q :=
  let ⟨n, T, hT, r, X, hTD⟩ := h
  ⟨n, T, hT, r, X, hTD.mono_width hkk'⟩

/-- A graph of `(k, q)`-bounded-depth treewidth also has `(q, q)`-bounded-depth treewidth. -/
theorem HasBoundedDepthTreewidth.le_depth {G : SimpleGraph V} {k q : ℕ}
    (h : G.HasBoundedDepthTreewidth k q) : G.HasBoundedDepthTreewidth q q :=
  HasBoundedDepthTreewidth.mono_width h.min_width_depth (min_le_right k q)

/-- Depth monotonicity of `SimpleGraph.HasBoundedDepthTreewidth`. -/
theorem HasBoundedDepthTreewidth.mono_depth {G : SimpleGraph V} {k q q' : ℕ}
    (h : G.HasBoundedDepthTreewidth k q) (hqq' : q ≤ q') : G.HasBoundedDepthTreewidth k q' :=
  let ⟨n, T, hT, r, X, hTD⟩ := h
  ⟨n, T, hT, r, X, hTD.mono_depth hqq'⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasBoundedDepthTreewidth`. -/
theorem HasBoundedDepthTreewidth.anti {G₁ G₂ : SimpleGraph V} {k q : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasBoundedDepthTreewidth k q) : G₁.HasBoundedDepthTreewidth k q :=
  let ⟨n, T, hT, r, X, hTD⟩ := h
  ⟨n, T, hT, r, X, hTD.anti hle⟩

private lemma Iso.hasBoundedDepthTreewidth_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k q : ℕ} : G.HasBoundedDepthTreewidth k q → H.HasBoundedDepthTreewidth k q := by
  rintro ⟨n, T, hT, r, X, hTD, hbags, hpath⟩
  refine ⟨n, T, hT, r, fun t ↦ e '' X t, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {t : Fin n | w ∈ e '' X t} = {t : Fin n | e.symm w ∈ X t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    change (T.induce {t : Fin n | w ∈ e '' X t}).Preconnected
    rw [hset]
    exact hTD.preconnected_fiber (e.symm w)
  · exact ⟨(hbags t).1.image e, (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags t).2⟩
  · have himg :
        (⋃ s ∈ {s : Fin n | hT.IsAncestor r s t}, e '' X s) =
          e '' ⋃ s ∈ {s : Fin n | hT.IsAncestor r s t}, X s := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨fun ⟨s, hs, x, hx, hwx⟩ ↦ ⟨x, ⟨s, hs, hx⟩, hwx⟩,
        fun ⟨x, ⟨s, hs, hx⟩, hwx⟩ ↦ ⟨s, hs, x, hx, hwx⟩⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact hpath t

/-- Graph isomorphism invariance of `SimpleGraph.HasBoundedDepthTreewidth`. -/
theorem Iso.hasBoundedDepthTreewidth_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k q : ℕ} : G.HasBoundedDepthTreewidth k q ↔ H.HasBoundedDepthTreewidth k q :=
  ⟨e.hasBoundedDepthTreewidth_imp, e.symm.hasBoundedDepthTreewidth_imp⟩

/-- When `1 ≤ k`, `(k, q)`-bounded-depth treewidth implies treewidth at most `k - 1`. -/
theorem hasTreewidthLe_of_hasBoundedDepthTreewidth {G : SimpleGraph V} {k q : ℕ} (hk : 1 ≤ k)
    (h : G.HasBoundedDepthTreewidth k q) : G.HasTreewidthLe (k - 1) := by
  rcases h with ⟨n, T, _, _, X, hTD⟩
  exact ⟨n, T, X, hTD.isTreeDecompositionOfWidthLe hk⟩

/-- On any vertex type `V`, `G.HasTreewidthLe k` holds if and only if `G` admits a
`(k + 1, q)`-bounded-depth tree decomposition for some finite depth `q`. -/
theorem hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔ ∃ q : ℕ, G.HasBoundedDepthTreewidth (k + 1) q := by
  refine ⟨fun ⟨n, T, X, hTD, hbags⟩ ↦ ?_,
    fun ⟨q, h⟩ ↦ hasTreewidthLe_of_hasBoundedDepthTreewidth (by omega) h⟩
  obtain ⟨r⟩ := hTD.isTree.connected.nonempty
  obtain ⟨k', q, hbd⟩ := hTD.exists_isTreeDecompositionOfDepthLe r fun t ↦ (hbags t).1
  refine ⟨q, n, T, hTD.isTree, r, X, hTD, hbags, hbd.ncard_path_le⟩

/-- Every finite simple graph `G` has `(Nat.card V, Nat.card V)`-bounded-depth treewidth. -/
theorem hasBoundedDepthTreewidth_natCard [Finite V] (G : SimpleGraph V) :
    G.HasBoundedDepthTreewidth (Nat.card V) (Nat.card V) := by
  refine ⟨1, ⊥, IsTree.of_subsingleton, 0, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial,
    fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]⟩, fun _ ↦ ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by rw [Set.ncard_univ])

end HasBoundedDepthTreewidth

/-! ### 4. Degenerate and Unit-Bound Characterizations -/

section BoundaryCharacterizations

variable {V : Type*}

/-- Every graph on an empty vertex type has `(k, q)`-bounded-depth treewidth for all `k, q`. -/
theorem hasBoundedDepthTreewidth_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k q : ℕ) :
    G.HasBoundedDepthTreewidth k q := by
  refine ⟨1, ⊥, IsTree.of_subsingleton, 0, fun _ ↦ ∅, ?_, fun _ ↦ ⟨Set.finite_empty, by simp⟩,
    fun t ↦ ?_⟩
  · refine ⟨IsTree.of_subsingleton, ?_, fun u ↦ IsEmpty.elim ‹IsEmpty V› u,
      fun v ↦ IsEmpty.elim ‹IsEmpty V› v⟩
    ext v
    exact IsEmpty.elim ‹IsEmpty V› v
  · simp

/-- When `k = 0` or `q = 0`, `G.HasBoundedDepthTreewidth k q` holds if and only if `V` is
empty. -/
theorem hasBoundedDepthTreewidth_empty_iff {k q : ℕ} (hkq : k = 0 ∨ q = 0) (G : SimpleGraph V) :
    G.HasBoundedDepthTreewidth k q ↔ IsEmpty V := by
  refine ⟨fun ⟨n, T, hT, r, X, h⟩ ↦ ?_, fun _ ↦ hasBoundedDepthTreewidth_of_isEmpty G k q⟩
  refine isEmpty_iff.mpr fun v ↦ ?_
  obtain ⟨t, ht⟩ := h.isTreeDecomposition.exists_mem_of_vertex v
  rcases hkq with rfl | rfl
  · have hpos : 0 < (X t).ncard := (Set.ncard_pos (h.finite_bag t)).mpr ⟨v, ht⟩
    have hle := h.ncard_bag_le t
    omega
  · have hv : v ∈ ⋃ s ∈ {s : Fin n | hT.IsAncestor r s t}, X s :=
      Set.mem_biUnion (hT.isAncestor_refl r t) ht
    have hpos : 0 < (⋃ s ∈ {s : Fin n | hT.IsAncestor r s t}, X s).ncard :=
      (Set.ncard_pos (h.finite_pathUnion t)).mpr ⟨v, hv⟩
    have hle := h.ncard_path_le t
    omega

/-- `G.HasBoundedDepthTreewidth 0 k` holds if and only if `V` is empty. -/
theorem hasBoundedDepthTreewidth_zero_left_iff {k : ℕ} (G : SimpleGraph V) :
    G.HasBoundedDepthTreewidth 0 k ↔ IsEmpty V :=
  hasBoundedDepthTreewidth_empty_iff (.inl rfl) G

/-- `G.HasBoundedDepthTreewidth k 0` holds if and only if `V` is empty. -/
theorem hasBoundedDepthTreewidth_zero_right_iff {k : ℕ} (G : SimpleGraph V) :
    G.HasBoundedDepthTreewidth k 0 ↔ IsEmpty V :=
  hasBoundedDepthTreewidth_empty_iff (.inr rfl) G

private lemma eq_bot_of_hasTreewidthLe_zero {G : SimpleGraph V} (h : G.HasTreewidthLe 0) :
    G = ⊥ := by
  rcases h with ⟨_, _, X, hTD, hbags⟩
  refine eq_bot_iff.mpr fun u v hadj ↦ ?_
  obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj
  have hsub : ({u, v} : Set V) ⊆ X t := fun x hx ↦ by
    rcases hx with rfl | rfl <;> assumption
  have hcard := (Set.ncard_le_ncard hsub (hbags t).1).trans (hbags t).2
  rw [Set.ncard_pair hadj.ne] at hcard
  omega

/-- Every finite edgeless graph has `(k, q)`-bounded-depth treewidth whenever `1 ≤ k` and
`1 ≤ q` (via a star tree on `Option V` centered at `none`). -/
theorem hasBoundedDepthTreewidth_of_eq_bot {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {G : SimpleGraph V} [Finite V] (hG : G = ⊥) : G.HasBoundedDepthTreewidth k q := by
  subst hG
  let T : SimpleGraph (Option V) := starGraph none
  have hT : T.IsTree := isTree_starGraph none
  let X : Option V → Set V := fun | none => ∅ | some v => {v}
  refine HasBoundedDepthTreewidth.of_finite (T := T) (hT := hT) (r := none) (X := X)
    ⟨⟨hT, ?_, fun _ _ hadj ↦ False.elim hadj, ?_⟩, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨some v, by simp [X]⟩
  · intro v
    have hfib : {t : Option V | v ∈ X t} = {some v} := by
      ext (_ | w) <;> simp [X, eq_comm]
    change (T.induce {t : Option V | v ∈ X t}).Preconnected
    rw [hfib]
    exact Preconnected.of_subsingleton
  · rintro (_ | v)
    · exact ⟨Set.finite_empty, by simp [X]⟩
    · exact ⟨Set.finite_singleton v, by simp [X, hk]⟩
  · rintro (_ | v)
    · have heq : (⋃ s ∈ {s : Option V | hT.IsAncestor none s none}, X s) = ∅ := by
        ext x
        simp [hT.isAncestor_root_iff, X]
      rw [heq]
      simp
    · have hadj : T.Adj none (some v) := starGraph_center_adj (Option.some_ne_none v).symm
      have hpath : (Walk.cons hadj (.nil : T.Walk (some v) (some v))).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil fun hmem ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hmem
          exact (Option.some_ne_none v).symm hmem
      have hup : hT.uniquePath none (some v) = Walk.cons hadj .nil :=
        (hT.uniquePath_eq_of_isPath hpath).symm
      have heq : (⋃ s ∈ {s : Option V | hT.IsAncestor none s (some v)}, X s) = {v} := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, IsTree.isAncestor_def, hup,
          Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl | rfl, hx⟩
          · simp [X] at hx
          · simpa [X] using hx
        · intro hx
          exact ⟨some v, .inr rfl, by simpa [X] using hx⟩
      rw [heq]
      simp [hq]

/-- Any graph satisfying `G.HasBoundedDepthTreewidth 1 q` is edgeless. -/
theorem eq_bot_of_hasBoundedDepthTreewidth_one_left {q : ℕ} {G : SimpleGraph V}
    (h : G.HasBoundedDepthTreewidth 1 q) : G = ⊥ :=
  eq_bot_of_hasTreewidthLe_zero (hasTreewidthLe_of_hasBoundedDepthTreewidth le_rfl h)

/-- Any graph satisfying `G.HasBoundedDepthTreewidth k 1` is edgeless. -/
theorem eq_bot_of_hasBoundedDepthTreewidth_one_right {k : ℕ} {G : SimpleGraph V}
    (h : G.HasBoundedDepthTreewidth k 1) : G = ⊥ :=
  eq_bot_of_hasBoundedDepthTreewidth_one_left (h.le_depth)

/-- On a finite vertex type, `G.HasBoundedDepthTreewidth 1 q ↔ G = ⊥` whenever `1 ≤ q`. -/
theorem hasBoundedDepthTreewidth_one_left_iff [Finite V] {q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph V) : G.HasBoundedDepthTreewidth 1 q ↔ G = ⊥ :=
  ⟨eq_bot_of_hasBoundedDepthTreewidth_one_left, hasBoundedDepthTreewidth_of_eq_bot le_rfl hq⟩

/-- On a finite vertex type, `G.HasBoundedDepthTreewidth k 1 ↔ G = ⊥` whenever `1 ≤ k`. -/
theorem hasBoundedDepthTreewidth_one_right_iff [Finite V] {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) : G.HasBoundedDepthTreewidth k 1 ↔ G = ⊥ :=
  ⟨eq_bot_of_hasBoundedDepthTreewidth_one_right, hasBoundedDepthTreewidth_of_eq_bot hk le_rfl⟩

end BoundaryCharacterizations

/-! ### 5. Concrete Witnesses and Sharpness Obstructions -/

section Witnesses

/-- Positive witness on `pathGraph 3`: rooting `pathGraph 3` at its midpoint `1` with bags
`X 0 = {0, 1}`, `X 1 = {1}`, `X 2 = {1, 2}` achieves `(2, 2)`-bounded-depth treewidth. -/
theorem hasBoundedDepthTreewidth_pathGraph_three :
    (pathGraph 3).HasBoundedDepthTreewidth 2 2 := by
  let T : SimpleGraph (Fin 3) := pathGraph 3
  have hT : T.IsTree := isTree_pathGraph_add_one 2
  let X : Fin 3 → Set (Fin 3) := fun | 0 => {0, 1} | 1 => {1} | 2 => {1, 2}
  refine ⟨3, T, hT, 1, X, ⟨hT, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, by simp [X]⟩
    · exact ⟨1, by simp [X]⟩
    · exact ⟨2, by simp [X]⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v
    all_goals simp only [pathGraph_adj] at hadj
    all_goals try exact absurd hadj (by decide)
    · exact ⟨0, by simp [X], by simp [X]⟩
    · exact ⟨0, by simp [X], by simp [X]⟩
    · exact ⟨2, by simp [X], by simp [X]⟩
    · exact ⟨2, by simp [X], by simp [X]⟩
  · intro v
    fin_cases v
    · have hfib : {t : Fin 3 | (0 : Fin 3) ∈ X t} = {0} := by
        ext t; fin_cases t <;> simp [X]
      change (T.induce {t : Fin 3 | (0 : Fin 3) ∈ X t}).Preconnected
      rw [hfib]
      exact Preconnected.of_subsingleton
    · have hfib : {t : Fin 3 | (1 : Fin 3) ∈ X t} = Set.univ := by
        ext t; fin_cases t <;> simp [X]
      change (T.induce {t : Fin 3 | (1 : Fin 3) ∈ X t}).Preconnected
      rw [hfib]
      intro a b
      obtain ⟨p⟩ := hT.connected a.1 b.1
      exact ⟨p.induce Set.univ fun _ _ ↦ trivial⟩
    · have hfib : {t : Fin 3 | (2 : Fin 3) ∈ X t} = {2} := by
        ext t; fin_cases t <;> simp [X]
      change (T.induce {t : Fin 3 | (2 : Fin 3) ∈ X t}).Preconnected
      rw [hfib]
      exact Preconnected.of_subsingleton
  · intro t
    fin_cases t
    · exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by simp)⟩
    · exact ⟨Set.finite_singleton _, by simp [X]⟩
    · exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by simp)⟩
  · intro t
    fin_cases t
    · change (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 0}, X s).ncard ≤ 2
      have hadj : T.Adj 1 0 := by simp [T, pathGraph_adj]
      have hpath : (Walk.cons hadj (.nil : T.Walk 0 0)).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp)
      have hup : hT.uniquePath 1 0 = Walk.cons hadj .nil :=
        (hT.uniquePath_eq_of_isPath hpath).symm
      have heq : (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 0}, X s) = {0, 1} := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, IsTree.isAncestor_def, hup,
          Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false]
        constructor
        · rintro ⟨_, rfl | rfl, hx⟩
          · exact .inr (by simpa [X] using hx)
          · simpa [X] using hx
        · intro hx
          exact ⟨0, .inr rfl, by simpa [X] using hx⟩
      rw [heq]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    · change (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 1}, X s).ncard ≤ 2
      have heq : (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 1}, X s) = {1} := by
        ext x
        simp [hT.isAncestor_root_iff, X]
      rw [heq]
      simp
    · change (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 2}, X s).ncard ≤ 2
      have hadj : T.Adj 1 2 := by simp [T, pathGraph_adj]
      have hpath : (Walk.cons hadj (.nil : T.Walk 2 2)).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp)
      have hup : hT.uniquePath 1 2 = Walk.cons hadj .nil :=
        (hT.uniquePath_eq_of_isPath hpath).symm
      have heq : (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 1 s 2}, X s) = {1, 2} := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, IsTree.isAncestor_def, hup,
          Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false]
        constructor
        · rintro ⟨_, rfl | rfl, hx⟩
          · exact .inl (by simpa [X] using hx)
          · simpa [X] using hx
        · intro hx
          exact ⟨2, .inr rfl, by simpa [X] using hx⟩
      rw [heq]
      exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Sharpness obstruction for `pathGraph 3`: `(pathGraph 3)` fails `(1, 2)`-bounded-depth
treewidth because it is not edgeless. -/
theorem not_hasBoundedDepthTreewidth_pathGraph_three_one_left :
    ¬ (pathGraph 3).HasBoundedDepthTreewidth 1 2 := by
  intro h
  have hbot := eq_bot_of_hasBoundedDepthTreewidth_one_left h
  have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  rw [hbot] at hadj
  exact hadj

/-- Sharpness obstruction for `pathGraph 3`: `(pathGraph 3)` fails `(2, 1)`-bounded-depth
treewidth because it is not edgeless. -/
theorem not_hasBoundedDepthTreewidth_pathGraph_three_one_right :
    ¬ (pathGraph 3).HasBoundedDepthTreewidth 2 1 := by
  intro h
  have hbot := eq_bot_of_hasBoundedDepthTreewidth_one_right h
  have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  rw [hbot] at hadj
  exact hadj

/-- Obstruction on `completeGraph (Fin 3)` ($K_3$): since `K_3` has treewidth `2`, it does not
admit `(2, 3)`-bounded-depth treewidth. -/
theorem not_hasBoundedDepthTreewidth_completeGraph_fin3_two :
    ¬ (completeGraph (Fin 3)).HasBoundedDepthTreewidth 2 3 := by
  intro h
  have htw : (completeGraph (Fin 3)).HasTreewidthLe 1 :=
    hasTreewidthLe_of_hasBoundedDepthTreewidth (by omega) h
  have hle : (completeGraph (Fin 3)).treewidth ≤ 1 := treewidth_le_iff_hasTreewidthLe.mpr htw
  rw [treewidth_completeGraph_fin] at hle
  omega

/-- Depth-2 obstruction on `completeGraph (Fin 3)` ($K_3$): since depth `2` forces bag size at
most `2`, `K_3` does not admit `(3, 2)`-bounded-depth treewidth either. -/
theorem not_hasBoundedDepthTreewidth_completeGraph_fin3_depth_two :
    ¬ (completeGraph (Fin 3)).HasBoundedDepthTreewidth 3 2 :=
  fun h ↦ not_hasBoundedDepthTreewidth_completeGraph_fin3_two
    ((h.le_depth).mono_depth (by omega))

/-- Positive witness on `completeGraph (Fin 3)` ($K_3$): `K_3` admits `(3, 3)`-bounded-depth
treewidth. -/
theorem hasBoundedDepthTreewidth_completeGraph_fin3_three :
    (completeGraph (Fin 3)).HasBoundedDepthTreewidth 3 3 := by
  simpa using hasBoundedDepthTreewidth_natCard (completeGraph (Fin 3))

end Witnesses

end SimpleGraph
