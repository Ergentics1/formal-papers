module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Tree Decompositions, Helly's Subtree Theorem, Chordal Completions, and Treewidth

This module develops Robertson and Seymour's theory of tree decompositions and treewidth on
canonical `SimpleGraph` carriers across arbitrary and finite vertex types, bridging set-valued
decompositions (`SimpleGraph.IsTreeDecomposition`, `SimpleGraph.HasTreewidthLe`) with upstream
`SimpleGraph.treewidth`:

1. **Tree decompositions, width bounds, and treewidth**: vertex cover, edge cover, running
   intersection, path-closure characterization of subtree coherence, finite-tree width bounds,
   isomorphism invariance, spanning-subgraph antitonicity, and the single-bag decomposition.
2. **Connected bag-fibers, Helly's subtree theorem, and clique containment**: connected images of
   connected induced subgraphs, Helly's theorem for path-closed subsets of a tree, finite clique
   containment in bags, `cliqueNum ≤ treewidth + 1`, and complete-graph treewidth formulas.
3. **Chordal completion duality, minor monotonicity, and forests**: characterization of
   `treewidth ≤ k` via chordal supergraphs, `treewidth = cliqueNum - 1` on finite chordal graphs,
   colorability in `treewidth + 1` colors, minor monotonicity, $K_3$-minor-freeness as acyclicity,
   and characterizations of treewidth `0` and `1`, with separation witnesses on `Fin 3` and `Fin 4`.

## Main declarations

* `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.IsTreeDecomposition.comap_treeIso`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe`,
  `SimpleGraph.treewidth_le_iff_hasTreewidthLe`: set-valued tree decompositions and bridge to
  `SimpleGraph.treewidth`.
* `SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset`: path-closure in trees.
* `SimpleGraph.bagFiber`, `SimpleGraph.IsTreeDecomposition.connected_bagFiber`,
  `SimpleGraph.IsTreeDecomposition.bagFiber_inter_nonempty`: bag-fibers of vertex subsets.
* `SimpleGraph.IsTree.helly_induce_preconnected`,
  `SimpleGraph.IsTree.iInter_nonempty_of_preconnected`: Helly's subtree theorem.
* `SimpleGraph.IsTreeDecomposition.exists_subset_bag_of_isClique`,
  `SimpleGraph.cliqueNum_sub_one_le_treewidth`, `SimpleGraph.treewidth_top_eq_natCard_sub_one`,
  `SimpleGraph.treewidth_completeGraph_fin`: finite clique containment and complete-graph treewidth.
* `SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph`,
  `SimpleGraph.treewidth_le_iff_exists_isChordal_supergraph`,
  `SimpleGraph.IsChordal.treewidth_eq_cliqueNum_sub_one`, `SimpleGraph.colorable_treewidth_add_one`,
  `SimpleGraph.chromaticNumber_le_treewidth_add_one`: chordal completion duality and coloring.
* `SimpleGraph.HasTreewidthLe.of_isMinor`, `SimpleGraph.IsMinor.treewidth_le`: minor monotonicity.
* `SimpleGraph.Walk.IsCycle.isMinor_completeGraph_fin3`,
  `SimpleGraph.isAcyclic_iff_not_isMinor_completeGraph_fin3`,
  `SimpleGraph.treewidth_le_one_iff_isAcyclic`, `SimpleGraph.treewidth_eq_one_iff`: cycle
  $K_3$-minors and characterizations of treewidth `0` and `1`.
-/

@[expose] public section

namespace SimpleGraph

section TreeDecomposition

variable {V W I J : Type*}

/-- In a tree `T`, `F ⊆ I` induces a preconnected subgraph iff `F` is closed under tree paths. -/
theorem IsTree.preconnected_induce_iff_forall_isPath_subset {T : SimpleGraph I} (hT : T.IsTree)
    {F : Set I} :
    (T.induce F).Preconnected ↔
      ∀ ⦃u v : I⦄, u ∈ F → v ∈ F → ∀ ⦃p : T.Walk u v⦄, p.IsPath →
        ∀ ⦃w : I⦄, w ∈ p.support → w ∈ F := by
  classical
  refine ⟨fun hconn u v hu hv p hp w hw ↦ ?_, fun hpath ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨q⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
    have hq'_path : (q.toPath.val.map ι).IsPath := q.toPath.property.map Subtype.coe_injective
    rw [(hT.existsUnique_path u v).unique hp hq'_path, Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨z, _, rfl⟩; exact z.2
  · obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
    exact ⟨p.induce F (fun w hw ↦ hpath hu hv hp hw)⟩

/-- `(T, X)` is a *tree decomposition* of `G` if `T` is a tree, the bags `X` cover `V` and every
edge of `G`, and every fiber `{t : I | v ∈ X t}` induces a preconnected subgraph of `T`. -/
def IsTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  T.IsTree ∧ (⋃ t, X t) = Set.univ ∧ (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
    (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected)

/-- Definitional expansion of `SimpleGraph.IsTreeDecomposition`. -/
lemma isTreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) :
    G.IsTreeDecomposition T X = (T.IsTree ∧ (⋃ t, X t) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
      (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected)) := rfl

/-- Characterization of `SimpleGraph.IsTreeDecomposition` by treehood, vertex cover, edge cover,
and preconnected vertex fibers. -/
@[simp, grind =]
lemma isTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} :
    G.IsTreeDecomposition T X ↔ T.IsTree ∧ (⋃ t, X t) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
      (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected) := Iff.rfl

/-- The underlying index graph of any tree decomposition is a tree. -/
theorem IsTreeDecomposition.isTree {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (h : G.IsTreeDecomposition T X) : T.IsTree := h.1

/-- The bags of a tree decomposition cover the entire vertex set `V`. -/
theorem IsTreeDecomposition.iUnion_eq_univ {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (h : G.IsTreeDecomposition T X) : (⋃ t, X t) = Set.univ := h.2.1

/-- Every vertex `v : V` belongs to at least one bag of a tree decomposition. -/
theorem IsTreeDecomposition.exists_mem_of_vertex {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) : ∃ t : I, v ∈ X t :=
  Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ v)

/-- Every edge of `G` has both endpoints contained in at least one common bag. -/
theorem IsTreeDecomposition.exists_bag_of_adj {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) {u v : V} (hadj : G.Adj u v) :
    ∃ t : I, u ∈ X t ∧ v ∈ X t := h.2.2.1 hadj

/-- Every vertex fiber `{t : I | v ∈ X t}` induces a preconnected subgraph of `T`. -/
theorem IsTreeDecomposition.preconnected_fiber {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) :
    (T.induce {t : I | v ∈ X t}).Preconnected := h.2.2.2 v

/-- Every vertex fiber `{t : I | v ∈ X t}` is nonempty and induces a connected subgraph of `T`. -/
theorem IsTreeDecomposition.connected_fiber {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) :
    (T.induce {t : I | v ∈ X t}).Connected :=
  let ⟨t₀, ht₀⟩ := h.exists_mem_of_vertex v
  (connected_iff _).mpr ⟨h.preconnected_fiber v, ⟨⟨t₀, ht₀⟩⟩⟩

/-- If `G₁ ≤ G₂`, every tree decomposition of `G₂` is also a tree decomposition of `G₁`. -/
theorem IsTreeDecomposition.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hle : G₁ ≤ G₂) (h : G₂.IsTreeDecomposition T X) : G₁.IsTreeDecomposition T X :=
  ⟨h.isTree, h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj (hle hadj), h.preconnected_fiber⟩

/-- Reindexing the tree of a tree decomposition along a graph isomorphism `e : T' ≃g T` yields a
tree decomposition `(T', X ∘ e)` of `G`. -/
theorem IsTreeDecomposition.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {X : I → Set V} (h : G.IsTreeDecomposition T X) (e : T' ≃g T) :
    G.IsTreeDecomposition T' (X ∘ e) := by
  refine ⟨e.isTree_iff.mpr h.isTree, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := h.exists_mem_of_vertex v; exact ⟨e.symm t, by simpa using ht⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := h.exists_bag_of_adj hadj
    exact ⟨e.symm t, by simpa using hu, by simpa using hv⟩
  · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨p⟩ := h.preconnected_fiber v ⟨e t₁, ht₁⟩ ⟨e t₂, ht₂⟩
    have hmem (z : {t | v ∈ X t}) : v ∈ (X ∘ e) (e.symm z.1) := by
      change v ∈ X (e (e.symm z.1)); rw [e.apply_symm_apply]; exact z.2
    let φ : T.induce {t | v ∈ X t} →g T'.induce {t' | v ∈ (X ∘ e) t'} :=
      { toFun := fun z ↦ ⟨e.symm z.1, hmem z⟩, map_rel' := fun hadj ↦ e.symm.map_rel_iff.mpr hadj }
    exact ⟨(p.map φ).copy (Subtype.ext (e.symm_apply_apply t₁))
      (Subtype.ext (e.symm_apply_apply t₂))⟩

/-- `(T, X)` *has width at most `k`* if every bag `X t` is finite with `(X t).ncard ≤ k + 1`. -/
def IsTreeDecompositionOfWidthLe (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧ ∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1

/-- Definitional expansion of `SimpleGraph.IsTreeDecompositionOfWidthLe`. -/
lemma isTreeDecompositionOfWidthLe_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : G.IsTreeDecompositionOfWidthLe T X k =
      (G.IsTreeDecomposition T X ∧ ∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1) := rfl

/-- Characterization of `SimpleGraph.IsTreeDecompositionOfWidthLe` as a tree decomposition whose
bags are finite of cardinality at most `k + 1`. -/
@[simp, grind =]
lemma isTreeDecompositionOfWidthLe_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k : ℕ} : G.IsTreeDecompositionOfWidthLe T X k ↔
      G.IsTreeDecomposition T X ∧ ∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1 := Iff.rfl

/-- `G` *has treewidth at most `k`* if it admits a width-`≤ k` tree decomposition on `Fin n`. -/
def HasTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V), G.IsTreeDecompositionOfWidthLe T X k

/-- Definitional expansion of `SimpleGraph.HasTreewidthLe`. -/
lemma hasTreewidthLe_def (G : SimpleGraph V) (k : ℕ) : G.HasTreewidthLe k =
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfWidthLe T X k := rfl

/-- Characterization of `SimpleGraph.HasTreewidthLe` as existence of a finite-tree decomposition
of width at most `k`. -/
@[simp, grind =]
lemma hasTreewidthLe_iff {G : SimpleGraph V} {k : ℕ} : G.HasTreewidthLe k ↔
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfWidthLe T X k := Iff.rfl

/-- Any width-`≤ k` tree decomposition on `[Finite I]` witnesses `G.HasTreewidthLe k`. -/
theorem HasTreewidthLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (h : G.IsTreeDecompositionOfWidthLe T X k) : G.HasTreewidthLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, X ∘ e,
    h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }, fun t ↦ h.2 (e t)⟩

/-- Width monotonicity of `SimpleGraph.HasTreewidthLe`. -/
theorem HasTreewidthLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasTreewidthLe k) (hkm : k ≤ m) :
    G.HasTreewidthLe m :=
  let ⟨n, T, X, hTD, hbags⟩ := h
  ⟨n, T, X, hTD, fun t ↦ ⟨(hbags t).1, (hbags t).2.trans (by omega)⟩⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTreewidthLe`. -/
theorem HasTreewidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasTreewidthLe k) : G₁.HasTreewidthLe k :=
  let ⟨n, T, X, hTD, hbags⟩ := h
  ⟨n, T, X, hTD.anti hle, hbags⟩

private lemma Iso.hasTreewidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasTreewidthLe k → H.HasTreewidthLe k := by
  rintro ⟨n, T, X, hTD, hbags⟩
  refine ⟨n, T, fun t ↦ e '' X t, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {t : Fin n | w ∈ e '' X t} = {t : Fin n | e.symm w ∈ X t} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    change (T.induce {t : Fin n | w ∈ e '' X t}).Preconnected
    rw [hset]; exact hTD.preconnected_fiber (e.symm w)
  · exact ⟨(hbags t).1.image e, (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags t).2⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasTreewidthLe`. -/
theorem Iso.hasTreewidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasTreewidthLe k ↔ H.HasTreewidthLe k :=
  ⟨e.hasTreewidthLe_imp, e.symm.hasTreewidthLe_imp⟩

/-- Every simple graph `G` admits the single-bag tree decomposition `(⊥, fun _ ↦ Set.univ)`. -/
theorem isTreeDecomposition_trivial (G : SimpleGraph V) :
    G.IsTreeDecomposition (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) :=
  ⟨IsTree.of_subsingleton, Set.iUnion_const Set.univ, fun _ _ _ ↦ ⟨0, trivial, trivial⟩,
    fun _ ↦ Preconnected.of_subsingleton⟩

/-- Every simple graph `G` on a finite vertex type `V` has treewidth at most `Nat.card V - 1`. -/
theorem hasTreewidthLe_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.HasTreewidthLe (Nat.card V - 1) :=
  ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial,
    fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]; omega⟩⟩

/-- On a finite vertex type, `G.treewidth ≤ k` if and only if `G.HasTreewidthLe k`. -/
@[simp, grind =]
theorem treewidth_le_iff_hasTreewidthLe [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ G.HasTreewidthLe k := by
  rw [treewidth_le_iff]
  constructor
  · rintro ⟨n, D, hD⟩
    refine ⟨n, D.tree, fun t ↦ (D.bag t : Set V),
      ⟨D.isTree, ?_, ?_, ?_⟩, fun t ↦ ⟨(D.bag t).finite_toSet, ?_⟩⟩
    · ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      exact D.exists_mem_bag v
    · intro u v huv
      simpa only [Finset.mem_coe] using D.exists_adj_mem_bag huv
    · intro v
      have hset : {t : Fin n | v ∈ (D.bag t : Set V)} = {t : Fin n | v ∈ D.bag t} := by
        ext t; exact Finset.mem_coe
      rw [hset]
      exact D.preconnected_bag v
    · rw [Set.ncard_coe_finset]
      exact (TreeDecomposition.width_le_iff D).mp hD t
  · rintro ⟨n, T, X, hTD, hbags⟩
    refine ⟨n, {
      tree := T
      isTree := hTD.isTree
      bag := fun t ↦ (hbags t).1.toFinset
      exists_mem_bag := fun v ↦ by
        obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
        exact ⟨t, (hbags t).1.mem_toFinset.mpr ht⟩
      exists_adj_mem_bag := fun _ _ huv ↦ by
        obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj huv
        exact ⟨t, (hbags t).1.mem_toFinset.mpr hu, (hbags t).1.mem_toFinset.mpr hv⟩
      preconnected_bag := fun v ↦ by
        have hset : {t : Fin n | v ∈ (hbags t).1.toFinset} = {t : Fin n | v ∈ X t} := by
          ext t; exact (hbags t).1.mem_toFinset
        rw [hset]
        exact hTD.preconnected_fiber v
    }, ?_⟩
    rw [TreeDecomposition.width_le_iff]
    intro t
    change ((hbags t).1.toFinset).card ≤ k + 1
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (hbags t).2

/-- Characterization of `SimpleGraph.treewidth` as `sInf {k : ℕ | G.HasTreewidthLe k}`. -/
lemma treewidth_def [Finite V] (G : SimpleGraph V) :
    G.treewidth = sInf {k : ℕ | G.HasTreewidthLe k} := by
  apply le_antisymm
  · exact le_csInf ⟨Nat.card V - 1, G.hasTreewidthLe_natCard_sub_one⟩
      (fun k hk ↦ treewidth_le_iff_hasTreewidthLe.mpr hk)
  · exact Nat.sInf_le (treewidth_le_iff_hasTreewidthLe.mp le_rfl)

/-- Every finite simple graph `G` achieves a tree decomposition of width at most `G.treewidth`. -/
theorem hasTreewidthLe_treewidth [Finite V] (G : SimpleGraph V) : G.HasTreewidthLe G.treewidth :=
  treewidth_le_iff_hasTreewidthLe.mp le_rfl

/-- On a finite vertex type `V`, `G.treewidth ≤ Nat.card V - 1`. -/
theorem treewidth_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ Nat.card V - 1 :=
  treewidth_le_iff_hasTreewidthLe.mpr G.hasTreewidthLe_natCard_sub_one

end TreeDecomposition

section HellyAndCliques

variable {V I A : Type*}

/-- The *bag fiber* `bagFiber X S` is `{t : I | (X t ∩ S).Nonempty}`. -/
def bagFiber (X : I → Set V) (S : Set V) : Set I := {t : I | (X t ∩ S).Nonempty}

/-- Definitional expansion of `SimpleGraph.bagFiber`. -/
lemma bagFiber_def (X : I → Set V) (S : Set V) : bagFiber X S = {t : I | (X t ∩ S).Nonempty} := rfl

/-- Membership characterization for `SimpleGraph.bagFiber`: a tree node `t` lies in `bagFiber X S`
if and only if its bag `X t` meets `S`. -/
@[simp, grind =]
lemma mem_bagFiber_iff {X : I → Set V} {S : Set V} {t : I} :
    t ∈ bagFiber X S ↔ (X t ∩ S).Nonempty := Iff.rfl

/-- `bagFiber X S` equals the union of the vertex fibers `{t : I | v ∈ X t}` over `v ∈ S`. -/
theorem bagFiber_eq_biUnion (X : I → Set V) (S : Set V) :
    bagFiber X S = ⋃ v ∈ S, {t : I | v ∈ X t} := by
  ext t
  simp only [mem_bagFiber_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hvX, hvS⟩ ↦ ⟨v, hvS, hvX⟩, fun ⟨v, hvS, hvX⟩ ↦ ⟨v, hvX, hvS⟩⟩

/-- If `S ⊆ V` is nonempty, then `bagFiber X S` is nonempty in any tree decomposition `(T, X)`. -/
theorem IsTreeDecomposition.bagFiber_nonempty {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {S : Set V} (h : G.IsTreeDecomposition T X) (hS : S.Nonempty) :
    (bagFiber X S).Nonempty :=
  let ⟨v, hv⟩ := hS; let ⟨t, ht⟩ := h.exists_mem_of_vertex v; ⟨t, v, ht, hv⟩

private lemma reachable_bagFiber_of_walk {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (h : G.IsTreeDecomposition T X) {S : Set V} {u v : S} (p : (G.induce S).Walk u v)
    {t₁ t₂ : I} (ht₁ : u.1 ∈ X t₁) (ht₂ : v.1 ∈ X t₂) :
    (T.induce (bagFiber X S)).Reachable ⟨t₁, u.1, ht₁, u.2⟩ ⟨t₂, v.1, ht₂, v.2⟩ := by
  have sub_v (x : S) : {t : I | x.1 ∈ X t} ⊆ bagFiber X S := fun _ ht ↦ ⟨x.1, ht, x.2⟩
  induction p generalizing t₁ with
  | @nil a =>
    exact (h.preconnected_fiber a.1 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩).map (T.induceHomOfLE (sub_v a)).toHom
  | @cons a b _ hadj _ ih =>
    obtain ⟨s, hsa, hsb⟩ := h.exists_bag_of_adj hadj
    exact ((h.preconnected_fiber a.1 ⟨t₁, ht₁⟩ ⟨s, hsa⟩).map
      (T.induceHomOfLE (sub_v a)).toHom).trans (ih hsb ht₂)

/-- Preconnected induced subgraphs of `G` have preconnected bag fibers in `T`. -/
theorem IsTreeDecomposition.preconnected_bagFiber {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {S : Set V} (h : G.IsTreeDecomposition T X)
    (hconn : (G.induce S).Preconnected) : (T.induce (bagFiber X S)).Preconnected := by
  rintro ⟨t₁, u, huX, huS⟩ ⟨t₂, v, hvX, hvS⟩
  obtain ⟨p⟩ := hconn ⟨u, huS⟩ ⟨v, hvS⟩
  exact reachable_bagFiber_of_walk h p huX hvX

/-- Connected induced subgraphs of `G` have connected bag fibers in `T`. -/
theorem IsTreeDecomposition.connected_bagFiber {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {S : Set V} (h : G.IsTreeDecomposition T X)
    (hconn : (G.induce S).Connected) : (T.induce (bagFiber X S)).Connected := by
  obtain ⟨t₀, ht₀⟩ := h.bagFiber_nonempty (let ⟨⟨v, hv⟩⟩ := hconn.nonempty; ⟨v, hv⟩)
  exact (connected_iff _).mpr ⟨h.preconnected_bagFiber hconn.preconnected, ⟨⟨t₀, ht₀⟩⟩⟩

/-- Touching vertex subsets `S₁, S₂ ⊆ V` have intersecting bag fibers in `T`. -/
theorem IsTreeDecomposition.bagFiber_inter_nonempty {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {S₁ S₂ : Set V} (h : G.IsTreeDecomposition T X)
    (htouch : (S₁ ∩ S₂).Nonempty ∨ ∃ x ∈ S₁, ∃ y ∈ S₂, G.Adj x y) :
    (bagFiber X S₁ ∩ bagFiber X S₂).Nonempty := by
  rcases htouch with ⟨z, hz₁, hz₂⟩ | ⟨x, hx₁, y, hy₂, hadj⟩
  · obtain ⟨t, ht⟩ := h.exists_mem_of_vertex z; exact ⟨t, ⟨z, ht, hz₁⟩, ⟨z, ht, hz₂⟩⟩
  · obtain ⟨t, htx, hty⟩ := h.exists_bag_of_adj hadj; exact ⟨t, ⟨x, htx, hx₁⟩, ⟨y, hty, hy₂⟩⟩

private lemma IsTree.preconnected_induce_inter {T : SimpleGraph I} (hT : T.IsTree)
    {F₁ F₂ : Set I} (h1 : (T.induce F₁).Preconnected) (h2 : (T.induce F₂).Preconnected) :
    (T.induce (F₁ ∩ F₂)).Preconnected := by
  rw [hT.preconnected_induce_iff_forall_isPath_subset] at h1 h2 ⊢
  exact fun _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ _ hp _ hw ↦ ⟨h1 hu1 hv1 hp hw, h2 hu2 hv2 hp hw⟩

private lemma IsTree.inter_three_nonempty_of_preconnected {T : SimpleGraph I} (hT : T.IsTree)
    {F₁ F₂ F₃ : Set I} (h1 : (T.induce F₁).Preconnected) (h2 : (T.induce F₂).Preconnected)
    (h3 : (T.induce F₃).Preconnected)
    (h12 : (F₁ ∩ F₂).Nonempty) (h23 : (F₂ ∩ F₃).Nonempty) (h13 : (F₁ ∩ F₃).Nonempty) :
    (F₁ ∩ F₂ ∩ F₃).Nonempty := by
  classical
  obtain ⟨a, ha1, ha2⟩ := h12; obtain ⟨b, hb2, hb3⟩ := h23; obtain ⟨c, hc1, hc3⟩ := h13
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path a c; obtain ⟨q, hq, -⟩ := hT.existsUnique_path a b
  have hpF1 := (hT.preconnected_induce_iff_forall_isPath_subset.mp h1) ha1 hc1 hp
  have hqF2 := (hT.preconnected_induce_iff_forall_isPath_subset.mp h2) ha2 hb2 hq
  let S : Finset ℕ := (Finset.range (p.length + 1)).filter (fun i ↦ p.getVert i ∈ q.support)
  have h0S : 0 ∈ S := by simp [S, q.start_mem_support]
  let k : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨_, hmem_q⟩ := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
  let m : I := p.getVert k
  let p_mc : T.Walk m c := p.drop k; let q_mb : T.Walk m b := q.dropUntil m hmem_q
  have hp_mc : p_mc.IsPath := hp.drop k; have hq_mb : q_mb.IsPath := hq.dropUntil hmem_q
  have h_cb : (p_mc.reverse.append q_mb).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp_mc.reverse, hq_mb.tail, fun x hx_p hx_q ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx_p
    have hx_q_supp : x ∈ q.support :=
      (q.isSubwalk_dropUntil hmem_q).support_subset (List.mem_of_mem_tail hx_q)
    have hxm_ne : x ≠ m := fun h ↦ hq_mb.start_notMem_tail_support (h ▸ hx_q)
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_p
    have hj_pos : 0 < j := by by_contra hj0; exact hxm_ne (by simp [p_mc, show j = 0 by omega])
    have hlen_drop : p_mc.length = p.length - k := Walk.drop_length p k
    have hkj_mem : k + j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Walk.drop_getVert p k j ▸ hx_q_supp⟩
    have := S.le_max' (k + j) hkj_mem; omega
  exact ⟨m, ⟨hpF1 (p.getVert_mem_support k), hqF2 hmem_q⟩,
    (hT.preconnected_induce_iff_forall_isPath_subset.mp h3) hc3 hb3 h_cb
      ((Walk.mem_support_append_iff _ _).mpr (.inr q_mb.start_mem_support))⟩

/-- **Helly's Subtree Theorem (`Finset` form)**: pairwise-intersecting path-closed subsets of a
tree `T` indexed by `s : Finset A` have nonempty common intersection. -/
theorem IsTree.helly_induce_preconnected {T : SimpleGraph I} (hT : T.IsTree) {s : Finset A}
    {F : A → Set I} (hconn : ∀ a ∈ s, (T.induce (F a)).Preconnected)
    (hinter : ∀ a ∈ s, ∀ b ∈ s, (F a ∩ F b).Nonempty) : (⋂ a ∈ s, F a).Nonempty := by
  classical
  suffices ∀ {C : Set I}, C.Nonempty → (T.induce C).Preconnected →
      (∀ a ∈ s, (C ∩ F a).Nonempty) → (C ∩ ⋂ a ∈ s, F a).Nonempty by
    have huniv_conn : (T.induce Set.univ).Preconnected := by
      rw [hT.preconnected_induce_iff_forall_isPath_subset]; exact fun _ _ _ _ _ _ _ _ ↦ trivial
    obtain ⟨x, -, hx⟩ := this (Set.nonempty_iff_univ_nonempty.mp hT.connected.nonempty) huniv_conn
      fun a ha ↦ let ⟨y, hy⟩ := hinter a ha a ha; ⟨y, trivial, hy.1⟩
    exact ⟨x, hx⟩
  induction s using Finset.induction_on with
  | empty => intro C ⟨x, hx⟩ _ _; exact ⟨x, hx, by simp⟩
  | @insert a₀ s' _ ih =>
    intro C _ hCconn hCinter
    have mem0 : a₀ ∈ insert a₀ s' := Finset.mem_insert_self a₀ s'
    obtain ⟨x, ⟨hxC, hxa₀⟩, hxs'⟩ :=
      ih (fun a ha ↦ hconn a (Finset.mem_insert_of_mem ha))
        (fun a ha b hb ↦ hinter a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
        (hCinter a₀ mem0) (hT.preconnected_induce_inter hCconn (hconn a₀ mem0))
        (fun a ha ↦ hT.inter_three_nonempty_of_preconnected hCconn (hconn a₀ mem0)
          (hconn a (Finset.mem_insert_of_mem ha)) (hCinter a₀ mem0)
          (hinter a₀ mem0 a (Finset.mem_insert_of_mem ha))
          (hCinter a (Finset.mem_insert_of_mem ha)))
    refine ⟨x, hxC, ?_⟩
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]; exact ⟨hxa₀, hxs'⟩

/-- **Helly's Subtree Theorem (`[Finite A]` form)**: pairwise-intersecting path-closed subsets of a
tree `T` indexed by `[Finite A]` have nonempty common intersection. -/
theorem IsTree.iInter_nonempty_of_preconnected [Finite A] {T : SimpleGraph I} (hT : T.IsTree)
    {F : A → Set I} (hconn : ∀ a : A, (T.induce (F a)).Preconnected)
    (hinter : ∀ a b : A, (F a ∩ F b).Nonempty) : (⋂ a : A, F a).Nonempty := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨t, ht⟩ := hT.helly_induce_preconnected (s := Finset.univ)
    (fun a _ ↦ hconn a) (fun a _ b _ ↦ hinter a b)
  exact ⟨t, Set.mem_iInter.mpr fun a ↦ Set.mem_iInter₂.mp ht a (Finset.mem_univ a)⟩

/-- Every finite clique `K ⊆ V` of `G` lies in a single bag `X t` of `(T, X)`. -/
theorem IsTreeDecomposition.exists_subset_bag_of_isClique {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) {K : Set V} (hfin : K.Finite)
    (hcl : G.IsClique K) : ∃ t : I, K ⊆ X t := by
  obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
  obtain ⟨t, ht⟩ := h.isTree.helly_induce_preconnected (s := s) (F := fun v ↦ {t : I | v ∈ X t})
    (fun v _ ↦ h.preconnected_fiber v) fun u hu v hv ↦ by
      by_cases huv : u = v
      · subst huv; obtain ⟨t₀, ht₀⟩ := h.exists_mem_of_vertex u; exact ⟨t₀, ht₀, ht₀⟩
      · obtain ⟨t₀, htu, htv⟩ := h.exists_bag_of_adj (hcl hu hv huv); exact ⟨t₀, htu, htv⟩
  exact ⟨t, fun v hv ↦ Set.mem_iInter₂.mp ht v hv⟩

/-- If `G.HasTreewidthLe k`, every finite clique `s : Finset V` of `G` has `s.card ≤ k + 1`. -/
theorem HasTreewidthLe.card_le_of_isClique {G : SimpleGraph V} {k : ℕ} (hG : G.HasTreewidthLe k)
    {s : Finset V} (hcl : G.IsClique (s : Set V)) : s.card ≤ k + 1 := by
  rcases hG with ⟨_, _, X, hTD, hbags⟩
  obtain ⟨t, hsub⟩ := hTD.exists_subset_bag_of_isClique s.finite_toSet hcl
  have hle : ((s : Set V)).ncard ≤ (X t).ncard := Set.ncard_le_ncard hsub (hbags t).1
  rw [Set.ncard_coe_finset] at hle; exact hle.trans (hbags t).2

/-- On a finite vertex type `V`, `G.cliqueNum - 1 ≤ G.treewidth`. -/
theorem cliqueNum_sub_one_le_treewidth [Finite V] (G : SimpleGraph V) :
    G.cliqueNum - 1 ≤ G.treewidth := by
  have := G.cliqueNum_le_treewidth_add_one; omega

/-- The treewidth of `(⊤ : SimpleGraph V)` on a finite type `V` equals `Nat.card V - 1`. -/
theorem treewidth_top_eq_natCard_sub_one [Finite V] :
    (⊤ : SimpleGraph V).treewidth = Nat.card V - 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [treewidth_top, Nat.card_eq_fintype_card]

/-- The treewidth of the complete graph `completeGraph (Fin n)` is `n - 1`. -/
@[simp]
theorem treewidth_completeGraph_fin (n : ℕ) : (completeGraph (Fin n)).treewidth = n - 1 := by
  simpa using treewidth_top (V := Fin n)

end HellyAndCliques

section ChordalAndMinors

variable {V W : Type*}

private lemma connected_induce_range_step {H : SimpleGraph V} {b d : ℕ} (f : ℕ → V)
    (hadj : ∀ i < d, H.Adj (f (b + i)) (f (b + i + 1))) :
    (H.induce {x : V | ∃ k : ℕ, b ≤ k ∧ k ≤ b + d ∧ f k = x}).Connected := by
  rw [connected_iff]
  have to_base : ∀ (k : ℕ) (hkb : b ≤ k) (hkd : k ≤ b + d),
      (H.induce {x : V | ∃ j : ℕ, b ≤ j ∧ j ≤ b + d ∧ f j = x}).Reachable
        ⟨f b, b, le_rfl, by omega, rfl⟩ ⟨f k, k, hkb, hkd, rfl⟩ := by
    intro k hkb hkd; obtain ⟨i, rfl⟩ : ∃ i, k = b + i := ⟨k - b, by omega⟩
    induction i with
    | zero => exact .refl _
    | succ i ih => exact (ih (by omega) (by omega)).trans (Adj.reachable (hadj i (by omega)))
  refine ⟨?_, ⟨⟨f b, b, le_rfl, by omega, rfl⟩⟩⟩
  rintro ⟨_, k₁, hk₁b, hk₁d, rfl⟩ ⟨_, k₂, hk₂b, hk₂d, rfl⟩
  exact (to_base k₁ hk₁b hk₁d).symm.trans (to_base k₂ hk₂b hk₂d)

private def bagCompletionGraph {I : Type*} (X : I → Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t : I, u ∈ X t ∧ v ∈ X t
  symm := ⟨fun _ _ ⟨hne, t, hu, hv⟩ ↦ ⟨hne.symm, t, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma le_bagCompletionGraph {I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) : G ≤ bagCompletionGraph X :=
  fun _ _ hadj ↦ ⟨hadj.ne, h.exists_bag_of_adj hadj⟩

private lemma isTreeDecomposition_bagCompletionGraph {I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (h : G.IsTreeDecomposition T X) :
    (bagCompletionGraph X).IsTreeDecomposition T X :=
  ⟨h.isTree, h.iUnion_eq_univ, fun _ _ hadj ↦ hadj.2, h.preconnected_fiber⟩

private lemma cycleGraph_adj_mk_succ {m : ℕ} (hm : 4 ≤ m) (k : ℕ) (hk : k + 1 < m) :
    (cycleGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  have : NeZero m := ⟨by omega⟩
  have hc := TauCeti.cycleGraph_adj_add_one (m := m) (by omega) ⟨k, by omega⟩
  have heq : (⟨k, by omega⟩ : Fin m) + 1 = ⟨k + 1, hk⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hk]
  rwa [heq] at hc

private lemma isChordal_bagCompletionGraph {I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) : (bagCompletionGraph X).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun f ↦ ?_⟩
  have hTD' := isTreeDecomposition_bagCompletionGraph h
  let g : ℕ → V := fun k ↦ if hk : k < m then f ⟨k, hk⟩ else f ⟨0, by omega⟩
  let S₃ : Set V := {x : V | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 + (m - 3) ∧ g k = x}
  have hconn₃ : ((bagCompletionGraph X).induce S₃).Connected :=
    connected_induce_range_step g fun i hi ↦ by
      simp only [g, show 2 + i < m by omega, show 2 + i + 1 < m by omega, ↓reduceDIte]
      exact f.map_adj_iff.2 (cycleGraph_adj_mk_succ hm (2 + i) (by omega))
  let v₀ : Fin m := ⟨0, by omega⟩; let v₁ : Fin m := ⟨1, by omega⟩
  let v₂ : Fin m := ⟨2, by omega⟩; let vm : Fin m := ⟨m - 1, by omega⟩
  let F : Fin 3 → Set I := fun
    | 0 => {t : I | f v₀ ∈ X t} | 1 => {t : I | f v₁ ∈ X t} | 2 => bagFiber X S₃
  have hpre : ∀ i : Fin 3, (T.induce (F i)).Preconnected := fun i ↦ by
    fin_cases i
    exacts [hTD'.preconnected_fiber _, hTD'.preconnected_fiber _,
      (hTD'.connected_bagFiber hconn₃).preconnected]
  have hadj_last : (bagCompletionGraph X).Adj (f vm) (f v₀) := by
    apply f.map_adj_iff.2
    have hc := TauCeti.cycleGraph_adj_add_one (m := m) (by omega) vm
    have heq : vm + 1 = v₀ := by
      apply Fin.ext; change (m - 1 + (1 : Fin m).val) % m = 0
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), show m - 1 + 1 = m by omega,
        Nat.mod_self]
    rwa [heq] at hc
  obtain ⟨t₀₁, ht₀₁⟩ := hTD'.exists_bag_of_adj (f.map_adj_iff.2 (cycleGraph_adj_mk_succ hm 0
    (by omega)))
  obtain ⟨t₁₂, ht₁₂⟩ := hTD'.exists_bag_of_adj (f.map_adj_iff.2 (cycleGraph_adj_mk_succ hm 1
    (by omega)))
  obtain ⟨t₂₀, ht₂₀⟩ := hTD'.exists_bag_of_adj hadj_last
  have hmem2 : f v₂ ∈ S₃ := ⟨2, le_rfl, by omega, by simp [g, v₂, show 2 < m by omega]⟩
  have hmem_last : f vm ∈ S₃ := ⟨m - 1, by omega, by omega,
    by simp [g, vm, show m - 1 < m by omega]⟩
  have hinter : ∀ a b : Fin 3, (F a ∩ F b).Nonempty := fun a b ↦ by
    fin_cases a <;> fin_cases b
    exacts [⟨t₀₁, ht₀₁.1, ht₀₁.1⟩, ⟨t₀₁, ht₀₁.1, ht₀₁.2⟩, ⟨t₂₀, ht₂₀.2, f vm, ht₂₀.1, hmem_last⟩,
      ⟨t₀₁, ht₀₁.2, ht₀₁.1⟩, ⟨t₀₁, ht₀₁.2, ht₀₁.2⟩, ⟨t₁₂, ht₁₂.1, f v₂, ht₁₂.2, hmem2⟩,
      ⟨t₂₀, ⟨f vm, ht₂₀.1, hmem_last⟩, ht₂₀.2⟩, ⟨t₁₂, ⟨f v₂, ht₁₂.2, hmem2⟩, ht₁₂.1⟩,
      ⟨t₁₂, ⟨f v₂, ht₁₂.2, hmem2⟩, ⟨f v₂, ht₁₂.2, hmem2⟩⟩]
  obtain ⟨t, ht⟩ := h.isTree.iInter_nonempty_of_preconnected hpre hinter
  have ht0 : f v₀ ∈ X t := Set.mem_iInter.mp ht 0
  have ht1 : f v₁ ∈ X t := Set.mem_iInter.mp ht 1
  obtain ⟨_, hxt, k, hk2, hkd, rfl⟩ := Set.mem_iInter.mp ht 2
  have hkm : k < m := by omega
  have hgk : g k = f ⟨k, hkm⟩ := by simp [g, hkm]
  rw [hgk] at hxt
  let j : Fin m := ⟨k, hkm⟩
  have hne0j : v₀ ≠ j := fun h ↦ by have : 0 = k := congrArg Fin.val h; omega
  have hne1j : v₁ ≠ j := fun h ↦ by have : 1 = k := congrArg Fin.val h; omega
  have hc0j : (cycleGraph m).Adj v₀ j := f.map_adj_iff.1 ⟨f.injective.ne hne0j, t, ht0, hxt⟩
  have hc1j : (cycleGraph m).Adj v₁ j := f.map_adj_iff.1 ⟨f.injective.ne hne1j, t, ht1, hxt⟩
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have step_val {a b : Fin m} (heq : b = a + 1) : b.val = (a.val + 1) % m := by
    rw [heq, Fin.val_add, h1m]
  have hv0 : v₀.val = 0 := rfl; have hv1 : v₁.val = 1 := rfl; have hjval : j.val = k := rfl
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc0j with hj0 | h0j <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc1j with hj1 | h1j
  · have h := step_val hj0; rw [hv0, hjval, zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
  · have h := step_val hj0; rw [hv0, hjval, zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
  · have ha := step_val h0j; have hb := step_val hj1
    rw [hv1, hjval, Nat.mod_eq_of_lt (by omega : 1 + 1 < m)] at hb
    rw [hv0, hjval, hb, Nat.mod_eq_of_lt (by omega : 2 + 1 < m)] at ha; omega
  · have hb := step_val h1j; rw [hv1, hjval] at hb
    by_cases hlt : k + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hb; omega
    · rw [show k + 1 = m by omega, Nat.mod_self] at hb; omega

private def attachLeafGraph {I : Type*} (T : SimpleGraph I) (t₀ : I) : SimpleGraph (Option I) where
  Adj | some x, some y => T.Adj x y | some x, none => x = t₀ | none, some y => y = t₀
      | none, none => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private lemma isTree_attachLeafGraph {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t₀ : I) :
    (attachLeafGraph T t₀).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · have to_t₀ : ∀ a : Option I, (attachLeafGraph T t₀).Reachable (some t₀) a
      | none => Adj.reachable (rfl : (attachLeafGraph T t₀).Adj (some t₀) none)
      | some x => let ⟨p⟩ := hT.connected t₀ x; ⟨p.map { toFun := some, map_rel' := id }⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b), ⟨none⟩⟩
  · intro a c hc
    by_cases hnone : none ∈ c.support
    · have hc' := hc.rotate hnone
      let cr := c.rotate none hnone
      have hadj1 := cr.adj_snd hc'.not_nil; have hadj2 := cr.adj_penultimate hc'.not_nil
      have hsnd : cr.snd = some t₀ := by
        rcases hs : cr.snd with _ | y <;> rw [hs] at hadj1
        exacts [hadj1.elim, congrArg some hadj1]
      have hpen : cr.penultimate = some t₀ := by
        rcases hp : cr.penultimate with _ | x <;> rw [hp] at hadj2
        exacts [hadj2.elim, congrArg some hadj2]
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · let S : Set (Option I) := {z | z.isSome}
      have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
        cases z with | none => exact (hnone hz).elim | some _ => rfl
      let cS := c.induce S hsub
      have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
      let f : (attachLeafGraph T t₀).induce S →g T :=
        { toFun := fun z ↦ z.1.get z.2
          map_rel' := fun {z₁ z₂} hadj ↦ by
            rcases z₁ with ⟨_ | _, h₁⟩ <;> rcases z₂ with ⟨_ | _, h₂⟩ <;>
              cases h₁ <;> cases h₂; exact hadj }
      have hfinj : Function.Injective f := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂; exact Subtype.ext (congrArg some heq)
      exact hT.isAcyclic (cS.map f) (hcS.map hfinj)

private lemma hasTreewidthLe_of_isChordal_aux :
    ∀ n : ℕ, ∀ {U : Type*} [Finite U] (H : SimpleGraph U) (k : ℕ),
      Nat.card U = n → H.IsChordal → H.cliqueNum ≤ k + 1 → H.HasTreewidthLe k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U _ H k hn hH hcl; classical
    let _ : Fintype U := Fintype.ofFinite U
    by_cases hle1 : Nat.card U ≤ 1
    · exact H.hasTreewidthLe_natCard_sub_one.mono (by omega)
    · have : Nonempty U := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      obtain ⟨v, hv⟩ := hH.exists_isSimplicial
      let S : Set U := {v}ᶜ
      have hv_notMem : v ∉ S := by simp [S]
      have hcardS : Nat.card S < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → U) Subtype.coe_injective
          (by rwa [Subtype.range_coe])
      obtain ⟨m, T', X', hTD', hbags'⟩ := ih (Nat.card S) hcardS (H.induce S) k rfl (hH.induce S)
        ((H.cliqueNum_induce_le S).trans hcl)
      have hNS_cl : (H.induce S).IsClique {u : S | H.Adj v u.1} := fun a ha b hb hne ↦
        hv ha hb (Subtype.coe_ne_coe.mpr hne)
      obtain ⟨t₀, ht₀⟩ := hTD'.exists_subset_bag_of_isClique (Set.toFinite _) hNS_cl
      let T : SimpleGraph (Option (Fin m)) := attachLeafGraph T' t₀
      let X : Option (Fin m) → Set U := fun
        | some t => Subtype.val '' X' t | none => insert v (H.neighborSet v)
      apply HasTreewidthLe.of_finite (T := T) (X := X)
      refine ⟨⟨isTree_attachLeafGraph hTD'.isTree t₀, ?_, ?_, ?_⟩, ?_⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact ⟨none, by simp [X, hxv]⟩
        · obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex ⟨x, hxv⟩; exact ⟨some t, ⟨x, hxv⟩, ht, rfl⟩
      · intro x y hadj
        by_cases hxv : x = v
        · subst hxv; exact ⟨none, Set.mem_insert _ _, Set.mem_insert_of_mem _ hadj⟩
        · by_cases hyv : y = v
          · subst hyv; exact ⟨none, Set.mem_insert_of_mem _ hadj.symm, Set.mem_insert _ _⟩
          · obtain ⟨t, htx, hty⟩ := hTD'.exists_bag_of_adj (u := ⟨x, hxv⟩) (v := ⟨y, hyv⟩) hadj
            exact ⟨some t, ⟨⟨x, hxv⟩, htx, rfl⟩, ⟨⟨y, hyv⟩, hty, rfl⟩⟩
      · intro x
        by_cases hxv : x = v
        · subst hxv
          have hset : {o : Option (Fin m) | x ∈ X o} = {none} := by
            ext (_ | t)
            · simp [X]
            · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false, X,
                Set.mem_image, not_exists, not_and]
              exact fun y _ hyx ↦ y.2 (Set.mem_singleton_iff.mpr hyx)
          rw [hset]; exact Preconnected.of_subsingleton
        · have hmem_some (t : Fin m) : x ∈ X (some t) ↔ (⟨x, hxv⟩ : S) ∈ X' t := by
            simp only [X, Set.mem_image]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
                have heq : y = ⟨x, hxv⟩ := Subtype.ext hyx; exact heq ▸ hy,
              fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩⟩
          let liftReach {t₁ t₂ : Fin m} {hx₁ : x ∈ X (some t₁)} {hx₂ : x ∈ X (some t₂)} :
              (T.induce {o | x ∈ X o}).Reachable ⟨some t₁, hx₁⟩ ⟨some t₂, hx₂⟩ := by
            obtain ⟨p⟩ := hTD'.preconnected_fiber ⟨x, hxv⟩
              ⟨t₁, (hmem_some t₁).mp hx₁⟩ ⟨t₂, (hmem_some t₂).mp hx₂⟩
            let φ : T'.induce {t | (⟨x, hxv⟩ : S) ∈ X' t} →g T.induce {o | x ∈ X o} :=
              { toFun := fun z ↦ ⟨some z.1, (hmem_some z.1).mpr z.2⟩, map_rel' := fun h ↦ h }
            exact ⟨p.map φ⟩
          by_cases hadj_vx : H.Adj v x
          · have ht₀_mem : x ∈ X (some t₀) := (hmem_some t₀).mpr (ht₀ hadj_vx)
            have hnone_mem : x ∈ X none := Set.mem_insert_of_mem _ hadj_vx
            have hadj_leaf : (T.induce {o | x ∈ X o}).Adj
                ⟨some t₀, ht₀_mem⟩ ⟨none, hnone_mem⟩ := rfl
            have to_t₀ : ∀ o : {o | x ∈ X o},
                (T.induce {o | x ∈ X o}).Reachable ⟨some t₀, ht₀_mem⟩ o := by
              rintro ⟨_ | _, _⟩; exacts [hadj_leaf.reachable, liftReach]
            exact fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b)
          · have hnone_not : x ∉ X none := by
              simp only [X, Set.mem_insert_iff, mem_neighborSet, not_or]; exact ⟨hxv, hadj_vx⟩
            rintro ⟨_ | _, ho₁⟩ ⟨_ | _, ho₂⟩
            exacts [(hnone_not ho₁).elim, (hnone_not ho₁).elim, (hnone_not ho₂).elim, liftReach]
      · rintro (_ | t)
        · refine ⟨Set.toFinite _, ?_⟩
          let s : Finset U := (Set.toFinite (insert v (H.neighborSet v))).toFinset
          have hs_coe : (s : Set U) = insert v (H.neighborSet v) := Set.Finite.coe_toFinset _
          have hs_cl : H.IsClique (s : Set U) := by
            rw [hs_coe, isClique_insert]; exact ⟨(isSimplicial_iff).mp hv, fun _ hw _ ↦ hw⟩
          change (insert v (H.neighborSet v)).ncard ≤ k + 1
          rw [← hs_coe, Set.ncard_coe_finset]; exact hs_cl.card_le_cliqueNum.trans hcl
        · refine ⟨Set.toFinite _, ?_⟩
          change (Subtype.val '' X' t).ncard ≤ k + 1
          rw [Set.ncard_image_of_injective _ Subtype.coe_injective]; exact (hbags' t).2

/-- On `[Finite V]`, `G.HasTreewidthLe k` iff `G` has a chordal supergraph `G'` with
`G'.cliqueNum ≤ k + 1`. -/
theorem hasTreewidthLe_iff_exists_isChordal_supergraph [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔ ∃ G' : SimpleGraph V, G ≤ G' ∧ G'.IsChordal ∧ G'.cliqueNum ≤ k + 1 := by
  refine ⟨fun ⟨n, T, X, hTD, hbags⟩ ↦ ⟨bagCompletionGraph X, le_bagCompletionGraph hTD,
    isChordal_bagCompletionGraph hTD, ?_⟩, fun ⟨G', hle, hch, hcl⟩ ↦
      (hasTreewidthLe_of_isChordal_aux (Nat.card V) G' k rfl hch hcl).anti hle⟩
  have htw' : (bagCompletionGraph X).HasTreewidthLe k :=
    ⟨n, T, X, isTreeDecomposition_bagCompletionGraph hTD, hbags⟩
  exact (bagCompletionGraph X).cliqueNum_le_treewidth_add_one.trans
    (Nat.add_le_add_right (treewidth_le_iff_hasTreewidthLe.mpr htw') 1)

/-- On `[Finite V]`, `G.treewidth ≤ k` iff `G` has a chordal supergraph `G'` with
`G'.cliqueNum ≤ k + 1`. -/
theorem treewidth_le_iff_exists_isChordal_supergraph [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ ∃ G' : SimpleGraph V, G ≤ G' ∧ G'.IsChordal ∧ G'.cliqueNum ≤ k + 1 :=
  treewidth_le_iff_hasTreewidthLe.trans hasTreewidthLe_iff_exists_isChordal_supergraph

/-- Every finite chordal graph `G` satisfies `G.treewidth = G.cliqueNum - 1`. -/
theorem IsChordal.treewidth_eq_cliqueNum_sub_one [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.treewidth = G.cliqueNum - 1 :=
  le_antisymm (treewidth_le_iff_exists_isChordal_supergraph.mpr ⟨G, le_rfl, hG, by omega⟩)
    G.cliqueNum_sub_one_le_treewidth

/-- Every simple graph `G` on a finite vertex type `V` is `(G.treewidth + 1)`-colorable. -/
theorem colorable_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    G.Colorable (G.treewidth + 1) := by
  obtain ⟨G', hle, hch, hcl⟩ := (treewidth_le_iff_exists_isChordal_supergraph (G := G)).mp le_rfl
  have hcolG' : G'.Colorable (G.treewidth + 1) := by
    rw [← chromaticNumber_le_iff_colorable, hch.chromaticNumber_eq_cliqueNum]
    exact Nat.cast_le.mpr hcl
  exact hcolG'.mono_left hle

/-- On a finite vertex type `V`, `G.chromaticNumber ≤ G.treewidth + 1` in `ℕ∞`. -/
theorem chromaticNumber_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.treewidth + 1 :=
  G.colorable_treewidth_add_one.chromaticNumber_le

/-- Minor monotonicity of `SimpleGraph.HasTreewidthLe` across arbitrary vertex types. -/
theorem HasTreewidthLe.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (hHG : IsMinor H G) (hG : G.HasTreewidthLe k) : H.HasTreewidthLe k := by
  classical
  rcases (isMinor_iff _ _).mp hHG with ⟨B, hB⟩
  rcases hG with ⟨n, T, X, hTD, hbags⟩
  let Y : Fin n → Set W := fun t ↦ {w : W | (X t ∩ B w).Nonempty}
  refine ⟨n, T, Y, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
    exact hTD.bagFiber_nonempty (hB.nonempty w)
  · intro u v hadj
    obtain ⟨t, htu, htv⟩ := hTD.bagFiber_inter_nonempty (.inr (hB.exists_adj hadj))
    exact ⟨t, htu, htv⟩
  · exact fun w ↦ (hTD.connected_bagFiber (hB.connected w)).preconnected
  · have hfinX : (X t).Finite := (hbags t).1
    let pick : W → V := fun w ↦
      if hw : (X t ∩ B w).Nonempty then hw.some else (hB.nonempty w).some
    have hpick_eq {w : W} (hne : (X t ∩ B w).Nonempty) : pick w = hne.some := by
      simp only [pick, hne, ↓reduceDIte]
    have hmaps : ∀ w ∈ Y t, pick w ∈ X t := fun w hw ↦ by
      rw [hpick_eq hw]; exact (Set.Nonempty.some_mem hw).1
    have hinj : Set.InjOn pick (Y t) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      have hm₁ : pick w₁ ∈ B w₁ := by rw [hpick_eq hw₁]; exact (Set.Nonempty.some_mem hw₁).2
      have hm₂ : pick w₁ ∈ B w₂ := by rw [heq, hpick_eq hw₂]; exact (Set.Nonempty.some_mem hw₂).2
      exact Set.disjoint_left.mp (hB.disjoint hne) hm₁ hm₂
    exact ⟨(hfinX.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj,
      (Set.ncard_le_ncard_of_injOn pick hmaps hinj hfinX).trans (hbags t).2⟩

/-- Minor monotonicity of `SimpleGraph.treewidth` on finite vertex types. -/
theorem IsMinor.treewidth_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsMinor H G) : H.treewidth ≤ G.treewidth :=
  treewidth_le_iff_hasTreewidthLe.mpr (G.hasTreewidthLe_treewidth.of_isMinor hHG)

/-- Every simple cycle `c` in `G` exhibits $K_3$ (`completeGraph (Fin 3)`) as a minor of `G`. -/
theorem Walk.IsCycle.isMinor_completeGraph_fin3 {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : IsMinor (completeGraph (Fin 3)) G := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  let B : Fin 3 → Set V := fun
    | 0 => {u} | 1 => {c.getVert 1}
    | 2 => {w | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 + (c.length - 3) ∧ c.getVert k = w}
  have hne01 : u ≠ c.getVert 1 := fun h ↦ by
    have := (hc.getVert_endpoint_iff (i := 1) (by omega)).mp h.symm; omega
  have hdisj02 : u ∉ B 2 := fun ⟨k, hk2, hkd, hk⟩ ↦ by
    have := (hc.getVert_endpoint_iff (i := k) (by omega)).mp hk; omega
  have hdisj12 : c.getVert 1 ∉ B 2 := fun ⟨k, hk2, hkd, hk⟩ ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hk; omega
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i
    exacts [Set.singleton_nonempty u, Set.singleton_nonempty _,
      ⟨c.getVert 2, 2, le_rfl, by omega, rfl⟩]
  · intro i; fin_cases i
    · exact (connected_iff _).mpr ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by simp_all [B], ⟨⟨u, rfl⟩⟩⟩
    · exact (connected_iff _).mpr ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by simp_all [B], ⟨⟨c.getVert 1, rfl⟩⟩⟩
    · exact connected_induce_range_step c.getVert fun i hi ↦ c.adj_getVert_succ (by omega)
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, Set.disjoint_singleton.mpr hne01,
      Set.disjoint_singleton_left.mpr hdisj02, Set.disjoint_singleton.mpr hne01.symm,
      absurd rfl hij, Set.disjoint_singleton_left.mpr hdisj12,
      Set.disjoint_singleton_right.mpr hdisj02, Set.disjoint_singleton_right.mpr hdisj12,
      absurd rfl hij]
  · have hadj01 : G.Adj u (c.getVert 1) := by simpa using c.adj_getVert_succ (i := 0) (by omega)
    have hadj12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have hadj_pen : G.Adj (c.getVert (c.length - 1)) u := by
      simpa [Walk.penultimate] using c.adj_penultimate hc.not_nil
    have hmem_pen : c.getVert (c.length - 1) ∈ B 2 := ⟨c.length - 1, by omega, by omega, rfl⟩
    have hmem2 : c.getVert 2 ∈ B 2 := ⟨2, le_rfl, by omega, rfl⟩
    intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ⟨u, rfl, c.getVert 1, rfl, hadj01⟩,
      ⟨u, rfl, _, hmem_pen, hadj_pen.symm⟩, ⟨c.getVert 1, rfl, u, rfl, hadj01.symm⟩, absurd rfl hij,
      ⟨c.getVert 1, rfl, c.getVert 2, hmem2, hadj12⟩, ⟨_, hmem_pen, u, rfl, hadj_pen⟩,
      ⟨c.getVert 2, hmem2, c.getVert 1, rfl, hadj12.symm⟩, absurd rfl hij]

/-- `G` is acyclic if and only if `G` excludes $K_3$ (`completeGraph (Fin 3)`) as a minor. -/
theorem isAcyclic_iff_not_isMinor_completeGraph_fin3 {G : SimpleGraph V} :
    G.IsAcyclic ↔ ¬ IsMinor (completeGraph (Fin 3)) G := by
  classical
  refine ⟨fun hG hmin ↦ ?_, fun hnot _ _ hc ↦ hnot hc.isMinor_completeGraph_fin3⟩
  rcases (isMinor_iff _ _).mp hmin with ⟨B, hB⟩
  have adj3 {i j : Fin 3} (hne : i ≠ j) : (completeGraph (Fin 3)).Adj i j := hne
  obtain ⟨x₀₁, hx₀₁, x₁₀, hx₁₀, hadj₀₁⟩ := hB.exists_adj (adj3 (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨x₁₂, hx₁₂, x₂₁, hx₂₁, hadj₁₂⟩ := hB.exists_adj (adj3 (by decide : (1 : Fin 3) ≠ 2))
  obtain ⟨x₂₀, hx₂₀, x₀₂, hx₀₂, hadj₂₀⟩ := hB.exists_adj (adj3 (by decide : (2 : Fin 3) ≠ 0))
  let ι (i : Fin 3) : G.induce (B i) →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  obtain ⟨p₀⟩ := (hB.connected 0).preconnected ⟨x₀₂, hx₀₂⟩ ⟨x₀₁, hx₀₁⟩
  obtain ⟨p₁⟩ := (hB.connected 1).preconnected ⟨x₁₀, hx₁₀⟩ ⟨x₁₂, hx₁₂⟩
  obtain ⟨p₂⟩ := (hB.connected 2).preconnected ⟨x₂₁, hx₂₁⟩ ⟨x₂₀, hx₂₀⟩
  let P₀ : G.Walk x₀₂ x₀₁ := p₀.toPath.val.map (ι 0)
  let P₁ : G.Walk x₁₀ x₁₂ := p₁.toPath.val.map (ι 1)
  let P₂ : G.Walk x₂₁ x₂₀ := p₂.toPath.val.map (ι 2)
  have hP₀ : P₀.IsPath := p₀.toPath.property.map Subtype.coe_injective
  have hP₁ : P₁.IsPath := p₁.toPath.property.map Subtype.coe_injective
  have hP₂ : P₂.IsPath := p₂.toPath.property.map Subtype.coe_injective
  have hsupp (i : Fin 3) {a b : B i} (q : (G.induce (B i)).Walk a b) :
      ∀ z ∈ (q.map (ι i)).support, z ∈ B i := fun _ hz ↦ by
    rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨w, _, rfl⟩; exact w.2
  have hP₀_supp := hsupp 0 p₀.toPath.val; have hP₁_supp := hsupp 1 p₁.toPath.val
  have hP₂_supp := hsupp 2 p₂.toPath.val
  have hdisj01 := Set.disjoint_left.mp (hB.disjoint (by decide : (0 : Fin 3) ≠ 1))
  have hdisj12 := Set.disjoint_left.mp (hB.disjoint (by decide : (1 : Fin 3) ≠ 2))
  have hdisj02 := Set.disjoint_left.mp (hB.disjoint (by decide : (0 : Fin 3) ≠ 2))
  let Q : G.Walk x₁₀ x₂₀ := P₁.append (.cons hadj₁₂ P₂)
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_append]
    have hcons : (Walk.cons hadj₁₂ P₂).IsPath := hP₂.cons (fun h ↦ hdisj12 hx₁₂ (hP₂_supp _ h))
    refine ⟨hP₁, hcons.tail, fun z hz₁ hz₂ ↦ ?_⟩
    have hz₂' := List.mem_of_mem_tail hz₂
    rw [Walk.support_cons, List.mem_cons] at hz₂'
    exact hz₂'.elim (fun h ↦ hcons.start_notMem_tail_support (h ▸ hz₂))
      (fun h ↦ hdisj12 (hP₁_supp z hz₁) (hP₂_supp z h))
  have hPQ_disj : P₀.reverse.support.Disjoint Q.support := fun z hz₀ hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz₀
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hzQ
    rcases hzQ with hz₁ | rfl | hz₂
    · exact hdisj01 (hP₀_supp z hz₀) (hP₁_supp z hz₁)
    · exact hdisj01 (hP₀_supp z hz₀) hx₁₂
    · exact hdisj02 (hP₀_supp z hz₀) (hP₂_supp z hz₂)
  have hedge_ne : s(x₀₁, x₁₀) ≠ s(x₂₀, x₀₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [hdisj02 hx₀₁ hx₂₀, hdisj12 hx₁₀ hx₂₀]
  exact hG _ (hP₀.reverse.isCycle_cons_append_cons_reverse hQ_path hPQ_disj hadj₀₁ hadj₂₀ hedge_ne)

/-- On a finite vertex type `V`, `G.treewidth ≤ 1` if and only if `G` is acyclic (a forest). -/
theorem treewidth_le_one_iff_isAcyclic [Finite V] {G : SimpleGraph V} :
    G.treewidth ≤ 1 ↔ G.IsAcyclic := by
  classical
  refine ⟨fun htw ↦ isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hmin ↦ ?_, fun hacyc ↦ ?_⟩
  · have hle := hmin.treewidth_le; rw [treewidth_completeGraph_fin] at hle; omega
  · rw [treewidth_le_iff_exists_isChordal_supergraph]
    refine ⟨G, le_rfl, hacyc.isChordal, ?_⟩
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum; rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    let f : Fin 3 → V := fun | 0 => a | 1 => b | 2 => c
    have hfinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [rfl, (hab hij).elim, (hac hij).elim, (hab hij.symm).elim, rfl, (hbc hij).elim,
        (hac hij.symm).elim, (hbc hij.symm).elim, rfl]
    have hadj_ab := hs.isClique (hts (by simp)) (hts (by simp)) hab
    have hadj_bc := hs.isClique (hts (by simp)) (hts (by simp)) hbc
    have hadj_ac := hs.isClique (hts (by simp)) (hts (by simp)) hac
    have hfadj : ∀ ⦃i j : Fin 3⦄, (completeGraph (Fin 3)).Adj i j → G.Adj (f i) (f j) := by
      intro i j hij; fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hadj_ab, hadj_ac, hadj_ab.symm, absurd rfl hij, hadj_bc,
        hadj_ac.symm, hadj_bc.symm, absurd rfl hij]
    exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hacyc
      (IsMinor.of_injective_of_adj hfinj hfadj)

/-- On a finite vertex type `V`, `G.treewidth = 1` if and only if `G` is acyclic and `G ≠ ⊥`. -/
theorem treewidth_eq_one_iff [Finite V] {G : SimpleGraph V} :
    G.treewidth = 1 ↔ G.IsAcyclic ∧ G ≠ ⊥ := by
  rw [show G.treewidth = 1 ↔ G.treewidth ≤ 1 ∧ G.treewidth ≠ 0 by omega,
    treewidth_le_one_iff_isAcyclic, ne_eq, treewidth_eq_zero_iff]

end ChordalAndMinors

section Witnesses

/-- The `3`-vertex path graph `pathGraph 3` is a forest with edges and has treewidth `1`. -/
theorem treewidth_pathGraph_three : (pathGraph 3).treewidth = 1 := by
  refine treewidth_eq_one_iff.mpr ⟨isAcyclic_pathGraph 3, fun hbot ↦ ?_⟩
  have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  rw [hbot] at hadj; exact hadj

/-- The `4`-cycle `cycleGraph 4` has treewidth `2` (non-chordal witness of width `2`). -/
theorem treewidth_cycleGraph_four : (cycleGraph 4).treewidth = 2 := by
  let G' : SimpleGraph (Fin 4) := diamondGraph.comap (Equiv.swap (2 : Fin 4) 3)
  let iso : G' ≃g diamondGraph := { toEquiv := Equiv.swap 2 3, map_rel_iff' := Iff.rfl }
  have hch' : G'.IsChordal := iso.isChordal_iff.mpr isChordal_diamondGraph
  apply le_antisymm
  · rw [treewidth_le_iff_exists_isChordal_supergraph]
    refine ⟨G', fun u v hadj ↦ ?_, hch', ?_⟩
    · change diamondGraph.Adj (Equiv.swap 2 3 u) (Equiv.swap 2 3 v)
      rw [diamondGraph_adj]; revert hadj; fin_cases u <;> fin_cases v <;> decide
    · have htw_eq : G'.treewidth = 2 := by
        rw [iso.treewidth_eq, isChordal_diamondGraph.treewidth_eq_cliqueNum_sub_one,
          cliqueNum_diamondGraph]
      have htw_cl := hch'.treewidth_eq_cliqueNum_sub_one
      have hpos : 0 < G'.cliqueNum := Nat.pos_of_ne_zero G'.cliqueNum_ne_zero_of_finite
      omega
  · by_contra! hlt
    exact not_isChordal_cycleGraph_four (treewidth_le_one_iff_isAcyclic.mp (by omega)).isChordal

/-- The complete graph `completeGraph (Fin 4)` has treewidth `3`. -/
theorem treewidth_completeGraph_fin_four : (completeGraph (Fin 4)).treewidth = 3 :=
  treewidth_completeGraph_fin 4

/-- `[Nontrivial]` separation witness on `Fin 4` for `HasTreewidthLe` at widths `1` and `2`. -/
theorem exists_nontrivial_hasTreewidthLe_and_not :
    (cycleGraph 4).HasTreewidthLe 2 ∧ ¬ (cycleGraph 4).HasTreewidthLe 1 ∧
      ¬ (completeGraph (Fin 4)).HasTreewidthLe 2 := by
  simp only [← treewidth_le_iff_hasTreewidthLe, treewidth_cycleGraph_four,
    treewidth_completeGraph_fin_four]; omega

/-- `[Nontrivial]` separation witness on `Fin 2` for `IsTreeDecomposition`: the single-bag
decomposition is a tree decomposition of $K_2$, whereas singleton bags on the tree $P_2$ fail
edge coverage. -/
theorem exists_nontrivial_isTreeDecomposition_and_not :
    (completeGraph (Fin 2)).IsTreeDecomposition (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) ∧
      ¬ (completeGraph (Fin 2)).IsTreeDecomposition (pathGraph 2) (fun i ↦ {i}) := by
  refine ⟨(completeGraph (Fin 2)).isTreeDecomposition_trivial, fun hTD ↦ ?_⟩
  obtain ⟨t, h0, h1⟩ := hTD.exists_bag_of_adj (show (completeGraph (Fin 2)).Adj 0 1 by decide)
  rw [Set.mem_singleton_iff] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

/-- `[Nontrivial]` separation witness on `Fin 2` for `IsTreeDecompositionOfWidthLe`: the single-bag
decomposition of $K_2$ has width at most `1` but not width at most `0`. -/
theorem exists_nontrivial_isTreeDecompositionOfWidthLe_and_not :
    (completeGraph (Fin 2)).IsTreeDecompositionOfWidthLe
        (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) 1 ∧
      ¬ (completeGraph (Fin 2)).IsTreeDecompositionOfWidthLe
        (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) 0 := by
  refine ⟨⟨(completeGraph (Fin 2)).isTreeDecomposition_trivial, fun _ ↦
    ⟨Set.finite_univ, by rw [Set.ncard_univ]; simp⟩⟩, fun h0 ↦ ?_⟩
  have hle := (h0.2 0).2
  rw [Set.ncard_univ, Nat.card_fin] at hle
  omega

end Witnesses

end SimpleGraph
