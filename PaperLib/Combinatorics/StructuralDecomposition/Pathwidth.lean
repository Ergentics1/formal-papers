module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Basic.Finite.Sum

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Path Decompositions, Pathwidth, Minor Monotonicity, and Separation from Treewidth

This module develops Robertson and Seymour's theory of path decompositions and pathwidth on
canonical `SimpleGraph` carriers across arbitrary and finite vertex types:

1. **Path decompositions, width bounds, and pathwidth**: vertex cover, edge cover, linear bag
   interpolation over `Fin m`, bounded-width path decompositions, isomorphism invariance,
   spanning-subgraph antitonicity, and the single-bag decomposition.
2. **Pathwidth as linear treewidth and exact formulas**: order-convexity characterization of
   preconnected induced subgraphs of `SimpleGraph.pathGraph`, unconditional equivalence between
   path decompositions and tree decompositions over `SimpleGraph.pathGraph`, domination of
   treewidth and clique number (`cliqueNum - 1 ≤ treewidth ≤ pathwidth ≤ Nat.card V - 1`), and
   exact formulas for complete graphs, edgeless graphs, and path graphs.
3. **Minor monotonicity, disjoint-sum law, vertex deletion, and separation from treewidth**:
   stability under connected branch-set graph minors, induced embeddings, and induced subgraphs;
   the exact disjoint-sum law `(G ⊕g H).pathwidth = max G.pathwidth H.pathwidth`; the one-vertex
   deletion bound `G.pathwidth ≤ (G.induce {v}ᶜ).pathwidth + 1`; and the `7`-vertex subdivided
   `3`-claw tree `SimpleGraph.subdividedClawGraph` witnessing strict separation
   `treewidth = 1 < 2 = pathwidth`.

## Main declarations

* `SimpleGraph.IsPathDecomposition`, `SimpleGraph.IsPathDecompositionOfWidthLe`,
  `SimpleGraph.HasPathwidthLe`, `SimpleGraph.pathwidth`: path decompositions and pathwidth,
  together with `SimpleGraph.isPathDecomposition_def`, `SimpleGraph.isPathDecomposition_iff`,
  `SimpleGraph.IsPathDecomposition.one_le`, `SimpleGraph.IsPathDecomposition.iUnion_eq_univ`,
  `SimpleGraph.IsPathDecomposition.exists_mem_of_vertex`,
  `SimpleGraph.IsPathDecomposition.exists_bag_of_adj`,
  `SimpleGraph.IsPathDecomposition.inter_subset_of_le`, `SimpleGraph.IsPathDecomposition.anti`,
  `SimpleGraph.isPathDecomposition_trivial`, `SimpleGraph.isPathDecompositionOfWidthLe_def`,
  `SimpleGraph.isPathDecompositionOfWidthLe_iff`, `SimpleGraph.hasPathwidthLe_def`,
  `SimpleGraph.hasPathwidthLe_iff`, `SimpleGraph.HasPathwidthLe.mono`,
  `SimpleGraph.HasPathwidthLe.anti`, `SimpleGraph.Iso.hasPathwidthLe_iff`,
  `SimpleGraph.hasPathwidthLe_natCard_sub_one`, `SimpleGraph.pathwidth_def`,
  `SimpleGraph.hasPathwidthLe_pathwidth`, `SimpleGraph.pathwidth_le_iff`,
  `SimpleGraph.pathwidth_le_natCard_sub_one`, `SimpleGraph.pathwidth_mono`, and
  `SimpleGraph.Iso.pathwidth_eq`.
* `SimpleGraph.preconnected_induce_pathGraph_iff`,
  `SimpleGraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph`,
  `SimpleGraph.isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph`,
  `SimpleGraph.HasPathwidthLe.hasTreewidthLe`, `SimpleGraph.treewidth_le_pathwidth`,
  `SimpleGraph.cliqueNum_sub_one_le_pathwidth`, `SimpleGraph.pathwidth_top`,
  `SimpleGraph.pathwidth_completeGraph_fin`, `SimpleGraph.pathwidth_eq_zero_iff`,
  `SimpleGraph.pathwidth_bot`, `SimpleGraph.pathwidth_pathGraph_of_two_le`: linear-treewidth
  characterization, treewidth comparison, and exact pathwidth formulas.
* `SimpleGraph.HasPathwidthLe.of_isMinor`, `SimpleGraph.IsMinor.pathwidth_le`,
  `SimpleGraph.Embedding.hasPathwidthLe`, `SimpleGraph.Embedding.pathwidth_le`,
  `SimpleGraph.HasPathwidthLe.induce`, `SimpleGraph.pathwidth_induce_le`,
  `SimpleGraph.hasPathwidthLe_sum_iff`, `SimpleGraph.pathwidth_sum`: minor monotonicity and the
  disjoint-sum law.
* `SimpleGraph.HasPathwidthLe.of_induce_compl_singleton`,
  `SimpleGraph.pathwidth_le_induce_compl_singleton_add_one`, `SimpleGraph.subdividedClawGraph`,
  `SimpleGraph.subdividedClawGraph_def`, `SimpleGraph.subdividedClawGraph_adj`,
  `SimpleGraph.instDecidableRelSubdividedClawGraphAdj`,
  `SimpleGraph.isTree_subdividedClawGraph`, `SimpleGraph.treewidth_subdividedClawGraph`,
  `SimpleGraph.pathwidth_subdividedClawGraph`, `SimpleGraph.exists_isTree_treewidth_lt_pathwidth`,
  `SimpleGraph.exists_nontrivial_hasPathwidthLe_and_not`: vertex-deletion step bound and the
  subdivided `3`-claw separation between treewidth and pathwidth.

## Source correspondence

* `\label{subsec:sd_pathwidth_rankwidth}` — subsection overview for path decompositions and
  pathwidth.
* `\label{def:sd_pathwidth}` —
  `SimpleGraph.IsPathDecomposition`, `SimpleGraph.isPathDecomposition_def`,
  `SimpleGraph.isPathDecomposition_iff`, `SimpleGraph.IsPathDecomposition.one_le`,
  `SimpleGraph.IsPathDecomposition.iUnion_eq_univ`,
  `SimpleGraph.IsPathDecomposition.exists_mem_of_vertex`,
  `SimpleGraph.IsPathDecomposition.exists_bag_of_adj`,
  `SimpleGraph.IsPathDecomposition.inter_subset_of_le`, `SimpleGraph.IsPathDecomposition.anti`,
  `SimpleGraph.isPathDecomposition_trivial`, `SimpleGraph.IsPathDecompositionOfWidthLe`,
  `SimpleGraph.isPathDecompositionOfWidthLe_def`, `SimpleGraph.isPathDecompositionOfWidthLe_iff`,
  `SimpleGraph.HasPathwidthLe`, `SimpleGraph.hasPathwidthLe_def`,
  `SimpleGraph.hasPathwidthLe_iff`, `SimpleGraph.HasPathwidthLe.mono`,
  `SimpleGraph.HasPathwidthLe.anti`, `SimpleGraph.Iso.hasPathwidthLe_iff`,
  `SimpleGraph.hasPathwidthLe_natCard_sub_one`, `SimpleGraph.pathwidth`,
  `SimpleGraph.pathwidth_def`, `SimpleGraph.hasPathwidthLe_pathwidth`,
  `SimpleGraph.pathwidth_le_iff`, `SimpleGraph.pathwidth_le_natCard_sub_one`,
  `SimpleGraph.pathwidth_mono`, `SimpleGraph.Iso.pathwidth_eq`.
* `\label{thm:sd_pathwidth_treewidth_minors}` —
  `SimpleGraph.preconnected_induce_pathGraph_iff`,
  `SimpleGraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph`,
  `SimpleGraph.isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph`,
  `SimpleGraph.HasPathwidthLe.hasTreewidthLe`, `SimpleGraph.treewidth_le_pathwidth`,
  `SimpleGraph.cliqueNum_sub_one_le_pathwidth`, `SimpleGraph.pathwidth_top`,
  `SimpleGraph.pathwidth_completeGraph_fin`, `SimpleGraph.pathwidth_eq_zero_iff`,
  `SimpleGraph.pathwidth_bot`, `SimpleGraph.pathwidth_pathGraph_of_two_le`,
  `SimpleGraph.HasPathwidthLe.of_isMinor`, `SimpleGraph.IsMinor.pathwidth_le`,
  `SimpleGraph.Embedding.hasPathwidthLe`, `SimpleGraph.Embedding.pathwidth_le`,
  `SimpleGraph.HasPathwidthLe.induce`, `SimpleGraph.pathwidth_induce_le`,
  `SimpleGraph.hasPathwidthLe_sum_iff`, `SimpleGraph.pathwidth_sum`,
  `SimpleGraph.HasPathwidthLe.of_induce_compl_singleton`,
  `SimpleGraph.pathwidth_le_induce_compl_singleton_add_one`, `SimpleGraph.subdividedClawGraph`,
  `SimpleGraph.subdividedClawGraph_def`, `SimpleGraph.subdividedClawGraph_adj`,
  `SimpleGraph.instDecidableRelSubdividedClawGraphAdj`,
  `SimpleGraph.isTree_subdividedClawGraph`, `SimpleGraph.treewidth_subdividedClawGraph`,
  `SimpleGraph.pathwidth_subdividedClawGraph`, `SimpleGraph.exists_isTree_treewidth_lt_pathwidth`,
  `SimpleGraph.exists_nontrivial_hasPathwidthLe_and_not`.
-/

@[expose] public section

namespace SimpleGraph

section PathDecomposition

variable {V W : Type*}

/-- A sequence of bags `X : Fin m → Set V` is a *path decomposition* of `G` if `1 ≤ m`, the bags
cover `V` and every edge of `G`, and `X` satisfies linear bag interpolation
(`i ≤ j → j ≤ l → X i ∩ X l ⊆ X j`). -/
def IsPathDecomposition (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) : Prop :=
  1 ≤ m ∧ (⋃ i, X i) = Set.univ ∧ (∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
    (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j)

/-- Definitional unfolding of `SimpleGraph.IsPathDecomposition`. -/
lemma isPathDecomposition_def (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) :
    G.IsPathDecomposition X = (1 ≤ m ∧ (⋃ i, X i) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
      (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsPathDecomposition` into its four axioms. -/
@[simp, grind =]
lemma isPathDecomposition_iff {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V} :
    G.IsPathDecomposition X ↔ 1 ≤ m ∧ (⋃ i, X i) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
      (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j) := Iff.rfl

/-- Every path decomposition has positive sequence length `1 ≤ m`. -/
theorem IsPathDecomposition.one_le {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) : 1 ≤ m := h.1

/-- The bags of a path decomposition cover the entire vertex set `V`. -/
theorem IsPathDecomposition.iUnion_eq_univ {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) : (⋃ i, X i) = Set.univ := h.2.1

/-- Every vertex `v : V` belongs to at least one bag of a path decomposition. -/
theorem IsPathDecomposition.exists_mem_of_vertex {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) (v : V) : ∃ i : Fin m, v ∈ X i :=
  Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ v)

/-- Every edge of `G` has both endpoints contained in at least one common bag. -/
theorem IsPathDecomposition.exists_bag_of_adj {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) {u v : V} (hadj : G.Adj u v) :
    ∃ i : Fin m, u ∈ X i ∧ v ∈ X i := h.2.2.1 hadj

/-- Linear interpolation: for `i ≤ j ≤ l`, `X i ∩ X l ⊆ X j`. -/
theorem IsPathDecomposition.inter_subset_of_le {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l) :
    X i ∩ X l ⊆ X j := h.2.2.2 hij hjl

/-- If `G₁ ≤ G₂`, every path decomposition of `G₂` is also a path decomposition of `G₁`. -/
theorem IsPathDecomposition.anti {G₁ G₂ : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (hle : G₁ ≤ G₂) (h : G₂.IsPathDecomposition X) : G₁.IsPathDecomposition X :=
  ⟨h.one_le, h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj (hle hadj),
    fun _ _ _ hij hjl ↦ h.inter_subset_of_le hij hjl⟩

/-- Every simple graph `G` admits the single-bag path decomposition `fun _ : Fin 1 ↦ Set.univ`. -/
theorem isPathDecomposition_trivial (G : SimpleGraph V) :
    G.IsPathDecomposition (fun _ : Fin 1 ↦ Set.univ) :=
  ⟨le_rfl, Set.iUnion_const Set.univ, fun _ _ _ ↦ ⟨0, trivial, trivial⟩,
    fun _ _ _ _ _ _ _ ↦ trivial⟩

/-- A path decomposition `X : Fin m → Set V` *has width at most `k`* if every bag `X i` is finite
with `(X i).ncard ≤ k + 1`. -/
def IsPathDecompositionOfWidthLe (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) (k : ℕ) : Prop :=
  G.IsPathDecomposition X ∧ ∀ i : Fin m, (X i).Finite ∧ (X i).ncard ≤ k + 1

/-- Definitional unfolding of `SimpleGraph.IsPathDecompositionOfWidthLe`. -/
lemma isPathDecompositionOfWidthLe_def (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) (k : ℕ) :
    G.IsPathDecompositionOfWidthLe X k =
      (G.IsPathDecomposition X ∧ ∀ i : Fin m, (X i).Finite ∧ (X i).ncard ≤ k + 1) := rfl

/-- Equivalence unfolding `SimpleGraph.IsPathDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isPathDecompositionOfWidthLe_iff {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V} {k : ℕ} :
    G.IsPathDecompositionOfWidthLe X k ↔
      G.IsPathDecomposition X ∧ ∀ i : Fin m, (X i).Finite ∧ (X i).ncard ≤ k + 1 := Iff.rfl

/-- `G` *has pathwidth at most `k`* if it admits a width-`≤ k` path decomposition on `Fin m`. -/
def HasPathwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Set V), G.IsPathDecompositionOfWidthLe X k

/-- Definitional unfolding of `SimpleGraph.HasPathwidthLe`. -/
lemma hasPathwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasPathwidthLe k = ∃ (m : ℕ) (X : Fin m → Set V), G.IsPathDecompositionOfWidthLe X k := rfl

/-- Equivalence unfolding `SimpleGraph.HasPathwidthLe`. -/
@[simp, grind =]
lemma hasPathwidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasPathwidthLe k ↔ ∃ (m : ℕ) (X : Fin m → Set V), G.IsPathDecompositionOfWidthLe X k :=
  Iff.rfl

/-- Width monotonicity of `SimpleGraph.HasPathwidthLe`. -/
theorem HasPathwidthLe.mono {G : SimpleGraph V} {k l : ℕ} (h : G.HasPathwidthLe k) (hkl : k ≤ l) :
    G.HasPathwidthLe l :=
  let ⟨m, X, hPD, hbags⟩ := h
  ⟨m, X, hPD, fun i ↦ ⟨(hbags i).1, (hbags i).2.trans (by omega)⟩⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasPathwidthLe`. -/
theorem HasPathwidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasPathwidthLe k) : G₁.HasPathwidthLe k :=
  let ⟨m, X, hPD, hbags⟩ := h
  ⟨m, X, hPD.anti hle, hbags⟩

private lemma Iso.hasPathwidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasPathwidthLe k → H.HasPathwidthLe k := by
  rintro ⟨m, X, hPD, hbags⟩
  refine ⟨m, fun i ↦ e '' X i, ⟨hPD.one_le, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex (e.symm w)
    exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨i, hu, hv⟩ := hPD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨i, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · rintro i j l hij hjl _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
    have hu_eq : u₁ = u₂ := e.injective heq.symm
    exact ⟨u₁, hPD.inter_subset_of_le hij hjl ⟨hu₁, hu_eq ▸ hu₂⟩, rfl⟩
  · exact ⟨(hbags i).1.image e, (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags i).2⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasPathwidthLe`. -/
theorem Iso.hasPathwidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasPathwidthLe k ↔ H.HasPathwidthLe k :=
  ⟨e.hasPathwidthLe_imp, e.symm.hasPathwidthLe_imp⟩

/-- Every simple graph `G` on a finite vertex type `V` has pathwidth at most `Nat.card V - 1`. -/
theorem hasPathwidthLe_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.HasPathwidthLe (Nat.card V - 1) :=
  ⟨1, fun _ ↦ Set.univ, G.isPathDecomposition_trivial,
    fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]; omega⟩⟩

/-- The *pathwidth* `G.pathwidth` of a finite graph `G` is `sInf {k : ℕ | G.HasPathwidthLe k}`. -/
@[nolint unusedArguments]
noncomputable def pathwidth [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasPathwidthLe k}

/-- Definitional unfolding of `SimpleGraph.pathwidth`. -/
@[nolint unusedArguments]
lemma pathwidth_def [Finite V] (G : SimpleGraph V) :
    G.pathwidth = sInf {k : ℕ | G.HasPathwidthLe k} := rfl

/-- Every finite simple graph `G` achieves a path decomposition of width at most `G.pathwidth`. -/
theorem hasPathwidthLe_pathwidth [Finite V] (G : SimpleGraph V) : G.HasPathwidthLe G.pathwidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasPathwidthLe k})
    ⟨Nat.card V - 1, G.hasPathwidthLe_natCard_sub_one⟩

/-- On a finite vertex type, `G.pathwidth ≤ k` if and only if `G.HasPathwidthLe k`. -/
@[simp, grind =]
theorem pathwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.pathwidth ≤ k ↔ G.HasPathwidthLe k :=
  ⟨G.hasPathwidthLe_pathwidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type `V`, `G.pathwidth ≤ Nat.card V - 1`. -/
theorem pathwidth_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.pathwidth ≤ Nat.card V - 1 :=
  pathwidth_le_iff.mpr G.hasPathwidthLe_natCard_sub_one

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.pathwidth ≤ G₂.pathwidth`. -/
theorem pathwidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.pathwidth ≤ G₂.pathwidth :=
  pathwidth_le_iff.mpr (G₂.hasPathwidthLe_pathwidth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.pathwidth`. -/
theorem Iso.pathwidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.pathwidth = H.pathwidth :=
  le_antisymm (pathwidth_le_iff.mpr (e.hasPathwidthLe_iff.mpr H.hasPathwidthLe_pathwidth))
    (pathwidth_le_iff.mpr (e.hasPathwidthLe_iff.mp G.hasPathwidthLe_pathwidth))

end PathDecomposition

section LinearTreewidthAndFormulas

variable {V : Type*}

/-- Subset `F ⊆ Fin m` induces a preconnected subgraph of `pathGraph m` if and only if `F` is
order-convex (`i ≤ j → j ≤ l → i ∈ F → l ∈ F → j ∈ F`). -/
theorem preconnected_induce_pathGraph_iff {m : ℕ} {F : Set (Fin m)} :
    ((pathGraph m).induce F).Preconnected ↔
      ∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → i ∈ F → l ∈ F → j ∈ F := by
  refine ⟨fun hconn i j l hij hjl hi hl ↦ ?_, fun hconv ⟨i, hi⟩ ⟨l, hl⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := hconn ⟨i, hi⟩ ⟨l, hl⟩
    let ι : (pathGraph m).induce F →g hasse (Fin m) :=
      { toFun := Subtype.val, map_rel' := fun hadj ↦ hadj }
    have hj := Walk.mem_support_hasse_of_ge_of_le (Fin m) (p.map ι) hij hjl
    rw [Walk.support_map] at hj
    rcases List.mem_map.mp hj with ⟨z, _, rfl⟩
    exact z.2
  · have step : ∀ (d : ℕ) {a b : Fin m} (ha : a ∈ F) (hb : b ∈ F),
        a.val + d = b.val → ((pathGraph m).induce F).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro d
      induction d with
      | zero => intro a b ha hb heq; obtain rfl : a = b := Fin.ext (by omega); exact .refl _
      | succ d ih =>
        intro a b ha hb heq
        let c : Fin m := ⟨a.val + d, by omega⟩
        have hcval : c.val = a.val + d := rfl
        have hc : c ∈ F := hconv (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)) ha hb
        have hadj : (pathGraph m).Adj c b := pathGraph_adj.mpr (.inl (by omega))
        exact (ih ha hc hcval.symm).trans (Adj.reachable hadj)
    rcases le_total i l with hil | hli
    · exact step (l.val - i.val) hi hl (by have := Fin.le_def.mp hil; omega)
    · exact (step (i.val - l.val) hl hi (by have := Fin.le_def.mp hli; omega)).symm

/-- `X : Fin m → Set V` is a path decomposition of `G` if and only if `(pathGraph m, X)` is a tree
decomposition of `G` over `pathGraph m` (holding unconditionally for every `m : ℕ`). -/
theorem isPathDecomposition_iff_isTreeDecomposition_pathGraph {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} :
    G.IsPathDecomposition X ↔ G.IsTreeDecomposition (pathGraph m) X := by
  rw [isPathDecomposition_iff, isTreeDecomposition_iff, isTree_pathGraph]
  refine ⟨fun ⟨hm, hcov, hadj, hint⟩ ↦ ⟨by omega, hcov, hadj, fun v ↦ ?_⟩,
    fun ⟨hm, hcov, hadj, hpre⟩ ↦ ⟨by omega, hcov, hadj, fun i j l hij hjl v ⟨hvi, hvl⟩ ↦ ?_⟩⟩
  · rw [preconnected_induce_pathGraph_iff]
    exact fun i j l hij hjl hvi hvl ↦ hint hij hjl ⟨hvi, hvl⟩
  · exact (preconnected_induce_pathGraph_iff.mp (hpre v)) hij hjl hvi hvl

/-- `X : Fin m → Set V` is a width-`≤ k` path decomposition of `G` if and only if
`(pathGraph m, X)` is a width-`≤ k` tree decomposition of `G`. -/
theorem isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph
    {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V} {k : ℕ} :
    G.IsPathDecompositionOfWidthLe X k ↔
      G.IsTreeDecompositionOfWidthLe (pathGraph m) X k := by
  rw [isPathDecompositionOfWidthLe_iff, isTreeDecompositionOfWidthLe_iff,
    isPathDecomposition_iff_isTreeDecomposition_pathGraph]

/-- Every simple graph of pathwidth at most `k` has treewidth at most `k`. -/
theorem HasPathwidthLe.hasTreewidthLe {G : SimpleGraph V} {k : ℕ} (h : G.HasPathwidthLe k) :
    G.HasTreewidthLe k := by
  rcases h with ⟨m, X, hPDW⟩
  exact hasTreewidthLe_iff.mpr ⟨m, pathGraph m, X,
    isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph.mp hPDW⟩

/-- On a finite vertex type `V`, `G.treewidth ≤ G.pathwidth`. -/
theorem treewidth_le_pathwidth [Finite V] (G : SimpleGraph V) : G.treewidth ≤ G.pathwidth :=
  treewidth_le_iff_hasTreewidthLe.mpr G.hasPathwidthLe_pathwidth.hasTreewidthLe

/-- On a finite vertex type `V`, `G.cliqueNum - 1 ≤ G.pathwidth`. -/
theorem cliqueNum_sub_one_le_pathwidth [Finite V] (G : SimpleGraph V) :
    G.cliqueNum - 1 ≤ G.pathwidth :=
  G.cliqueNum_sub_one_le_treewidth.trans G.treewidth_le_pathwidth

/-- The pathwidth of `(⊤ : SimpleGraph V)` on a finite type `V` equals `Nat.card V - 1`. -/
theorem pathwidth_top [Finite V] : (⊤ : SimpleGraph V).pathwidth = Nat.card V - 1 := by
  apply le_antisymm (⊤ : SimpleGraph V).pathwidth_le_natCard_sub_one
  have hle := (⊤ : SimpleGraph V).treewidth_le_pathwidth
  rwa [treewidth_top_eq_natCard_sub_one] at hle

/-- The pathwidth of the complete graph `completeGraph (Fin n)` is `n - 1`. -/
@[simp]
theorem pathwidth_completeGraph_fin (n : ℕ) : (completeGraph (Fin n)).pathwidth = n - 1 := by
  simpa using pathwidth_top (V := Fin n)

/-- On a finite vertex type `V`, `G.pathwidth = 0` if and only if `G = ⊥`. -/
theorem pathwidth_eq_zero_iff [Finite V] {G : SimpleGraph V} : G.pathwidth = 0 ↔ G = ⊥ := by
  refine ⟨fun hpw ↦ ?_, fun hbot ↦ ?_⟩
  · have htw := G.treewidth_le_pathwidth
    exact treewidth_eq_zero_iff.mp (by omega)
  · subst hbot
    rw [← Nat.le_zero, pathwidth_le_iff]
    let _ : Fintype V := Fintype.ofFinite V
    by_cases hne : Nonempty V
    · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
      refine ⟨Fintype.card V, fun i ↦ {e i}, ⟨hcard, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
      · ext v; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨e.symm v, (e.apply_symm_apply v).symm⟩
      · intro _ _ hadj; exact hadj.elim
      · intro i j l hij hjl v ⟨hvi, hvl⟩
        rw [Set.mem_singleton_iff] at hvi hvl ⊢
        have heq : i = l := e.injective (hvi.symm.trans hvl)
        have hijl : j = i := le_antisymm (heq ▸ hjl) hij
        exact hijl ▸ hvi
      · exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]⟩
    · have : IsEmpty V := not_nonempty_iff.mp hne
      refine ⟨1, fun _ ↦ ∅, ⟨le_rfl, ?_, fun u ↦ isEmptyElim u, fun _ _ _ _ _ _ h ↦ h.1⟩,
        fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩
      ext v; exact isEmptyElim v

/-- The edgeless graph `⊥` on any finite vertex type has pathwidth `0`. -/
@[simp]
theorem pathwidth_bot [Finite V] : (⊥ : SimpleGraph V).pathwidth = 0 :=
  pathwidth_eq_zero_iff.mpr rfl

/-- For every `n ≥ 2`, the `n`-vertex path graph `pathGraph n` has pathwidth `1`. -/
theorem pathwidth_pathGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).pathwidth = 1 := by
  apply le_antisymm
  · rw [pathwidth_le_iff]
    let X : Fin (n - 1) → Set (Fin n) :=
      fun i ↦ {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}
    refine ⟨n - 1, X, ⟨by omega, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hv : v.val < n - 1
      · exact ⟨⟨v.val, hv⟩, Set.mem_insert _ _⟩
      · refine ⟨⟨n - 2, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)⟩
        exact Fin.ext (by dsimp; omega)
    · intro u v hadj
      rcases pathGraph_adj.mp hadj with huv | hvu
      · have hu : u.val < n - 1 := by omega
        refine ⟨⟨u.val, hu⟩, Set.mem_insert _ _, Set.mem_insert_of_mem _ ?_⟩
        exact Set.mem_singleton_iff.mpr (Fin.ext huv.symm)
      · have hv : v.val < n - 1 := by omega
        refine ⟨⟨v.val, hv⟩, Set.mem_insert_of_mem _ ?_, Set.mem_insert _ _⟩
        exact Set.mem_singleton_iff.mpr (Fin.ext hvu.symm)
    · intro i j l hij hjl x ⟨hxi, hxl⟩
      have hij' := Fin.le_def.mp hij; have hjl' := Fin.le_def.mp hjl
      have hxi' : x.val = i.val ∨ x.val = i.val + 1 := by
        rcases hxi with rfl | hx
        · exact .inl rfl
        · rw [Set.mem_singleton_iff] at hx; exact .inr (congrArg Fin.val hx)
      have hxl' : x.val = l.val ∨ x.val = l.val + 1 := by
        rcases hxl with rfl | hx
        · exact .inl rfl
        · rw [Set.mem_singleton_iff] at hx; exact .inr (congrArg Fin.val hx)
      have hxj : x.val = j.val ∨ x.val = j.val + 1 := by omega
      rcases hxj with hxj1 | hxj2
      · have hxeq : x = ⟨j.val, by omega⟩ := Fin.ext hxj1
        rw [hxeq]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Fin.ext hxj2))
    · refine ⟨Set.toFinite _, ?_⟩
      change ({(⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩} : Set (Fin n)).ncard ≤ 2
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  · by_contra! hlt
    have hbot := pathwidth_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (.inl rfl)
    rwa [hbot] at hadj

end LinearTreewidthAndFormulas

section MinorsAndDisjointSum

variable {V W : Type*}

/-- Minor monotonicity of `SimpleGraph.HasPathwidthLe` across arbitrary vertex types. -/
theorem HasPathwidthLe.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (hmin : H.IsMinor G) (hG : G.HasPathwidthLe k) : H.HasPathwidthLe k := by
  classical
  rcases (isMinor_iff _ _).mp hmin with ⟨B, hB⟩
  rcases hG with ⟨m, X, hPDW⟩
  obtain ⟨hTD, hbags⟩ :=
    isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph.mp hPDW
  let Y : Fin m → Set W := fun i ↦ {w : W | (X i ∩ B w).Nonempty}
  refine ⟨m, Y, isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph.mpr
    (isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hTD.isTree, ?_, ?_, ?_⟩,
      fun i ↦ ?_⟩)⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
    exact hTD.bagFiber_nonempty (hB.nonempty w)
  · intro u v hadj
    obtain ⟨i, hiu, hiv⟩ := hTD.bagFiber_inter_nonempty (.inr (hB.exists_adj hadj))
    exact ⟨i, hiu, hiv⟩
  · exact fun w ↦ (hTD.connected_bagFiber (hB.connected w)).preconnected
  · have hfinX : (X i).Finite := (hbags i).1
    let pick : W → V := fun w ↦
      if hw : (X i ∩ B w).Nonempty then hw.some else (hB.nonempty w).some
    have hpick_eq {w : W} (hne : (X i ∩ B w).Nonempty) : pick w = hne.some := by
      simp only [pick, hne, ↓reduceDIte]
    have hmaps : ∀ w ∈ Y i, pick w ∈ X i := fun w hw ↦ by
      rw [hpick_eq hw]; exact (Set.Nonempty.some_mem hw).1
    have hinj : Set.InjOn pick (Y i) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      have hm₁ : pick w₁ ∈ B w₁ := by rw [hpick_eq hw₁]; exact (Set.Nonempty.some_mem hw₁).2
      have hm₂ : pick w₁ ∈ B w₂ := by rw [heq, hpick_eq hw₂]; exact (Set.Nonempty.some_mem hw₂).2
      exact Set.disjoint_left.mp (hB.disjoint hne) hm₁ hm₂
    exact ⟨(hfinX.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj,
      (Set.ncard_le_ncard_of_injOn pick hmaps hinj hfinX).trans (hbags i).2⟩

/-- Minor monotonicity of `SimpleGraph.pathwidth` on finite vertex types. -/
theorem IsMinor.pathwidth_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hmin : H.IsMinor G) : H.pathwidth ≤ G.pathwidth :=
  pathwidth_le_iff.mpr (G.hasPathwidthLe_pathwidth.of_isMinor hmin)

/-- Induced-embedding monotonicity of `SimpleGraph.HasPathwidthLe`. -/
theorem Embedding.hasPathwidthLe {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {k : ℕ}
    (hG : G.HasPathwidthLe k) : H.HasPathwidthLe k :=
  hG.of_isMinor f.isMinor

/-- Induced-embedding monotonicity of `SimpleGraph.pathwidth` on finite vertex types. -/
theorem Embedding.pathwidth_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : H.pathwidth ≤ G.pathwidth :=
  f.isMinor.pathwidth_le

/-- Hereditary closure of `SimpleGraph.HasPathwidthLe` under induced subgraphs. -/
theorem HasPathwidthLe.induce {G : SimpleGraph V} {k : ℕ} (hG : G.HasPathwidthLe k) (S : Set V) :
    (G.induce S).HasPathwidthLe k :=
  hG.of_isMinor (isMinor_induce G S)

/-- Induced-subgraph monotonicity of `SimpleGraph.pathwidth` on finite vertex types. -/
theorem pathwidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).pathwidth ≤ G.pathwidth :=
  (isMinor_induce G S).pathwidth_le

/-- A disjoint sum `G ⊕g H` has pathwidth at most `k` if and only if both `G` and `H` have
pathwidth at most `k`. -/
theorem hasPathwidthLe_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    (G ⊕g H).HasPathwidthLe k ↔ G.HasPathwidthLe k ∧ H.HasPathwidthLe k := by
  refine ⟨fun hsum ↦ ⟨Embedding.sumInl.hasPathwidthLe hsum,
    Embedding.sumInr.hasPathwidthLe hsum⟩, fun ⟨⟨m₁, X, hX, hXbags⟩, ⟨m₂, Y, hY, hYbags⟩⟩ ↦ ?_⟩
  let Z : Fin (m₁ + m₂) → Set (V ⊕ W) :=
    Fin.addCases (fun i ↦ Sum.inl '' X i) (fun j ↦ Sum.inr '' Y j)
  refine ⟨m₁ + m₂, Z, ⟨⟨by have := hX.one_le; omega, ?_, ?_, ?_⟩, ?_⟩⟩
  · ext (v | w)
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hX.exists_mem_of_vertex v
      exact ⟨Fin.castAdd m₂ i, by simp [Z, hi]⟩
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := hY.exists_mem_of_vertex w
      exact ⟨Fin.natAdd m₁ j, by simp [Z, hj]⟩
  · rintro (u | u) (v | v) hadj
    · obtain ⟨i, hu, hv⟩ := hX.exists_bag_of_adj (sum_adj_inl.mp hadj)
      exact ⟨Fin.castAdd m₂ i, by simp [Z, hu], by simp [Z, hv]⟩
    · exact (not_adj_sum_inl_inr u v hadj).elim
    · exact (not_adj_sum_inl_inr v u hadj.symm).elim
    · obtain ⟨j, hu, hv⟩ := hY.exists_bag_of_adj (sum_adj_inr.mp hadj)
      exact ⟨Fin.natAdd m₁ j, by simp [Z, hu], by simp [Z, hv]⟩
  · intro i j l hij hjl x ⟨hxi, hxl⟩
    induction i using Fin.addCases with
    | left i' =>
      induction l using Fin.addCases with
      | left l' =>
        induction j using Fin.addCases with
        | left j' =>
          simp only [Z, Fin.addCases_left, Set.mem_image] at hxi hxl ⊢
          rcases hxi with ⟨v₁, hv₁, rfl⟩
          rcases hxl with ⟨v₂, hv₂, heq⟩
          cases heq
          exact ⟨v₁, hX.inter_subset_of_le (Fin.le_def.mpr (Fin.le_def.mp hij))
            (Fin.le_def.mpr (Fin.le_def.mp hjl)) ⟨hv₁, hv₂⟩, rfl⟩
        | right j' =>
          have hjl_val := Fin.le_def.mp hjl
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hjl_val
          omega
      | right _ =>
        simp only [Z, Fin.addCases_left, Fin.addCases_right, Set.mem_image] at hxi hxl
        rcases hxi with ⟨_, _, rfl⟩; rcases hxl with ⟨_, _, heq⟩; cases heq
    | right i' =>
      induction l using Fin.addCases with
      | left _ =>
        simp only [Z, Fin.addCases_right, Fin.addCases_left, Set.mem_image] at hxi hxl
        rcases hxi with ⟨_, _, rfl⟩; rcases hxl with ⟨_, _, heq⟩; cases heq
      | right l' =>
        induction j using Fin.addCases with
        | left j' =>
          have hij_val := Fin.le_def.mp hij
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hij_val
          omega
        | right j' =>
          simp only [Z, Fin.addCases_right, Set.mem_image] at hxi hxl ⊢
          rcases hxi with ⟨w₁, hw₁, rfl⟩
          rcases hxl with ⟨w₂, hw₂, heq⟩
          cases heq
          have hij_val := Fin.le_def.mp hij
          have hjl_val := Fin.le_def.mp hjl
          simp only [Fin.val_natAdd] at hij_val hjl_val
          exact ⟨w₁, hY.inter_subset_of_le (Fin.le_def.mpr (by omega))
            (Fin.le_def.mpr (by omega)) ⟨hw₁, hw₂⟩, rfl⟩
  · intro i
    induction i using Fin.addCases with
    | left i' =>
      simp only [Z, Fin.addCases_left]
      exact ⟨(hXbags i').1.image Sum.inl,
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hXbags i').2⟩
    | right j' =>
      simp only [Z, Fin.addCases_right]
      exact ⟨(hYbags j').1.image Sum.inr,
        (Set.ncard_image_of_injective _ Sum.inr_injective).symm ▸ (hYbags j').2⟩

/-- The pathwidth of a disjoint sum `G ⊕g H` of finite graphs equals `max G.pathwidth H.pathwidth`.
-/
@[simp]
theorem pathwidth_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).pathwidth = max G.pathwidth H.pathwidth := by
  apply le_antisymm
  · rw [pathwidth_le_iff, hasPathwidthLe_sum_iff]
    exact ⟨pathwidth_le_iff.mp (le_max_left _ _), pathwidth_le_iff.mp (le_max_right _ _)⟩
  · exact max_le Embedding.sumInl.pathwidth_le Embedding.sumInr.pathwidth_le

end MinorsAndDisjointSum

section VertexDeletionAndClawSeparation

variable {V : Type*}

/-- Deleting a single vertex `v` reduces pathwidth by at most `1`: if `G.induce {v}ᶜ` has
pathwidth at most `k`, then `G` has pathwidth at most `k + 1`. -/
theorem HasPathwidthLe.of_induce_compl_singleton {G : SimpleGraph V} {v : V} {k : ℕ}
    (h : (G.induce ({v}ᶜ : Set V)).HasPathwidthLe k) : G.HasPathwidthLe (k + 1) := by
  rcases h with ⟨m, X, hPD, hbags⟩
  let Y : Fin m → Set V := fun i ↦ insert v (Subtype.val '' X i)
  have h0 : 0 < m := hPD.one_le
  refine ⟨m, Y, ⟨hPD.one_le, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y]
    by_cases hxv : x = v
    · exact ⟨⟨0, h0⟩, Set.mem_insert_iff.mpr (.inl hxv)⟩
    · obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex ⟨x, hxv⟩
      exact ⟨i, Set.mem_insert_of_mem _ ⟨⟨x, hxv⟩, hi, rfl⟩⟩
  · intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hadj.ne.symm
      obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex ⟨y, hyv⟩
      exact ⟨i, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨⟨y, hyv⟩, hi, rfl⟩⟩
    · by_cases hyv : y = v
      · subst hyv
        obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex ⟨x, hxv⟩
        exact ⟨i, Set.mem_insert_of_mem _ ⟨⟨x, hxv⟩, hi, rfl⟩, Set.mem_insert _ _⟩
      · obtain ⟨i, hix, hiy⟩ := hPD.exists_bag_of_adj (u := ⟨x, hxv⟩) (v := ⟨y, hyv⟩) hadj
        exact ⟨i, Set.mem_insert_of_mem _ ⟨⟨x, hxv⟩, hix, rfl⟩,
          Set.mem_insert_of_mem _ ⟨⟨y, hyv⟩, hiy, rfl⟩⟩
  · intro i j l hij hjl x ⟨hxi, hxl⟩
    rcases Set.mem_insert_iff.mp hxi with rfl | ⟨u₁, hu₁, rfl⟩
    · exact Set.mem_insert _ _
    · rcases Set.mem_insert_iff.mp hxl with hveq | ⟨u₂, hu₂, heq⟩
      · rw [hveq]; exact Set.mem_insert _ _
      · have hu_eq : u₁ = u₂ := Subtype.ext heq.symm
        exact Set.mem_insert_of_mem _ ⟨u₁, hPD.inter_subset_of_le hij hjl ⟨hu₁, hu_eq ▸ hu₂⟩, rfl⟩
  · have hfin : (Subtype.val '' X i).Finite := (hbags i).1.image Subtype.val
    refine ⟨hfin.insert v, ?_⟩
    change (insert v (Subtype.val '' X i)).ncard ≤ (k + 1) + 1
    refine (Set.ncard_insert_le v _).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective]
    exact Nat.add_le_add_right (hbags i).2 1

/-- On a finite vertex type `V`, `G.pathwidth ≤ (G.induce {v}ᶜ).pathwidth + 1` for every `v : V`. -/
theorem pathwidth_le_induce_compl_singleton_add_one [Finite V] (G : SimpleGraph V) (v : V) :
    G.pathwidth ≤ (G.induce ({v}ᶜ : Set V)).pathwidth + 1 :=
  pathwidth_le_iff.mpr (G.induce ({v}ᶜ : Set V)).hasPathwidthLe_pathwidth.of_induce_compl_singleton

/-- The `7`-vertex subdivided `3`-claw tree on `Unit ⊕ (Fin 3 × Bool)`: `.inl ()` is the center
vertex `c`, `.inr (r, false)` is the midpoint `a_r` of arm `r`, and `.inr (r, true)` is the leaf
`b_r` of arm `r`, with edges `c`–`a_r` and `a_r`–`b_r` for each `r : Fin 3`. -/
def subdividedClawGraph : SimpleGraph (Unit ⊕ (Fin 3 × Bool)) where
  Adj u v :=
    match u, v with
    | .inl (), .inr (_, false) => True
    | .inr (_, false), .inl () => True
    | .inr (r, false), .inr (s, true) => r = s
    | .inr (r, true), .inr (s, false) => r = s
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with ⟨⟩ | ⟨r, _ | _⟩ <;> rcases v with ⟨⟩ | ⟨s, _ | _⟩ <;> simp [eq_comm]⟩
  loopless := ⟨fun u ↦ by rcases u with ⟨⟩ | ⟨r, _ | _⟩ <;> simp⟩

/-- Definitional unfolding of `SimpleGraph.subdividedClawGraph`. -/
lemma subdividedClawGraph_def :
    subdividedClawGraph =
      { Adj := fun u v ↦
          match u, v with
          | .inl (), .inr (_, false) => True
          | .inr (_, false), .inl () => True
          | .inr (r, false), .inr (s, true) => r = s
          | .inr (r, true), .inr (s, false) => r = s
          | _, _ => False
        symm := subdividedClawGraph.symm
        loopless := subdividedClawGraph.loopless } := rfl

/-- Adjacency characterization for `SimpleGraph.subdividedClawGraph`. -/
@[simp, grind =]
lemma subdividedClawGraph_adj {u v : Unit ⊕ (Fin 3 × Bool)} :
    subdividedClawGraph.Adj u v ↔
      (u = .inl () ∧ ∃ r : Fin 3, v = .inr (r, false)) ∨
        (v = .inl () ∧ ∃ r : Fin 3, u = .inr (r, false)) ∨
        (∃ r : Fin 3, (u = .inr (r, false) ∧ v = .inr (r, true)) ∨
          (u = .inr (r, true) ∧ v = .inr (r, false))) := by
  rcases u with ⟨⟩ | ⟨r, _ | _⟩ <;> rcases v with ⟨⟩ | ⟨s, _ | _⟩ <;>
    simp [subdividedClawGraph, eq_comm]

/-- Computable adjacency decidability for `SimpleGraph.subdividedClawGraph`. -/
instance instDecidableRelSubdividedClawGraphAdj : DecidableRel subdividedClawGraph.Adj
  | .inl (), .inr (_, false) => isTrue trivial
  | .inr (_, false), .inl () => isTrue trivial
  | .inr (r, false), .inr (s, true) => inferInstanceAs (Decidable (r = s))
  | .inr (r, true), .inr (s, false) => inferInstanceAs (Decidable (r = s))
  | .inl (), .inl () => isFalse not_false
  | .inl (), .inr (_, true) => isFalse not_false
  | .inr (_, true), .inl () => isFalse not_false
  | .inr (_, false), .inr (_, false) => isFalse not_false
  | .inr (_, true), .inr (_, true) => isFalse not_false

/-- The `7`-vertex subdivided `3`-claw `subdividedClawGraph` is a tree. -/
theorem isTree_subdividedClawGraph : subdividedClawGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have to_center : ∀ v : Unit ⊕ (Fin 3 × Bool), subdividedClawGraph.Reachable (.inl ()) v
      | .inl () => .refl _
      | .inr (r, false) =>
        have hadj : subdividedClawGraph.Adj (.inl ()) (.inr (r, false)) := trivial
        hadj.reachable
      | .inr (r, true) =>
        have hadj1 : subdividedClawGraph.Adj (.inl ()) (.inr (r, false)) := trivial
        have hadj2 : subdividedClawGraph.Adj (.inr (r, false)) (.inr (r, true)) := rfl
        hadj1.reachable.trans hadj2.reachable
    exact (connected_iff _).mpr ⟨fun u v ↦ (to_center u).symm.trans (to_center v), ⟨.inl ()⟩⟩
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    decide

/-- The subdivided `3`-claw tree `subdividedClawGraph` has treewidth `1`. -/
@[simp]
theorem treewidth_subdividedClawGraph : subdividedClawGraph.treewidth = 1 := by
  refine treewidth_eq_one_iff.mpr ⟨isTree_subdividedClawGraph.isAcyclic, fun hbot ↦ ?_⟩
  have hadj : subdividedClawGraph.Adj (.inl ()) (.inr (0, false)) := trivial
  rwa [hbot] at hadj

private def clawArmVertex : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → Fin 3 × Bool
  | .inl (.inl 0) => (0, false)
  | .inl (.inl 1) => (0, true)
  | .inl (.inr 0) => (1, false)
  | .inl (.inr 1) => (1, true)
  | .inr 0 => (2, false)
  | .inr 1 => (2, true)

private def clawArmInv : Fin 3 × Bool → (Fin 2 ⊕ Fin 2) ⊕ Fin 2
  | (0, false) => .inl (.inl 0)
  | (0, true) => .inl (.inl 1)
  | (1, false) => .inl (.inr 0)
  | (1, true) => .inl (.inr 1)
  | (2, false) => .inr 0
  | (2, true) => .inr 1

private lemma hasPathwidthLe_two_subdividedClawGraph : subdividedClawGraph.HasPathwidthLe 2 := by
  apply HasPathwidthLe.of_induce_compl_singleton (v := .inl ())
  let ev : ({(.inl () : Unit ⊕ (Fin 3 × Bool))}ᶜ : Set (Unit ⊕ (Fin 3 × Bool))) ≃
      (Fin 2 ⊕ Fin 2) ⊕ Fin 2 :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | .inl (), hx => (hx rfl).elim
        | .inr p, _ => clawArmInv p
      invFun := fun y ↦ ⟨.inr (clawArmVertex y), by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with ⟨⟩ | ⟨r, b⟩
        · exact (hx rfl).elim
        · apply Subtype.ext; fin_cases r <;> cases b <;> rfl
      right_inv := fun y ↦ by
        rcases y with (u | u) | u <;> fin_cases u <;> rfl }
  have hadj_aux : ∀ p q : Fin 3 × Bool,
      ((pathGraph 2 ⊕g pathGraph 2) ⊕g pathGraph 2).Adj (clawArmInv p) (clawArmInv q) ↔
        subdividedClawGraph.Adj (.inr p) (.inr q) := by
    rintro ⟨r, b₁⟩ ⟨s, b₂⟩
    fin_cases r <;> fin_cases s <;> cases b₁ <;> cases b₂ <;> simp [clawArmInv, pathGraph_adj]
  let iso : subdividedClawGraph.induce ({.inl ()}ᶜ : Set (Unit ⊕ (Fin 3 × Bool))) ≃g
      (pathGraph 2 ⊕g pathGraph 2) ⊕g pathGraph 2 :=
    { toEquiv := ev
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨⟩ | p, hx⟩
        · exact (hx rfl).elim
        · rcases y with ⟨⟨⟩ | q, hy⟩
          · exact (hy rfl).elim
          · exact hadj_aux p q }
  rw [iso.hasPathwidthLe_iff, ← pathwidth_le_iff, pathwidth_sum, pathwidth_sum,
    pathwidth_pathGraph_of_two_le (by omega)]
  omega

private lemma not_hasPathwidthLe_one_subdividedClawGraph :
    ¬ subdividedClawGraph.HasPathwidthLe 1 := by
  rintro ⟨m, X, hPD, hbags⟩
  have hTD : subdividedClawGraph.IsTreeDecomposition (pathGraph m) X :=
    isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp hPD
  let arm : Fin 3 → Set (Unit ⊕ (Fin 3 × Bool)) :=
    fun r ↦ {x | x = .inr (r, false) ∨ x = .inr (r, true)}
  have harm_eq (r : Fin 3) : arm r = {.inr (r, false), .inr (r, true)} := rfl
  have harm_adj (r : Fin 3) : subdividedClawGraph.Adj (.inr (r, false)) (.inr (r, true)) := rfl
  have harm_conn (r : Fin 3) : (subdividedClawGraph.induce (arm r)).Preconnected := by
    rintro ⟨u, rfl | rfl⟩ ⟨v, rfl | rfl⟩
    · exact .refl _
    · exact Adj.reachable (harm_adj r)
    · exact Adj.reachable (harm_adj r).symm
    · exact .refl _
  have harm_card (r : Fin 3) : (arm r).ncard = 2 := by
    rw [harm_eq, Set.ncard_pair]; intro h; cases h
  have hex_arm (r : Fin 3) : ∃ i : Fin m, X i = arm r := by
    obtain ⟨i, ha, hb⟩ := hPD.exists_bag_of_adj (harm_adj r)
    have hsub : arm r ⊆ X i := by rintro x (rfl | rfl) <;> assumption
    have hcard_le : (X i).ncard ≤ (arm r).ncard := by
      rw [harm_card]; exact (hbags i).2
    exact ⟨i, (Set.eq_of_subset_of_ncard_le hsub hcard_le (hbags i).1).symm⟩
  choose p hp using hex_arm
  have hp_inj : Function.Injective p := by
    intro r₁ r₂ heq
    have hmem : (Sum.inr (r₁, false) : Unit ⊕ (Fin 3 × Bool)) ∈ arm r₂ := by
      rw [← hp r₂, ← heq, hp r₁]; exact .inl rfl
    rcases hmem with h | h <;> cases h
    rfl
  let S : Finset (Fin m) := Finset.univ.image p
  have hScard : S.card = 3 := by rw [Finset.card_image_of_injective _ hp_inj]; decide
  have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₁, -, hr₁⟩ := Finset.mem_image.mp (S.min'_mem hSpos)
  obtain ⟨r₂, -, hr₂⟩ := Finset.mem_image.mp (S.max'_mem hSpos)
  have hex_mid_aux : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨rM, hne1, hne2⟩ := hex_mid_aux r₁ r₂
  have hpM_mem : p rM ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ rM)
  have hlt1 : p r₁ < p rM :=
    lt_of_le_of_ne (hr₁ ▸ S.min'_le (p rM) hpM_mem) (hp_inj.ne hne1.symm)
  have hlt2 : p rM < p r₂ :=
    lt_of_le_of_ne (hr₂ ▸ S.le_max' (p rM) hpM_mem) (hp_inj.ne hne2)
  have hadj_c (r : Fin 3) : subdividedClawGraph.Adj (.inl ()) (.inr (r, false)) := trivial
  obtain ⟨q₁, hq₁c, hq₁a⟩ := hPD.exists_bag_of_adj (hadj_c r₁)
  obtain ⟨q₂, hq₂c, hq₂a⟩ := hPD.exists_bag_of_adj (hadj_c r₂)
  have hc_not_pM : (Sum.inl () : Unit ⊕ (Fin 3 × Bool)) ∉ X (p rM) := by
    rw [hp rM]; rintro (h | h) <;> cases h
  have harm_disj {r s : Fin 3} (hne : r ≠ s) {x : Unit ⊕ (Fin 3 × Bool)}
      (hxr : x ∈ arm r) (hxs : x ∈ arm s) : False := by
    rcases hxr with rfl | rfl <;> rcases hxs with h | h <;> cases h <;> exact hne rfl
  have hconv_arm (r : Fin 3) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l)
      (hi : (X i ∩ arm r).Nonempty) (hl : (X l ∩ arm r).Nonempty) : (X j ∩ arm r).Nonempty :=
    (preconnected_induce_pathGraph_iff.mp (hTD.preconnected_bagFiber (harm_conn r))) hij hjl hi hl
  rcases le_or_gt q₁ (p rM) with hq₁_le | hpM_lt_q₁
  · rcases le_or_gt (p rM) q₂ with hpM_le_q₂ | hq₂_lt_pM
    · exact hc_not_pM (hPD.inter_subset_of_le hq₁_le hpM_le_q₂ ⟨hq₁c, hq₂c⟩)
    · obtain ⟨x, hx₁, hx₂⟩ :=
        hconv_arm r₂ hq₂_lt_pM.le hlt2.le ⟨.inr (r₂, false), hq₂a, .inl rfl⟩
          ⟨.inr (r₂, false), by rw [hp r₂]; exact .inl rfl, .inl rfl⟩
      rw [hp rM] at hx₁
      exact harm_disj hne2 hx₁ hx₂
  · obtain ⟨x, hx₁, hx₂⟩ :=
      hconv_arm r₁ hlt1.le hpM_lt_q₁.le
        ⟨.inr (r₁, false), by rw [hp r₁]; exact .inl rfl, .inl rfl⟩
        ⟨.inr (r₁, false), hq₁a, .inl rfl⟩
    rw [hp rM] at hx₁
    exact harm_disj hne1 hx₁ hx₂

/-- The subdivided `3`-claw tree `subdividedClawGraph` has pathwidth `2`. -/
@[simp]
theorem pathwidth_subdividedClawGraph : subdividedClawGraph.pathwidth = 2 := by
  apply le_antisymm (pathwidth_le_iff.mpr hasPathwidthLe_two_subdividedClawGraph)
  by_contra! hlt
  exact not_hasPathwidthLe_one_subdividedClawGraph (pathwidth_le_iff.mp (by omega))

/-- Explicit finite tree witness strictly separating treewidth from pathwidth:
`subdividedClawGraph` is a tree with `treewidth = 1` and `pathwidth = 2`. -/
theorem exists_isTree_treewidth_lt_pathwidth :
    ∃ G : SimpleGraph (Unit ⊕ (Fin 3 × Bool)),
      G.IsTree ∧ G.treewidth = 1 ∧ G.pathwidth = 2 ∧ G.treewidth < G.pathwidth :=
  ⟨subdividedClawGraph, isTree_subdividedClawGraph, treewidth_subdividedClawGraph,
    pathwidth_subdividedClawGraph, by simp⟩

/-- `[Nontrivial]` separation witness on `Unit ⊕ (Fin 3 × Bool)` and `Fin 4` for
`HasPathwidthLe` at widths `1` and `2`. -/
theorem exists_nontrivial_hasPathwidthLe_and_not :
    (pathGraph 4).HasPathwidthLe 1 ∧ ¬ subdividedClawGraph.HasPathwidthLe 1 ∧
      subdividedClawGraph.HasPathwidthLe 2 ∧ ¬ (completeGraph (Fin 4)).HasPathwidthLe 2 := by
  simp only [← pathwidth_le_iff, pathwidth_pathGraph_of_two_le (by omega : 2 ≤ 4),
    pathwidth_subdividedClawGraph, pathwidth_completeGraph_fin]
  omega

end VertexDeletionAndClawSeparation

end SimpleGraph
