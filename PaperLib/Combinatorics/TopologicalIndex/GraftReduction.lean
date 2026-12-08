/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.GreedyExtremal
public import PaperLib.Combinatorics.TopologicalIndex.LeafWeighting

import Mathlib.Tactic.Linarith

/-!
# Grafting Reduction Stages for Alternating Greedy Tree Minimization

Reusable theory (under standard Lean axioms) proving the four-stage tree-switch reduction
(`SimpleGraph.exists_graft_reduced_tree`) used in Hua Wang's (2014) minimization theorem for
alternating greedy trees under crossing kernels `SimpleGraph.IsCrossingKernel`:

1. **Switch-sector and leaf-partition helpers**: `SimpleGraph.leaf_partition_of_graft_struct` and
   unique-path/sector preservation lemmas under degree-preserving tree switches.
2. **Graft reduction stages (`graft_stage1`–`graft_stage4b`)**:
   - Stage 1 isolates internal neighbors around a minimum-degree internal vertex `r` of degree
     `q = d.getLast`.
   - Stage 2 connects `r` to a top-degree `(q - 1)`-subset `K` plus one branch root `u_B`.
   - Stage 3 gathers all remaining internal nodes `(internalNodes.erase r) \ K` inside
     `sector r u_B`.
   - Stage 4a separates leaf weights so `w l₁ ≤ w l₂` for `l₁ ∈ L_T` (outside `sector r u_B`)
     and `l₂ ∈ L_B` (inside `sector r u_B`).
   - Stage 4b orders leaf weights antitonically on `L_T` relative to `leafNeighborDeg`.

## Main declarations

- `SimpleGraph.leaf_partition_of_graft_struct`
- `SimpleGraph.exists_graft_reduced_tree`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Switch-Sector Transfer and Leaf Partition Helpers -/

section SwitchSectorHelpers

private lemma treeSwitch_preserves_leafWeighting {V : Type*} [Fintype V]
    {d : List ℕ} {lw : Multiset ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hdT : T.HasInternalDegSeq d) {x y u v : V} (hsw : hT.Switchable x y u v)
    {w : V → ℕ} (hw : LeafWeighting T lw w)
    [DecidableRel (T.treeSwitch x y u v).Adj] :
    let T₁ := T.treeSwitch x y u v
    T₁.IsTree ∧ (∀ z, T₁.degree z = T.degree z) ∧ T₁.HasInternalDegSeq d ∧
      T₁.internalNodes = T.internalNodes ∧ T₁.leaves = T.leaves ∧ LeafWeighting T₁ lw w := by
  classical
  let T₁ := T.treeSwitch x y u v
  have hT₁_tree : T₁.IsTree := hsw.isTree_treeSwitch
  have hdeg₁ : ∀ z, T₁.degree z = T.degree z := fun z ↦ hsw.degree_treeSwitch z
  have hT₁_has : T₁.HasInternalDegSeq d := (hsw.hasInternalDegSeq_treeSwitch_iff d).mpr hdT
  have hT₁_int : T₁.internalNodes = T.internalNodes := by ext z; simp [mem_internalNodes_iff, hdeg₁]
  have hT₁_leaves : T₁.leaves = T.leaves := by ext z; simp [mem_leaves_iff, hdeg₁]
  have hw₁ : LeafWeighting T₁ lw w :=
    ⟨fun a ha ↦ (hw.1 a (hdeg₁ a ▸ ha)).trans (hdeg₁ a).symm, by rw [hT₁_leaves]; exact hw.2⟩
  exact ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, hT₁_leaves, hw₁⟩

private lemma treeSwitch_neighborFinset_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {x y u v r : V}
    (hxr : x ≠ r) (hyr : y ≠ r) (hur : u ≠ r) (hvr : v ≠ r) :
    let _ : DecidableRel (T.treeSwitch x y u v).Adj := instDecidableRelTreeSwitchAdj T x y u v
    (T.treeSwitch x y u v).neighborFinset r = T.neighborFinset r := by
  ext z
  simp only [mem_neighborFinset, T.treeSwitch_adj, edge_adj, ne_eq]
  constructor
  · rintro (⟨hadj, -⟩ | ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩ | ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩)
    · exact hadj
    · exact (hxr h1.symm).elim
    · exact (hvr h1.symm).elim
    · exact (hyr h1.symm).elim
    · exact (hur h1.symm).elim
  · intro hadj
    refine Or.inl ⟨hadj, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxr h1.symm
      · exact hur h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hyr h1.symm
      · exact hvr h1.symm

private lemma treeSwitch_uniquePath_internal_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {p₁ p₂ l₁ l₂ r w : V}
    (hs : hT.Switchable p₁ p₂ l₁ l₂) (hl₁ : T.degree l₁ = 1) (hl₂ : T.degree l₂ = 1)
    (hwr₁ : w ≠ l₁) (hwr₂ : w ≠ l₂) (hrr₁ : r ≠ l₁) (hrr₂ : r ≠ l₂) :
    (hs.isTree_treeSwitch.uniquePath r w).support = (hT.uniquePath r w).support := by
  let T' := T.treeSwitch p₁ p₂ l₁ l₂
  let p := hT.uniquePath r w
  have hwalk : ∀ e ∈ p.edges, e ∈ T'.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hab : T.Adj a b := p.edges_subset_edgeSet he
    rw [mem_edgeSet, T.treeSwitch_adj]
    refine Or.inl ⟨hab, ?_, ?_⟩
    · intro heq
      have hl1m : l₁ ∈ p.support := by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Walk.snd_mem_support_of_mem_edges _ he
        · exact Walk.fst_mem_support_of_mem_edges _ he
      exact hT.notMem_uniquePath_interior_of_degree_eq_one hl₁ hrr₁.symm hwr₁.symm hl1m
    · intro heq
      have hl2m : l₂ ∈ p.support := by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Walk.snd_mem_support_of_mem_edges _ he
        · exact Walk.fst_mem_support_of_mem_edges _ he
      exact hT.notMem_uniquePath_interior_of_degree_eq_one hl₂ hrr₂.symm hwr₂.symm hl2m
  let q : T'.Walk r w := p.transfer _ fun e he ↦ hwalk e he
  have hq_path : q.IsPath := (hT.uniquePath_isPath r w).transfer _
  have hq_eq : q = hs.isTree_treeSwitch.uniquePath r w :=
    hs.isTree_treeSwitch.uniquePath_eq_of_isPath hq_path
  rw [← hq_eq, Walk.support_transfer]

private lemma mem_sector_iff_uniqueNeighbor {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {r u_B : V} (hr2 : 2 ≤ T.degree r) (hru : T.Adj r u_B)
    (hr_adj_int : ∀ z, T.Adj r z → 2 ≤ T.degree z)
    {l p : V} (hl : T.degree l = 1) (hlp : T.Adj l p) :
    l ∈ hT.sector r u_B ↔ p ∈ hT.sector r u_B := by
  have hlr : l ≠ r := fun h ↦ by rw [h] at hl; omega
  have hpr : p ≠ r := fun h ↦ by rw [h] at hlp; have := hr_adj_int l hlp.symm; omega
  have hp_child : hT.IsChild r p l := by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hlp with h1 | h2
    · have := hT.two_le_degree_of_isChild hlr h1; omega
    · exact h2
  constructor
  · intro hl_sec
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hlr).mp hl_sec with heq | hmem
    · have := hr_adj_int u_B hru; rw [heq] at this; omega
    · rwa [hT.isAncestor_treeParent_of_isChild hp_child] at hmem
  · exact fun hp_sec ↦ hT.isAncestor_trans hp_sec hp_child.isAncestor

private lemma mem_sector_treeSwitch_leaf_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r u_B p₁ p₂ l₁ l₂ : V} (hr2 : 2 ≤ T.degree r) (hru : T.Adj r u_B)
    (hr_adj : ∀ z, T.Adj r z → 2 ≤ T.degree z)
    (hsw : hT.Switchable p₁ p₂ l₁ l₂) (hl₁ : T.degree l₁ = 1) (hl₂ : T.degree l₂ = 1)
    (hp₁_ne_r : p₁ ≠ r) (hp₂_ne_r : p₂ ≠ r) (hl₁_ne_r : l₁ ≠ r) (hl₂_ne_r : l₂ ≠ r)
    {l : V} (hl : T.degree l = 1) (hll₁ : l ≠ l₁) (hll₂ : l ≠ l₂) :
    l ∈ hsw.isTree_treeSwitch.sector r u_B ↔ l ∈ hT.sector r u_B := by
  classical
  let T₁ := T.treeSwitch p₁ p₂ l₁ l₂
  let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p₁ p₂ l₁ l₂
  have hT₁_tree := hsw.isTree_treeSwitch
  have hdeg₁ : ∀ z, T₁.degree z = T.degree z := fun z ↦ hsw.degree_treeSwitch z
  have hnf₁ : T₁.neighborFinset r = T.neighborFinset r :=
    treeSwitch_neighborFinset_eq_of_ne hp₁_ne_r hp₂_ne_r hl₁_ne_r hl₂_ne_r
  have hru₁ : T₁.Adj r u_B := (mem_neighborFinset T₁ r u_B).mp
    (hnf₁ ▸ (mem_neighborFinset T r u_B).mpr hru)
  have hr_adj₁ : ∀ z, T₁.Adj r z → 2 ≤ T₁.degree z := fun z hrz ↦ by
    rw [hdeg₁]
    exact hr_adj z ((mem_neighborFinset T r z).mp (hnf₁ ▸ (mem_neighborFinset T₁ r z).mpr hrz))
  obtain ⟨u, hlu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  have hu2 : 2 ≤ T.degree u := two_le_degree_of_adj_leaf hT hcard hl hlu
  have hlu₁ : T₁.Adj l u := by
    rw [T.treeSwitch_adj]
    refine Or.inl ⟨hlu, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · omega
      · exact hll₁ rfl
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · omega
      · exact hll₂ rfl
  rw [mem_sector_iff_uniqueNeighbor hT₁_tree (by rw [hdeg₁]; exact hr2) hru₁ hr_adj₁
      (by rw [hdeg₁, hl]) hlu₁,
    mem_sector_iff_uniqueNeighbor hT hr2 hru hr_adj hl hlu]
  have hsupp := treeSwitch_uniquePath_internal_eq hT hsw hl₁ hl₂ (w := u)
    (fun h ↦ by rw [h] at hu2; omega) (fun h ↦ by rw [h] at hu2; omega)
    hl₁_ne_r.symm hl₂_ne_r.symm
  simp only [IsTree.mem_sector_iff, IsTree.isAncestor_def]
  change u_B ∈ (hsw.isTree_treeSwitch.uniquePath r u).support ↔
    u_B ∈ (hT.uniquePath r u).support
  rw [hsupp]

/-- Leaf partition induced by a grafting structure centered at `r` with top neighborhood `K` and
branch root `u_B`: every leaf's unique neighbor lies in `T.internalNodes.erase r`, leaves outside
`sector r u_B` correspond to neighbors of `K`, leaves inside `sector r u_B` correspond to
neighbors of `(T.internalNodes.erase r) \ K`, and the cardinality of leaves outside `sector r u_B`
equals `∑ k ∈ K, (T.degree k - 1)`. -/
theorem leaf_partition_of_graft_struct {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r u_B : V} (hr : r ∈ T.internalNodes)
    (K : Finset V) (hK_sub : K ⊆ T.internalNodes.erase r)
    (hu_rest : u_B ∈ (T.internalNodes.erase r) \ K)
    (hr_nf : T.neighborFinset r = insert u_B K)
    (hrest_sec : ∀ z ∈ (T.internalNodes.erase r) \ K, z ∈ hT.sector r u_B)
    [DecidablePred fun l ↦ l ∈ hT.sector r u_B] :
    (∀ l ∈ T.leaves, ∃ p ∈ T.internalNodes.erase r, T.Adj l p) ∧
    (∀ l ∈ T.leaves, ∀ p, T.Adj l p →
      ((l ∉ hT.sector r u_B ↔ p ∈ K) ∧
       (l ∈ hT.sector r u_B ↔ p ∈ (T.internalNodes.erase r) \ K))) ∧
    (T.leaves.filter fun l ↦ l ∉ hT.sector r u_B).card =
      ∑ k ∈ K, (T.degree k - 1) := by
  have hr2 : 2 ≤ T.degree r := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
  have hr_adj_int : ∀ z, T.Adj r z → 2 ≤ T.degree z := fun z hrz ↦ by
    have hz_nf : z ∈ T.neighborFinset r := (mem_neighborFinset T r z).mpr hrz
    rw [hr_nf, Finset.mem_insert] at hz_nf
    have hz_int : z ∈ T.internalNodes := by
      rcases hz_nf with rfl | hzK
      · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu_rest).1
      · exact Finset.mem_of_mem_erase (hK_sub hzK)
    exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hz_int
  have hru : T.Adj r u_B := (mem_neighborFinset T r u_B).mp
    (by rw [hr_nf]; exact Finset.mem_insert_self _ _)
  have hu_not_K : u_B ∉ K := (Finset.mem_sdiff.mp hu_rest).2
  have hp_mem : ∀ l ∈ T.leaves, ∀ p, T.Adj l p → p ∈ T.internalNodes.erase r := fun l hl p hlp ↦ by
    have h2 : 2 ≤ T.degree p := two_le_degree_of_adj_leaf hT hcard (mem_leaves_iff.mp hl) hlp
    have hpr : p ≠ r := fun h ↦ by
      rw [h] at hlp; have := hr_adj_int l hlp.symm; have := mem_leaves_iff.mp hl; omega
    exact Finset.mem_erase.mpr ⟨hpr, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr h2⟩
  refine ⟨fun l hl ↦ ?_, fun l hl p hlp ↦ ?_, ?_⟩
  · obtain ⟨p, hlp, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hl)
    exact ⟨p, hp_mem l hl p hlp, hlp⟩
  · have hp_er := hp_mem l hl p hlp
    have hiff := mem_sector_iff_uniqueNeighbor hT hr2 hru hr_adj_int (mem_leaves_iff.mp hl) hlp
    have hdisj : ∀ k ∈ K, k ∉ hT.sector r u_B := fun k hk hks ↦ by
      have hkc : hT.IsChild r r k :=
        ⟨(mem_neighborFinset T r k).mp (by rw [hr_nf]; exact Finset.mem_insert_of_mem hk),
          hT.isAncestor_root r k⟩
      have huc : hT.IsChild r r u_B := ⟨hru, hT.isAncestor_root r u_B⟩
      have hku : k ≠ u_B := fun h ↦ hu_not_K (h ▸ hk)
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hkc huc hku)
        (hT.self_mem_sector r k) hks
    have hps : p ∈ hT.sector r u_B ↔ p ∈ (T.internalNodes.erase r) \ K := by
      constructor
      · intro hps
        exact Finset.mem_sdiff.mpr ⟨hp_er, fun hpK ↦ hdisj p hpK hps⟩
      · exact fun hpr ↦ hrest_sec p hpr
    rw [hiff, hps]
    refine ⟨?_, Iff.rfl⟩
    rw [Finset.mem_sdiff]
    tauto
  · let L_T := T.leaves.filter fun l ↦ l ∉ hT.sector r u_B
    let fiber : V → Finset V := fun k ↦ (T.neighborFinset k).erase r
    have hpart : L_T = K.biUnion fiber := by
      ext l
      simp only [L_T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
        mem_neighborFinset, fiber]
      constructor
      · rintro ⟨hl, hnot⟩
        obtain ⟨p, hlp, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hl)
        have hp_er := hp_mem l hl p hlp
        have hp_not_sec : p ∉ hT.sector r u_B := fun hs ↦
          hnot ((mem_sector_iff_uniqueNeighbor hT hr2 hru hr_adj_int
            (mem_leaves_iff.mp hl) hlp).mpr hs)
        have hpK : p ∈ K := by
          by_contra hpnot
          exact hp_not_sec (hrest_sec p (Finset.mem_sdiff.mpr ⟨hp_er, hpnot⟩))
        have hlr : l ≠ r := fun h ↦ by rw [h] at hl; have := mem_leaves_iff.mp hl; omega
        exact ⟨p, hpK, hlr, hlp.symm⟩
      · rintro ⟨k, hk, hlr, hkl⟩
        have hrk : T.Adj r k := (mem_neighborFinset T r k).mp (by
          rw [hr_nf]; exact Finset.mem_insert_of_mem hk)
        have hl_child : hT.IsChild r k l := by
          rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hkl with hc | hp
          · exact hc
          · have hkc : hT.IsChild r r k := ⟨hrk, hT.isAncestor_root r k⟩
            exact (hlr (hp.unique_parent hkc)).elim
        have hl_not_sec : l ∉ hT.sector r u_B := fun hls ↦ by
          have hkc : hT.IsChild r r k := ⟨hrk, hT.isAncestor_root r k⟩
          have huc : hT.IsChild r r u_B := ⟨hru, hT.isAncestor_root r u_B⟩
          have hku : k ≠ u_B := fun h ↦ hu_not_K (h ▸ hk)
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hkc huc hku)
            hl_child.isAncestor hls
        have hl_leaf : l ∈ T.leaves := by
          rw [mem_leaves_iff]
          by_contra hne1
          have hl2 : 2 ≤ T.degree l := by have := hT.one_le_degree (by omega) l; omega
          have hl_er : l ∈ T.internalNodes.erase r :=
            Finset.mem_erase.mpr ⟨hlr, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr hl2⟩
          by_cases hlK : l ∈ K
          · have hrl : T.Adj r l := (mem_neighborFinset T r l).mp (by
              rw [hr_nf]; exact Finset.mem_insert_of_mem hlK)
            exact not_adj_internal_of_adj_root hT hrk hrl (hl_child.ne) hkl
          · exact hl_not_sec (hrest_sec l (Finset.mem_sdiff.mpr ⟨hl_er, hlK⟩))
        exact ⟨hl_leaf, hl_not_sec⟩
    have hdisj_f : Set.PairwiseDisjoint K fiber := by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [Function.onFun, Finset.disjoint_left, fiber, Finset.mem_erase, mem_neighborFinset]
      intro z ⟨hzr, hk₁z⟩ ⟨_, hk₂z⟩
      have hrk₁ : T.Adj r k₁ := (mem_neighborFinset T r k₁).mp (by
        rw [hr_nf]; exact Finset.mem_insert_of_mem hk₁)
      have hrk₂ : T.Adj r k₂ := (mem_neighborFinset T r k₂).mp (by
        rw [hr_nf]; exact Finset.mem_insert_of_mem hk₂)
      have hc₁ : hT.IsChild r r k₁ := ⟨hrk₁, hT.isAncestor_root r k₁⟩
      have hc₂ : hT.IsChild r r k₂ := ⟨hrk₂, hT.isAncestor_root r k₂⟩
      have hz₁ : hT.IsChild r k₁ z := by
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hk₁z with hc | hp
        · exact hc
        · exact (hzr (hp.unique_parent hc₁)).elim
      have hz₂ : hT.IsChild r k₂ z := by
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hk₂z with hc | hp
        · exact hc
        · exact (hzr (hp.unique_parent hc₂)).elim
      exact hne (hz₁.unique_parent hz₂)
    change L_T.card = ∑ k ∈ K, (T.degree k - 1)
    rw [hpart, Finset.card_biUnion hdisj_f]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrk : r ∈ T.neighborFinset k := (mem_neighborFinset T k r).mpr
      ((mem_neighborFinset T r k).mp (by rw [hr_nf]; exact Finset.mem_insert_of_mem hk)).symm
    rw [Finset.card_erase_of_mem hrk, T.card_neighborFinset_eq_degree]

end SwitchSectorHelpers

/-! ### 2. Graft Reduction Stages 1–4b (`exists_graft_reduced_tree`) -/

section GraftStages

private lemma graft_stage1 {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ []) (hd : IsInternalDegSeq d) (hlt : d.getLast hdne < d.dropLast.length)
    {lw : Multiset ℕ} (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r : V} :
    ∀ k : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree →
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne →
      (T.neighborFinset r ∩ T.leaves).card = k →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      ∃ T' : SimpleGraph V, T'.IsTree ∧
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ z, T'.degree z = T.degree z) ∧ T'.neighborFinset r ⊆ T'.internalNodes.erase r ∧
          LeafWeighting T' lw w ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro T instT hT hcard hdT hr hrdeg hk w hw
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : T.neighborFinset r ∩ T.leaves = ∅ := Finset.card_eq_zero.mp hk
    refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    refine ⟨hdT, hr, hrdeg, fun _ ↦ rfl, fun z hz ↦ ?_, hw, le_rfl⟩
    have hzr : z ≠ r := (T.ne_of_adj ((mem_neighborFinset T r z).mp hz)).symm
    have h1 := hT.one_le_degree (by omega) z
    have hz_not_leaf : z ∉ T.leaves := fun hl ↦ by
      have := hzero ▸ Finset.mem_inter.mpr ⟨hz, hl⟩; simp at this
    rw [mem_leaves_iff] at hz_not_leaf
    exact Finset.mem_erase.mpr ⟨hzr, mem_internalNodes_iff.mpr hz_not_leaf⟩
  · obtain ⟨l, hl_inter⟩ := Finset.card_pos.mp (hk.symm ▸ hk_pos)
    rcases Finset.mem_inter.mp hl_inter with ⟨hrl_mem, hl_leaf⟩
    have hrl : T.Adj r l := (mem_neighborFinset T r l).mp hrl_mem
    have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl_leaf
    have hcard_er : (T.internalNodes.erase r).card = d.dropLast.length := by
      have hc := congrArg Multiset.card (internal_erase_map_degree hT (by omega) hdne hdT hr hrdeg)
      rwa [Multiset.card_map, Multiset.coe_card, ← Finset.card_def] at hc
    have hlt_card : (T.neighborFinset r).card < (T.internalNodes.erase r).card := by
      rw [T.card_neighborFinset_eq_degree, hrdeg, hcard_er]; exact hlt
    obtain ⟨x, hx_er, hx_not_nf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hx_ne_r : x ≠ r := (Finset.mem_erase.mp hx_er).1
    have hx_int : x ∈ T.internalNodes := Finset.mem_of_mem_erase hx_er
    have hx2 : 2 ≤ T.degree x := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hx_int
    have hnrx : ¬T.Adj r x := fun hrx ↦ hx_not_nf ((mem_neighborFinset T r x).mpr hrx)
    let p := hT.treeParent r x
    have hp_child : hT.IsChild r p x := hT.isChild_treeParent hx_ne_r
    have hp_ne_r : p ≠ r := fun hpr ↦ hnrx (hpr ▸ hp_child.adj)
    have hp2 : 2 ≤ T.degree p := hT.two_le_degree_of_isChild hp_ne_r hp_child
    have hl_ne_p : l ≠ p := fun hlp ↦ by rw [hlp] at hl_deg; omega
    have hsw : hT.Switchable p r x l :=
      ⟨hp_ne_r, hp_child.adj, hT.notMem_uniquePath_of_isChild hp_child (fun hx_r ↦
        hx_ne_r (hT.isAncestor_root_iff.mp hx_r)), hrl,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl_deg hl_ne_p hrl.ne'⟩
    let T₁ := T.treeSwitch p r x l
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p r x l
    obtain ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, hT₁_leaves, hw₁⟩ :=
      treeSwitch_preserves_leafWeighting hT hdT hsw hw
    have hr_deg1 : T₁.degree r = d.getLast hdne := by rw [hdeg₁, hrdeg]
    have hwrp : w r ≤ w p := by
      rw [hw.1 r ((hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr), hw.1 p hp2, hrdeg]
      have hp_mem : T.degree p ∈ d := by
        rw [← Multiset.mem_coe, ← internalNodes_map_degree hT (by omega) hdT]
        exact Multiset.mem_map.mpr ⟨p, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr hp2,
          rfl⟩
      exact List.getLast_le_of_pairwise hd.1 hdne hp_mem
    have hwlx : w l ≤ w x := by
      rw [hw.1 x hx2]
      have hl_mem : w l ∈ lw := by
        rw [← hw.2]; exact Multiset.mem_map.mpr ⟨l, mem_leaves_iff.mpr hl_deg, rfl⟩
      have hx_mem_d : T.degree x ∈ d := by
        rw [← Multiset.mem_coe, ← internalNodes_map_degree hT (by omega) hdT]
        exact Multiset.mem_map.mpr ⟨x, hx_int, rfl⟩
      exact hbound (w l) hl_mem (T.degree x) hx_mem_d
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwrp hwlx
    have hinter_eq : T₁.neighborFinset r ∩ T₁.leaves = (T.neighborFinset r ∩ T.leaves).erase l := by
      ext z
      rw [hT₁_leaves, Finset.mem_inter, Finset.mem_erase, Finset.mem_inter,
        mem_neighborFinset, mem_neighborFinset]
      constructor
      · rintro ⟨hrz₁, hz_leaf⟩
        have hz_deg : T.degree z = 1 := mem_leaves_iff.mp hz_leaf
        dsimp only [T₁] at hrz₁
        rw [T.treeSwitch_adj, edge_adj, edge_adj] at hrz₁
        rcases hrz₁ with ⟨hrz, _, hne⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩, -⟩ | ⟨⟨_, h2⟩ | ⟨h1, _⟩, -⟩
        · exact ⟨fun hzl ↦ hne (hzl ▸ rfl), hrz, hz_leaf⟩
        · exact (hp_ne_r h1.symm).elim
        · exact (hrl.ne h1).elim
        · rw [h2] at hz_deg; omega
        · exact (hsw.y_ne_u h1).elim
      · rintro ⟨hzl, hrz, hz_leaf⟩
        refine ⟨?_, hz_leaf⟩
        dsimp only [T₁]
        rw [T.treeSwitch_adj]
        refine Or.inl ⟨hrz, ?_, ?_⟩
        · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hp_ne_r h1.symm
          · have hz_deg : T.degree z = 1 := mem_leaves_iff.mp hz_leaf; rw [h2] at hz_deg; omega
        · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzl h2
          · exact hrl.ne h1
    have hk_lt : (T₁.neighborFinset r ∩ T₁.leaves).card < k := by
      rw [hinter_eq, Finset.card_erase_of_mem hl_inter, hk]; exact Nat.sub_lt hk_pos Nat.zero_lt_one
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hk_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr_deg1 rfl hw₁
    refine ⟨T', hT'_tree, fun {_} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hspec
    exact ⟨h1, h2, h3, fun z ↦ (h4 z).trans (hdeg₁ z), h5, h6, h7.trans hsum_le⟩

private lemma graft_stage2 {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ []) (hd : IsInternalDegSeq d)
    {lw : Multiset ℕ} {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r : V}
    (K : Finset V) (hK_card : K.card = d.getLast hdne - 1) :
    ∀ k : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree →
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne → K ⊆ T.internalNodes.erase r →
      (∀ x ∈ K, ∀ z ∈ (T.internalNodes.erase r) \ K, T.degree z ≤ T.degree x) →
      T.neighborFinset r ⊆ T.internalNodes.erase r →
      (K \ T.neighborFinset r).card = k →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      ∃ T' : SimpleGraph V, T'.IsTree ∧
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ z, T'.degree z = T.degree z) ∧
          (∃ u_B ∈ (T'.internalNodes.erase r) \ K, T'.neighborFinset r = insert u_B K) ∧
          LeafWeighting T' lw w ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro T instT hT hcard hdT hr hrdeg hK_sub hK_ge hnf_sub hk w hw
  have hq2 : 2 ≤ d.getLast hdne := hd.ge_two (List.getLast_mem hdne)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hK_nf : K ⊆ T.neighborFinset r :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have hdiff_card : (T.neighborFinset r \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset hK_nf, T.card_neighborFinset_eq_degree, hrdeg, hK_card]; omega
    obtain ⟨u_B, hu_B⟩ := Finset.card_eq_one.mp hdiff_card
    have hu_mem : u_B ∈ T.neighborFinset r \ K := hu_B ▸ Finset.mem_singleton_self u_B
    have hu_rest : u_B ∈ (T.internalNodes.erase r) \ K :=
      Finset.mem_sdiff.mpr ⟨hnf_sub (Finset.mem_sdiff.mp hu_mem).1, (Finset.mem_sdiff.mp hu_mem).2⟩
    have hnf_eq : T.neighborFinset r = insert u_B K := by
      ext z; rw [Finset.mem_insert]
      by_cases hzK : z ∈ K
      · exact ⟨fun _ ↦ Or.inr hzK, fun _ ↦ hK_nf hzK⟩
      · constructor
        · intro hz; left
          have : z ∈ T.neighborFinset r \ K := Finset.mem_sdiff.mpr ⟨hz, hzK⟩
          rw [hu_B, Finset.mem_singleton] at this; exact this
        · intro h; rcases h with rfl | hz
          · exact (Finset.mem_sdiff.mp hu_mem).1
          · exact (hzK hz).elim
    refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    exact ⟨hdT, hr, hrdeg, fun _ ↦ rfl, ⟨u_B, hu_rest, hnf_eq⟩, hw, le_rfl⟩
  · obtain ⟨x, hx_sdiff⟩ := Finset.card_pos.mp (hk.symm ▸ hk_pos)
    rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_K, hx_not_nf⟩
    have hx_er := hK_sub hx_K
    have hx_ne_r : x ≠ r := (Finset.mem_erase.mp hx_er).1
    have hx_int : x ∈ T.internalNodes := Finset.mem_of_mem_erase hx_er
    have hx2 : 2 ≤ T.degree x := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hx_int
    have hnrx : ¬T.Adj r x := fun hrx ↦ hx_not_nf ((mem_neighborFinset T r x).mpr hrx)
    let p := hT.treeParent r x
    have hp_child : hT.IsChild r p x := hT.isChild_treeParent hx_ne_r
    have hp_ne_r : p ≠ r := fun hpr ↦ hnrx (hpr ▸ hp_child.adj)
    have hp2 : 2 ≤ T.degree p := hT.two_le_degree_of_isChild hp_ne_r hp_child
    let rest := (T.internalNodes.erase r) \ K
    have hinter_le : (T.neighborFinset r ∩ K).card ≤ K.card - 1 := by
      have hsub : T.neighborFinset r ∩ K ⊆ K.erase x := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzx ↦ hx_not_nf (hzx ▸ (Finset.mem_inter.mp hz).1),
          (Finset.mem_inter.mp hz).2⟩
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx_K)
    have hrest_ge : 2 ≤ (T.neighborFinset r ∩ rest).card := by
      have hpart : T.neighborFinset r ∩ K ∪ T.neighborFinset r ∩ rest = T.neighborFinset r := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, rest]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ ?_⟩
        by_cases hzK : z ∈ K
        · exact Or.inl ⟨hz, hzK⟩
        · exact Or.inr ⟨hz, hnf_sub hz, hzK⟩
      have hdisj : Disjoint (T.neighborFinset r ∩ K) (T.neighborFinset r ∩ rest) := by
        rw [Finset.disjoint_left]; intro z hz₁ hz₂
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz₂).2).2 (Finset.mem_inter.mp hz₁).2
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hpart, T.card_neighborFinset_eq_degree, hrdeg] at hc
      omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hrest_ge)
    rcases Finset.mem_inter.mp hz₁ with ⟨hz₁_nf, hz₁_rest⟩
    rcases Finset.mem_inter.mp hz₂ with ⟨hz₂_nf, hz₂_rest⟩
    have hrz₁ : T.Adj r z₁ := (mem_neighborFinset T r z₁).mp hz₁_nf
    have hrz₂ : T.Adj r z₂ := (mem_neighborFinset T r z₂).mp hz₂_nf
    have hz_pick : ∃ z ∈ rest, T.Adj r z ∧ z ∉ (hT.uniquePath p r).support := by
      by_cases hpz₁ : p ∈ hT.sector r z₁
      · refine ⟨z₂, hz₂_rest, hrz₂, fun hz₂_mem ↦ ?_⟩
        rw [← hT.uniquePath_reverse r p, Walk.support_reverse, List.mem_reverse] at hz₂_mem
        have hc₁ : hT.IsChild r r z₁ := ⟨hrz₁, hT.isAncestor_root r z₁⟩
        have hc₂ : hT.IsChild r r z₂ := ⟨hrz₂, hT.isAncestor_root r z₂⟩
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hz₁₂) hpz₁ hz₂_mem
      · refine ⟨z₁, hz₁_rest, hrz₁, fun hz₁_mem ↦ hpz₁ ?_⟩
        rwa [← hT.uniquePath_reverse r p, Walk.support_reverse, List.mem_reverse] at hz₁_mem
    obtain ⟨z, hz_rest, hrz, hz_not_path⟩ := hz_pick
    have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp hz_rest).2 (h ▸ hx_K)
    have hsw : hT.Switchable p r x z :=
      ⟨hp_ne_r, hp_child.adj, hT.notMem_uniquePath_of_isChild hp_child (fun hx_r ↦
        hx_ne_r (hT.isAncestor_root_iff.mp hx_r)), hrz, hz_not_path⟩
    let T₁ := T.treeSwitch p r x z
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p r x z
    obtain ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, _, hw₁⟩ :=
      treeSwitch_preserves_leafWeighting hT hdT hsw hw
    have hr₁_deg : T₁.degree r = d.getLast hdne := by rw [hdeg₁, hrdeg]
    have hwrp : w r ≤ w p := by
      rw [hw.1 r ((hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr), hw.1 p hp2, hrdeg]
      have hp_mem : T.degree p ∈ d := by
        rw [← Multiset.mem_coe, ← internalNodes_map_degree hT (by omega) hdT]
        exact Multiset.mem_map.mpr ⟨p, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr hp2,
          rfl⟩
      exact List.getLast_le_of_pairwise hd.1 hdne hp_mem
    have hz_int : z ∈ T.internalNodes := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz_rest).1
    have hz2 : 2 ≤ T.degree z := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hz_int
    have hwzx : w z ≤ w x := by
      rw [hw.1 z hz2, hw.1 x hx2]; exact hK_ge x hx_K z hz_rest
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwrp hwzx
    have hnf₁_sub : T₁.neighborFinset r ⊆ T₁.internalNodes.erase r := fun q hq ↦ by
      rw [mem_neighborFinset] at hq
      dsimp only [T₁] at hq
      rw [T.treeSwitch_adj, edge_adj, edge_adj] at hq
      rw [hT₁_int]
      rcases hq with ⟨hrq, _, _⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩, -⟩ | ⟨⟨_, h2⟩ | ⟨h1, _⟩, -⟩
      · exact hnf_sub ((mem_neighborFinset T r q).mpr hrq)
      · exact (hp_ne_r h1.symm).elim
      · exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_rest).1).1 h1.symm).elim
      · rw [h2]; exact hx_er
      · exact (hsw.y_ne_u h1).elim
    have hsdiff_eq : K \ T₁.neighborFinset r = (K \ T.neighborFinset r).erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, ne_eq]
      constructor
      · rintro ⟨hyK, hnot⟩
        refine ⟨fun hyx ↦ hnot ((T.treeSwitch_adj p r x z r y).mpr
          (Or.inr (Or.inr ((edge_adj r x r y).mpr
            ⟨Or.inl ⟨rfl, hyx⟩, fun h ↦ hx_ne_r (hyx ▸ h.symm)⟩)))),
          hyK, fun hry ↦ ?_⟩
        refine hnot ((T.treeSwitch_adj p r x z r y).mpr (Or.inl ⟨hry, ?_, ?_⟩))
        · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp_ne_r h1.symm
          · exact hsw.y_ne_u h1
        · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (Finset.mem_sdiff.mp hz_rest).2 (h2 ▸ hyK)
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_rest).1).1 h1.symm
      · rintro ⟨hyx, hyK, hnot⟩
        refine ⟨hyK, fun hadj₁ ↦ ?_⟩
        dsimp only [T₁] at hadj₁
        rw [T.treeSwitch_adj, edge_adj, edge_adj] at hadj₁
        rcases hadj₁ with ⟨hry, -⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩, -⟩ | ⟨⟨_, h2⟩ | ⟨h1, _⟩, -⟩
        · exact hnot hry
        · exact hp_ne_r h1.symm
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_rest).1).1 h1.symm
        · exact hyx h2
        · exact hsw.y_ne_u h1
    have hk_lt : (K \ T₁.neighborFinset r).card < k := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hx_sdiff, hk]; exact Nat.sub_lt hk_pos Nat.zero_lt_one
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hk_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr₁_deg
      (hT₁_int ▸ hK_sub) (fun a ha b hb ↦ by rw [hdeg₁, hdeg₁]; exact hK_ge a ha b (hT₁_int ▸ hb))
      hnf₁_sub rfl hw₁
    refine ⟨T', hT'_tree, fun {_} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hspec
    exact ⟨h1, h2, h3, fun v ↦ (h4 v).trans (hdeg₁ v), h5, h6, h7.trans hsum_le⟩

private lemma graft_stage3 {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ [])
    {lw : Multiset ℕ} (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r u_B : V} (K : Finset V) :
    ∀ k : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
      [DecidablePred fun v ↦ v ∈ hT.sector r u_B],
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne → K ⊆ T.internalNodes.erase r →
      u_B ∈ (T.internalNodes.erase r) \ K →
      (∀ x ∈ K, ∀ z ∈ (T.internalNodes.erase r) \ K, T.degree z ≤ T.degree x) →
      T.neighborFinset r = insert u_B K →
      (((T.internalNodes.erase r) \ K).filter fun v ↦ v ∉ hT.sector r u_B).card = k →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      ∃ (T' : SimpleGraph V) (hT' : T'.IsTree),
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ z, T'.degree z = T.degree z) ∧ T'.neighborFinset r = insert u_B K ∧
          (∀ v ∈ (T'.internalNodes.erase r) \ K, v ∈ hT'.sector r u_B) ∧
          LeafWeighting T' lw w ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro T instT hT instP hcard hdT hr hrdeg hK_sub hu_rest hK_ge hnf hk w hw
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : ((T.internalNodes.erase r) \ K).filter (fun v ↦ v ∉ hT.sector r u_B) = ∅ :=
      Finset.card_eq_zero.mp hk
    refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    refine ⟨hdT, hr, hrdeg, fun _ ↦ rfl, hnf, fun v hv ↦ ?_, hw, le_rfl⟩
    have hmem := Finset.filter_eq_empty_iff.mp hzero
    by_contra hnot
    exact hmem hv hnot
  · obtain ⟨z₀, hz₀_filt⟩ := Finset.card_pos.mp (hk.symm ▸ hk_pos)
    rcases Finset.mem_filter.mp hz₀_filt with ⟨hz₀_rest, hz₀_not_sec⟩
    have hz₀_er := (Finset.mem_sdiff.mp hz₀_rest).1
    have hz₀_ne_r : z₀ ≠ r := (Finset.mem_erase.mp hz₀_er).1
    obtain ⟨c₀, hc₀_child, hz₀_c₀⟩ :=
      hT.isChild_of_mem_sector_ne (hT.isAncestor_root r z₀) hz₀_ne_r
    have hc₀_nf : c₀ ∈ T.neighborFinset r := (mem_neighborFinset T r c₀).mpr hc₀_child.adj
    rw [hnf, Finset.mem_insert] at hc₀_nf
    have hc₀_K : c₀ ∈ K := by
      rcases hc₀_nf with rfl | hc₀K
      · exact (hz₀_not_sec hz₀_c₀).elim
      · exact hc₀K
    have hz₀_ne_c₀ : z₀ ≠ c₀ := fun h ↦ (Finset.mem_sdiff.mp hz₀_rest).2 (h ▸ hc₀_K)
    obtain ⟨z, hz_child, hz₀_z⟩ := hT.isChild_of_mem_sector_ne hz₀_c₀ hz₀_ne_c₀
    have hz_ne_r : z ≠ r := hz_child.ne_root
    have hz2 : 2 ≤ T.degree z := by
      by_cases hzz₀ : z = z₀
      · rw [hzz₀]; exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase hz₀_er)
      · obtain ⟨c', hc', _⟩ := hT.isChild_of_mem_sector_ne hz₀_z (Ne.symm hzz₀)
        exact hT.two_le_degree_of_isChild hz_ne_r hc'
    have hz_er : z ∈ T.internalNodes.erase r :=
      Finset.mem_erase.mpr ⟨hz_ne_r, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr hz2⟩
    have hz_not_K : z ∉ K := fun hzK ↦ by
      have hrz : T.Adj r z := (mem_neighborFinset T r z).mp (by
        rw [hnf]; exact Finset.mem_insert_of_mem hzK)
      have h1 : T.dist r z = 1 := dist_eq_one_iff_adj.mpr hrz
      have h2 := hc₀_child.vertexLength_eq
      have h3 := hz_child.vertexLength_eq
      rw [vertexLength_def, vertexLength_def] at h2 h3
      have hrc : T.dist r c₀ = 1 := dist_eq_one_iff_adj.mpr hc₀_child.adj
      omega
    have hz_rest : z ∈ (T.internalNodes.erase r) \ K := Finset.mem_sdiff.mpr ⟨hz_er, hz_not_K⟩
    have hu_er := (Finset.mem_sdiff.mp hu_rest).1
    have hu_not_K := (Finset.mem_sdiff.mp hu_rest).2
    have hu_ne_r : u_B ≠ r := (Finset.mem_erase.mp hu_er).1
    have hu2 : 2 ≤ T.degree u_B := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
      (Finset.mem_of_mem_erase hu_er)
    obtain ⟨l, hl_sec, _, hl_deg, hy_sec⟩ := hT.isLeaf_of_max_dist_in_sector hu2 hu_ne_r
    let y := hT.treeParent r l
    have hl_ne_r : l ≠ r := fun h ↦ by
      rw [h] at hl_deg; have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr; omega
    have hy_child : hT.IsChild r y l := hT.isChild_treeParent hl_ne_r
    have hy_ne_r : y ≠ r := fun h ↦ by
      change y ∈ hT.sector r u_B at hy_sec
      rw [h] at hy_sec
      exact hu_ne_r (hT.isAncestor_root_iff.mp hy_sec)
    have hy2 : 2 ≤ T.degree y := hT.two_le_degree_of_isChild hy_ne_r hy_child
    have hy_er : y ∈ T.internalNodes.erase r :=
      Finset.mem_erase.mpr ⟨hy_ne_r, (hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr hy2⟩
    have hru : T.Adj r u_B := (mem_neighborFinset T r u_B).mp (by
      rw [hnf]; exact Finset.mem_insert_self _ _)
    have huc : hT.IsChild r r u_B := ⟨hru, hT.isAncestor_root r u_B⟩
    have hc₀_ne_u : c₀ ≠ u_B := fun h ↦ hu_not_K (h ▸ hc₀_K)
    have hdisj_c₀_u : Disjoint (hT.sector r c₀) (hT.sector r u_B) :=
      hT.disjoint_sector_of_isChild_ne hc₀_child huc hc₀_ne_u
    have hy_not_K : y ∉ K := fun hyK ↦ by
      have hry : T.Adj r y := (mem_neighborFinset T r y).mp (by
        rw [hnf]; exact Finset.mem_insert_of_mem hyK)
      have hy_ne_u : y ≠ u_B := fun h ↦ hu_not_K (h ▸ hyK)
      exact Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne ⟨hry, hT.isAncestor_root r y⟩ huc hy_ne_u)
        (hT.self_mem_sector r y) hy_sec
    have hy_rest : y ∈ (T.internalNodes.erase r) \ K := Finset.mem_sdiff.mpr ⟨hy_er, hy_not_K⟩
    have hc₀_ne_y : c₀ ≠ y := fun h ↦ hy_not_K (h ▸ hc₀_K)
    have hz_sec_c₀ : z ∈ hT.sector r c₀ := hz_child.isAncestor
    have hz_not_sec_u : z ∉ hT.sector r u_B := Set.disjoint_left.mp hdisj_c₀_u hz_sec_c₀
    have hc₀_not_sec_u : c₀ ∉ hT.sector r u_B :=
      Set.disjoint_left.mp hdisj_c₀_u (hT.self_mem_sector r c₀)
    have hy_not_sec_z : y ∉ hT.sector r z := fun hyz ↦
      Set.disjoint_left.mp hdisj_c₀_u (hT.isAncestor_trans hz_sec_c₀ hyz) hy_sec
    have hl_ne_c₀ : l ≠ c₀ := fun h ↦ by
      rw [h] at hl_deg
      have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (hK_sub hc₀_K))
      omega
    have hl_ne_y : l ≠ y := fun h ↦ by rw [h] at hl_deg; omega
    have hsw : hT.Switchable c₀ y z l :=
      ⟨hc₀_ne_y, hz_child.adj, hT.notMem_uniquePath_of_isChild hz_child hy_not_sec_z,
        hy_child.adj,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl_deg hl_ne_c₀ hl_ne_y⟩
    let T₁ := T.treeSwitch c₀ y z l
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T c₀ y z l
    obtain ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, _, hw₁⟩ :=
      treeSwitch_preserves_leafWeighting hT hdT hsw hw
    have hr₁_deg : T₁.degree r = d.getLast hdne := by rw [hdeg₁, hrdeg]
    have hnf₁ : T₁.neighborFinset r = insert u_B K := by
      rw [treeSwitch_neighborFinset_eq_of_ne hc₀_child.ne_root hy_ne_r hz_ne_r hl_ne_r, hnf]
    have hc₀2 : 2 ≤ T.degree c₀ := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
      (Finset.mem_of_mem_erase (hK_sub hc₀_K))
    have hwyc : w y ≤ w c₀ := by rw [hw.1 y hy2, hw.1 c₀ hc₀2]; exact hK_ge c₀ hc₀_K y hy_rest
    have hwlz : w l ≤ w z := by
      rw [hw.1 z hz2]
      have hl_mem : w l ∈ lw := by
        rw [← hw.2]; exact Multiset.mem_map.mpr ⟨l, mem_leaves_iff.mpr hl_deg, rfl⟩
      have hz_mem_d : T.degree z ∈ d := by
        rw [← Multiset.mem_coe, ← internalNodes_map_degree hT (by omega) hdT]
        exact Multiset.mem_map.mpr ⟨z, Finset.mem_of_mem_erase hz_er, rfl⟩
      exact hbound (w l) hl_mem (T.degree z) hz_mem_d
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwyc hwlz
    have htransfer : ∀ v ∈ (T.internalNodes.erase r) \ K,
        v ∈ hT.sector r u_B → v ∈ hT₁_tree.sector r u_B := fun v hv hv_sec ↦ by
      have hv_deg : 2 ≤ T.degree v := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)
      have hlv : l ≠ v := fun h ↦ by rw [h] at hl_deg; omega
      exact (hT.treeSwitch_transfer_path_to_sector hru hc₀_not_sec_u hz_not_sec_u
        hc₀_child.ne_root hz_ne_r hl_deg hl_ne_r hlv hv_sec hsw).1
    have hy_info := hT.treeSwitch_transfer_path_to_sector hru hc₀_not_sec_u hz_not_sec_u
      hc₀_child.ne_root hz_ne_r hl_deg hl_ne_r hl_ne_y hy_sec hsw
    have hy_sec₁ : y ∈ hT₁_tree.sector r u_B := hy_info.1
    have hz_sec₁ : z ∈ hT₁_tree.sector r u_B := by
      have hyz₁ : T₁.Adj y z := (T.treeSwitch_adj c₀ y z l y z).mpr
        (Or.inr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.y_ne_u⟩)))
      rcases (hT₁_tree.adj_iff_isChild_or_isChild (o := r)).mp hyz₁ with hc | hp
      · exact hT₁_tree.isAncestor_trans hy_sec₁ hc.isAncestor
      · exfalso
        have hz_supp₁ : z ∈ (hT₁_tree.uniquePath r y).support := hp.isAncestor
        rw [hy_info.2] at hz_supp₁
        exact hz_not_sec_u
          (hT.mem_sector_of_mem_uniquePath_of_mem_sector hru hy_sec hz_supp₁ hz_ne_r)
    have hfilt_sub : ((T₁.internalNodes.erase r) \ K).filter (fun v ↦ v ∉ hT₁_tree.sector r u_B) ⊂
        ((T.internalNodes.erase r) \ K).filter (fun v ↦ v ∉ hT.sector r u_B) := by
      rw [hT₁_int, Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · rcases Finset.mem_filter.mp hv with ⟨hv_rest, hv_not₁⟩
        exact Finset.mem_filter.mpr ⟨hv_rest, fun hv_sec ↦ hv_not₁ (htransfer v hv_rest hv_sec)⟩
      · have hz_in : z ∈ ((T.internalNodes.erase r) \ K).filter (fun v ↦ v ∉ hT.sector r u_B) :=
          Finset.mem_filter.mpr ⟨hz_rest, hz_not_sec_u⟩
        rw [← heq] at hz_in
        exact (Finset.mem_filter.mp hz_in).2 hz_sec₁
    have hk_lt : (((T₁.internalNodes.erase r) \ K).filter
        (fun v ↦ v ∉ hT₁_tree.sector r u_B)).card < k := by
      rw [← hk]; exact Finset.card_lt_card hfilt_sub
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hk_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr₁_deg
      (hT₁_int ▸ hK_sub) (hT₁_int ▸ hu_rest)
      (fun a ha b hb ↦ by rw [hdeg₁, hdeg₁]; exact hK_ge a ha b (hT₁_int ▸ hb))
      hnf₁ rfl hw₁
    refine ⟨T', hT'_tree, fun {_} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hspec
    exact ⟨h1, h2, h3, fun v ↦ (h4 v).trans (hdeg₁ v), h5, h6, h7, h8.trans hsum_le⟩

private lemma graft_stage4a {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ [])
    {lw : Multiset ℕ} {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r u_B : V} (K : Finset V) :
    ∀ m : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
      [DecidablePred fun v ↦ v ∈ hT.sector r u_B],
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne → K ⊆ T.internalNodes.erase r →
      u_B ∈ (T.internalNodes.erase r) \ K →
      (∀ x ∈ K, ∀ z ∈ (T.internalNodes.erase r) \ K, T.degree z ≤ T.degree x) →
      T.neighborFinset r = insert u_B K →
      (∀ v ∈ (T.internalNodes.erase r) \ K, v ∈ hT.sector r u_B) →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      (∑ l ∈ T.leaves.filter (fun l ↦ l ∉ hT.sector r u_B), w l) = m →
      ∃ (T' : SimpleGraph V) (hT' : T'.IsTree),
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ z, T'.degree z = T.degree z) ∧ T'.neighborFinset r = insert u_B K ∧
          (∀ v ∈ (T'.internalNodes.erase r) \ K, v ∈ hT'.sector r u_B) ∧
          LeafWeighting T' lw w ∧
          (∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
            ∀ l₂ ∈ T'.leaves, l₂ ∈ hT'.sector r u_B → w l₁ ≤ w l₂) ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro T instT hT instP hcard hdT hr hrdeg hK_sub hu_rest hK_ge hnf hrest_sec w hw hm
  classical
  let L_T := T.leaves.filter fun l ↦ l ∉ hT.sector r u_B
  let L_B := T.leaves.filter fun l ↦ l ∈ hT.sector r u_B
  by_cases horder : ∀ l₁ ∈ L_T, ∀ l₂ ∈ L_B, w l₁ ≤ w l₂
  · refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    exact ⟨hdT, hr, hrdeg, fun _ ↦ rfl, hnf, hrest_sec, hw,
      fun l₁ hl₁ h1 l₂ hl₂ h2 ↦ horder l₁ (Finset.mem_filter.mpr ⟨hl₁, h1⟩) l₂
        (Finset.mem_filter.mpr ⟨hl₂, h2⟩), le_rfl⟩
  · push Not at horder
    rcases horder with ⟨l_T, hl_T, l_B, hl_B, hw_lt⟩
    rcases Finset.mem_filter.mp hl_T with ⟨hlT_leaf, hlT_not⟩
    rcases Finset.mem_filter.mp hl_B with ⟨hlB_leaf, hlB_sec⟩
    have hlT_deg : T.degree l_T = 1 := mem_leaves_iff.mp hlT_leaf
    have hlB_deg : T.degree l_B = 1 := mem_leaves_iff.mp hlB_leaf
    obtain ⟨p_T, hpT_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hlT_deg
    obtain ⟨p_B, hpB_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hlB_deg
    have hpart := leaf_partition_of_graft_struct hT hcard hr K hK_sub hu_rest hnf hrest_sec
    have hpT_K : p_T ∈ K := (hpart.2.1 l_T hlT_leaf p_T hpT_adj).1.mp hlT_not
    have hpB_rest : p_B ∈ (T.internalNodes.erase r) \ K :=
      (hpart.2.1 l_B hlB_leaf p_B hpB_adj).2.mp hlB_sec
    have hp_ne : p_T ≠ p_B := fun h ↦ (Finset.mem_sdiff.mp hpB_rest).2 (h ▸ hpT_K)
    have hlT_ne_pB : l_T ≠ p_B := fun h ↦ by
      rw [h] at hlT_deg
      have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hpB_rest).1)
      omega
    have hlB_ne_pT : l_B ≠ p_T := fun h ↦ by
      rw [h] at hlB_deg
      have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (hK_sub hpT_K))
      omega
    have hlTB_ne : l_T ≠ l_B := fun h ↦ hlT_not (h ▸ hlB_sec)
    have hsw : hT.Switchable p_T p_B l_T l_B :=
      ⟨hp_ne, hpT_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hlT_deg hpT_adj.ne hlT_ne_pB,
        hpB_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hlB_deg hlB_ne_pT hpB_adj.ne⟩
    let T₁ := T.treeSwitch p_T p_B l_T l_B
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p_T p_B l_T l_B
    obtain ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, hT₁_leaves, hw₁⟩ :=
      treeSwitch_preserves_leafWeighting hT hdT hsw hw
    have hr₁_deg : T₁.degree r = d.getLast hdne := by rw [hdeg₁, hrdeg]
    have hpT_ne_r : p_T ≠ r := (Finset.mem_erase.mp (hK_sub hpT_K)).1
    have hpB_ne_r : p_B ≠ r := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hpB_rest).1).1
    have hlT_ne_r : l_T ≠ r := fun h ↦ by
      rw [h] at hlT_deg; have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr; omega
    have hlB_ne_r : l_B ≠ r := fun h ↦ by
      rw [h] at hlB_deg; have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr; omega
    have hnf₁ : T₁.neighborFinset r = insert u_B K := by
      rw [treeSwitch_neighborFinset_eq_of_ne hpT_ne_r hpB_ne_r hlT_ne_r hlB_ne_r, hnf]
    have hrest₁_sec : ∀ v ∈ (T₁.internalNodes.erase r) \ K, v ∈ hT₁_tree.sector r u_B := by
      intro v hv
      rw [hT₁_int] at hv
      have hv2 : 2 ≤ T.degree v := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)
      have hsupp := treeSwitch_uniquePath_internal_eq hT hsw hlT_deg hlB_deg (w := v)
        (fun h ↦ by rw [h] at hv2; omega) (fun h ↦ by rw [h] at hv2; omega)
        hlT_ne_r.symm hlB_ne_r.symm
      rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
      change u_B ∈ (hsw.isTree_treeSwitch.uniquePath r v).support
      rw [hsupp]
      exact hrest_sec v hv
    have hpT2 : 2 ≤ T.degree p_T := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
      (Finset.mem_of_mem_erase (hK_sub hpT_K))
    have hpB2 : 2 ≤ T.degree p_B := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
      (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hpB_rest).1)
    have hwp : w p_B ≤ w p_T := by
      rw [hw.1 p_B hpB2, hw.1 p_T hpT2]; exact hK_ge p_T hpT_K p_B hpB_rest
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwp hw_lt.le
    have hr2 : 2 ≤ T.degree r := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
    have hru : T.Adj r u_B := (mem_neighborFinset T r u_B).mp (by
      rw [hnf]; exact Finset.mem_insert_self _ _)
    have hru₁ : T₁.Adj r u_B := (mem_neighborFinset T₁ r u_B).mp (by
      rw [hnf₁]; exact Finset.mem_insert_self _ _)
    have hradj : ∀ z, T.Adj r z → 2 ≤ T.degree z := fun z hrz ↦ by
      have hznf := (mem_neighborFinset T r z).mpr hrz
      rw [hnf, Finset.mem_insert] at hznf
      rcases hznf with rfl | hzK
      · exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu_rest).1)
      · exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (hK_sub hzK))
    have hradj₁ : ∀ z, T₁.Adj r z → 2 ≤ T₁.degree z := fun z hrz ↦ by
      rw [hdeg₁]
      have hz_nf : z ∈ T.neighborFinset r := hnf ▸ hnf₁ ▸ (mem_neighborFinset T₁ r z).mpr hrz
      exact hradj z ((mem_neighborFinset T r z).mp hz_nf)
    have hlT_sec₁ : l_T ∈ hT₁_tree.sector r u_B := by
      have ha : T₁.Adj l_T p_B := ((T.treeSwitch_adj p_T p_B l_T l_B p_B l_T).mpr
        (Or.inr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.y_ne_u⟩)))).symm
      rw [mem_sector_iff_uniqueNeighbor hT₁_tree (by rw [hdeg₁]; exact hr2) hru₁ hradj₁
        (by rw [hdeg₁, hlT_deg]) ha]
      exact hrest₁_sec p_B (hT₁_int ▸ hpB_rest)
    have hlB_not₁ : l_B ∉ hT₁_tree.sector r u_B := by
      have ha : T₁.Adj l_B p_T := ((T.treeSwitch_adj p_T p_B l_T l_B p_T l_B).mpr
        (Or.inr (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.x_ne_v⟩)))).symm
      rw [mem_sector_iff_uniqueNeighbor hT₁_tree (by rw [hdeg₁]; exact hr2) hru₁ hradj₁
        (by rw [hdeg₁, hlB_deg]) ha]
      intro hpT_sec₁
      have hsupp := treeSwitch_uniquePath_internal_eq hT hsw hlT_deg hlB_deg
        (fun h ↦ by rw [h] at hpT2; omega) hlB_ne_pT.symm hlT_ne_r.symm hlB_ne_r.symm
      change u_B ∈ (hsw.isTree_treeSwitch.uniquePath r p_T).support at hpT_sec₁
      rw [hsupp] at hpT_sec₁
      have hrpT : T.Adj r p_T := (mem_neighborFinset T r p_T).mp (by
        rw [hnf]; exact Finset.mem_insert_of_mem hpT_K)
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        ⟨hrpT, hT.isAncestor_root r p_T⟩ ⟨hru, hT.isAncestor_root r u_B⟩
        (fun h ↦ (Finset.mem_sdiff.mp hu_rest).2 (h ▸ hpT_K))) (hT.self_mem_sector r p_T) hpT_sec₁
    have hLT₁_eq : T₁.leaves.filter (fun l ↦ l ∉ hT₁_tree.sector r u_B) =
        insert l_B (L_T.erase l_T) := by
      ext l
      rw [hT₁_leaves, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hllT : l = l_T
      · subst hllT; simp [hlT_sec₁, hlTB_ne]
      · by_cases hllB : l = l_B
        · subst hllB; simp [hlB_leaf, hlB_not₁]
        · constructor
          · rintro ⟨hl_leaf, hnot₁⟩
            right
            refine ⟨hllT, Finset.mem_filter.mpr ⟨hl_leaf, fun hl_sec ↦ hnot₁ ?_⟩⟩
            exact (mem_sector_treeSwitch_leaf_iff hT hcard hr2 hru hradj hsw hlT_deg hlB_deg
              hpT_ne_r hpB_ne_r hlT_ne_r hlB_ne_r (mem_leaves_iff.mp hl_leaf) hllT hllB).mpr
              hl_sec
          · rintro (rfl | ⟨_, hlLT⟩)
            · exact (hllB rfl).elim
            · rcases Finset.mem_filter.mp hlLT with ⟨hl_leaf, hl_not⟩
              refine ⟨hl_leaf, fun hl_sec₁ ↦ hl_not ?_⟩
              exact (mem_sector_treeSwitch_leaf_iff hT hcard hr2 hru hradj hsw hlT_deg hlB_deg
                hpT_ne_r hpB_ne_r hlT_ne_r hlB_ne_r (mem_leaves_iff.mp hl_leaf) hllT hllB).mp
                hl_sec₁
    have hlB_not_mem : l_B ∉ L_T.erase l_T := fun h ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 hlB_sec
    have hm_lt : (∑ l ∈ T₁.leaves.filter (fun l ↦ l ∉ hT₁_tree.sector r u_B), w l) < m := by
      rw [hLT₁_eq, Finset.sum_insert hlB_not_mem, ← hm]
      have hsub := Finset.add_sum_erase L_T w hl_T
      change w l_B + ∑ l ∈ L_T.erase l_T, w l < ∑ l ∈ L_T, w l
      omega
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hm_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr₁_deg
      (hT₁_int ▸ hK_sub) (hT₁_int ▸ hu_rest)
      (fun a ha b hb ↦ by rw [hdeg₁, hdeg₁]; exact hK_ge a ha b (hT₁_int ▸ hb))
      hnf₁ hrest₁_sec hw₁ rfl
    refine ⟨T', hT'_tree, fun {_} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hspec
    exact ⟨h1, h2, h3, fun z ↦ (h4 z).trans (hdeg₁ z), h5, h6, h7, h8, h9.trans hsum_le⟩

private lemma graft_stage4b {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ [])
    {lw : Multiset ℕ} {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r u_B : V} (K : Finset V) :
    ∀ m : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
      [DecidablePred fun v ↦ v ∈ hT.sector r u_B],
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne → K ⊆ T.internalNodes.erase r →
      u_B ∈ (T.internalNodes.erase r) \ K →
      T.neighborFinset r = insert u_B K →
      (∀ v ∈ (T.internalNodes.erase r) \ K, v ∈ hT.sector r u_B) →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      (∑ l ∈ T.leaves.filter (fun l ↦ l ∉ hT.sector r u_B), leafNeighborDeg T l * w l) = m →
      ∃ (T' : SimpleGraph V) (hT' : T'.IsTree),
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ z, T'.degree z = T.degree z) ∧ T'.neighborFinset r = insert u_B K ∧
          (∀ v ∈ (T'.internalNodes.erase r) \ K, v ∈ hT'.sector r u_B) ∧
          LeafWeighting T' lw w ∧
          (∀ l ∈ T'.leaves, (l ∈ hT'.sector r u_B ↔ l ∈ hT.sector r u_B)) ∧
          (∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
            ∀ l₂ ∈ T'.leaves, l₂ ∉ hT'.sector r u_B →
              leafNeighborDeg T' l₁ < leafNeighborDeg T' l₂ → w l₂ ≤ w l₁) ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro T instT hT instP hcard hdT hr hrdeg hK_sub hu_rest hnf hrest_sec w hw hm
  classical
  let L_T := T.leaves.filter fun l ↦ l ∉ hT.sector r u_B
  by_cases hanti : ∀ l₁ ∈ L_T, ∀ l₂ ∈ L_T,
      leafNeighborDeg T l₁ < leafNeighborDeg T l₂ → w l₂ ≤ w l₁
  · refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    exact ⟨hdT, hr, hrdeg, fun _ ↦ rfl, hnf, hrest_sec, hw, fun _ _ ↦ Iff.rfl,
      fun l₁ hl₁ h1 l₂ hl₂ h2 hlt ↦ hanti l₁ (Finset.mem_filter.mpr ⟨hl₁, h1⟩) l₂
        (Finset.mem_filter.mpr ⟨hl₂, h2⟩) hlt, le_rfl⟩
  · push Not at hanti
    rcases hanti with ⟨l₁, hl₁_mem, l₂, hl₂_mem, hdeg_lt, hw_lt⟩
    rcases Finset.mem_filter.mp hl₁_mem with ⟨hl₁_leaf, hl₁_not⟩
    rcases Finset.mem_filter.mp hl₂_mem with ⟨hl₂_leaf, hl₂_not⟩
    have hl₁_deg : T.degree l₁ = 1 := mem_leaves_iff.mp hl₁_leaf
    have hl₂_deg : T.degree l₂ = 1 := mem_leaves_iff.mp hl₂_leaf
    obtain ⟨p₁, hp₁_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hl₁_deg
    obtain ⟨p₂, hp₂_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hl₂_deg
    have hd₁ : leafNeighborDeg T l₁ = T.degree p₁ := leafNeighborDeg_eq_of_adj hl₁_deg hp₁_adj
    have hd₂ : leafNeighborDeg T l₂ = T.degree p₂ := leafNeighborDeg_eq_of_adj hl₂_deg hp₂_adj
    rw [hd₁, hd₂] at hdeg_lt
    have hpart := leaf_partition_of_graft_struct hT hcard hr K hK_sub hu_rest hnf hrest_sec
    have hp₁_K : p₁ ∈ K := (hpart.2.1 l₁ hl₁_leaf p₁ hp₁_adj).1.mp hl₁_not
    have hp₂_K : p₂ ∈ K := (hpart.2.1 l₂ hl₂_leaf p₂ hp₂_adj).1.mp hl₂_not
    have hp_ne : p₂ ≠ p₁ := fun h ↦ by rw [h] at hdeg_lt; exact (lt_irrefl _ hdeg_lt).elim
    have hl₁_ne_p₂ : l₁ ≠ p₂ := fun h ↦ by
      rw [h] at hl₁_deg
      have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (hK_sub hp₂_K))
      omega
    have hl₂_ne_p₁ : l₂ ≠ p₁ := fun h ↦ by
      rw [h] at hl₂_deg
      have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (hK_sub hp₁_K))
      omega
    have hl₁₂ : l₁ ≠ l₂ := fun h ↦ by rw [h] at hw_lt; exact (lt_irrefl _ hw_lt).elim
    have hsw : hT.Switchable p₂ p₁ l₂ l₁ :=
      ⟨hp_ne, hp₂_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl₂_deg hp₂_adj.ne hl₂_ne_p₁,
        hp₁_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl₁_deg hl₁_ne_p₂ hp₁_adj.ne⟩
    let T₁ := T.treeSwitch p₂ p₁ l₂ l₁
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p₂ p₁ l₂ l₁
    obtain ⟨hT₁_tree, hdeg₁, hT₁_has, hT₁_int, hT₁_leaves, hw₁⟩ :=
      treeSwitch_preserves_leafWeighting hT hdT hsw hw
    have hr₁_deg : T₁.degree r = d.getLast hdne := by rw [hdeg₁, hrdeg]
    have hp₁_ne_r : p₁ ≠ r := (Finset.mem_erase.mp (hK_sub hp₁_K)).1
    have hp₂_ne_r : p₂ ≠ r := (Finset.mem_erase.mp (hK_sub hp₂_K)).1
    have hl₁_ne_r : l₁ ≠ r := fun h ↦ by
      rw [h] at hl₁_deg; have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr; omega
    have hl₂_ne_r : l₂ ≠ r := fun h ↦ by
      rw [h] at hl₂_deg; have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr; omega
    have hnf₁ : T₁.neighborFinset r = insert u_B K := by
      rw [treeSwitch_neighborFinset_eq_of_ne hp₂_ne_r hp₁_ne_r hl₂_ne_r hl₁_ne_r, hnf]
    have hrest₁_sec : ∀ v ∈ (T₁.internalNodes.erase r) \ K, v ∈ hT₁_tree.sector r u_B := by
      intro v hv
      rw [hT₁_int] at hv
      have hv2 : 2 ≤ T.degree v := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)
      have hsupp := treeSwitch_uniquePath_internal_eq hT hsw hl₂_deg hl₁_deg (w := v)
        (fun h ↦ by rw [h] at hv2; omega) (fun h ↦ by rw [h] at hv2; omega)
        hl₂_ne_r.symm hl₁_ne_r.symm
      rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
      change u_B ∈ (hsw.isTree_treeSwitch.uniquePath r v).support
      rw [hsupp]
      exact hrest_sec v hv
    have hp₁2 : 2 ≤ T.degree p₁ := two_le_degree_of_adj_leaf hT hcard hl₁_deg hp₁_adj
    have hp₂2 : 2 ≤ T.degree p₂ := two_le_degree_of_adj_leaf hT hcard hl₂_deg hp₂_adj
    have hwp : w p₁ ≤ w p₂ := by rw [hw.1 p₁ hp₁2, hw.1 p₂ hp₂2]; exact hdeg_lt.le
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwp hw_lt.le
    have hr2 : 2 ≤ T.degree r := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
    have hru : T.Adj r u_B := (mem_neighborFinset T r u_B).mp (by
      rw [hnf]; exact Finset.mem_insert_self _ _)
    have hru₁ : T₁.Adj r u_B := (mem_neighborFinset T₁ r u_B).mp (by
      rw [hnf₁]; exact Finset.mem_insert_self _ _)
    have hradj : ∀ z, T.Adj r z → 2 ≤ T.degree z := fun z hrz ↦ by
      have hznf := (mem_neighborFinset T r z).mpr hrz
      rw [hnf, Finset.mem_insert] at hznf
      rcases hznf with rfl | hzK
      · exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu_rest).1)
      · exact (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (hK_sub hzK))
    have hradj₁ : ∀ z, T₁.Adj r z → 2 ≤ T₁.degree z := fun z hrz ↦ by
      rw [hdeg₁]
      have hz_nf : z ∈ T.neighborFinset r := hnf ▸ hnf₁ ▸ (mem_neighborFinset T₁ r z).mpr hrz
      exact hradj z ((mem_neighborFinset T r z).mp hz_nf)
    have hK_not_sec₁ : ∀ k ∈ K, k ∉ hT₁_tree.sector r u_B := fun k hk hks ↦ by
      have hrk₁ : T₁.Adj r k := (mem_neighborFinset T₁ r k).mp (by
        rw [hnf₁]; exact Finset.mem_insert_of_mem hk)
      have hku : k ≠ u_B := fun h ↦ (Finset.mem_sdiff.mp hu_rest).2 (h ▸ hk)
      exact Set.disjoint_left.mp (hT₁_tree.disjoint_sector_of_isChild_ne
        ⟨hrk₁, hT₁_tree.isAncestor_root r k⟩ ⟨hru₁, hT₁_tree.isAncestor_root r u_B⟩ hku)
        (hT₁_tree.self_mem_sector r k) hks
    have hl₁_not₁ : l₁ ∉ hT₁_tree.sector r u_B := by
      have ha : T₁.Adj l₁ p₂ := ((T.treeSwitch_adj p₂ p₁ l₂ l₁ p₂ l₁).mpr
        (Or.inr (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.x_ne_v⟩)))).symm
      rw [mem_sector_iff_uniqueNeighbor hT₁_tree (by rw [hdeg₁]; exact hr2) hru₁ hradj₁
        (by rw [hdeg₁, hl₁_deg]) ha]
      exact hK_not_sec₁ p₂ hp₂_K
    have hl₂_not₁ : l₂ ∉ hT₁_tree.sector r u_B := by
      have ha : T₁.Adj l₂ p₁ := ((T.treeSwitch_adj p₂ p₁ l₂ l₁ p₁ l₂).mpr
        (Or.inr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.y_ne_u⟩)))).symm
      rw [mem_sector_iff_uniqueNeighbor hT₁_tree (by rw [hdeg₁]; exact hr2) hru₁ hradj₁
        (by rw [hdeg₁, hl₂_deg]) ha]
      exact hK_not_sec₁ p₁ hp₁_K
    have hsec_iff : ∀ l ∈ T.leaves, (l ∈ hT₁_tree.sector r u_B ↔ l ∈ hT.sector r u_B) := by
      intro l hl_leaf
      by_cases hll₁ : l = l₁
      · subst hll₁; simp [hl₁_not, hl₁_not₁]
      · by_cases hll₂ : l = l₂
        · subst hll₂; simp [hl₂_not, hl₂_not₁]
        · exact mem_sector_treeSwitch_leaf_iff hT hcard hr2 hru hradj hsw hl₂_deg hl₁_deg
            hp₂_ne_r hp₁_ne_r hl₂_ne_r hl₁_ne_r (mem_leaves_iff.mp hl_leaf) hll₂ hll₁
    have hLT₁_eq : T₁.leaves.filter (fun l ↦ l ∉ hT₁_tree.sector r u_B) = L_T := by
      ext l; rw [hT₁_leaves, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun ⟨hl, hnot⟩ ↦ ⟨hl, fun hs ↦ hnot ((hsec_iff l hl).mpr hs)⟩,
        fun ⟨hl, hnot⟩ ↦ ⟨hl, fun hs ↦ hnot ((hsec_iff l hl).mp hs)⟩⟩
    obtain ⟨hlnd₂, hlnd₁, hlnd_rest⟩ := leafNeighborDeg_treeSwitch hT hcard hsw hl₂_deg hl₁_deg
    have hm_lt : (∑ l ∈ T₁.leaves.filter (fun l ↦ l ∉ hT₁_tree.sector r u_B),
        leafNeighborDeg T₁ l * w l) < m := by
      rw [hLT₁_eq, ← hm]
      let g₀ : V → ℕ := fun l ↦ leafNeighborDeg T l * w l
      let g₁ : V → ℕ := fun l ↦ leafNeighborDeg T₁ l * w l
      have hsub : {l₁, l₂} ⊆ L_T := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hl₁_mem
        · rw [Finset.mem_singleton.mp hz]; exact hl₂_mem
      have hs₀ := Finset.sum_sdiff hsub (f := g₀)
      have hs₁ := Finset.sum_sdiff hsub (f := g₁)
      have hrest : ∑ l ∈ L_T \ {l₁, l₂}, g₁ l = ∑ l ∈ L_T \ {l₁, l₂}, g₀ l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases Finset.mem_sdiff.mp hl with ⟨hlT, hlnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlnot
        change leafNeighborDeg T₁ l * w l = leafNeighborDeg T l * w l
        rw [hlnd_rest l (Finset.mem_filter.mp hlT).1 hlnot.2 hlnot.1]
      have hpair₀ : ∑ l ∈ ({l₁, l₂} : Finset V), g₀ l =
          T.degree p₁ * w l₁ + T.degree p₂ * w l₂ := by
        rw [Finset.sum_pair hl₁₂]; simp [g₀, hd₁, hd₂]
      have hpair₁ : ∑ l ∈ ({l₁, l₂} : Finset V), g₁ l =
          T.degree p₂ * w l₁ + T.degree p₁ * w l₂ := by
        rw [Finset.sum_pair hl₁₂]; simp only [g₁]; rw [hlnd₁, hlnd₂]
      have hdrop : T.degree p₂ * w l₁ + T.degree p₁ * w l₂ <
          T.degree p₁ * w l₁ + T.degree p₂ * w l₂ := by
        zify; nlinarith
      change ∑ l ∈ L_T, g₁ l < ∑ l ∈ L_T, g₀ l
      rw [← hs₁, ← hs₀, hrest, hpair₁, hpair₀]
      exact Nat.add_lt_add_left hdrop _
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hm_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr₁_deg
      (hT₁_int ▸ hK_sub) (hT₁_int ▸ hu_rest) hnf₁ hrest₁_sec hw₁ rfl
    refine ⟨T', hT'_tree, fun {_} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hspec
    refine ⟨h1, h2, h3, fun z ↦ (h4 z).trans (hdeg₁ z), h5, h6, h7, ?_, h9, h10.trans hsum_le⟩
    intro l hl
    have hl' : l ∈ T.leaves := by
      rw [← hT₁_leaves, mem_leaves_iff, ← h4 l, ← mem_leaves_iff]; exact hl
    exact (h8 l hl).trans (hsec_iff l hl')

/-- Combined four-stage grafting reduction: transforms any finite tree `T` realizing an internal
degree sequence `d` with `d.getLast < d.dropLast.length` and `LeafWeighting T lw w` (bounded by
all entries of `d`) into a tree `T'` with smaller or equal `symEdgeWeightSum`, isolating a root
`r` of degree `q = d.getLast`, top-degree `(q - 1)`-neighborhood `K`, branch root `u_B`, all other
internal nodes inside `sector r u_B`, smaller weights on leaves outside `sector r u_B` than
inside `sector r u_B`, and antitone pairing of weights against `leafNeighborDeg` outside
`sector r u_B`. -/
theorem exists_graft_reduced_tree {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ []) (hd : IsInternalDegSeq d) (hlt : d.getLast hdne < d.dropLast.length)
    {lw : Multiset ℕ} (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hdT : T.HasInternalDegSeq d)
    {w : V → ℕ} (hw : LeafWeighting T lw w) :
    ∃ (T' : SimpleGraph V) (hT' : T'.IsTree) (r u_B : V) (K : Finset V),
      ∀ [DecidableRel T'.Adj],
        T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
        K ⊆ T'.internalNodes.erase r ∧ K.card = d.getLast hdne - 1 ∧
        K.val.map (fun v ↦ T'.degree v) = ↑(d.dropLast.take (d.getLast hdne - 1)) ∧
        ((T'.internalNodes.erase r) \ K).val.map (fun v ↦ T'.degree v) =
          ↑(d.dropLast.drop (d.getLast hdne - 1)) ∧
        u_B ∈ (T'.internalNodes.erase r) \ K ∧
        T'.neighborFinset r = insert u_B K ∧
        (∀ v ∈ (T'.internalNodes.erase r) \ K, v ∈ hT'.sector r u_B) ∧
        LeafWeighting T' lw w ∧
        (∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
          ∀ l₂ ∈ T'.leaves, l₂ ∈ hT'.sector r u_B → w l₁ ≤ w l₂) ∧
        (∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
          ∀ l₂ ∈ T'.leaves, l₂ ∉ hT'.sector r u_B →
            leafNeighborDeg T' l₁ < leafNeighborDeg T' l₂ → w l₂ ≤ w l₁) ∧
        T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
          T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  classical
  have hcard : 3 ≤ Fintype.card V := hdT.three_le_card_of_ne_nil hdne
  obtain ⟨r, hr, hrdeg⟩ := exists_degree_eq_getLast hT (by omega) hdne hdT
  obtain ⟨T₁, hT₁, hspec₁⟩ := graft_stage1 hdne hd hlt hbound hf _ hT hcard hdT hr hrdeg rfl hw
  let _ : DecidableRel T₁.Adj := Classical.decRel T₁.Adj
  obtain ⟨hdT₁, hr₁, hrdeg₁, _, hnf₁, hw₁, hsum₁⟩ := hspec₁
  have her₁ := internal_erase_map_degree hT₁ (by omega) hdne hdT₁ hr₁ hrdeg₁
  obtain ⟨K, hK_sub, hK_card, hK_map, hK_diff, hK_ge⟩ :=
    Finset.exists_subset_map_eq_take (fun v ↦ T₁.degree v) d.dropLast (T₁.internalNodes.erase r)
      (d.getLast hdne - 1) hd.dropLast.1 her₁ (by omega)
  obtain ⟨T₂, hT₂, hspec₂⟩ := graft_stage2 hdne hd hf K hK_card _ hT₁ hcard hdT₁ hr₁ hrdeg₁
    hK_sub hK_ge hnf₁ rfl hw₁
  let _ : DecidableRel T₂.Adj := Classical.decRel T₂.Adj
  obtain ⟨hdT₂, hr₂, hrdeg₂, hdeg₂, ⟨u_B, hu_rest₂, hnf₂⟩, hw₂, hsum₂⟩ := hspec₂
  have hK_sub₂ : K ⊆ T₂.internalNodes.erase r := fun x hx ↦ by
    have hx₁ := hK_sub hx
    rw [Finset.mem_erase, hT₂.mem_internalNodes_iff_two_le_degree (by omega), hdeg₂]
    exact ⟨(Finset.mem_erase.mp hx₁).1,
      (hT₁.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hx₁)⟩
  have hK_ge₂ : ∀ x ∈ K, ∀ z ∈ (T₂.internalNodes.erase r) \ K, T₂.degree z ≤ T₂.degree x := by
    intro x hx z hz
    rw [hdeg₂, hdeg₂]
    refine hK_ge x hx z (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp
      (Finset.mem_sdiff.mp hz).1).1, (hT₁.mem_internalNodes_iff_two_le_degree (by omega)).mpr
      (hdeg₂ z ▸ (hT₂.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1))⟩, (Finset.mem_sdiff.mp hz).2⟩)
  obtain ⟨T₃, hT₃, hspec₃⟩ := graft_stage3 hdne hbound hf K _ hT₂ hcard hdT₂ hr₂ hrdeg₂
    hK_sub₂ hu_rest₂ hK_ge₂ hnf₂ rfl hw₂
  let _ : DecidableRel T₃.Adj := Classical.decRel T₃.Adj
  obtain ⟨hdT₃, hr₃, hrdeg₃, hdeg₃, hnf₃, hrest₃, hw₃, hsum₃⟩ := hspec₃
  have hK_sub₃ : K ⊆ T₃.internalNodes.erase r := fun x hx ↦ by
    have hx₂ := hK_sub₂ hx
    rw [Finset.mem_erase, hT₃.mem_internalNodes_iff_two_le_degree (by omega), hdeg₃]
    exact ⟨(Finset.mem_erase.mp hx₂).1,
      (hT₂.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hx₂)⟩
  have hu_rest₃ : u_B ∈ (T₃.internalNodes.erase r) \ K := by
    rcases Finset.mem_sdiff.mp hu_rest₂ with ⟨hu_er, hu_nK⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_er).1,
      (hT₃.mem_internalNodes_iff_two_le_degree (by omega)).mpr (hdeg₃ u_B ▸
        (hT₂.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hu_er))⟩,
      hu_nK⟩
  have hK_ge₃ : ∀ x ∈ K, ∀ z ∈ (T₃.internalNodes.erase r) \ K, T₃.degree z ≤ T₃.degree x := by
    intro x hx z hz
    rw [hdeg₃, hdeg₃]
    refine hK_ge₂ x hx z (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp
      (Finset.mem_sdiff.mp hz).1).1, (hT₂.mem_internalNodes_iff_two_le_degree (by omega)).mpr
      (hdeg₃ z ▸ (hT₃.mem_internalNodes_iff_two_le_degree (by omega)).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1))⟩, (Finset.mem_sdiff.mp hz).2⟩)
  obtain ⟨T₄, hT₄, hspec₄⟩ := graft_stage4a hdne hf K _ hT₃ hcard hdT₃ hr₃ hrdeg₃
    hK_sub₃ hu_rest₃ hK_ge₃ hnf₃ hrest₃ hw₃ rfl
  let _ : DecidableRel T₄.Adj := Classical.decRel T₄.Adj
  obtain ⟨hdT₄, hr₄, hrdeg₄, hdeg₄, hnf₄, hrest₄, hw₄, horder₄, hsum₄⟩ := hspec₄
  have hK_sub₄ : K ⊆ T₄.internalNodes.erase r := fun x hx ↦ by
    have hx₃ := hK_sub₃ hx
    rw [Finset.mem_erase, hT₄.mem_internalNodes_iff_two_le_degree (by omega), hdeg₄]
    exact ⟨(Finset.mem_erase.mp hx₃).1,
      (hT₃.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hx₃)⟩
  have hu_rest₄ : u_B ∈ (T₄.internalNodes.erase r) \ K := by
    rcases Finset.mem_sdiff.mp hu_rest₃ with ⟨hu_er, hu_nK⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_er).1,
      (hT₄.mem_internalNodes_iff_two_le_degree (by omega)).mpr (hdeg₄ u_B ▸
        (hT₃.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hu_er))⟩,
      hu_nK⟩
  obtain ⟨T', hT', hspec'⟩ := graft_stage4b hdne hf K _ hT₄ hcard hdT₄ hr₄ hrdeg₄
    hK_sub₄ hu_rest₄ hnf₄ hrest₄ hw₄ rfl
  refine ⟨T', hT', r, u_B, K, fun {_} ↦ ?_⟩
  obtain ⟨hdT', hr', hrdeg', hdeg', hnf', hrest', hw', hsec_iff, hanti', hsum'⟩ := hspec'
  have hdeg_all : ∀ z, T'.degree z = T₁.degree z := fun z ↦
    (hdeg' z).trans ((hdeg₄ z).trans ((hdeg₃ z).trans (hdeg₂ z)))
  have hK_sub' : K ⊆ T'.internalNodes.erase r := fun x hx ↦ by
    have hx₁ := hK_sub hx
    rw [Finset.mem_erase, hT'.mem_internalNodes_iff_two_le_degree (by omega), hdeg_all]
    exact ⟨(Finset.mem_erase.mp hx₁).1,
      (hT₁.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hx₁)⟩
  have hK_map' : K.val.map (fun v ↦ T'.degree v) = ↑(d.dropLast.take (d.getLast hdne - 1)) := by
    rw [← hK_map]; exact Multiset.map_congr rfl fun v _ ↦ hdeg_all v
  have her_eq : T'.internalNodes.erase r = T₁.internalNodes.erase r := by
    ext v; simp [Finset.mem_erase, hT'.mem_internalNodes_iff_two_le_degree (by omega),
      hT₁.mem_internalNodes_iff_two_le_degree (by omega), hdeg_all]
  have hK_diff' : ((T'.internalNodes.erase r) \ K).val.map (fun v ↦ T'.degree v) =
      ↑(d.dropLast.drop (d.getLast hdne - 1)) := by
    rw [her_eq, ← hK_diff]; exact Multiset.map_congr rfl fun v _ ↦ hdeg_all v
  have hu_rest' : u_B ∈ (T'.internalNodes.erase r) \ K := by
    rcases Finset.mem_sdiff.mp hu_rest₄ with ⟨hu_er, hu_nK⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_er).1,
      (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mpr (hdeg' u_B ▸
        (hT₄.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hu_er))⟩,
      hu_nK⟩
  have horder' : ∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
      ∀ l₂ ∈ T'.leaves, l₂ ∈ hT'.sector r u_B → w l₁ ≤ w l₂ := by
    intro l₁ hl₁ h1 l₂ hl₂ h2
    have hl₁' : l₁ ∈ T₄.leaves := by rw [mem_leaves_iff, ← hdeg' l₁, ← mem_leaves_iff]; exact hl₁
    have hl₂' : l₂ ∈ T₄.leaves := by rw [mem_leaves_iff, ← hdeg' l₂, ← mem_leaves_iff]; exact hl₂
    exact horder₄ l₁ hl₁' (fun hs ↦ h1 ((hsec_iff l₁ hl₁).mpr hs))
      l₂ hl₂' ((hsec_iff l₂ hl₂).mp h2)
  exact ⟨hdT', hr', hrdeg', hK_sub', hK_card, hK_map', hK_diff', hu_rest', hnf', hrest', hw',
    horder', hanti',
    hsum'.trans ((by convert hsum₄ : _ ≤ _).trans ((by convert hsum₃ : _ ≤ _).trans
      ((by convert hsum₂ : _ ≤ _).trans (by convert hsum₁))))⟩

end GraftStages

end SimpleGraph
