/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.AltGraftSplit

import Mathlib.Tactic.Linarith

/-!
# Alternating Greedy Tree Minimization for Crossing Kernels

Reusable theory (under standard Lean axioms) proving Hua Wang's (2014) minimization theorem for
alternating greedy trees under crossing kernels `SimpleGraph.IsCrossingKernel` on finite simple
trees:

1. **Star base minimization (`altGreedy_star_min`)**: transforms any tree realizing `d` with
   `d.dropLast.length ≤ d.getLast` into a two-level star centered at a minimum-degree internal node
   and antitone on leaf-neighbor degrees.
2. **Inductive minimization**: combines `edgeWeightSum_split_decomp`,
   `splitTree_graft_invariants`, `leaf_swap_edgeWeightSum_le`, and
   `altGreedyStar_graft_edgeWeightSum_eq` to establish
   `A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm` across all alternating greedy trees `A`
   and trees `T` sharing an internal or full degree sequence.

## Main declarations

- `SimpleGraph.isAltGreedyTree_edgeDegreeSum_le`
- `SimpleGraph.altGreedyTree_edgeDegreeSum_le`
- `SimpleGraph.isAltGreedyTree_edgeDegreeSum_le_of_sameDegreeSeq`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Star Base Case (`altGreedy_star_min`) -/

section AltGreedyStarMin

private lemma multiset_count_map_eq_filter_card {α : Type*} (s : Finset α) (g : α → ℕ) (k : ℕ) :
    (s.val.map g).count k = (s.filter fun x ↦ g x = k).card := by
  rw [Multiset.count_map, Finset.card_def]
  exact congrArg Multiset.card
    (by rw [Finset.filter_val]; exact Multiset.filter_congr fun _ _ ↦ by simp [eq_comm])

private lemma star_step1 {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ} (hdne : d ≠ [])
    (hd : IsInternalDegSeq d) (_hle : d.dropLast.length ≤ d.getLast hdne)
    {lw : Multiset ℕ} (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r : V} :
    ∀ k : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree →
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes →
      T.degree r = d.getLast hdne →
      ((T.internalNodes.erase r).filter fun x ↦ ¬T.Adj r x).card = k →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      ∃ T' : SimpleGraph V, T'.IsTree ∧
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = d.getLast hdne ∧
          (∀ x ∈ T'.internalNodes.erase r, T'.Adj r x) ∧ LeafWeighting T' lw w ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro T instT hT hcard hdT hr hrdeg hk w hw
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : (T.internalNodes.erase r).filter (fun x ↦ ¬T.Adj r x) = ∅ :=
      Finset.card_eq_zero.mp hk
    refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    refine ⟨hdT, hr, hrdeg, fun x hx ↦ ?_, hw, le_rfl⟩
    have hmem := Finset.filter_eq_empty_iff.mp hzero
    by_contra hnot
    exact hmem hx hnot
  · obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (hk.symm ▸ hk_pos)
    rcases Finset.mem_filter.mp hx_mem with ⟨hx_er, hnrx⟩
    have hx_ne_r : x ≠ r := (Finset.mem_erase.mp hx_er).1
    have hx_int : x ∈ T.internalNodes := Finset.mem_of_mem_erase hx_er
    have hx2 : 2 ≤ T.degree x := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hx_int
    have hcard_er : (T.internalNodes.erase r).card = d.dropLast.length := by
      have hm := internal_erase_map_degree hT (by omega) hdne hdT hr hrdeg
      have hc := congrArg Multiset.card hm
      rw [Multiset.card_map, ← Finset.card_def, Multiset.coe_card] at hc
      exact hc
    have hleaf_nb : ∃ l ∈ T.neighborFinset r, l ∉ T.internalNodes := by
      by_contra hsub
      push Not at hsub
      have hsub' : T.neighborFinset r ⊆ (T.internalNodes.erase r).erase x := by
        intro z hz
        have hzr : z ≠ r := (T.ne_of_adj ((mem_neighborFinset T r z).mp hz)).symm
        have hzx : z ≠ x := fun heq ↦ hnrx (heq ▸ (mem_neighborFinset T r z).mp hz)
        exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzr, hsub z hz⟩⟩
      have hle_c := Finset.card_le_card hsub'
      rw [T.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx_er] at hle_c
      have hxpos : 0 < (T.internalNodes.erase r).card := Finset.card_pos.mpr ⟨x, hx_er⟩
      omega
    obtain ⟨l, hrl_mem, hl_not⟩ := hleaf_nb
    have hrl : T.Adj r l := (mem_neighborFinset T r l).mp hrl_mem
    have hl_deg : T.degree l = 1 := by
      have := hT.one_le_degree (by omega) l
      rw [mem_internalNodes_iff] at hl_not; omega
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
    have hT₁_tree : T₁.IsTree := hsw.isTree_treeSwitch
    have hdeg₁ : ∀ z, T₁.degree z = T.degree z := fun z ↦ hsw.degree_treeSwitch z
    have hT₁_has : T₁.HasInternalDegSeq d :=
      (hsw.hasInternalDegSeq_treeSwitch_iff d).mpr hdT
    have hT₁_int : T₁.internalNodes = T.internalNodes := by
      ext z; simp [mem_internalNodes_iff, hdeg₁]
    have hT₁_leaves : T₁.leaves = T.leaves := by ext z; simp [mem_leaves_iff, hdeg₁]
    have hw₁ : LeafWeighting T₁ lw w :=
      ⟨fun v hv ↦ by rw [hdeg₁ v] at hv ⊢; exact hw.1 v hv, by rw [hT₁_leaves]; exact hw.2⟩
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
    have hfilt_eq : (T₁.internalNodes.erase r).filter (fun z ↦ ¬T₁.Adj r z) =
        ((T.internalNodes.erase r).filter fun z ↦ ¬T.Adj r z).erase x := by
      ext z
      simp only [hT₁_int, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hz_er, hnot⟩
        refine ⟨fun hzx ↦ hnot ?_, hz_er, fun hrz ↦ hnot ?_⟩
        · subst hzx; rw [T.treeSwitch_adj]
          exact Or.inr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.y_ne_u⟩))
        · rw [T.treeSwitch_adj]
          refine Or.inl ⟨hrz, ?_, ?_⟩
          · intro h1; rcases Sym2.eq_iff.mp h1 with ⟨hpr, _⟩ | ⟨hrx, _⟩
            · exact hp_ne_r hpr.symm
            · exact hx_ne_r hrx.symm
          · intro h2; rcases Sym2.eq_iff.mp h2 with ⟨_, hzl⟩ | ⟨hrl, hzr⟩
            · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hz_er.2
              rw [hzl] at this; omega
            · exact hz_er.1 hzr
      · rintro ⟨hzx, hz_er, hnr⟩
        refine ⟨hz_er, fun hadj₁ ↦ hnr ?_⟩
        rw [T.treeSwitch_adj] at hadj₁
        rcases hadj₁ with ⟨h, -⟩ | h | h
        · exact h
        · rw [edge_adj] at h
          rcases h.1 with ⟨hrp, _⟩ | ⟨hrl, _⟩
          · exact (hp_ne_r hrp.symm).elim
          · rw [← hrl] at hl_deg; have := (hT.mem_internalNodes_iff_two_le_degree
              (by omega)).mp hr; omega
        · rw [edge_adj] at h
          rcases h.1 with ⟨_, hzx'⟩ | ⟨hrx, hzr⟩
          · exact (hzx hzx').elim
          · exact (hz_er.1 hzr).elim
    have hk_lt : ((T₁.internalNodes.erase r).filter fun z ↦ ¬T₁.Adj r z).card < k := by
      rw [hfilt_eq, Finset.card_erase_of_mem hx_mem, hk]; exact Nat.sub_lt hk_pos Nat.zero_lt_one
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hk_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr_deg1 rfl hw₁
    refine ⟨T', hT'_tree, fun {inst'} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := @hspec inst'
    exact ⟨h1, h2, h3, h4, h5, h6.trans hsum_le⟩

private lemma star_step2 {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ} {q : ℕ}
    {lw : Multiset ℕ} {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {r : V} :
    ∀ m : ℕ, ∀ {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree →
      3 ≤ Fintype.card V → T.HasInternalDegSeq d → r ∈ T.internalNodes → T.degree r = q →
      (∀ x ∈ T.internalNodes.erase r, T.Adj r x) →
      ∀ {w : V → ℕ}, LeafWeighting T lw w →
      (∑ l ∈ T.leaves, leafNeighborDeg T l * w l) = m →
      ∃ T' : SimpleGraph V, T'.IsTree ∧
        ∀ [DecidableRel T'.Adj],
          T'.HasInternalDegSeq d ∧ r ∈ T'.internalNodes ∧ T'.degree r = q ∧
          (∀ x ∈ T'.internalNodes.erase r, T'.Adj r x) ∧ LeafWeighting T' lw w ∧
          (∀ l₁ ∈ T'.leaves, ∀ l₂ ∈ T'.leaves,
            leafNeighborDeg T' l₁ < leafNeighborDeg T' l₂ → w l₂ ≤ w l₁) ∧
          T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
            T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro T instT hT hcard hdT hr hrdeg hadj w hw hm
  by_cases hanti : ∀ l₁ ∈ T.leaves, ∀ l₂ ∈ T.leaves,
      leafNeighborDeg T l₁ < leafNeighborDeg T l₂ → w l₂ ≤ w l₁
  · refine ⟨T, hT, fun {inst'} ↦ ?_⟩
    obtain rfl := Subsingleton.elim inst' instT
    exact ⟨hdT, hr, hrdeg, hadj, hw, hanti, le_rfl⟩
  · push Not at hanti
    rcases hanti with ⟨l₁, hl₁_mem, l₂, hl₂_mem, hdeg_lt, hw_lt⟩
    have hl₁_deg : T.degree l₁ = 1 := mem_leaves_iff.mp hl₁_mem
    have hl₂_deg : T.degree l₂ = 1 := mem_leaves_iff.mp hl₂_mem
    obtain ⟨p₁, hp₁_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hl₁_deg
    obtain ⟨p₂, hp₂_adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hl₂_deg
    have hd₁ : leafNeighborDeg T l₁ = T.degree p₁ := leafNeighborDeg_eq_of_adj hl₁_deg hp₁_adj
    have hd₂ : leafNeighborDeg T l₂ = T.degree p₂ := leafNeighborDeg_eq_of_adj hl₂_deg hp₂_adj
    rw [hd₁, hd₂] at hdeg_lt
    have hp₁2 : 2 ≤ T.degree p₁ := two_le_degree_of_adj_leaf hT hcard hl₁_deg hp₁_adj
    have hp₂2 : 2 ≤ T.degree p₂ := two_le_degree_of_adj_leaf hT hcard hl₂_deg hp₂_adj
    have hp_ne : p₂ ≠ p₁ := fun h ↦ by rw [h] at hdeg_lt; exact (lt_irrefl _ hdeg_lt).elim
    have hl₁_ne_p₂ : l₁ ≠ p₂ := fun h ↦ by rw [h] at hl₁_deg; omega
    have hl₂_ne_p₁ : l₂ ≠ p₁ := fun h ↦ by rw [h] at hl₂_deg; omega
    have hl₁₂ : l₁ ≠ l₂ := fun h ↦ by rw [h] at hw_lt; exact (lt_irrefl _ hw_lt).elim
    have hsw : hT.Switchable p₂ p₁ l₂ l₁ :=
      ⟨hp_ne, hp₂_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl₂_deg hp₂_adj.ne hl₂_ne_p₁,
        hp₁_adj.symm,
        hT.notMem_uniquePath_interior_of_degree_eq_one hl₁_deg hl₁_ne_p₂ hp₁_adj.ne⟩
    let T₁ := T.treeSwitch p₂ p₁ l₂ l₁
    let _ : DecidableRel T₁.Adj := instDecidableRelTreeSwitchAdj T p₂ p₁ l₂ l₁
    have hT₁_tree : T₁.IsTree := hsw.isTree_treeSwitch
    have hdeg₁ : ∀ z, T₁.degree z = T.degree z := fun z ↦ hsw.degree_treeSwitch z
    have hT₁_has : T₁.HasInternalDegSeq d := (hsw.hasInternalDegSeq_treeSwitch_iff d).mpr hdT
    have hT₁_int : T₁.internalNodes = T.internalNodes := by
      ext z; simp [mem_internalNodes_iff, hdeg₁]
    have hT₁_leaves : T₁.leaves = T.leaves := by ext z; simp [mem_leaves_iff, hdeg₁]
    have hw₁ : LeafWeighting T₁ lw w :=
      ⟨fun v hv ↦ by rw [hdeg₁ v] at hv ⊢; exact hw.1 v hv, by rw [hT₁_leaves]; exact hw.2⟩
    have hr₁_deg : T₁.degree r = q := by rw [hdeg₁, hrdeg]
    have hadj₁ : ∀ x ∈ T₁.internalNodes.erase r, T₁.Adj r x := fun x hx ↦ by
      rw [hT₁_int] at hx
      rw [T.treeSwitch_adj]
      refine Or.inl ⟨hadj x hx, ?_, ?_⟩
      · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
            (Finset.mem_of_mem_erase hx)
          rw [h'] at this; omega
        · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
          rw [h'] at this; omega
      · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
            (Finset.mem_of_mem_erase hx)
          rw [h'] at this; omega
        · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
          rw [h'] at this; omega
    have hwp : w p₁ ≤ w p₂ := by
      rw [hw.1 p₁ hp₁2, hw.1 p₂ hp₂2]; exact hdeg_lt.le
    have hsum_le := edgeWeightSum_treeSwitch_le_edgeWeightSum hT hsw.1 hsw.2.1 hsw.2.2.1
      hsw.2.2.2.1 hsw.2.2.2.2 hf w hwp hw_lt.le
    obtain ⟨hlnd₂, hlnd₁, hlnd_rest⟩ := leafNeighborDeg_treeSwitch hT hcard hsw hl₂_deg hl₁_deg
    have hm_lt : (∑ l ∈ T₁.leaves, leafNeighborDeg T₁ l * w l) < m := by
      rw [← hm, hT₁_leaves]
      let g₀ : V → ℕ := fun l ↦ leafNeighborDeg T l * w l
      let g₁ : V → ℕ := fun l ↦ leafNeighborDeg T₁ l * w l
      have hsub : {l₁, l₂} ⊆ T.leaves := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hl₁_mem
        · rw [Finset.mem_singleton.mp hz]; exact hl₂_mem
      have hs₀ := Finset.sum_sdiff hsub (f := g₀)
      have hs₁ := Finset.sum_sdiff hsub (f := g₁)
      have hrest : ∑ l ∈ T.leaves \ {l₁, l₂}, g₁ l = ∑ l ∈ T.leaves \ {l₁, l₂}, g₀ l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases Finset.mem_sdiff.mp hl with ⟨hlT, hlnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlnot
        change leafNeighborDeg T₁ l * w l = leafNeighborDeg T l * w l
        rw [hlnd_rest l hlT hlnot.2 hlnot.1]
      have hpair₀ :
          ∑ l ∈ ({l₁, l₂} : Finset V), g₀ l = T.degree p₁ * w l₁ + T.degree p₂ * w l₂ := by
        rw [Finset.sum_pair hl₁₂]; simp only [g₀]; rw [hd₁, hd₂]
      have hpair₁ :
          ∑ l ∈ ({l₁, l₂} : Finset V), g₁ l = T.degree p₂ * w l₁ + T.degree p₁ * w l₂ := by
        rw [Finset.sum_pair hl₁₂]; simp only [g₁]; rw [hlnd₁, hlnd₂]
      have hdrop : T.degree p₂ * w l₁ + T.degree p₁ * w l₂ <
          T.degree p₁ * w l₁ + T.degree p₂ * w l₂ := by
        zify; nlinarith
      change ∑ l ∈ T.leaves, g₁ l < ∑ l ∈ T.leaves, g₀ l
      rw [← hs₁, ← hs₀, hrest, hpair₁, hpair₀]
      exact Nat.add_lt_add_left hdrop _
    obtain ⟨T', hT'_tree, hspec⟩ := ih _ hm_lt hT₁_tree hcard hT₁_has (hT₁_int ▸ hr) hr₁_deg
      hadj₁ hw₁ rfl
    refine ⟨T', hT'_tree, fun {inst'} ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := @hspec inst'
    exact ⟨h1, h2, h3, h4, h5, h6, h7.trans hsum_le⟩

private lemma star_antitone_edgeWeightSum_eq {V₀ V₂ : Type*} [Fintype V₀] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₂] {T₀ : SimpleGraph V₀} {T₂ : SimpleGraph V₂}
    [DecidableRel T₀.Adj] [DecidableRel T₂.Adj] (hT₀_tree : T₀.IsTree) (hT₂_tree : T₂.IsTree)
    (hcard₀ : 3 ≤ Fintype.card V₀) (hcard₂ : 3 ≤ Fintype.card V₂)
    {d : List ℕ} (hdne : d ≠ []) (hT₀_has : T₀.HasInternalDegSeq d)
    (hT₂_has : T₂.HasInternalDegSeq d) {r₀ : V₀} {r₂ : V₂}
    (hr₀_int : r₀ ∈ T₀.internalNodes) (hr₂_int : r₂ ∈ T₂.internalNodes)
    (hr₀_deg : T₀.degree r₀ = d.getLast hdne) (hr₂_deg : T₂.degree r₂ = d.getLast hdne)
    (hadj₀ : ∀ x ∈ T₀.internalNodes.erase r₀, T₀.Adj r₀ x)
    (hadj₂ : ∀ x ∈ T₂.internalNodes.erase r₂, T₂.Adj r₂ x)
    {lw : Multiset ℕ} {w₂ : V₂ → ℕ} (hw₂ : LeafWeighting T₂ lw w₂)
    (hanti₂ : ∀ l₁ ∈ T₂.leaves, ∀ l₂ ∈ T₂.leaves,
      leafNeighborDeg T₂ l₁ < leafNeighborDeg T₂ l₂ → w₂ l₂ ≤ w₂ l₁)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    ∃ w₀ : V₀ → ℕ, LeafWeighting T₀ lw w₀ ∧
      T₀.symEdgeWeightSum (fun a b ↦ f (w₀ a) (w₀ b)) (fun _ _ ↦ hf.symm _ _) =
        T₂.symEdgeWeightSum (fun a b ↦ f (w₂ a) (w₂ b)) (fun _ _ ↦ hf.symm _ _) := by
  have hc2 := hT₂_tree.hasInternalDegSeq_card_eq (by omega) hT₂_has
  have hc0 := hT₀_tree.hasInternalDegSeq_card_eq (by omega) hT₀_has
  have hcl2 : T₂.leaves.card = lw.card := by
    have hc := congrArg Multiset.card hw₂.2
    rw [Multiset.card_map, ← Finset.card_def] at hc
    exact hc
  have hcard_leaves₀ : T₀.leaves.card = lw.card := hc0.2.trans (hc2.2.symm.trans hcl2)
  obtain ⟨w₀, hw₀_int, _, hw₀_leaves, hanti₀⟩ :=
    exists_canonicalLeafWeights T₀ T₀.leaves (Finset.Subset.refl _) lw hcard_leaves₀ (fun _ ↦ 0)
  have her₀ : (T₀.internalNodes.erase r₀).val.map (fun v ↦ T₀.degree v) =
      Multiset.ofList d.dropLast :=
    internal_erase_map_degree hT₀_tree (by omega) hdne hT₀_has hr₀_int hr₀_deg
  have her₂ : (T₂.internalNodes.erase r₂).val.map (fun v ↦ T₂.degree v) =
      Multiset.ofList d.dropLast :=
    internal_erase_map_degree hT₂_tree (by omega) hdne hT₂_has hr₂_int hr₂_deg
  have her_card : (T₀.internalNodes.erase r₀).card = (T₂.internalNodes.erase r₂).card := by
    change (T₀.internalNodes.erase r₀).val.card = (T₂.internalNodes.erase r₂).val.card
    rw [← Multiset.card_map (fun v ↦ T₀.degree v),
      ← Multiset.card_map (fun v ↦ T₂.degree v), her₀, her₂]
  let M₀ := T₀.leaves.val.map fun l ↦ (leafNeighborDeg T₀ l, w₀ l)
  let M₂ := T₂.leaves.val.map fun l ↦ (leafNeighborDeg T₂ l, w₂ l)
  have hM : M₀ = M₂ := by
    refine Multiset.pair_eq_of_antitone ?_ ?_ ?_ ?_
    · rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.ext.mpr fun k ↦ ?_
      change (T₀.leaves.val.map (leafNeighborDeg T₀)).count k =
        (T₂.leaves.val.map (leafNeighborDeg T₂)).count k
      rw [star_leafNeighborDeg_count hT₀_tree hcard₀ hr₀_int hadj₀ k,
        star_leafNeighborDeg_count hT₂_tree hcard₂ hr₂_int hadj₂ k, hr₀_deg, hr₂_deg, her_card,
        ← multiset_count_map_eq_filter_card, ← multiset_count_map_eq_filter_card, her₀, her₂]
    · simp only [M₀, M₂, Multiset.map_map, Function.comp_def]
      exact hw₀_leaves.trans hw₂.2.symm
    · intro p hp q' hq' hlt
      obtain ⟨l₁, hl₁, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨l₂, hl₂, rfl⟩ := Multiset.mem_map.mp hq'
      exact hanti₀ l₁ hl₁ l₂ hl₂ hlt
    · intro p hp q' hq' hlt
      obtain ⟨l₁, hl₁, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨l₂, hl₂, rfl⟩ := Multiset.mem_map.mp hq'
      exact hanti₂ l₁ hl₁ l₂ hl₂ hlt
  have hsum₀_eq :
      T₀.symEdgeWeightSum (fun a b ↦ f (w₀ a) (w₀ b)) (fun _ _ ↦ hf.symm _ _) =
        T₂.symEdgeWeightSum (fun a b ↦ f (w₂ a) (w₂ b)) (fun _ _ ↦ hf.symm _ _) := by
    rw [star_edgeWeightSum_decomp hT₀_tree hcard₀ hr₀_int hadj₀ w₀ hw₀_int f hf.symm,
      star_edgeWeightSum_decomp hT₂_tree hcard₂ hr₂_int hadj₂ w₂ hw₂.1 f hf.symm]
    have hint_eq :
        ∑ x ∈ T₀.internalNodes.erase r₀, f (T₀.degree r₀) (T₀.degree x) =
          ∑ x ∈ T₂.internalNodes.erase r₂, f (T₂.degree r₂) (T₂.degree x) := by
      simp only [hr₀_deg, hr₂_deg, Finset.sum_eq_multiset_sum]
      have hm0 : (T₀.internalNodes.erase r₀).val.map (fun x ↦ f (d.getLast hdne) (T₀.degree x)) =
          (Multiset.ofList d.dropLast).map (f (d.getLast hdne)) := by
        rw [← her₀, Multiset.map_map]; rfl
      have hm2 : (T₂.internalNodes.erase r₂).val.map (fun x ↦ f (d.getLast hdne) (T₂.degree x)) =
          (Multiset.ofList d.dropLast).map (f (d.getLast hdne)) := by
        rw [← her₂, Multiset.map_map]; rfl
      rw [hm0, hm2]
    have hleaf_eq :
        ∑ l ∈ T₀.leaves, f (leafNeighborDeg T₀ l) (w₀ l) =
          ∑ l ∈ T₂.leaves, f (leafNeighborDeg T₂ l) (w₂ l) := by
      have h1 : T₀.leaves.val.map (fun l ↦ f (leafNeighborDeg T₀ l) (w₀ l)) =
          M₀.map (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
        rw [Multiset.map_map]; rfl
      have h2 : T₂.leaves.val.map (fun l ↦ f (leafNeighborDeg T₂ l) (w₂ l)) =
          M₂.map (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
        rw [Multiset.map_map]; rfl
      rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, h1, h2, hM]
    rw [hint_eq, hleaf_eq]
  exact ⟨w₀, ⟨hw₀_int, hw₀_leaves⟩, hsum₀_eq⟩

private lemma altGreedyStar_star_hasInternalDegSeq {d : List ℕ} (hdne : d ≠ [])
    (hd : IsInternalDegSeq d) (hle : d.dropLast.length ≤ d.getLast hdne) :
    (altGreedyStar (d.getLast hdne) d.dropLast).HasInternalDegSeq d := by
  have hq2 : 2 ≤ d.getLast hdne := hd.ge_two (List.getLast_mem hdne)
  have hdl2 : ∀ x ∈ d.dropLast, 2 ≤ x := fun x hx ↦ hd.ge_two (d.dropLast_sublist.subset hx)
  rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def,
    internalDegreeMultiset_altGreedyStar hle hdl2]
  simp only [hq2, ↓reduceIte]
  conv_rhs => rw [← List.dropLast_append_getLast hdne]
  rw [← Multiset.coe_add, show Multiset.ofList [d.getLast hdne] = {d.getLast hdne} from rfl,
    add_comm]

private lemma altGreedyStar_adj_internalNodes (k : ℕ) (cs : List ℕ) (hk : 2 ≤ k)
    {x : AltGreedyStarVert k cs}
    (hx : x ∈ (altGreedyStar k cs).internalNodes.erase (altGreedyStarRoot k cs)) :
    (altGreedyStar k cs).Adj (altGreedyStarRoot k cs) x := by
  have hT₀_tree : (altGreedyStar k cs).IsTree := isTree_altGreedyStar k cs
  have hcard₀ : 2 ≤ Fintype.card (AltGreedyStarVert k cs) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega
  rcases Finset.mem_erase.mp hx with ⟨hne, hxint⟩
  have hx2 : 2 ≤ (altGreedyStar k cs).degree x :=
    (hT₀_tree.mem_internalNodes_iff_two_le_degree hcard₀).mp hxint
  rcases x with _ | (i | p)
  · exact (hne (altGreedyStarRoot_eq_none k cs).symm).elim
  · rw [altGreedyStarRoot_eq_none]; exact altGreedyStar_adj_none_inl k cs i
  · rw [degree_altGreedyStar_inr] at hx2; omega

private lemma altGreedyStar_three_le_card (k : ℕ) (cs : List ℕ) (hk : 2 ≤ k) :
    3 ≤ Fintype.card (AltGreedyStarVert k cs) := by
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega

private lemma altGreedyStar_mem_internalNodes (k : ℕ) (cs : List ℕ) (hk : 2 ≤ k) :
    altGreedyStarRoot k cs ∈ (altGreedyStar k cs).internalNodes :=
  ((isTree_altGreedyStar k cs).mem_internalNodes_iff_two_le_degree
    (Nat.le_trans (by decide) (altGreedyStar_three_le_card k cs hk))).mpr
    ((degree_altGreedyStar_root k cs).symm ▸ hk)

private lemma altGreedy_star_min {V : Type*} {U : Type} [Fintype V] [Fintype U] {d : List ℕ}
    (hdne : d ≠ []) (hd : IsInternalDegSeq d) (hle : d.dropLast.length ≤ d.getLast hdne)
    {A : SimpleGraph U} [DecidableRel A.Adj]
    (heA : Nonempty (A ≃g altGreedyStar (d.getLast hdne) d.dropLast))
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hdT : T.HasInternalDegSeq d)
    {lw : Multiset ℕ} (_hlw : lw.card = T.leaves.card)
    (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {w : V → ℕ} (hw : LeafWeighting T lw w)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    ∃ w_A : U → ℕ, LeafWeighting A lw w_A ∧
      A.symEdgeWeightSum (fun a b ↦ f (w_A a) (w_A b)) (fun _ _ ↦ hf.symm _ _) ≤
        T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨e⟩ := heA
  have hcardT : 3 ≤ Fintype.card V := hdT.three_le_card_of_ne_nil hdne
  obtain ⟨r, hr_int, hr_deg⟩ := exists_degree_eq_getLast hT (by omega) hdne hdT
  obtain ⟨T₁, hT₁_tree, hspec₁⟩ := star_step1 hdne hd hle hbound hf _ hT hcardT hdT hr_int
    hr_deg rfl hw
  let _ : DecidableRel T₁.Adj := Classical.decRel T₁.Adj
  obtain ⟨hT₁_has, hr₁_int, hr₁_deg, hadj₁, hw₁, hsum₁⟩ := hspec₁
  obtain ⟨T₂, hT₂_tree, hspec₂⟩ := star_step2 hf _ hT₁_tree hcardT hT₁_has hr₁_int hr₁_deg
    hadj₁ hw₁ rfl
  let _ : DecidableRel T₂.Adj := Classical.decRel T₂.Adj
  obtain ⟨hT₂_has, hr₂_int, hr₂_deg, hadj₂, hw₂, hanti₂, hsum₂⟩ := hspec₂
  have hq2 : 2 ≤ d.getLast hdne := hd.ge_two (List.getLast_mem hdne)
  obtain ⟨w₀, hw₀, hsum₀_eq⟩ := star_antitone_edgeWeightSum_eq
    (isTree_altGreedyStar (d.getLast hdne) d.dropLast) hT₂_tree
    (altGreedyStar_three_le_card (d.getLast hdne) d.dropLast hq2) hcardT hdne
    (altGreedyStar_star_hasInternalDegSeq hdne hd hle) hT₂_has
    (altGreedyStar_mem_internalNodes (d.getLast hdne) d.dropLast hq2) hr₂_int
    (degree_altGreedyStar_root (d.getLast hdne) d.dropLast) hr₂_deg
    (fun _ hx ↦ altGreedyStar_adj_internalNodes (d.getLast hdne) d.dropLast hq2 hx)
    hadj₂ hw₂ hanti₂ hf
  have hwA : LeafWeighting A lw (w₀ ∘ e) := hw₀.comp_iso e
  have hleA : A.symEdgeWeightSum (fun a b ↦ f ((w₀ ∘ e) a) ((w₀ ∘ e) b)) (fun _ _ ↦ hf.symm _ _) ≤
      T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
    change A.symEdgeWeightSum (fun a b ↦ f (w₀ (e a)) (w₀ (e b))) (fun _ _ ↦ hf.symm _ _) ≤ _
    rw [e.edgeWeightSum_eq (fun a b ↦ f (w₀ a) (w₀ b)) (fun _ _ ↦ hf.symm _ _), hsum₀_eq]
    exact hsum₂.trans hsum₁
  exact ⟨w₀ ∘ e, hwA, hleA⟩

end AltGreedyStarMin

/-! ### 2. Inductive Minimization and Public Theorems -/

section AltGreedyMin

private lemma altGreedyCore_le_edgeWeightSum :
    ∀ (n : ℕ) (d : List ℕ), d.length = n → IsInternalDegSeq d →
      ∀ {U : Type} {V : Type*} [Fintype U] [Fintype V] {A : SimpleGraph U} [DecidableRel A.Adj]
        (_ : IsAltGreedyCore d A) {T : SimpleGraph V} [DecidableRel T.Adj] (_ : T.IsTree),
        2 ≤ Fintype.card V → T.HasInternalDegSeq d →
        ∀ {lw : Multiset ℕ}, (∀ a ∈ lw, ∀ x ∈ d, a ≤ x) →
        ∀ {w : V → ℕ}, LeafWeighting T lw w →
        ∀ {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f),
          ∃ w_A : U → ℕ, LeafWeighting A lw w_A ∧
            A.symEdgeWeightSum (fun a b ↦ f (w_A a) (w_A b)) (fun _ _ ↦ hf.symm _ _) ≤
              T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rintro d rfl hd U V _ _ A _ hA T _ hT hcardV hdT lw hbound w hw f hf
  classical
  cases hA with
  | nil heA =>
    obtain ⟨eA⟩ := heA
    have hcard2 : Fintype.card V = 2 := by
      have hcard_eq := (hT.hasInternalDegSeq_card_eq hcardV hdT).1
      simpa using hcard_eq
    obtain ⟨eT⟩ := hT.nonempty_iso_top_fin_two hcard2
    let e : A ≃g T := eA.trans eT.symm
    exact ⟨w ∘ e, hw.comp_iso e,
      le_of_eq (e.edgeWeightSum_eq (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _))⟩
  | star hdne _ hle heA =>
    have hlw : lw.card = T.leaves.card := by rw [← hw.2, Multiset.card_map]; rfl
    exact altGreedy_star_min hdne hd hle heA hT hdT hlw hbound hw hf
  | @graft _ W _ _ hdne _ hlt S hS instS v hv hmin _ heA =>
    let q := d.getLast hdne
    let cs := d.dropLast.take (q - 1)
    let d' := d.dropLast.drop (q - 1)
    have hq : 2 ≤ q := hd.ge_two (List.getLast_mem hdne)
    have hcs_len : cs.length = q - 1 := by
      simp only [cs]
      rw [List.length_take_of_le (by rw [List.length_dropLast] at hlt ⊢; omega)]
    have hcs2 : ∀ x ∈ cs, 2 ≤ x := fun x hx ↦
      hd.ge_two (d.dropLast_sublist.subset (List.mem_of_mem_take hx))
    have hd'_seq : IsInternalDegSeq d' := (hd.dropLast).drop (q - 1)
    have hd'_len : d'.length < d.length := by
      simp only [d', List.length_drop, List.length_dropLast]
      have : 1 ≤ d.length := List.length_pos_iff.mpr hdne
      omega
    have hcardV3 : 3 ≤ Fintype.card V := hdT.three_le_card_of_ne_nil hdne
    obtain ⟨T', hT', r, u_B, K, hspec'⟩ := exists_graft_reduced_tree hdne hd hlt hbound hf hT hdT hw
    let _ : DecidableRel T'.Adj := Classical.decRel T'.Adj
    obtain ⟨hdT', hr', hrdeg', hK_sub', _, hK_map', hK_diff', hu_rest', hnf', hrest_sec', hw',
      _, hanti', hsum_le'⟩ := hspec'
    obtain ⟨hB_tree, hB_card, hB_has, hB_w, hpart_lw, hbound_B, hd'_ne⟩ :=
      splitTree_graft_invariants hdne hd hlt hbound hT' hcardV3 hrdeg' hK_diff'
        hu_rest' hnf' hrest_sec' hw'
    have hsplit_eq := edgeWeightSum_split_decomp hT' hcardV3 hr' hK_sub' hu_rest' hnf' hrest_sec'
      hrdeg' w hw'.1 hf
    let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
    let L_B := T'.leaves.filter fun l ↦ l ∈ hT'.sector r u_B
    let lw_B := L_B.val.map w
    let B := hT'.splitTree u_B r
    let w_B : Option (hT'.splitSide u_B r) → ℕ := fun | none => q | some x => w x.1
    obtain ⟨w_S, hw_S, hSB_le⟩ := ih d'.length hd'_len d' rfl hd'_seq hS hB_tree hB_card hB_has
      hbound_B hB_w hf
    have hdS : S.HasInternalDegSeq d' := by
      rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]; exact hS.internalDegreeMultiset_eq
    have hcardW3 : 3 ≤ Fintype.card W := hdS.three_le_card_of_ne_nil hd'_ne
    have hle_q : ∀ a ∈ q ::ₘ lw_B, a ≤ q := fun a ha ↦ by
      rcases Multiset.mem_cons.mp ha with rfl | ha_B
      · exact le_rfl
      · have ha_lw : a ∈ lw := by
          have hp := hpart_lw; exact hp ▸ Multiset.mem_add.mpr (Or.inr ha_B)
        exact hbound a ha_lw q (List.getLast_mem hdne)
    obtain ⟨w_S', hw_S', hw_S'_v, hlw_B, hS'_le⟩ :=
      leaf_swap_edgeWeightSum_le hS.isTree hcardW3 hw_S hle_q hv hmin hf
    obtain ⟨w_G, hw_G, hG_eq⟩ := altGreedyStar_graft_edgeWeightSum_eq hq hcs_len hcs2 hS.isTree hv
      hw_S'.1 hw_S'_v hlw_B hT' hcardV3 hr' hK_sub' hK_map' hu_rest' hnf' hrest_sec' w hanti' hf
    obtain ⟨eA⟩ := heA
    let T₀ := altGreedyStar (q - 1) cs
    let r₀ := altGreedyStarRoot (q - 1) cs
    let G := graftAtLeaf S v T₀ r₀
    have hw_G' : LeafWeighting G lw w_G := by
      rw [← hpart_lw]
      exact hw_G
    refine ⟨w_G ∘ eA, hw_G'.comp_iso eA, ?_⟩
    have heA_sum := eA.edgeWeightSum_eq (fun a b ↦ f (w_G a) (w_G b)) (fun _ _ ↦ hf.symm _ _)
    change A.symEdgeWeightSum (fun a b ↦ f (w_G (eA a)) (w_G (eA b))) (fun _ _ ↦ hf.symm _ _) ≤ _
    rw [heA_sum, hG_eq]
    linarith

/-- **Wang's alternating-greedy minimization theorem** (arbitrary alternating greedy realization):
for any valid internal degree sequence `d`, any crossing kernel `f`, any alternating greedy tree
`A` for `d`, and any finite tree `T` on at least two vertices with `T.HasInternalDegSeq d`,
`A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm`. -/
theorem isAltGreedyTree_edgeDegreeSum_le {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {A : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel A.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm := by
  classical
  rcases hA with ⟨U, G, hG, ⟨e⟩⟩
  let _ : Fintype U := Fintype.ofEquiv W e.toEquiv
  let lw : Multiset ℕ := T.leaves.val.map fun _ ↦ 1
  have hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x := fun a ha x hx ↦ by
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.one_le_of_lt (hd.ge_two hx)
  have hw : LeafWeighting T lw (fun v ↦ T.degree v) :=
    ⟨fun _ _ ↦ rfl, Multiset.map_congr rfl fun v hv ↦ mem_leaves_iff.mp hv⟩
  obtain ⟨w_G, hw_G, hle⟩ := altGreedyCore_le_edgeWeightSum d.length d rfl hd hG hT hcard hdT
    hbound hw hf
  have hG_deg : ∀ z : U, w_G z = G.degree z := fun z ↦ by
    by_cases hz2 : 2 ≤ G.degree z
    · exact hw_G.1 z hz2
    · have hz1 : G.degree z = 1 := by
        have := hG.isTree.one_le_degree hG.two_le_card z; omega
      have hmem : w_G z ∈ lw := by
        rw [← hw_G.2]; exact Multiset.mem_map.mpr ⟨z, mem_leaves_iff.mpr hz1, rfl⟩
      obtain ⟨_, _, h1⟩ := Multiset.mem_map.mp hmem
      exact h1.symm.trans hz1.symm
  have hG_sum : G.symEdgeWeightSum (fun a b ↦ f (w_G a) (w_G b)) (fun _ _ ↦ hf.symm _ _) =
      G.edgeDegreeSum f hf.symm := by
    rw [edgeDegreeSum_def]
    exact G.edgeWeightSum_congr _ _ fun a b _ ↦ by rw [hG_deg a, hG_deg b]
  rw [e.edgeDegreeSum_eq f hf.symm, ← hG_sum]
  exact hle

/-- **Wang's alternating-greedy minimization theorem** (canonical `altGreedyTree` form):
for any valid internal degree sequence `d`, any crossing kernel `f`, and any finite tree `T` on at
least two vertices with `T.HasInternalDegSeq d`,
`(altGreedyTree d).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm`. -/
theorem altGreedyTree_edgeDegreeSum_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hd : IsInternalDegSeq d) (hdT : T.HasInternalDegSeq d)
    [DecidableRel (altGreedyTree d).Adj] {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    (altGreedyTree d).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm :=
  isAltGreedyTree_edgeDegreeSum_le hT hcard hd hdT (isAltGreedyTree_altGreedyTree hd.2) hf

/-- **Wang's alternating-greedy minimization theorem** (same-degree-sequence form):
for any valid internal degree sequence `d`, any crossing kernel `f`, any alternating greedy tree
`A` for `d`, and any finite tree `T` with `T.SameDegreeSeq A`,
`A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm`. -/
theorem isAltGreedyTree_edgeDegreeSum_le_of_sameDegreeSeq {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {A : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel A.Adj]
    (hT : T.IsTree) {d : List ℕ} (hd : IsInternalDegSeq d) (hA : IsAltGreedyTree d A)
    (hsame : T.SameDegreeSeq A) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm := by
  have hcard : 2 ≤ Fintype.card V := by
    rw [hsame.card_eq, hA.card_eq]; exact two_le_greedyTreeOrder d
  exact isAltGreedyTree_edgeDegreeSum_le hT hcard hd
    ((hsame.hasInternalDegSeq_iff d).mpr hA.hasInternalDegSeq) hA hf

end AltGreedyMin

end SimpleGraph
