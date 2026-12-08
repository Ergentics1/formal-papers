/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.AltGreedyTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Rooted-Tree Switch Helpers and Greedy Tree Maximization

Reusable theory (under standard Lean axioms) providing rooted-tree sector and tree-switch
transfer lemmas together with Hua Wang's (2014) greedy-tree maximization theorem for crossing
kernels `SimpleGraph.IsCrossingKernel` on finite simple trees:

1. **Rooted-tree sector and tree-switch helpers**: sector/split-side identification
   `SimpleGraph.IsTree.sector_eq_splitSide_of_isChild`, unique-path exclusion lemmas
   (`SimpleGraph.IsTree.notMem_uniquePath_of_isChild`,
   `SimpleGraph.IsTree.notMem_uniquePath_of_mem_sector`,
   `SimpleGraph.IsTree.notMem_uniquePath_interior_of_degree_eq_one`), sector leaf and internal-tree
   leaf lemmas (`SimpleGraph.IsTree.isLeaf_of_max_dist_in_sector`,
   `SimpleGraph.IsTree.exists_leaf_of_internal_tree`), and path preservation
   `SimpleGraph.IsTree.treeSwitch_transfer_path_to_sector`.
2. **Greedy-tree maximization**: `SimpleGraph.internalGreedyTree_degree_antitone_all`,
   `SimpleGraph.edgeDegreeSum_le_internalGreedyTree`, `SimpleGraph.edgeDegreeSum_le_isGreedyTree`,
   and `SimpleGraph.edgeDegreeSum_le_of_sameDegreeSeq_internalGreedyTree`.

## Main declarations

- `SimpleGraph.Iso.edgeWeightSum_eq`, `SimpleGraph.IsTree.sector_eq_splitSide_of_isChild`,
  `SimpleGraph.IsTree.notMem_uniquePath_of_isChild`,
  `SimpleGraph.IsTree.notMem_uniquePath_of_mem_sector`,
  `SimpleGraph.IsTree.isChild_of_mem_sector_ne`, `SimpleGraph.IsTree.two_le_degree_of_isChild`,
  `SimpleGraph.IsTree.exists_child_of_two_le_degree`,
  `SimpleGraph.IsTree.isLeaf_of_max_dist_in_sector`,
  `SimpleGraph.IsTree.exists_leaf_of_internal_tree`,
  `SimpleGraph.IsTree.mem_sector_of_mem_uniquePath_of_mem_sector`,
  `SimpleGraph.IsTree.notMem_uniquePath_interior_of_degree_eq_one`,
  `SimpleGraph.IsTree.treeSwitch_transfer_path_to_sector`.
- `SimpleGraph.internalGreedyTree_degree_antitone_all`,
  `SimpleGraph.edgeDegreeSum_le_internalGreedyTree`, `SimpleGraph.edgeDegreeSum_le_isGreedyTree`,
  `SimpleGraph.edgeDegreeSum_le_of_sameDegreeSeq_internalGreedyTree`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Rooted-Tree Sector and Tree-Switch Helpers -/

section RootedSwitchHelpers

variable {V W : Type*} {T : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms transport weighted edge sums along vertex pullback. -/
theorem Iso.edgeWeightSum_eq [Fintype V] [Fintype W] [DecidableRel T.Adj] [DecidableRel H.Adj]
    (e : T ≃g H) (φ : W → W → ℝ) (hφ : ∀ a b, φ a b = φ b a) :
    T.symEdgeWeightSum (fun u v ↦ φ (e u) (e v)) (fun _ _ ↦ hφ _ _) = H.symEdgeWeightSum φ hφ := by
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (T.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, T.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => rfl)

/-- For any child `u` of `x` in a rooted tree `(T, o)`, `hT.sector o u = hT.splitSide u x`. -/
theorem IsTree.sector_eq_splitSide_of_isChild (hT : T.IsTree) {o x u : V}
    (hc : hT.IsChild o x u) : hT.sector o u = hT.splitSide u x := by
  ext z
  rw [IsTree.mem_sector_iff, IsTree.isAncestor_iff_dist_add_dist_eq,
    IsTree.splitSide_def, IsTree.mem_sector_iff, IsTree.isAncestor_iff_dist_add_dist_eq]
  have hox : T.dist o u = T.dist o x + 1 := hc.vertexLength_eq
  have hxu : T.dist x u = 1 := dist_eq_one_iff_adj.mpr hc.adj
  constructor
  · intro h
    have htri := hT.connected.dist_triangle (u := o) (v := x) (w := z)
    rcases hT.dist_eq_dist_add_one_of_adj z hc.adj.symm with h1 | h2
    · rw [T.dist_comm (u := z) (v := x), T.dist_comm (u := z) (v := u)] at h1; omega
    · rw [T.dist_comm (u := z) (v := u), T.dist_comm (u := z) (v := x)] at h2; omega
  · intro h
    rcases hT.dist_eq_dist_add_one_of_adj o hc.adj with hox1 | hox2
    · omega
    · have ho_in : o ∈ hT.splitSide x u := by
        rw [hT.mem_splitSide_iff_dist_lt hc.adj]; omega
      have hz_notin : z ∉ hT.splitSide x u := by
        rw [← hT.compl_splitSide hc.adj.symm]
        simp only [Set.mem_compl_iff, not_not, IsTree.splitSide_def, IsTree.mem_sector_iff,
          IsTree.isAncestor_iff_dist_add_dist_eq]
        exact h
      obtain ⟨d, hd, hfst, _⟩ := (hT.uniquePath o z).exists_boundary_dart (hT.splitSide x u)
        ho_in hz_notin
      have hsnd' : d.snd ∈ hT.splitSide u x := by rwa [← hT.compl_splitSide hc.adj]
      have heq := hT.eq_endpoints_of_adj_of_mem_splitSide hc.adj d.adj hfst hsnd'
      have hu_mem : u ∈ (hT.uniquePath o z).support := by
        rw [← heq.2]; exact Walk.snd_mem_support_of_mem_edges _ (List.mem_map_of_mem hd)
      exact hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem

/-- If `u` is a child of `x` in `(T, o)` and `y ∉ hT.sector o u`, then `u` does not lie on
`hT.uniquePath x y`. -/
theorem IsTree.notMem_uniquePath_of_isChild (hT : T.IsTree) {o x u y : V}
    (hc : hT.IsChild o x u) (hy : y ∉ hT.sector o u) :
    u ∉ (hT.uniquePath x y).support := by
  rwa [hT.sector_eq_splitSide_of_isChild hc, IsTree.splitSide_def,
    IsTree.mem_sector_iff, IsTree.isAncestor_def] at hy

/-- If `u` is a child of `x` in `(T, o)` and `y ∈ hT.sector o u`, then `x` does not lie on
`hT.uniquePath u y`. -/
theorem IsTree.notMem_uniquePath_of_mem_sector (hT : T.IsTree) {o x u y : V}
    (hc : hT.IsChild o x u) (hy : y ∈ hT.sector o u) :
    x ∉ (hT.uniquePath u y).support := by
  intro hx
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hy
  have h3 := hc.vertexLength_eq
  have h4 := dist_eq_one_iff_adj.mpr hc.adj.symm
  have htri := hT.connected.dist_triangle (u := o) (v := x) (w := y)
  rw [vertexLength_def, vertexLength_def] at h3
  omega

/-- Any strict descendant `y ≠ x` in `hT.sector o x` belongs to `hT.sector o c` for some child
`c` of `x`. -/
theorem IsTree.isChild_of_mem_sector_ne (hT : T.IsTree) {o x y : V}
    (hy : y ∈ hT.sector o x) (hne : y ≠ x) :
    ∃ c, hT.IsChild o x c ∧ y ∈ hT.sector o c :=
  (hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hy, hne⟩).exists

/-- Every non-root vertex `w ≠ o` with at least one child `c` in a finite tree `(T, o)` has degree
at least `2`. -/
theorem IsTree.two_le_degree_of_isChild (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    {o w c : V} (hw : w ≠ o) (hc : hT.IsChild o w c) : 2 ≤ T.degree w := by
  classical
  have hpar := hT.isChild_treeParent hw
  have hne : hT.treeParent o w ≠ c := fun heq ↦ by
    have h1 := hpar.vertexLength_eq; have h2 := hc.vertexLength_eq
    rw [heq] at h1; omega
  refine (Finset.card_pair hne).symm.trans_le
    ((Finset.card_le_card fun z hz ↦ ?_).trans_eq (T.card_neighborFinset_eq_degree w))
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact (mem_neighborFinset T w _).mpr hpar.adj.symm
  · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset T w _).mpr hc.adj

/-- Every non-root vertex `w ≠ o` of degree at least `2` in a finite tree `(T, o)` has at least one
child. -/
theorem IsTree.exists_child_of_two_le_degree (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    {o w : V} (hw : w ≠ o) (hdeg : 2 ≤ T.degree w) :
    ∃ c, hT.IsChild o w c := by
  have hpar := hT.isChild_treeParent hw
  have hex : ∃ z, T.Adj w z ∧ z ≠ hT.treeParent o w := by
    by_contra hno; push Not at hno
    have hsub : T.neighborFinset w ⊆ {hT.treeParent o w} := fun z hz ↦
      Finset.mem_singleton.mpr (hno z ((mem_neighborFinset T w z).mp hz))
    have := Finset.card_le_card hsub
    rw [T.card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
  obtain ⟨z, hwz, hzp⟩ := hex
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hwz with hc | hp
  · exact ⟨z, hc⟩
  · exact (hzp (hp.unique_parent hpar)).elim

/-- Every non-root vertex `u ≠ o` of degree at least `2` in a finite tree `(T, o)` has a strict
descendant leaf `l ∈ hT.sector o u` whose parent also lies in `hT.sector o u`. -/
theorem IsTree.isLeaf_of_max_dist_in_sector (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    {o u : V} (hdeg : 2 ≤ T.degree u) (hu_ne : u ≠ o) :
    ∃ l : V, l ∈ hT.sector o u ∧ l ≠ u ∧ T.degree l = 1 ∧
      hT.treeParent o l ∈ hT.sector o u := by
  classical
  let B : Finset V := Finset.univ.filter fun z ↦ z ∈ hT.sector o u
  have hBne : B.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.self_mem_sector o u⟩⟩
  obtain ⟨l, hlB, hlmax⟩ := B.exists_max_image (fun z ↦ T.dist o z) hBne
  have hl_sec : l ∈ hT.sector o u := (Finset.mem_filter.mp hlB).2
  obtain ⟨z₀, hz₀⟩ := hT.exists_child_of_two_le_degree hu_ne hdeg
  have hz₀_B : z₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀.isAncestor⟩
  have hlt_u : T.dist o u < T.dist o z₀ := by
    have := hz₀.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
  have hl_ne_u : l ≠ u := fun hlu ↦ by
    have := hlmax z₀ hz₀_B; rw [hlu] at this; omega
  have hl_ne_o : l ≠ o := fun hlo ↦ by
    rw [hlo] at hl_sec; exact hu_ne (hT.isAncestor_root_iff.mp hl_sec)
  have hpar_l : hT.IsChild o (hT.treeParent o l) l := hT.isChild_treeParent hl_ne_o
  have hl_deg : T.degree l = 1 := by
    rw [← T.card_neighborFinset_eq_degree]
    have hnf : T.neighborFinset l = {hT.treeParent o l} := by
      ext y; rw [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hly ↦ ?_, fun hy ↦ hy ▸ hpar_l.adj.symm⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hly with hc | hp
      · exfalso
        have hy_B : y ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hT.isAncestor_trans hl_sec hc.isAncestor⟩
        have hlen := hc.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at hlen
        have := hlmax y hy_B; omega
      · exact hp.unique_parent hpar_l
    rw [hnf, Finset.card_singleton]
  have hpar_sec : hT.treeParent o l ∈ hT.sector o u := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hl_ne_o).mp hl_sec with rfl | hmem
    · exact (hl_ne_u rfl).elim
    · exact hmem
  exact ⟨l, hl_sec, hl_ne_u, hl_deg, hpar_sec⟩

/-- If a finite tree `T` has at least `2` internal nodes and `r` is any vertex, there exists an
internal node `w ≠ r` adjacent to exactly one internal node. -/
theorem IsTree.exists_leaf_of_internal_tree (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {r : V} (hcard_int : 2 ≤ T.internalNodes.card) :
    ∃ w ∈ T.internalNodes, w ≠ r ∧
      (Finset.univ.filter fun z ↦ T.Adj w z ∧ z ∈ T.internalNodes).card = 1 := by
  classical
  let Tint := T.induce (T.internalNodes : Set V)
  have hTint_conn : Tint.Connected := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < T.internalNodes.card)
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨w₀, hw₀⟩⟩⟩
    refine ⟨(hT.uniquePath a.1 b.1).induce _ fun z hz ↦ ?_⟩
    by_cases hza : z = a.1
    · exact hza ▸ a.2
    by_cases hzb : z = b.1
    · exact hzb ▸ b.2
    have hcardV : 2 ≤ Fintype.card V := by have := Finset.card_le_univ T.internalNodes; omega
    refine (hT.mem_internalNodes_iff_two_le_degree hcardV).mpr ?_
    have hp := hT.uniquePath_isPath a.1 b.1
    obtain ⟨p₁, p₂, -, -, happ⟩ := hp.mem_support_iff_exists_append.mp hz
    have h1_adj : T.Adj z p₁.penultimate :=
      (p₁.adj_penultimate (Walk.not_nil_of_ne (Ne.symm hza))).symm
    have h2_adj : T.Adj z p₂.snd := p₂.adj_snd (Walk.not_nil_of_ne hzb)
    have hne12 : p₁.penultimate ≠ p₂.snd := fun heq ↦ by
      have hpm1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
      have hpm2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
      exact (happ ▸ hp).ne_of_mem_support_of_append h1_adj.ne.symm hpm1 (heq ▸ hpm2) rfl
    refine (Finset.card_pair hne12).symm.trans_le
      ((Finset.card_le_card fun q hq ↦ ?_).trans_eq (T.card_neighborFinset_eq_degree z))
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (mem_neighborFinset T z _).mpr h1_adj
    · rw [Finset.mem_singleton.mp hq]; exact (mem_neighborFinset T z _).mpr h2_adj
  have hTint_tree : Tint.IsTree := ⟨hTint_conn, hT.isAcyclic.induce _⟩
  obtain ⟨a, b, hab, ha, hb⟩ :=
    have : Nontrivial {z : V // z ∈ T.internalNodes} :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    hTint_tree.exists_ne_and_degree_eq_one
  have hpick : ∃ x : {z : V // z ∈ T.internalNodes}, x.1 ≠ r ∧ Tint.degree x = 1 := by
    by_cases har : a.1 = r
    · exact ⟨b, fun hbr ↦ hab (Subtype.ext (har.trans hbr.symm)), hb⟩
    · exact ⟨a, har, ha⟩
  obtain ⟨x, hxr, hx_deg⟩ := hpick
  refine ⟨x.1, x.2, hxr, ?_⟩
  rw [← Tint.card_neighborFinset_eq_degree] at hx_deg
  have hcard_eq :
      (Finset.univ.filter fun z ↦ T.Adj x.1 z ∧ z ∈ T.internalNodes).card =
        (Tint.neighborFinset x).card := by
    refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2.2⟩)
      (fun z hz ↦ (mem_neighborFinset Tint x _).mpr (Finset.mem_filter.mp hz).2.1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
    exact ⟨y.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_neighborFinset Tint x y).mp hy, y.2⟩, rfl⟩
  omega

/-- Every non-root vertex on `hT.uniquePath r z` for `z ∈ hT.sector r u` (with `T.Adj r u`)
belongs to `hT.sector r u`. -/
theorem IsTree.mem_sector_of_mem_uniquePath_of_mem_sector (hT : T.IsTree)
    {r u z v : V} (hru : T.Adj r u) (hz : z ∈ hT.sector r u)
    (hv : v ∈ (hT.uniquePath r z).support) (hvr : v ≠ r) : v ∈ hT.sector r u := by
  have happ : (hT.uniquePath r u).append (hT.uniquePath u z) = hT.uniquePath r z :=
    hT.uniquePath_append_of_mem_support hz
  have hru_path : hT.uniquePath r u = Walk.cons hru Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hru.ne]))).symm
  rw [← happ, hru_path] at hv
  simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hv_uz
  · exact (hvr rfl).elim
  · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_uz
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    have htri := hT.connected.dist_triangle (u := r) (v := u) (w := v)
    have hru1 : T.dist r u = 1 := dist_eq_one_iff_adj.mpr hru
    have hrz1 : T.dist r v + T.dist v z = T.dist r z := by
      have hp : (hT.uniquePath r v).append (hT.uniquePath v z) = hT.uniquePath r z := by
        apply hT.uniquePath_append_of_mem_support
        rw [← happ, hru_path]; simp [hv_uz]
      have hlen := congrArg Walk.length hp
      rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
        hT.uniquePath_length_eq_dist] at hlen
      exact hlen
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_iff_dist_add_dist_eq]; omega

/-- A leaf `l` distinct from both endpoints `a` and `b` cannot lie on `hT.uniquePath a b`. -/
theorem IsTree.notMem_uniquePath_interior_of_degree_eq_one (hT : T.IsTree) [Fintype V]
    [DecidableRel T.Adj] {a b l : V} (hl : T.degree l = 1) (hla : l ≠ a) (hlb : l ≠ b) :
    l ∉ (hT.uniquePath a b).support := by
  classical
  intro hmem
  have hp := hT.uniquePath_isPath a b
  obtain ⟨p₁, p₂, -, -, happ⟩ := hp.mem_support_iff_exists_append.mp hmem
  have h1 : T.Adj l p₁.penultimate := (p₁.adj_penultimate (Walk.not_nil_of_ne hla.symm)).symm
  have h2 : T.Adj l p₂.snd := p₂.adj_snd (Walk.not_nil_of_ne hlb)
  have hne : p₁.penultimate ≠ p₂.snd := fun heq ↦ by
    have hpm1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
    have hpm2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
    exact (happ ▸ hp).ne_of_mem_support_of_append h1.ne.symm hpm1 (heq ▸ hpm2) rfl
  have h2le : 2 ≤ T.degree l := (Finset.card_pair hne).symm.trans_le
    ((Finset.card_le_card fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (mem_neighborFinset T l _).mpr h1
      · rw [Finset.mem_singleton.mp hq]; exact (mem_neighborFinset T l _).mpr h2).trans_eq
      (T.card_neighborFinset_eq_degree l))
  omega

/-- A tree switch `T.treeSwitch x y c l` avoiding `hT.sector r u` at `x, c` and using a leaf
`l ∉ {r, z}` preserves membership in `hT.sector r u` and the unique path support from `r` to
`z`. -/
theorem IsTree.treeSwitch_transfer_path_to_sector (hT : T.IsTree) [Fintype V]
    [DecidableRel T.Adj] {r u x y c l z : V} (hru : T.Adj r u)
    (hx_not : x ∉ hT.sector r u) (hc_not : c ∉ hT.sector r u)
    (hx_ne_r : x ≠ r) (hc_ne_r : c ≠ r)
    (hl_deg : T.degree l = 1) (hl_ne_r : l ≠ r) (hl_ne_z : l ≠ z)
    (hz_sec : z ∈ hT.sector r u) (hs : hT.Switchable x y c l) :
    z ∈ hs.isTree_treeSwitch.sector r u ∧
      (hs.isTree_treeSwitch.uniquePath r z).support = (hT.uniquePath r z).support := by
  let p := hT.uniquePath r z
  have hwalk : ∀ e ∈ p.edges, e ∈ (T.treeSwitch x y c l).edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hab : T.Adj a b := p.edges_subset_edgeSet he
    rw [mem_edgeSet, T.treeSwitch_adj]
    refine Or.inl ⟨hab, ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx_not (hT.mem_sector_of_mem_uniquePath_of_mem_sector hru hz_sec
          (Walk.fst_mem_support_of_mem_edges _ he) hx_ne_r)
      · exact hc_not (hT.mem_sector_of_mem_uniquePath_of_mem_sector hru hz_sec
          (Walk.fst_mem_support_of_mem_edges _ he) hc_ne_r)
    · intro heq
      have hl_mem : l ∈ p.support := by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Walk.snd_mem_support_of_mem_edges _ he
        · exact Walk.fst_mem_support_of_mem_edges _ he
      exact hT.notMem_uniquePath_interior_of_degree_eq_one hl_deg hl_ne_r hl_ne_z hl_mem
  let q : (T.treeSwitch x y c l).Walk r z := p.transfer _ fun e he ↦ hwalk e he
  have hq_path : q.IsPath := (hT.uniquePath_isPath r z).transfer _
  have hq_eq : q = hs.isTree_treeSwitch.uniquePath r z :=
    hs.isTree_treeSwitch.uniquePath_eq_of_isPath hq_path
  have hsupp : q.support = p.support := Walk.support_transfer p _
  refine ⟨?_, ?_⟩
  · rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← hq_eq, hsupp]
    exact hz_sec
  · rw [← hq_eq, hsupp]

end RootedSwitchHelpers

/-! ### 2. Greedy Tree Maximization (`edgeDegreeSum_le_internalGreedyTree`) -/

section GreedyMax

/-- For a valid internal degree sequence `d`, vertex degrees in `internalGreedyTree d` are antitone
across all indices `a ≤ b` in `Fin (greedyTreeOrder d)`. -/
theorem internalGreedyTree_degree_antitone_all {d : List ℕ} (hd : IsInternalDegSeq d)
    {a b : Fin (greedyTreeOrder d)} (hab : a ≤ b) :
    (internalGreedyTree d).degree b ≤ (internalGreedyTree d).degree a := by
  rcases Nat.lt_or_ge a.1 d.length with ha | ha <;> rcases Nat.lt_or_ge b.1 d.length with hb | hb
  · exact internalGreedyTree_degree_antitone hd.2 hd.1 hab hb a.2 b.2
  · rw [degree_internalGreedyTree_lt hd.2 ha a.2, degree_internalGreedyTree_ge hd.2 hb b.2]
    exact le_trans (by decide) (hd.2 _ (List.getElem_mem ha))
  · have : b.1 < a.1 := lt_of_lt_of_le hb ha
    exact absurd hab (not_le_of_gt this)
  · rw [degree_internalGreedyTree_ge hd.2 ha a.2, degree_internalGreedyTree_ge hd.2 hb b.2]

private lemma card_childrenFinset_eq_greedyChildCount {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : List ℕ}
    (hd : IsInternalDegSeq d) (π : Fin (greedyTreeOrder d) ≃ V)
    (hdeg : ∀ a, T.degree (π a) = (internalGreedyTree d).degree a)
    {i : ℕ} (hi : i < d.length) (hi_lt : i < greedyTreeOrder d) :
    (hT.childrenFinset (π ⟨0, lt_of_lt_of_le (by decide) (two_le_greedyTreeOrder d)⟩)
      (π ⟨i, hi_lt⟩)).card = internalGreedyChildCount d i := by
  classical
  let o := π ⟨0, lt_of_lt_of_le (by decide) (two_le_greedyTreeOrder d)⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hset : hT.childrenFinset o (π ⟨0, hi_lt⟩) = T.neighborFinset (π ⟨0, hi_lt⟩) := by
      ext z; rw [IsTree.mem_childrenFinset_iff, mem_neighborFinset]
      refine ⟨fun h ↦ h.adj, fun h ↦ ⟨h, hT.isAncestor_root _ _⟩⟩
    rw [hset, T.card_neighborFinset_eq_degree, hdeg, degree_internalGreedyTree_lt hd.2 hi hi_lt,
      internalGreedyChildCount_def]
    simp [hi]
  · have hne : π ⟨i, hi_lt⟩ ≠ o := fun h ↦ by
      have := congrArg Fin.val (π.injective h); dsimp at this; omega
    have hpar := hT.isChild_treeParent hne
    have hset : hT.childrenFinset o (π ⟨i, hi_lt⟩) =
        (T.neighborFinset (π ⟨i, hi_lt⟩)).erase (hT.treeParent o (π ⟨i, hi_lt⟩)) := by
      ext z; rw [IsTree.mem_childrenFinset_iff, Finset.mem_erase, mem_neighborFinset]
      constructor
      · intro hc
        refine ⟨fun heq ↦ ?_, hc.adj⟩
        have h1 := hc.vertexLength_eq; have h2 := hpar.vertexLength_eq
        rw [heq] at h1; omega
      · rintro ⟨hzne, hadj⟩
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hp
        · exact hc
        · exact (hzne (hp.unique_parent hpar)).elim
    have hmem : hT.treeParent o (π ⟨i, hi_lt⟩) ∈ T.neighborFinset (π ⟨i, hi_lt⟩) :=
      (mem_neighborFinset T _ _).mpr hpar.adj.symm
    rw [hset, Finset.card_erase_of_mem hmem, T.card_neighborFinset_eq_degree, hdeg,
      degree_internalGreedyTree_lt hd.2 hi hi_lt, internalGreedyChildCount_def]
    simp [hi, hi_pos.ne']

private lemma greedy_switch_step {V : Type*} [Fintype V]
    {d : List ℕ} (hd : IsInternalDegSeq d) (hdne : d ≠ [])
    (π : Fin (greedyTreeOrder d) ≃ V)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    {S : SimpleGraph V} [DecidableRel S.Adj] (hS : S.IsTree)
    (hSdeg : ∀ a : Fin (greedyTreeOrder d), S.degree (π a) = (internalGreedyTree d).degree a)
    {k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < greedyTreeOrder d)
    (hSadj : ∀ (j : ℕ) (hj1 : 1 ≤ j), j < k → ∀ (hj : j < greedyTreeOrder d),
      S.Adj (π ⟨internalGreedyParent d j, (internalGreedyParent_lt_self hdne hd.2 hj1 hj).trans hj⟩)
        (π ⟨j, hj⟩)) :
    ∃ S' : SimpleGraph V, S'.IsTree ∧
      (∀ [DecidableRel S'.Adj] (a : Fin (greedyTreeOrder d)),
        S'.degree (π a) = (internalGreedyTree d).degree a) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j), j < k + 1 → ∀ (hj : j < greedyTreeOrder d),
        S'.Adj (π ⟨internalGreedyParent d j,
          (internalGreedyParent_lt_self hdne hd.2 hj1 hj).trans hj⟩)
          (π ⟨j, hj⟩)) ∧
      ∀ [DecidableRel S'.Adj], S.edgeDegreeSum f hf.symm ≤ S'.edgeDegreeSum f hf.symm := by
  classical
  let n := greedyTreeOrder d
  let hn_pos : 0 < n := lt_of_lt_of_le (by decide) (two_le_greedyTreeOrder d)
  let o := π ⟨0, hn_pos⟩
  let i := internalGreedyParent d k
  obtain ⟨hi_len, hi_s1, hi_s2⟩ := internalGreedyParent_spec hdne hd.2 hk_pos hk_lt
  have hi_lt_k : i < k := internalGreedyParent_lt_self hdne hd.2 hk_pos hk_lt
  have hi_lt_n : i < n := hi_lt_k.trans hk_lt
  by_cases hadj : S.Adj (π ⟨i, hi_lt_n⟩) (π ⟨k, hk_lt⟩)
  · refine ⟨S, hS, fun a ↦ by convert hSdeg a, fun j hj1 hj2 hj_lt ↦ ?_,
      by intro _; convert le_rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjk | rfl
    · exact hSadj j hj1 hjk hj_lt
    · exact hadj
  have hchild_lt : ∀ (j : ℕ) (hj1 : 1 ≤ j), j < k → ∀ (hj : j < n),
      hS.IsChild o (π ⟨internalGreedyParent d j,
        (internalGreedyParent_lt_self hdne hd.2 hj1 hj).trans hj⟩) (π ⟨j, hj⟩) := by
    intro j
    induction j using Nat.strong_induction_on with | ind j ihj =>
    intro hj1 hjk hj_lt
    let p := internalGreedyParent d j
    have hp_lt_j : p < j := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt
    have hp_lt_n : p < n := hp_lt_j.trans hj_lt
    have hadj_j := hSadj j hj1 hjk hj_lt
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · have hp_eq : π ⟨p, hp_lt_n⟩ = o := by simp only [o, hp0]
      rw [hp_eq] at hadj_j ⊢
      rcases (hS.adj_iff_isChild_or_isChild (o := o)).mp hadj_j with hc | hup
      · exact hc
      · exact (hup.ne_root rfl).elim
    · have hpar_p := ihj p hp_lt_j hp_pos (hp_lt_j.trans hjk) hp_lt_n
      have hne_par : π ⟨j, hj_lt⟩ ≠ π ⟨internalGreedyParent d p,
          (internalGreedyParent_lt_self hdne hd.2 hp_pos hp_lt_n).trans hp_lt_n⟩ := fun h ↦ by
        have hv := congrArg Fin.val (π.injective h)
        dsimp at hv
        have := internalGreedyParent_lt_self hdne hd.2 hp_pos hp_lt_n; omega
      rcases (hS.adj_iff_isChild_or_isChild (o := o)).mp hadj_j with hc | hup
      · exact hc
      · exact (hne_par (hup.unique_parent hpar_p)).elim
  have hanc_lt : ∀ m : ℕ, m < k → ∀ (hm : m < n) (a : V),
      hS.IsAncestor o a (π ⟨m, hm⟩) → ∃ r ≤ m, ∃ (hr : r < n), a = π ⟨r, hr⟩ := by
    intro m
    induction m using Nat.strong_induction_on with | ind m ihm =>
    intro hmk hm a ha
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨0, le_rfl, hm, hS.isAncestor_root_iff.mp ha⟩
    · have hne_o : π ⟨m, hm⟩ ≠ o := fun h ↦ by
        have := congrArg Fin.val (π.injective h); dsimp at this; omega
      rcases (hS.isAncestor_iff_eq_or_isAncestor_treeParent hne_o).mp ha with rfl | ha'
      · exact ⟨m, le_rfl, hm, rfl⟩
      · have hp_lt_m : internalGreedyParent d m < m :=
          internalGreedyParent_lt_self hdne hd.2 hm_pos hm
        have hp_lt_n : internalGreedyParent d m < n := hp_lt_m.trans hm
        have hpar_eq : hS.treeParent o (π ⟨m, hm⟩) = π ⟨internalGreedyParent d m, hp_lt_n⟩ :=
          hS.isAncestor_treeParent_of_isChild (hchild_lt m hm_pos hmk hm)
        rw [hpar_eq] at ha'
        obtain ⟨r, hrm, hr, har⟩ :=
          ihm (internalGreedyParent d m) hp_lt_m (hp_lt_m.trans hmk) hp_lt_n a ha'
        exact ⟨r, hrm.trans hp_lt_m.le, hr, har⟩
  have hchild_of_lt_i : ∀ r : ℕ, r < i → ∀ (hr : r < n) (z : V),
      hS.IsChild o (π ⟨r, hr⟩) z →
        ∃ j < internalGreedyChildStart d i, ∃ (hj : j < n), z = π ⟨j, hj⟩ := by
    intro r hri hr z hz
    have hr_len : r < d.length := hri.trans hi_len
    let cr := hS.childrenFinset o (π ⟨r, hr⟩)
    let imgs : Finset V := (Finset.Ico (internalGreedyChildStart d r)
      (internalGreedyChildStart d (r + 1))).attach.image fun j ↦
        π ⟨j.1, by
          have hj := (Finset.mem_Ico.mp j.2).2
          have := internalGreedyChildStart_mono d hr_len
          rw [internalGreedyChildStart_length hdne hd.2] at this
          exact hj.trans_le this⟩
    have hsub : imgs ⊆ cr := by
      intro q hq; rw [Finset.mem_image] at hq
      obtain ⟨⟨j, hj_mem⟩, _, rfl⟩ := hq
      have hj_ico := Finset.mem_Ico.mp hj_mem
      have hj1 : 1 ≤ j := (internalGreedyChildStart_mono d (Nat.zero_le r)).trans hj_ico.1
        |>.trans_eq' (internalGreedyChildStart_zero d).symm
      have hsr1 : internalGreedyChildStart d (r + 1) ≤ internalGreedyChildStart d i :=
        internalGreedyChildStart_mono d hri
      have hj_lt_k : j < k := lt_of_lt_of_le hj_ico.2 (hsr1.trans hi_s1)
      have hj_lt_n : j < n := hj_lt_k.trans hk_lt
      have hp_eq : internalGreedyParent d j = r :=
        internalGreedyParent_eq_of_mem_slice hr_len hj_ico.1 hj_ico.2
      rw [IsTree.mem_childrenFinset_iff]
      convert hchild_lt j hj1 hj_lt_k hj_lt_n using 2; exact Fin.ext hp_eq.symm
    have hcard_imgs : imgs.card = internalGreedyChildCount d r := by
      rw [Finset.card_image_of_injective _ fun a b h ↦
        Subtype.ext (congrArg Fin.val (π.injective h)), Finset.card_attach, Nat.card_Ico,
        internalGreedyChildStart_succ]
      omega
    have hcard_cr : cr.card = internalGreedyChildCount d r :=
      card_childrenFinset_eq_greedyChildCount hS hd π hSdeg hr_len hr
    have heq_set : imgs = cr := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hz_mem : z ∈ imgs := by rw [heq_set]; exact (IsTree.mem_childrenFinset_iff hS).mpr hz
    rw [Finset.mem_image] at hz_mem
    obtain ⟨⟨j, hj_mem⟩, _, rfl⟩ := hz_mem
    have hj_ico := Finset.mem_Ico.mp hj_mem
    exact ⟨j, hj_ico.2.trans_le (internalGreedyChildStart_mono d hri), _, rfl⟩
  have hch_i_card : (hS.childrenFinset o (π ⟨i, hi_lt_n⟩)).card = internalGreedyChildCount d i :=
    card_childrenFinset_eq_greedyChildCount hS hd π hSdeg hi_len hi_lt_n
  let pre : Finset V := (Finset.Ico (internalGreedyChildStart d i) k).attach.image fun j ↦
    π ⟨j.1, (Finset.mem_Ico.mp j.2).2.trans hk_lt⟩
  have hpre_sub : pre ⊆ hS.childrenFinset o (π ⟨i, hi_lt_n⟩) := by
    intro q hq; rw [Finset.mem_image] at hq
    obtain ⟨⟨j, hj_mem⟩, _, rfl⟩ := hq
    have hj_ico := Finset.mem_Ico.mp hj_mem
    have hj1 : 1 ≤ j := (internalGreedyChildStart_mono d (Nat.zero_le i)).trans hj_ico.1
      |>.trans_eq' (internalGreedyChildStart_zero d).symm
    have hp_eq : internalGreedyParent d j = i :=
      internalGreedyParent_eq_of_mem_slice hi_len hj_ico.1 (hj_ico.2.trans hi_s2)
    rw [IsTree.mem_childrenFinset_iff]
    convert hchild_lt j hj1 hj_ico.2 (hj_ico.2.trans hk_lt) using 2
    exact Fin.ext hp_eq.symm
  have hpre_card : pre.card < (hS.childrenFinset o (π ⟨i, hi_lt_n⟩)).card := by
    have hi_lt_cnt : k < internalGreedyChildStart d i + internalGreedyChildCount d i := by
      simpa [i, internalGreedyChildStart_succ] using hi_s2
    have hi_s1' : internalGreedyChildStart d i ≤ k := hi_s1
    rw [Finset.card_image_of_injective _ fun a b h ↦
      Subtype.ext (congrArg Fin.val (π.injective h)), Finset.card_attach, Nat.card_Ico,
      hch_i_card]
    omega
  obtain ⟨w, hw_mem, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpre_card
  have hw_child : hS.IsChild o (π ⟨i, hi_lt_n⟩) w := (IsTree.mem_childrenFinset_iff hS).mp hw_mem
  let m := (π.symm w).1
  have hm_eq : π ⟨m, (π.symm w).2⟩ = w := by simp [m]
  have hk_lt_m : k < m := by
    by_contra hm_le
    have hm_le' : m ≤ k := Nat.le_of_not_lt hm_le
    rcases Nat.eq_or_lt_of_le hm_le' with hmk | hmk
    · apply hadj
      have hwk : π ⟨k, hk_lt⟩ = w := (congrArg π (Fin.ext hmk.symm)).trans hm_eq
      exact hwk ▸ hw_child.adj
    · rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · exact hw_child.ne_root (by rw [← hm_eq]; simp [o, hm0])
      · by_cases hms : m < internalGreedyChildStart d i
        · have hp_lt_i : internalGreedyParent d m < i := by
            by_contra hge
            have h1 := internalGreedyChildStart_mono d (Nat.le_of_not_lt hge)
            have h2 := (internalGreedyParent_spec hdne hd.2 hm_pos (π.symm w).2).2.1
            omega
          have hpar_m := hchild_lt m hm_pos hmk (π.symm w).2
          rw [hm_eq] at hpar_m
          have heq := hpar_m.unique_parent hw_child
          have hval := congrArg Fin.val (π.injective heq); dsimp at hval; omega
        · exact hw_not (Finset.mem_image.mpr
            ⟨⟨m, Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hms, hmk⟩⟩, Finset.mem_attach _ _, hm_eq⟩)
  have hdeg_wk : S.degree w ≤ S.degree (π ⟨k, hk_lt⟩) := by
    rw [← hm_eq, hSdeg, hSdeg]
    exact internalGreedyTree_degree_antitone_all hd (Nat.le_of_lt hk_lt_m)
  by_cases hkw : π ⟨k, hk_lt⟩ ∈ hS.sector o w
  · have hw_ne_o : w ≠ o := hw_child.ne_root
    have hw_deg2 : 2 ≤ S.degree w := by
      obtain ⟨c₀, hc₀, _⟩ := hS.isChild_of_mem_sector_ne hkw fun h ↦ by
        rw [← hm_eq] at h; have := congrArg Fin.val (π.injective h); dsimp at this; omega
      exact hS.two_le_degree_of_isChild hw_ne_o hc₀
    have hk_ne_o : π ⟨k, hk_lt⟩ ≠ o := fun h ↦ by
      have := congrArg Fin.val (π.injective h); dsimp at this; omega
    obtain ⟨z, hz_child⟩ := hS.exists_child_of_two_le_degree hk_ne_o (hw_deg2.trans hdeg_wk)
    let mz := (π.symm z).1
    have hmz_eq : π ⟨mz, (π.symm z).2⟩ = z := by simp [mz]
    have hi_lt_mz : i < mz := by
      by_contra hle
      have hle' : mz ≤ i := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hle' with hmi | hmi
      · have heq : z = π ⟨i, hi_lt_n⟩ := by rw [← hmz_eq]; simp [mz, hmi]
        rw [heq] at hz_child; exact hadj hz_child.adj.symm
      · rcases Nat.eq_zero_or_pos mz with hm0 | hm_pos
        · exact hz_child.ne_root (by rw [← hmz_eq]; simp [o, hm0])
        · have hpar_z := hchild_lt mz hm_pos (hmi.trans hi_lt_k) (π.symm z).2
          rw [hmz_eq] at hpar_z
          have hval := congrArg Fin.val (π.injective (hpar_z.unique_parent hz_child))
          dsimp at hval
          have := internalGreedyParent_lt_self hdne hd.2 hm_pos (π.symm z).2; omega
    have hdeg_zi : S.degree z ≤ S.degree (π ⟨i, hi_lt_n⟩) := by
      rw [← hmz_eq, hSdeg, hSdeg]
      exact internalGreedyTree_degree_antitone_all hd (Nat.le_of_lt hi_lt_mz)
    have hkw_ne : π ⟨k, hk_lt⟩ ≠ w := fun h ↦ by
      rw [← hm_eq] at h; have := congrArg Fin.val (π.injective h); dsimp at this; omega
    have hw_notin_z : w ∉ hS.sector o z := fun hwz ↦ by
      have hz_in_w : z ∈ hS.sector o w := hS.isAncestor_trans hkw hz_child.isAncestor
      have hwz_eq : w = z := hS.isAncestor_antisymm hz_in_w hwz
      rw [← hwz_eq] at hz_child
      exact hkw_ne (hS.isAncestor_antisymm hz_child.isAncestor hkw)
    have hsw : hS.Switchable (π ⟨k, hk_lt⟩) w z (π ⟨i, hi_lt_n⟩) :=
      ⟨hkw_ne, hz_child.adj, hS.notMem_uniquePath_of_isChild hz_child hw_notin_z,
        hw_child.adj.symm, by
        rw [← hS.uniquePath_reverse w (π ⟨k, hk_lt⟩), Walk.support_reverse, List.mem_reverse]
        exact hS.notMem_uniquePath_of_mem_sector hw_child hkw⟩
    refine ⟨S.treeSwitch (π ⟨k, hk_lt⟩) w z (π ⟨i, hi_lt_n⟩), hsw.isTree_treeSwitch,
      fun a ↦ by rw [hsw.degree_treeSwitch, hSdeg], fun j hj1 hj2 hj_lt ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjk | rfl
      · rw [S.treeSwitch_adj]
        refine Or.inl ⟨hSadj j hj1 hjk hj_lt, ?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
            [have hv := congrArg Fin.val (π.injective h1);
             have hv := congrArg Fin.val (π.injective h2)] <;>
            dsimp at hv <;> have := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt <;> omega
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hv := congrArg Fin.val (π.injective (h1.trans hm_eq.symm))
            dsimp at hv; have := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt; omega
          · have hv := congrArg Fin.val (π.injective (h2.trans hm_eq.symm))
            dsimp at hv; have := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt; omega
      · rw [S.treeSwitch_adj]
        exact Or.inr (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hsw.x_ne_v.symm⟩))
    · exact edgeDegreeSum_le_edgeDegreeSum_treeSwitch hS hsw.1 hsw.2.1 hsw.2.2.1
        hsw.2.2.2.1 hsw.2.2.2.2 hf hdeg_wk hdeg_zi
  · have hk_ne_o : π ⟨k, hk_lt⟩ ≠ o := fun h ↦ by
      have := congrArg Fin.val (π.injective h); dsimp at this; omega
    let p := hS.treeParent o (π ⟨k, hk_lt⟩)
    have hp_child : hS.IsChild o p (π ⟨k, hk_lt⟩) := hS.isChild_treeParent hk_ne_o
    have hp_notin_w : p ∉ hS.sector o w := fun hpw ↦
      hkw (hS.isAncestor_trans hpw hp_child.isAncestor)
    have hp_idx : ∃ (mp : ℕ) (hmp : mp < n), p = π ⟨mp, hmp⟩ ∧ i < mp := by
      refine ⟨(π.symm p).1, (π.symm p).2, by simp, ?_⟩
      by_contra hle
      have hle' : (π.symm p).1 ≤ i := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hle' with hpi | hpi
      · apply hadj
        have heq : π ⟨i, hi_lt_n⟩ = p :=
          (congrArg π (Fin.ext hpi.symm)).trans (π.apply_symm_apply p)
        rw [heq]; exact hp_child.adj
      · obtain ⟨j, hj_lt_s, hj_lt_n, hjk_eq⟩ := hchild_of_lt_i (π.symm p).1 hpi
          (π.symm p).2 (π ⟨k, hk_lt⟩) (by simpa using hp_child)
        dsimp only [i] at hj_lt_s
        have hv := congrArg Fin.val (π.injective hjk_eq); dsimp at hv; omega
    obtain ⟨mp, hmp_lt_n, hpeq, hi_lt_mp⟩ := hp_idx
    have hdeg_pi : S.degree p ≤ S.degree (π ⟨i, hi_lt_n⟩) := by
      rw [hpeq, hSdeg, hSdeg]
      exact internalGreedyTree_degree_antitone_all hd (Nat.le_of_lt hi_lt_mp)
    have hi_notin_k : π ⟨i, hi_lt_n⟩ ∉ hS.sector o (π ⟨k, hk_lt⟩) := fun hik ↦ by
      obtain ⟨r, hri, hr_lt_n, har⟩ := hanc_lt i hi_lt_k hi_lt_n (π ⟨k, hk_lt⟩) hik
      have hv := congrArg Fin.val (π.injective har); dsimp at hv; omega
    have hip_ne : π ⟨i, hi_lt_n⟩ ≠ p := fun h ↦ by
      rw [hpeq] at h; have := congrArg Fin.val (π.injective h); dsimp at this; omega
    have hsw : hS.Switchable (π ⟨i, hi_lt_n⟩) p w (π ⟨k, hk_lt⟩) :=
      ⟨hip_ne, hw_child.adj, hS.notMem_uniquePath_of_isChild hw_child hp_notin_w,
        hp_child.adj, by
        rw [← hS.uniquePath_reverse p (π ⟨i, hi_lt_n⟩), Walk.support_reverse, List.mem_reverse]
        exact hS.notMem_uniquePath_of_isChild hp_child hi_notin_k⟩
    refine ⟨S.treeSwitch (π ⟨i, hi_lt_n⟩) p w (π ⟨k, hk_lt⟩), hsw.isTree_treeSwitch,
      fun a ↦ by rw [hsw.degree_treeSwitch, hSdeg], fun j hj1 hj2 hj_lt ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjk | rfl
      · rw [S.treeSwitch_adj]
        refine Or.inl ⟨hSadj j hj1 hjk hj_lt, ?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have hv := congrArg Fin.val (π.injective (h2.trans hm_eq.symm))
            dsimp at hv; omega
          · have hv := congrArg Fin.val (π.injective (h1.trans hm_eq.symm))
            dsimp at hv; have := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt; omega
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
            [have hv := congrArg Fin.val (π.injective h2);
             have hv := congrArg Fin.val (π.injective h1)] <;>
            dsimp at hv <;> have := internalGreedyParent_lt_self hdne hd.2 hj1 hj_lt <;> omega
      · rw [S.treeSwitch_adj]
        exact Or.inr (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hsw.x_ne_v⟩))
    · exact edgeDegreeSum_le_edgeDegreeSum_treeSwitch hS hsw.1 hsw.2.1 hsw.2.2.1
        hsw.2.2.2.1 hsw.2.2.2.2 hf hdeg_pi hdeg_wk

/-- **Wang's greedy-tree maximization theorem** (internal degree sequence form): for any
valid internal degree sequence `d`, any crossing kernel `f`, and any finite tree `T` on at least
two vertices with internal degree sequence `d`,
`T.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm`. -/
theorem edgeDegreeSum_le_internalGreedyTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hd : IsInternalDegSeq d) (hdT : T.HasInternalDegSeq d)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    T.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm := by
  classical
  by_cases hdne : d = []
  · subst hdne
    have hc : Fintype.card V = 2 := by
      have := (hT.hasInternalDegSeq_card_eq hcard hdT).1
      simp only [List.map_nil, List.sum_nil, add_zero] at this
      exact this
    obtain ⟨e⟩ := hT.nonempty_iso_top_fin_two hc
    exact le_of_eq (e.edgeDegreeSum_eq f hf.symm |>.trans
      (isGreedyTree_top_fin_two.edgeDegreeSum_eq (isGreedyTree_internalGreedyTree []) f hf.symm))
  · let n := greedyTreeOrder d
    let G := internalGreedyTree d
    have hG_tree : G.IsTree := isTree_internalGreedyTree hd.2
    have hG_has : G.HasInternalDegSeq d := by
      rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
      exact internalDegreeMultiset_internalGreedyTree hd.2
    have hsame : G.SameDegreeSeq T :=
      hG_tree.sameDegreeSeq_of_hasInternalDegSeq hT
        (by rw [Fintype.card_fin]; exact two_le_greedyTreeOrder d) hcard hG_has hdT
    obtain ⟨π, hdeg_G⟩ := hsame
    have hdeg : ∀ a : Fin n, T.degree (π a) = G.degree a := fun a ↦ (hdeg_G a).symm
    have hstep : ∀ k : ℕ, k ≤ n →
        ∃ S : SimpleGraph V, S.IsTree ∧
          (∀ [DecidableRel S.Adj] (a : Fin n), S.degree (π a) = G.degree a) ∧
          (∀ (j : ℕ) (hj1 : 1 ≤ j), j < k → ∀ (hj : j < n),
            S.Adj (π ⟨internalGreedyParent d j,
              (internalGreedyParent_lt_self hdne hd.2 hj1 hj).trans hj⟩) (π ⟨j, hj⟩)) ∧
          ∀ [DecidableRel S.Adj], T.edgeDegreeSum f hf.symm ≤ S.edgeDegreeSum f hf.symm := by
      intro k hk_le
      induction k with
      | zero => exact ⟨T, hT, fun a ↦ by convert hdeg a, fun _ _ h _ ↦ by omega,
          by intro _; convert le_rfl⟩
      | succ k ih =>
        obtain ⟨S, hS, hSdeg, hSadj, hSsum⟩ := ih (Nat.le_of_succ_le hk_le)
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact ⟨S, hS, hSdeg, fun j hj1 hj2 _ ↦ by omega, hSsum⟩
        · let _ : DecidableRel S.Adj := Classical.decRel S.Adj
          obtain ⟨S', hS', hS'deg, hS'adj, hS'sum⟩ :=
            greedy_switch_step hd hdne π hf hS hSdeg hk_pos hk_le hSadj
          exact ⟨S', hS', hS'deg, hS'adj, hSsum.trans hS'sum⟩
    obtain ⟨S_fin, hS_tree, _, hS_adj, hS_sum⟩ := hstep n le_rfl
    have hG_fin : IsGreedyTree d S_fin := by
      refine isGreedyTree_of_slice_adj hd.2 hS_tree π fun i hi k hk1 hk2 hi_lt hk_lt ↦ ?_
      have hk_pos : 1 ≤ k := (internalGreedyChildStart_mono d (Nat.zero_le i)).trans hk1
        |>.trans_eq' (internalGreedyChildStart_zero d).symm
      have hp := internalGreedyParent_eq_of_mem_slice hi hk1 hk2
      convert hS_adj k hk_pos hk_lt hk_lt using 2; exact Fin.ext hp.symm
    let _ : DecidableRel S_fin.Adj := Classical.decRel S_fin.Adj
    exact hS_sum.trans
      (le_of_eq (hG_fin.edgeDegreeSum_eq (isGreedyTree_internalGreedyTree d) f hf.symm))

/-- **Wang's greedy-tree maximization theorem** (arbitrary greedy tree realization): for any
valid internal degree sequence `d`, any crossing kernel `f`, any greedy tree `G` for `d`, and
any finite tree `T` on at least two vertices with `T.HasInternalDegSeq d`,
`T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm`. -/
theorem edgeDegreeSum_le_isGreedyTree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm :=
  (edgeDegreeSum_le_internalGreedyTree hT hcard hd hdT hf).trans
    (le_of_eq ((isGreedyTree_internalGreedyTree d).edgeDegreeSum_eq hG f hf.symm))

/-- **Wang's greedy-tree maximization theorem** (same-degree-sequence form): for any
valid internal degree sequence `d`, any crossing kernel `f`, any greedy tree `G` for `d`, and
any finite tree `T` with `T.SameDegreeSeq G`,
`T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm`. -/
theorem edgeDegreeSum_le_of_sameDegreeSeq_internalGreedyTree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) {d : List ℕ} (hd : IsInternalDegSeq d) (hG : IsGreedyTree d G)
    (hsame : T.SameDegreeSeq G) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm := by
  have hcard : 2 ≤ Fintype.card V := by
    rw [hsame.card_eq, hG.card_eq]; exact two_le_greedyTreeOrder d
  have hG_has : G.HasInternalDegSeq d := by
    rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
    exact hG.internalDegreeMultiset_eq hd.2
  exact edgeDegreeSum_le_isGreedyTree hT hcard hd ((hsame.hasInternalDegSeq_iff d).mpr hG_has) hG hf

end GreedyMax

end SimpleGraph
