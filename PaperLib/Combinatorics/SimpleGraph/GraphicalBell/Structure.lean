module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Structural Reductions for Chordal Graphs and Graphs of Maximum Degree at Most Two

This module proves two structural reduction theorems used in graphical Bell extremity proofs:
1. Deleting an edge incident to a simplicial vertex preserves chordality.
2. Every finite connected graph (and hence every connected component of any finite graph) of
   maximum degree at most `2` is isomorphic either to a path graph `pathGraph m` (`1 ≤ m`) or
   to a cycle graph `cycleGraph m` (`3 ≤ m`).

## Main declarations

* `SimpleGraph.IsChordal.deleteEdges_singleton_of_isSimplicial`: deleting an edge `s(v, w)` from
  a chordal graph `G` with `G.IsSimplicial v` yields a chordal graph.
* `SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two`: a finite
  connected graph of maximum degree at most `2` is isomorphic to `pathGraph (Fintype.card V)` or
  to `cycleGraph (Fintype.card V)` (with `3 ≤ Fintype.card V`).
* `SimpleGraph.ConnectedComponent.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two`: component
  decomposition for any finite graph `G` with `∀ v : V, G.degree v ≤ 2`.

## Source correspondence

* `thm:sg_gb_structural_chordal_and_deg2`:
  `SimpleGraph.IsChordal.deleteEdges_singleton_of_isSimplicial`,
  `SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two`,
  `SimpleGraph.ConnectedComponent.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two`.
-/

@[expose] public section

namespace SimpleGraph

section ChordalEdgeDeletion

variable {V : Type*} {G : SimpleGraph V} {v w : V}

private lemma cycle_getVert_one_penultimate_notMem_edges {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    s(c.getVert 1, c.getVert (c.length - 1)) ∉ c.edges := by
  intro hmem
  obtain ⟨k, hk, heq⟩ := (Walk.mk_mem_edges_iff_exists c).1 hmem
  rcases Sym2.eq_iff.1 heq with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · have h1 : k = 1 :=
      hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hk1
    subst h1
    have h2 : 2 = c.length - 1 :=
      hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]) hk2
    omega
  · have h1 : k = c.length - 1 :=
      hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]) hk1
    have hk2' : c.getVert 0 = c.getVert 1 := by
      rw [Walk.getVert_zero]
      rw [show k + 1 = c.length by omega, Walk.getVert_length] at hk2
      exact hk2
    have h2 : 0 = 1 :=
      hc.getVert_injOn' (Nat.zero_le _) (by rw [Set.mem_ofPred_eq]; omega) hk2'
    omega

/-- Deleting an edge `s(v, w)` incident to a simplicial vertex `v` from a chordal simple graph
`G` produces another chordal simple graph `G.deleteEdges {s(v, w)}`. -/
theorem IsChordal.deleteEdges_singleton_of_isSimplicial (hG : G.IsChordal)
    (hv : G.IsSimplicial v) : (G.deleteEdges {s(v, w)}).IsChordal := by
  classical
  intro u c hc hlen hcl
  let cG : G.Walk u u := c.map (Hom.ofLE (G.deleteEdges_le {s(v, w)}))
  have hcG : cG.IsCycle := hc.map Function.injective_id
  have hlenG : 4 ≤ cG.length := by simpa [cG] using hlen
  have hncl : ¬ cG.IsChordless := hG hcG hlenG
  rw [Walk.isChordless_iff_forall_mem_edges] at hncl
  push Not at hncl
  obtain ⟨a, b, ha, hb, hadj_ab, hnot_mem⟩ := hncl
  have hmem_pair : s(a, b) = s(v, w) := by
    by_contra hne
    have hadj_del : (G.deleteEdges {s(v, w)}).Adj a b :=
      (deleteEdges_adj ..).2 ⟨hadj_ab, hne⟩
    have ha' : a ∈ c.support := by simpa [cG] using ha
    have hb' : b ∈ c.support := by simpa [cG] using hb
    have hmem' : s(a, b) ∈ c.edges := hcl.mem_edges ha' hb' hadj_del
    apply hnot_mem
    simpa [cG] using hmem'
  have hv_mem : v ∈ c.support := by
    have ha' : a ∈ c.support := by simpa [cG] using ha
    have hb' : b ∈ c.support := by simpa [cG] using hb
    rcases Sym2.eq_iff.1 hmem_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ha'
    · exact hb'
  let c' := c.rotate v hv_mem
  have hc' : c'.IsCycle := hc.rotate hv_mem
  have hlen' : 4 ≤ c'.length := by simpa [c'] using hlen
  have hsnd_adj : (G.deleteEdges {s(v, w)}).Adj v c'.snd := c'.adj_snd hc'.not_nil
  have hpen_adj : (G.deleteEdges {s(v, w)}).Adj c'.penultimate v :=
    c'.adj_penultimate hc'.not_nil
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hsnd_adj hpen_adj
  have hne_sp : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hadj_sp_G : G.Adj c'.snd c'.penultimate :=
    hv hsnd_adj.1 hpen_adj.1.symm hne_sp
  have hne_sv : c'.snd ≠ v := (G.ne_of_adj hsnd_adj.1).symm
  have hne_pv : c'.penultimate ≠ v := G.ne_of_adj hpen_adj.1
  have hne_edge : s(c'.snd, c'.penultimate) ≠ s(v, w) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_sv h1
    · exact hne_pv h2
  have hadj_sp_del : (G.deleteEdges {s(v, w)}).Adj c'.snd c'.penultimate :=
    (deleteEdges_adj ..).2 ⟨hadj_sp_G, hne_edge⟩
  have hsp_supp : c'.snd ∈ c.support ∧ c'.penultimate ∈ c.support := by
    rw [← c.mem_support_rotate_iff v hv_mem, ← c.mem_support_rotate_iff v hv_mem]
    exact ⟨c'.getVert_mem_support 1, c'.getVert_mem_support (c'.length - 1)⟩
  have hmem_edges : s(c'.snd, c'.penultimate) ∈ c.edges :=
    hcl.mem_edges hsp_supp.1 hsp_supp.2 hadj_sp_del
  rw [← (c.rotate_edges v hv_mem).mem_iff] at hmem_edges
  exact cycle_getVert_one_penultimate_notMem_edges hc' hlen' hmem_edges

end ChordalEdgeDeletion

section MaxDegreeTwo

variable {V : Type*} {G : SimpleGraph V}

private lemma mem_of_connected_of_closed {G : SimpleGraph V} (hconn : G.Connected)
    {s : Set V} {u₀ : V} (hu₀ : u₀ ∈ s) (hclosed : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) (v : V) :
    v ∈ s := by
  obtain ⟨p⟩ := hconn.preconnected u₀ v
  induction p with
  | nil => exact hu₀
  | @cons a b _ hab _ ih => exact ih (hclosed a hu₀ b hab)

private lemma iso_cycleGraph_of_isCycle_of_degree_le_two [Fintype V] [G.LocallyFinite]
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2) {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  let m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  have h1m : (1 : Fin m).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  let f : Fin m → V := fun i ↦ c.getVert i.val
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (by simp; omega) (by simp; omega) hij)
  have hadj_succ : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have hi1 : i + 1 = 0 := Fin.ext <| by
        rw [Fin.val_add, h1m, hlast, Nat.mod_self, Fin.val_zero]
      have hpen : i.val = m - 1 := by omega
      dsimp only [f]
      rw [hi1, hpen, Fin.val_zero, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)]
      dsimp only [f]
      rw [hi1]
      exact c.adj_getVert_succ (by omega)
  have hfwd : ∀ i j : Fin m, (cycleGraph m).Adj i j → G.Adj (f i) (f j) := fun i j h ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact hadj_succ i
    · exact (hadj_succ j).symm
  have hne_step : ∀ i : Fin m, i - 1 ≠ i + 1 := fun i h ↦ by
    have h1 := congrArg (· + 1) h
    rw [sub_add_cancel] at h1
    have h2 : (0 : Fin m) = (1 : Fin m) + 1 := by
      have := congrArg (fun x ↦ x - i) h1
      simpa [add_assoc] using this
    have hval := congrArg Fin.val h2
    rw [Fin.val_zero, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hneighbors : ∀ i : Fin m, G.neighborFinset (f i) = {f (i - 1), f (i + 1)} := fun i ↦ by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (G.mem_neighborFinset ..).2 (hfwd i (i - 1)
          (by simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hm3 (i - 1)).symm))
      · exact (G.mem_neighborFinset ..).2 (hadj_succ i)
    · rw [Finset.card_pair (hinj.ne (hne_step i)), G.card_neighborFinset_eq_degree]
      exact hdeg (f i)
  have hclosed : ∀ v : V, v ∈ Set.range f := fun v ↦ by
    refine mem_of_connected_of_closed hconn (s := Set.range f) ⟨0, Walk.getVert_zero c⟩
      (fun x hx y hxy ↦ ?_) v
    obtain ⟨i, rfl⟩ := hx
    have hmem : y ∈ G.neighborFinset (f i) := (G.mem_neighborFinset ..).2 hxy
    rw [hneighbors i, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨i - 1, rfl⟩
    · exact ⟨i + 1, rfl⟩
  have hbij : Function.Bijective f := ⟨hinj, hclosed⟩
  let eFin : Fin m ≃ V := Equiv.ofBijective f hbij
  have hcard : Fintype.card V = m := (Fintype.card_congr eFin).symm.trans (Fintype.card_fin m)
  have hiso_m : cycleGraph m ≃g G :=
    { toEquiv := eFin
      map_rel_iff' := by
        intro i j
        refine ⟨fun hadj ↦ ?_, hfwd i j⟩
        have hj : f j ∈ G.neighborFinset (f i) := (G.mem_neighborFinset ..).2 hadj
        rw [hneighbors i, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h
        · have hj' : j = i - 1 := hinj h
          rw [hj']
          simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hm3 (i - 1)).symm
        · have hj' : j = i + 1 := hinj h
          rw [hj']
          exact TauCeti.cycleGraph_adj_add_one hm3 i }
  have hiso_card : cycleGraph (Fintype.card V) ≃g cycleGraph m := hcard ▸ Iso.refl
  exact ⟨by omega, ⟨(hiso_card.trans hiso_m).symm⟩⟩

/-- Every finite connected graph of maximum degree at most `2` is isomorphic either to a path
graph `pathGraph (Fintype.card V)` or to a cycle graph `cycleGraph (Fintype.card V)` with
`3 ≤ Fintype.card V`. -/
theorem Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two [Fintype V]
    [G.LocallyFinite] (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
      (3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl (IsTree.nonempty_iso_pathGraph_of_degree_le_two ⟨hconn, hacyc⟩ hdeg)
  · rw [isAcyclic_iff_forall_not_isCycle] at hacyc
    push Not at hacyc
    obtain ⟨u₀, c, hc⟩ := hacyc
    exact Or.inr (iso_cycleGraph_of_isCycle_of_degree_le_two hconn hdeg hc)

/-- Connected-component classification for finite graphs of maximum degree at most `2`: every
connected component `C` induces a graph isomorphic to a path graph `pathGraph (Nat.card C)`
or to a cycle graph `cycleGraph (Nat.card C)` (`3 ≤ Nat.card C`). -/
theorem ConnectedComponent.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two [Fintype V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) ∨
      (3 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph (Nat.card C))) := by
  classical
  have : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card]
  refine C.connected_toSimpleGraph.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two fun x ↦ ?_
  calc
    C.toSimpleGraph.degree x ≤ G.degree x.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, mem_neighborFinset] at hy ⊢
        exact hy
      · exact Subtype.coe_injective.injOn
    _ ≤ 2 := hdeg x.1

end MaxDegreeTwo

end SimpleGraph
