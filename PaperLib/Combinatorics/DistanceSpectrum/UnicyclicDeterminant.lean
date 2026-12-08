/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.Determinant
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distance Matrix Determinants of Trees, Cycles, and Unicyclic Graphs

This module proves the planted-tree determinant collapse onto induced subgraphs with equal
cyclomatic number, the Graham–Pollack determinant formula for paths and finite trees, the
even- and odd-cycle pendant-path determinant formulas, the Bapat–Kirkland–Neumann determinant
formulas for unicyclic graphs, and concrete positive and negative witnesses.

## Main declarations

- **Planted-tree determinant collapse (`SimpleGraph`)**:
  `det_distanceMatrix_eq_attachPendantPaths_of_embedding`,
  `det_distanceMatrix_eq_attachPendantPaths_of_cyclomaticNumber_eq`.
- **Graham–Pollack formula (`SimpleGraph`)**: `det_distanceMatrix_pathGraph`,
  `det_distanceMatrix_isTree`.
- **Cycle and pendant-cycle determinants (`SimpleGraph`)**: `det_distanceMatrix_cycleGraph_even`,
  `det_distanceMatrix_cycleGraph_attachPendantPaths_even`,
  `det_distanceMatrix_cycleGraph_attachPendantPaths_odd_zero`,
  `det_distanceMatrix_cycleGraph_attachPendantPaths_odd_succ`,
  `det_distanceMatrix_cycleGraph_attachPendantPaths_odd`.
- **Unicyclic graph determinants (`SimpleGraph`)**: `det_distanceMatrix_isUnicyclic_even`,
  `det_distanceMatrix_isUnicyclic_odd`.
- **Concrete witnesses (`SimpleGraph`)**: `det_distanceMatrix_pathGraph_four`,
  `det_distanceMatrix_cycleGraph_three`, `det_distanceMatrix_cycleGraph_four`,
  `not_det_distanceMatrix_attachPendantPaths_indep_disconnected`.
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Planted-Tree Determinant Collapse onto an Induced Subgraph -/

section PlantedTrees

private lemma exists_pendant_outside {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (e : H ↪g G)
    (hEdge : G.edgeFinset.card + Fintype.card W = H.edgeFinset.card + Fintype.card V)
    (hOut : Fintype.card W < Fintype.card V) :
    ∃ v : V, v ∉ Set.range e ∧ G.degree v = 1 := by
  classical
  obtain ⟨T_H, hT_le, hT_tree⟩ := hH.exists_spanning_tree
  let S_del : Finset (Sym2 V) := (H.coTree T_H).edgeFinset.image (Sym2.map e)
  let G' : SimpleGraph V := G.deleteEdges (S_del : Set (Sym2 V))
  have hG'_adj_out : ∀ {v w : V}, v ∉ Set.range e → (G'.Adj v w ↔ G.Adj v w) := fun {v w} hv ↦ by
    rw [deleteEdges_adj, Finset.mem_coe]
    refine ⟨And.left, fun hadj ↦ ⟨hadj, fun hmem ↦ ?_⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨y, _, heq⟩
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp (heq ▸ (by simp : v ∈ s(v, w)))
    exact hv ⟨a, rfl⟩
  have hS_sub : S_del ⊆ G.edgeFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    induction y using Sym2.ind with | _ a b =>
      exact mem_edgeFinset.mpr (e.map_adj_iff.mpr ((coTree_adj H T_H a b).mp
        (mem_edgeFinset.mp hy)).1)
  have hG'_card : G'.edgeFinset.card + 1 = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    have h2 : S_del.card = (H.coTree T_H).edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective e.injective)
    have h3 := card_edgeFinset_coTree_add_card_verts hT_le hT_tree
    have : 1 ≤ Fintype.card W := @Fintype.card_pos W _ hH.nonempty
    rw [edgeFinset_deleteEdges S_del] at *; omega
  let eT : T_H →g G' :=
    { toFun := e
      map_rel' := fun {a b} hab ↦ by
        rw [deleteEdges_adj, Finset.mem_coe]
        refine ⟨e.map_adj_iff.mpr (hT_le hab), fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
        obtain rfl : y = s(a, b) := Sym2.map.injective e.injective heq
        exact ((coTree_adj H T_H a b).mp (mem_edgeFinset.mp hy)).2 hab }
  have hG'_conn : G'.Connected := by
    have : Nonempty V := hG.nonempty
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨p⟩ := hG x y
    induction p with
    | nil => exact .refl _
    | @cons u v w huv _ ih =>
      refine (?_ : G'.Reachable u v).trans ih
      by_cases hmem : s(u, v) ∈ S_del
      · rcases Finset.mem_image.mp hmem with ⟨z, _, heq⟩
        induction z using Sym2.ind with | _ a b =>
          obtain ⟨a', _, ha'⟩ := Sym2.mem_map.mp (heq ▸ (by simp : u ∈ s(u, v)))
          obtain ⟨b', _, hb'⟩ := Sym2.mem_map.mp (heq ▸ (by simp : v ∈ s(u, v)))
          rw [← ha', ← hb']; exact (hT_tree.connected a' b').map eT
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨huv, hmem⟩)
  have hG'_tree : G'.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card G'.edgeSet = G'.edgeFinset.card := by convert G'.edgeFinset_card.symm
    exact ⟨hG'_conn, by omega⟩
  let s : Finset V := Finset.univ.filter (· ∉ Set.range e)
  have hs_ne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hle := Fintype.card_le_of_surjective e fun v ↦ by
      by_contra hv; exact hemp (Finset.mem_univ v) hv
    omega
  let w₀ : W := hH.nonempty.some
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image s (fun y ↦ G'.dist (e w₀) y) hs_ne
  have hv_out : v ∉ Set.range e := (Finset.mem_filter.mp hv_mem).2
  obtain ⟨p, hp_path, _⟩ := (hG'_conn v (e w₀)).exists_path_of_dist
  cases p with
  | nil => exact (hv_out ⟨w₀, rfl⟩).elim
  | @cons _ u _ huv q =>
    have hw₀_mem : e w₀ ∈ G'.bridgeReachSet u v := by
      rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk]
      refine ⟨q, fun hmem ↦ ?_⟩
      have hnd := hp_path.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (q.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem))
    have hrange_sub : Set.range e ⊆ G'.bridgeReachSet u v := by
      rintro _ ⟨w, rfl⟩; obtain ⟨pw⟩ := hT_tree.connected w₀ w
      refine mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hw₀_mem).trans
        (reachable_deleteEdges_iff_exists_walk.mpr ⟨pw.map eT, fun hmem ↦ ?_⟩))
      have hv_supp := (pw.map eT).fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem)
      rw [Walk.support_map] at hv_supp; obtain ⟨w', _, hw'⟩ := List.mem_map.mp hv_supp
      exact hv_out ⟨w', hw'⟩
    refine ⟨v, hv_out, degree_eq_one_iff_existsUnique_adj.mpr
      ⟨u, (hG'_adj_out hv_out).mp huv, fun w hvw ↦ ?_⟩⟩
    by_contra hwu
    have hvw' : G'.Adj v w := (hG'_adj_out hv_out).mpr hvw
    have hne_edge : s(v, w) ≠ s(v, u) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwu h2
      · exact huv.ne h1
    have hw_side : w ∈ G'.bridgeReachSet v u :=
      (hvw'.mem_bridgeReachSet_iff hne_edge).mp (G'.self_mem_bridgeReachSet v u)
    have hbr_uv : G'.IsBridge s(u, v) := hG'_tree.isBridge_of_adj huv.symm
    have hw_out : w ∉ Set.range e := fun hw_in ↦
      Set.disjoint_left.mp hbr_uv.disjoint_bridgeReachSet.symm hw_side (hrange_sub hw_in)
    have hdv := hG'_conn.dist_eq_add_one_add_of_isBridge hbr_uv hw₀_mem
      (G'.self_mem_bridgeReachSet v u)
    have hdw := hG'_conn.dist_eq_add_one_add_of_isBridge hbr_uv hw₀_mem hw_side
    have hle := hv_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_out⟩)
    simp only [G'.dist_self, add_zero, G'.dist_eq_one_iff_adj.mpr hvw'] at hdv hdw; omega

private lemma notMem_support_of_isPath_of_adj_unique {V : Type*} {G : SimpleGraph V} {v : V}
    (huniq : ∀ w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂) :
    ∀ {a b : V}, v ≠ a → v ≠ b → {p : G.Walk a b} → p.IsPath → v ∉ p.support
  | _, _, ha, _, .nil, _ => by simp [ha]
  | a, _, ha, hb, .cons h q, hp => by
    rename_i z
    simp only [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨ha, ?_⟩
    by_cases hzv : v = z
    · subst hzv
      cases q with
      | nil => exact (hb rfl).elim
      | @cons _ w _ h' r =>
        obtain rfl : a = w := huniq a w h.symm h'
        have hnd := hp.support_nodup; simp [r.start_mem_support] at hnd
    · exact notMem_support_of_isPath_of_adj_unique huniq hzv hb hp.of_cons

private def attachPendantOneTwoIso {V : Type*} (G : SimpleGraph V) (u : V) :
    (G.attachPendantPaths u 1 0).attachPendantPaths (.inr (.inl 0)) 1 0 ≃g
      G.attachPendantPaths u 2 0 where
  toEquiv :=
    { toFun
      | .inl (.inl v) => .inl v | .inl (.inr (.inl _)) => .inr (.inl 0)
      | .inl (.inr (.inr j)) => Fin.elim0 j | .inr (.inl _) => .inr (.inl 1)
      | .inr (.inr j) => Fin.elim0 j
      invFun
      | .inl v => .inl (.inl v) | .inr (.inl ⟨0, _⟩) => .inl (.inr (.inl 0))
      | .inr (.inl ⟨1, _⟩) => .inr (.inl 0) | .inr (.inl ⟨i + 2, hi⟩) => absurd hi (by omega)
      | .inr (.inr j) => Fin.elim0 j
      left_inv := by
        rintro ((v | ⟨i, hi⟩ | j) | ⟨i, hi⟩ | j) <;>
          first | exact Fin.elim0 j | rfl | (obtain rfl : i = 0 := (by omega); rfl)
      right_inv := by
        rintro (v | ⟨_ | _ | i, hi⟩ | j) <;> first | exact Fin.elim0 j | rfl | omega }
  map_rel_iff' := by
    rintro ((v₁ | ⟨i₁, hi₁⟩ | j₁) | ⟨k₁, hk₁⟩ | l₁) ((v₂ | ⟨i₂, hi₂⟩ | j₂) | ⟨k₂, hk₂⟩ | l₂)
    all_goals first
      | exact Fin.elim0 j₁ | exact Fin.elim0 j₂ | exact Fin.elim0 l₁ | exact Fin.elim0 l₂
      | ((try obtain rfl : i₁ = 0 := by omega); (try obtain rfl : i₂ = 0 := by omega);
         (try obtain rfl : k₁ = 0 := by omega); (try obtain rfl : k₂ = 0 := by omega); simp)

private def attachPendantSwapOneIso {V : Type*} (G : SimpleGraph V) (u₁ u₂ : V) :
    (G.attachPendantPaths u₁ 1 0).attachPendantPaths (.inl u₂) 1 0 ≃g
      (G.attachPendantPaths u₂ 1 0).attachPendantPaths (.inl u₁) 1 0 where
  toEquiv :=
    { toFun
      | .inl (.inl v) => .inl (.inl v) | .inl (.inr (.inl i)) => .inr (.inl i)
      | .inl (.inr (.inr j)) => Fin.elim0 j | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr j) => Fin.elim0 j
      invFun
      | .inl (.inl v) => .inl (.inl v) | .inl (.inr (.inl i)) => .inr (.inl i)
      | .inl (.inr (.inr j)) => Fin.elim0 j | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr j) => Fin.elim0 j
      left_inv := by rintro ((v | i | j) | i | j) <;> first | exact Fin.elim0 j | rfl
      right_inv := by rintro ((v | i | j) | i | j) <;> first | exact Fin.elim0 j | rfl }
  map_rel_iff' := by
    rintro ((v₁ | i₁ | j₁) | k₁ | l₁) ((v₂ | i₂ | j₂) | k₂ | l₂)
    all_goals first
      | exact Fin.elim0 j₁ | exact Fin.elim0 j₂ | exact Fin.elim0 l₁ | exact Fin.elim0 l₂
      | ((try obtain rfl : i₁ = 0 := Fin.eq_zero i₁); (try obtain rfl : i₂ = 0 := Fin.eq_zero i₂);
         (try obtain rfl : k₁ = 0 := Fin.eq_zero k₁); (try obtain rfl : k₂ = 0 := Fin.eq_zero k₂);
         simp [Equiv.coe_fn_mk])

private lemma det_distanceMatrix_attachPendantPaths_ind
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.Connected) (w₀ : W) (R : Type*) [CommRing R] (m : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.Connected → (e : H ↪g G) →
      G.edgeFinset.card + Fintype.card W = H.edgeFinset.card + Fintype.card V →
      Fintype.card V = Fintype.card W + m →
      ∀ k : ℕ, ((G.attachPendantPaths (e w₀) k 0).distanceMatrix R).det =
        ((H.attachPendantPaths w₀ (m + k) 0).distanceMatrix R).det := by
  induction m with
  | zero =>
    intro V _ _ G _ _ e _ hm k
    have hbij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by omega⟩
    let iso : H ≃g G := { toEquiv := Equiv.ofBijective e hbij, map_rel_iff' := e.map_rel_iff }
    rw [Nat.zero_add]
    exact ((attachPendantPathsCongrIso iso w₀ k 0).det_distanceMatrix_eq R).symm
  | succ m ih =>
    intro V _ _ G _ hG e hEdge hm k
    obtain ⟨v, hv_out, hv_deg⟩ := exists_pendant_outside hG hH e hEdge (by omega)
    obtain ⟨u, huv, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have huv_ne : u ≠ v := huv.ne.symm
    let S₁ : Set V := {x | x ≠ v}
    let G₁ : SimpleGraph S₁ := G.induce S₁
    let : DecidableRel (G.induce {x : V | x ≠ v}).Adj :=
      fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1))
    let u' : S₁ := ⟨u, huv_ne⟩
    let e₁ : H ↪g G₁ :=
      { toFun := fun w ↦ ⟨e w, fun h ↦ hv_out ⟨w, h⟩⟩
        inj' := fun _ _ h ↦ e.injective (congrArg Subtype.val h)
        map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
    have hG₁_conn : G₁.Connected := by
      have : Nonempty S₁ := ⟨e₁ w₀⟩
      refine Connected.mk fun x y ↦ ?_
      obtain ⟨p, hp_path, _⟩ := (hG x.1 y.1).exists_path_of_dist
      refine ⟨p.induce S₁ fun z hz hzv ↦ notMem_support_of_isPath_of_adj_unique
        (fun w₁ w₂ h₁ h₂ ↦ (hu_uniq w₁ h₁).trans (hu_uniq w₂ h₂).symm)
        x.2.symm y.2.symm hp_path (hzv ▸ hz)⟩
    have hV₁_card : Fintype.card S₁ + 1 = Fintype.card V := by
      have h := Fintype.card_subtype_compl (fun x : V ↦ x = v)
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [Fintype.card_subtype_eq] at h
      have hsub : Fintype.card S₁ = Fintype.card {x : V // ¬x = v} := rfl
      omega
    have hG₁_edge : G₁.edgeFinset.card + 1 = G.edgeFinset.card := by
      have himg : G₁.edgeFinset.image (Sym2.map Subtype.val) = G.edgeFinset.erase s(v, u) := by
        ext x
        induction x using Sym2.ind with | _ a b =>
          simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_erase, G.mem_edgeSet]
          refine ⟨?_, ?_⟩
          · rintro ⟨y, hy, heq⟩
            induction y using Sym2.ind with | _ a' b' =>
              refine ⟨fun h ↦ ?_, ?_⟩
              · obtain ⟨z, _, hzv⟩ := Sym2.mem_map.mp (heq ▸ h ▸ (by simp : v ∈ s(v, u)))
                exact z.2 hzv
              · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [hy, hy.symm]
          · rintro ⟨hne, hab⟩
            have ha_ne : a ≠ v := fun h ↦ hne (by subst h; rw [hu_uniq b hab])
            have hb_ne : b ≠ v := fun h ↦ hne (by subst h; rw [hu_uniq a hab.symm, Sym2.eq_swap])
            exact ⟨s(⟨a, ha_ne⟩, ⟨b, hb_ne⟩), hab, rfl⟩
      have hcard := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Finset.card_erase_of_mem (mem_edgeFinset.mpr huv)] at hcard
      have hpos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨s(v, u), mem_edgeFinset.mpr huv⟩
      omega
    have hIH := ih hG₁_conn e₁ (by omega) (by omega)
    have hadj_v : ∀ x, G.Adj v x ↔ x = u := fun x ↦ ⟨hu_uniq x, fun h ↦ h ▸ huv⟩
    let hisoG : G ≃g G₁.attachPendantPaths u' 1 0 :=
      { toFun := fun x ↦ if hx : x = v then .inr (.inl 0) else .inl ⟨x, hx⟩
        invFun := Sum.elim Subtype.val (Sum.elim (fun _ ↦ v) Fin.elim0)
        left_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx]
        right_inv := by
          rintro (x | ⟨i, hi⟩ | j)
          · have hx : x.1 ≠ v := x.2; simp [hx]
          · obtain rfl : i = 0 := by omega
            simp
          · exact Fin.elim0 j
        map_rel_iff' := fun {a b} ↦ by
          by_cases ha : a = v <;> by_cases hb : b = v
          · simp [ha, hb]
          · have hvb : v ≠ b := Ne.symm hb
            simp [ha, hvb, attachPendantPaths_adj_inr_inl_inl, u', hadj_v b, eq_comm]
          · have hva : v ≠ a := Ne.symm ha
            simp [hb, hva, attachPendantPaths_adj_inl_inr_inl, u', G.adj_comm, hadj_v a, eq_comm]
          · simp [ha, hb, G₁] }
    have hk0 : ((G.attachPendantPaths (e w₀) 0 0).distanceMatrix R).det =
        ((H.attachPendantPaths w₀ (m + 1 + 0) 0).distanceMatrix R).det := by
      rw [(attachPendantPathsZeroZeroIso G (e w₀)).det_distanceMatrix_eq R,
        hisoG.det_distanceMatrix_eq R,
        det_distanceMatrix_attachPendantPaths_one_indep hG₁_conn u' (e₁ w₀) R, hIH 1]
    have hk1 : ((G.attachPendantPaths (e w₀) 1 0).distanceMatrix R).det =
        ((H.attachPendantPaths w₀ (m + 1 + 1) 0).distanceMatrix R).det := by
      have hiso_ew₀ : hisoG (e w₀) = .inl (e₁ w₀) := by
        have hne : e w₀ ≠ v := fun h ↦ hv_out ⟨w₀, h⟩
        dsimp [hisoG, e₁]; split_ifs with h
        · exact (hne h).elim
        · rfl
      have hiso1 : G.attachPendantPaths (e w₀) 1 0 ≃g
          (G₁.attachPendantPaths (e₁ w₀) 1 0).attachPendantPaths (.inl u') 1 0 :=
        (hiso_ew₀ ▸ attachPendantPathsCongrIso hisoG (e w₀) 1 0).trans
          (attachPendantSwapOneIso G₁ u' (e₁ w₀))
      rw [hiso1.det_distanceMatrix_eq R,
        det_distanceMatrix_attachPendantPaths_one_indep
          (hG₁_conn.attachPendantPaths (e₁ w₀) 1 0) (.inl u') (.inr (.inl 0)) R,
        (attachPendantOneTwoIso G₁ (e₁ w₀)).det_distanceMatrix_eq R, hIH 2]
    induction k using Nat.twoStepInduction with
    | zero => exact hk0
    | one => exact hk1
    | more j ih0 ih1 =>
      rw [det_distanceMatrix_attachPendantPaths_add_two hG (e w₀) j R, ih0, ih1,
        show m + 1 + (j + 2) = (m + 1 + j) + 2 by omega,
        show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega,
        det_distanceMatrix_attachPendantPaths_add_two hH w₀ (m + 1 + j) R]

/-- **Planted-tree determinant collapse**: if `e : H ↪g G` embeds a finite connected graph `H`
into a finite connected graph `G` with `|E(G)| + |V(H)| = |E(H)| + |V(G)|` (equivalently
`ν(G) = ν(H)`), then `det D(G) = det D(H_{|V(G)| - |V(H)|, 0}(w₀))` over any commutative ring
`R`. -/
theorem det_distanceMatrix_eq_attachPendantPaths_of_embedding
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (e : H ↪g G)
    (hEdge : G.edgeFinset.card + Fintype.card W = H.edgeFinset.card + Fintype.card V)
    (w₀ : W) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det =
      ((H.attachPendantPaths w₀ (Fintype.card V - Fintype.card W) 0).distanceMatrix R).det := by
  have hle : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective e e.injective
  rw [← (attachPendantPathsZeroZeroIso G (e w₀)).det_distanceMatrix_eq R,
    det_distanceMatrix_attachPendantPaths_ind hH w₀ R (Fintype.card V - Fintype.card W)
      hG e hEdge (by omega) 0, add_zero]

/-- Cyclomatic-number form of `det_distanceMatrix_eq_attachPendantPaths_of_embedding`: if `G` and
`H` are connected finite graphs with `e : H ↪g G` and `G.cyclomaticNumber = H.cyclomaticNumber`,
then `det D(G) = det D(H_{|V(G)| - |V(H)|, 0}(w₀))`. -/
theorem det_distanceMatrix_eq_attachPendantPaths_of_cyclomaticNumber_eq
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (e : H ↪g G)
    (hcyc : G.cyclomaticNumber = H.cyclomaticNumber) (w₀ : W) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det =
      ((H.attachPendantPaths w₀ (Fintype.card V - Fintype.card W) 0).distanceMatrix R).det := by
  have h1 := hG.cyclomaticNumber_add_card_verts
  have h2 := hH.cyclomaticNumber_add_card_verts
  exact det_distanceMatrix_eq_attachPendantPaths_of_embedding hG hH e (by omega) w₀ R

end PlantedTrees

/-! ### 2. Graham–Pollack Theorem for Paths and Trees -/

section GrahamPollack

private def pathGraphAttachPendantIso (m : ℕ) :
    pathGraph (m + 1) ≃g (⊥ : SimpleGraph Unit).attachPendantPaths () m 0 where
  toEquiv :=
    { toFun := fun ⟨i, hi⟩ ↦ match i with | 0 => .inl () | k + 1 => .inr (.inl ⟨k, by omega⟩)
      invFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ ⟨i.val + 1, by omega⟩) Fin.elim0)
      left_inv := by rintro ⟨i, hi⟩; cases i <;> rfl
      right_inv := by rintro (_ | ⟨i, hi⟩ | j) <;> first | exact Fin.elim0 j | rfl }
  map_rel_iff' := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩; cases i₁ <;> cases i₂ <;> simp [pathGraph_adj, eq_comm]

private lemma det_distanceMatrix_bot_attachPendantPaths_succ (k : ℕ) (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph Unit).attachPendantPaths () (k + 1) 0).distanceMatrix R).det =
      -(k + 1 : R) * (-2 : R) ^ k := by
  have hbot : (⊥ : SimpleGraph Unit).Connected := Connected.mk fun _ _ ↦ .refl _
  have hx0 : (((⊥ : SimpleGraph Unit).attachPendantPaths () 0 0).distanceMatrix R).det = 0 := by
    rw [(attachPendantPathsZeroZeroIso (⊥ : SimpleGraph Unit) ()).det_distanceMatrix_eq R]
    exact Matrix.det_eq_zero_of_row_eq_zero () fun j ↦ by simp
  have hx1 : (((⊥ : SimpleGraph Unit).attachPendantPaths () 1 0).distanceMatrix R).det = -1 := by
    rw [det_distanceMatrix_attachPendantPaths_one_eq hbot () R]
    have hbotM : (⊥ : SimpleGraph Unit).distanceMatrix R = 0 := by ext _ _; simp
    let e : Unit ⊕ Unit ≃ Fin 2 :=
      { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        invFun := fun i ↦ if i = 0 then .inl () else .inr ()
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [hbotM, ← Matrix.det_reindex_self e]; simp [Matrix.det_fin_two, e]
  have hx2 : (((⊥ : SimpleGraph Unit).attachPendantPaths () 2 0).distanceMatrix R).det = 4 := by
    rw [det_distanceMatrix_attachPendantPaths_add_two hbot () 0 R, hx1, hx0]; ring
  induction k using Nat.twoStepInduction with
  | zero => simpa using hx1
  | one => rw [hx2]; ring
  | more j ih0 ih1 =>
    rw [show j + 2 + 1 = (j + 1) + 2 by omega,
      det_distanceMatrix_attachPendantPaths_add_two hbot () (j + 1) R, ih1, ih0]
    push_cast; ring

/-- **Graham–Pollack formula for paths**: for `n ≥ 1`,
`det D(P_n) = (-1) ^ (n - 1) * (n - 1) * 2 ^ (n - 2)` over any commutative ring `R`. -/
theorem det_distanceMatrix_pathGraph {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    ((pathGraph n).distanceMatrix R).det =
      (-1 : R) ^ (n - 1) * ((n : R) - 1) * (2 : R) ^ (n - 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · have hzero : (pathGraph 1).distanceMatrix R = 0 := by
      ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
    simp [hzero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [(pathGraphAttachPendantIso (k + 1)).det_distanceMatrix_eq R,
      det_distanceMatrix_bot_attachPendantPaths_succ k R,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show (-2 : R) ^ k = (-1 : R) ^ k * (2 : R) ^ k by
        rw [show (-2 : R) = (-1 : R) * 2 by ring, mul_pow], pow_succ]
    push_cast; ring

/-- **Graham–Pollack theorem for trees**: for any finite tree `T` on `V`,
`det D(T) = (-1) ^ (|V| - 1) * (|V| - 1) * 2 ^ (|V| - 2)` over any commutative ring `R`. -/
theorem det_distanceMatrix_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (-1 : R) ^ (Fintype.card V - 1) *
      ((Fintype.card V : R) - 1) * (2 : R) ^ (Fintype.card V - 2) := by
  classical
  have hbot : (⊥ : SimpleGraph Unit).Connected := Connected.mk fun _ _ ↦ .refl _
  let e : (⊥ : SimpleGraph Unit) ↪g G :=
    ⟨⟨fun _ ↦ hT.connected.nonempty.some, fun _ _ _ ↦ rfl⟩, by simp⟩
  have hbot0 : (⊥ : SimpleGraph Unit).edgeFinset = ∅ := by
    ext x; induction x using Sym2.ind with | _ a b => simp
  have hEdge : G.edgeFinset.card + Fintype.card Unit =
      (⊥ : SimpleGraph Unit).edgeFinset.card + Fintype.card V := by
    rw [hbot0, Finset.card_empty, Fintype.card_unit, zero_add, hT.card_edgeFinset]
  have h1 := det_distanceMatrix_eq_attachPendantPaths_of_embedding hT.connected hbot e
    (by convert hEdge) () R
  have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [show Fintype.card V - Fintype.card Unit = m by simp [hm]] at h1
  rw [h1, ← (pathGraphAttachPendantIso m).det_distanceMatrix_eq R, ← hm]
  exact det_distanceMatrix_pathGraph hpos R

end GrahamPollack

/-! ### 3. Even-Cycle and Pendant-Even-Cycle Distance Determinants -/

section EvenCycles

private lemma connected_cycleGraph' {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma dist_cycleGraph_of_le {n : ℕ} {u v : Fin n} (h : u.val ≤ v.val) :
    (cycleGraph n).dist u v = min (v.val - u.val) (n - (v.val - u.val)) := by
  have : NeZero n := u.neZero
  have hvu : (v - u).val = v.val - u.val := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr h)
  rw [dist_cycleGraph_eq_min, min_comm, hvu]
  rcases eq_or_lt_of_le h with heq | hlt
  · obtain rfl : u = v := Fin.ext heq; simp
  · have hne : v - u ≠ 0 := fun h0 ↦ by
      have := congrArg Fin.val h0; rw [hvu] at this; simp at this; omega
    rw [show (u - v).val = n - (v.val - u.val) by
      rw [show u - v = -(v - u) by abel, Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        hvu]]

private lemma dist_cycleGraph_add_antipodal {k : ℕ} (hk : 2 ≤ k) (a y : Fin (2 * k)) :
    (cycleGraph (2 * k)).dist a y + (cycleGraph (2 * k)).dist (a + ⟨k, by omega⟩) y = k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hdist : ∀ u v : Fin (2 * k), (cycleGraph (2 * k)).dist u v =
      if u.val ≤ v.val then min (v.val - u.val) (2 * k - (v.val - u.val))
      else min (u.val - v.val) (2 * k - (u.val - v.val)) := fun u v ↦ by
    split_ifs with h
    · exact dist_cycleGraph_of_le h
    · rw [SimpleGraph.dist_comm]; exact dist_cycleGraph_of_le (Nat.le_of_not_le h)
  have hadd : (a + ⟨k, by omega⟩ : Fin (2 * k)).val =
      if a.val < k then a.val + k else a.val - k := by
    rw [Fin.val_add]; dsimp only; have ha := a.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * k ≤ a.val + k),
        Nat.mod_eq_of_lt (by omega : a.val + k - 2 * k < 2 * k)]
      omega
  rw [hdist a y, hdist (a + ⟨k, by omega⟩) y, hadd]
  have := a.isLt; have := y.isLt
  split_ifs <;> omega

/-- Distance-matrix determinant of a pendant path attached to an even cycle `cycleGraph (2 * k)`
(`k ≥ 2`) vanishes over every commutative ring `R`. -/
theorem det_distanceMatrix_cycleGraph_attachPendantPaths_even {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (R : Type*) [CommRing R] :
    (((cycleGraph (2 * k)).attachPendantPaths ⟨0, by omega⟩ n 0).distanceMatrix R).det = 0 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hC : (cycleGraph (2 * k)).Connected := connected_cycleGraph' (by omega)
  let i₀ : Fin (2 * k) ⊕ Fin n ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let i₁ : Fin (2 * k) ⊕ Fin n ⊕ Fin 0 := .inl ⟨1, by omega⟩
  let i₂ : Fin (2 * k) ⊕ Fin n ⊕ Fin 0 := .inl ⟨k, by omega⟩
  let i₃ : Fin (2 * k) ⊕ Fin n ⊕ Fin 0 := .inl ⟨k + 1, by omega⟩
  have h₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val (Sum.inl.inj h); simp at this
  have h₀₂ : i₀ ≠ i₂ := by
    intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega
  have h₀₃ : i₀ ≠ i₃ := by intro h; have := congrArg Fin.val (Sum.inl.inj h); simp at this
  refine det_eq_zero_of_four_rows_relation _ h₀₁ h₀₂ h₀₃ fun j ↦ ?_
  have hk0 : (⟨0, by omega⟩ + ⟨k, by omega⟩ : Fin (2 * k)) = ⟨k, by omega⟩ := by
    ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : k < 2 * k)]
  have hk1 : (⟨1, by omega⟩ + ⟨k, by omega⟩ : Fin (2 * k)) = ⟨k + 1, by omega⟩ := by
    ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 + k < 2 * k)]; omega
  rcases j with y | r | s
  · simp only [i₀, i₁, i₂, i₃, distanceMatrix_apply, hC.dist_attachPendantPaths_inl_inl]
    have ha := dist_cycleGraph_add_antipodal hk ⟨0, by omega⟩ y
    have hb := dist_cycleGraph_add_antipodal hk ⟨1, by omega⟩ y
    rw [hk0] at ha; rw [hk1] at hb
    simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) (ha.trans hb.symm)
  · simp only [i₀, i₁, i₂, i₃, distanceMatrix_apply, hC.dist_attachPendantPaths_inl_inr_inl]
    have ha := dist_cycleGraph_add_antipodal hk ⟨0, by omega⟩ ⟨0, by omega⟩
    have hb := dist_cycleGraph_add_antipodal hk ⟨1, by omega⟩ ⟨0, by omega⟩
    rw [hk0] at ha; rw [hk1] at hb
    have hnat : (cycleGraph (2 * k)).dist ⟨0, by omega⟩ ⟨0, by omega⟩ + r.val + 1 +
        ((cycleGraph (2 * k)).dist ⟨k, by omega⟩ ⟨0, by omega⟩ + r.val + 1) =
        (cycleGraph (2 * k)).dist ⟨1, by omega⟩ ⟨0, by omega⟩ + r.val + 1 +
        ((cycleGraph (2 * k)).dist ⟨k + 1, by omega⟩ ⟨0, by omega⟩ + r.val + 1) := by omega
    simpa only [Nat.cast_add, add_assoc] using congrArg (Nat.cast : ℕ → R) hnat
  · exact Fin.elim0 s

/-- Distance-matrix determinant of an even cycle `cycleGraph (2 * k)` (`k ≥ 2`) is `0` over
every commutative ring `R`. -/
theorem det_distanceMatrix_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] :
    ((cycleGraph (2 * k)).distanceMatrix R).det = 0 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [← (attachPendantPathsZeroZeroIso (cycleGraph (2 * k)) ⟨0, by omega⟩).det_distanceMatrix_eq R]
  exact det_distanceMatrix_cycleGraph_attachPendantPaths_even hk 0 R

end EvenCycles

/-! ### 4. Odd-Cycle and Pendant-Odd-Cycle Distance Determinants -/

section OddCycles

private def oddCycleEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) where
  toFun
  | .inl _ => 0 | .inr (.inl i) => ⟨i.val + 1, by omega⟩
  | .inr (.inr j) => ⟨k + 1 + j.val, by omega⟩
  invFun x := if h0 : x.val = 0 then .inl ()
    else if h1 : x.val ≤ k then .inr (.inl ⟨x.val - 1, by omega⟩)
    else .inr (.inr ⟨x.val - k - 1, by omega⟩)
  left_inv := by
    rintro (_ | i | j)
    · simp
    · simp [show i.val + 1 ≤ k by omega]
    · dsimp only; split_ifs <;> first | omega | (congr 2; ext; dsimp only; omega)
  right_inv := by rintro ⟨x, hx⟩; dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma dist_cycleGraph_odd_zero_left (k : ℕ) (i : Fin k) :
    (cycleGraph (2 * k + 1)).dist 0 ⟨i.val + 1, by omega⟩ = i.val + 1 := by
  rw [dist_cycleGraph_of_le (Nat.zero_le _)]; simp; omega

private lemma dist_cycleGraph_odd_zero_right (k : ℕ) (j : Fin k) :
    (cycleGraph (2 * k + 1)).dist 0 ⟨k + 1 + j.val, by omega⟩ = k - j.val := by
  rw [dist_cycleGraph_of_le (Nat.zero_le _)]; simp; omega

private lemma dist_cycleGraph_odd_left_left (k : ℕ) (i₁ i₂ : Fin k) :
    (cycleGraph (2 * k + 1)).dist ⟨i₁.val + 1, by omega⟩ ⟨i₂.val + 1, by omega⟩ =
      ((i₁.val : ℤ) - i₂.val).natAbs := by
  rcases le_total i₁.val i₂.val with h | h
  · rw [dist_cycleGraph_of_le (by dsimp; omega)]; dsimp; omega
  · rw [SimpleGraph.dist_comm, dist_cycleGraph_of_le (by dsimp; omega)]; dsimp; omega

private lemma dist_cycleGraph_odd_right_right (k : ℕ) (j₁ j₂ : Fin k) :
    (cycleGraph (2 * k + 1)).dist ⟨k + 1 + j₁.val, by omega⟩ ⟨k + 1 + j₂.val, by omega⟩ =
      ((j₁.val : ℤ) - j₂.val).natAbs := by
  rcases le_total j₁.val j₂.val with h | h
  · rw [dist_cycleGraph_of_le (by dsimp; omega)]; dsimp; omega
  · rw [SimpleGraph.dist_comm, dist_cycleGraph_of_le (by dsimp; omega)]; dsimp; omega

private lemma dist_cycleGraph_odd_left_right (k : ℕ) (i j : Fin k) :
    (cycleGraph (2 * k + 1)).dist ⟨i.val + 1, by omega⟩ ⟨k + 1 + j.val, by omega⟩ =
      if j.val ≤ i.val then k + j.val - i.val else k + 1 + i.val - j.val := by
  rw [dist_cycleGraph_of_le (by dsimp; omega)]; dsimp; split_ifs <;> omega

private noncomputable def oddCycleD1 (k : ℕ) : Fin k ⊕ Fin k → ℚ
  | .inl i => (i.val + 1 : ℚ) | .inr j => ((k - j.val : ℕ) : ℚ)

private noncomputable def oddCycleDp (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
  Matrix.of fun
    | .inl i₁, .inl i₂ => -2 * (min (i₁.val : ℚ) i₂.val + 1)
    | .inr j₁, .inr j₂ => -2 * ((k - max j₁.val j₂.val : ℕ) : ℚ)
    | .inl i, .inr j => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0
    | .inr j, .inl i => if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0

private lemma dist_oddCycleEquiv_zero (k : ℕ) (x : Fin k ⊕ Fin k) :
    ((cycleGraph (2 * k + 1)).dist 0 (oddCycleEquiv k (.inr x)) : ℚ) = oddCycleD1 k x := by
  rcases x with i | j
  · dsimp [oddCycleEquiv, oddCycleD1]; rw [dist_cycleGraph_odd_zero_left]; push_cast; rfl
  · dsimp [oddCycleEquiv, oddCycleD1]; rw [dist_cycleGraph_odd_zero_right]

private lemma oddCycleDp_eq_sub (k : ℕ) (x y : Fin k ⊕ Fin k) :
    oddCycleDp k x y =
      ((cycleGraph (2 * k + 1)).dist (oddCycleEquiv k (.inr x))
        (oddCycleEquiv k (.inr y)) : ℚ) - oddCycleD1 k x - oddCycleD1 k y := by
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;>
    simp only [oddCycleDp, oddCycleEquiv, oddCycleD1, Matrix.of_apply, Equiv.coe_fn_mk]
  · rw [dist_cycleGraph_odd_left_left]
    rcases le_total i₁.val i₂.val with h | h
    · rw [min_eq_left (by exact_mod_cast h),
        show ((i₁.val : ℤ) - i₂.val).natAbs = i₂.val - i₁.val by omega, Nat.cast_sub h]; ring
    · rw [min_eq_right (by exact_mod_cast h),
        show ((i₁.val : ℤ) - i₂.val).natAbs = i₁.val - i₂.val by omega, Nat.cast_sub h]; ring
  · rw [dist_cycleGraph_odd_left_right]; split_ifs with h
    · rw [Nat.cast_sub (by omega : i₁.val ≤ k + j₂.val),
        Nat.cast_sub (by omega : j₂.val ≤ k), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega : j₂.val ≤ k + 1 + i₁.val),
        Nat.cast_sub (by omega : j₂.val ≤ k)]; push_cast; ring
  · rw [SimpleGraph.dist_comm, dist_cycleGraph_odd_left_right]; split_ifs with h
    · rw [Nat.cast_sub (by omega : i₂.val ≤ k + j₁.val),
        Nat.cast_sub (by omega : j₁.val ≤ k), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega : j₁.val ≤ k + 1 + i₂.val),
        Nat.cast_sub (by omega : j₁.val ≤ k)]; push_cast; ring
  · rw [dist_cycleGraph_odd_right_right]
    rcases le_total j₁.val j₂.val with h | h
    · rw [max_eq_right h, Nat.cast_sub (by omega : j₂.val ≤ k),
        Nat.cast_sub (by omega : j₁.val ≤ k),
        show ((j₁.val : ℤ) - j₂.val).natAbs = j₂.val - j₁.val by omega, Nat.cast_sub h]; ring
    · rw [max_eq_left h, Nat.cast_sub (by omega : j₁.val ≤ k),
        Nat.cast_sub (by omega : j₂.val ≤ k),
        show ((j₁.val : ℤ) - j₂.val).natAbs = j₁.val - j₂.val by omega, Nat.cast_sub h]; ring

private lemma oddCycle_reduce_dp (k : ℕ) :
    (((cycleGraph (2 * k + 1)).distanceMatrix ℚ).reindex
      (oddCycleEquiv k).symm (oddCycleEquiv k).symm).det =
      (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ x ↦ oddCycleD1 k x) (Matrix.of fun x _ ↦ oddCycleD1 k x)
        (oddCycleDp k)).det := by
  let M : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℚ :=
    ((cycleGraph (2 * k + 1)).distanceMatrix ℚ).reindex
      (oddCycleEquiv k).symm (oddCycleEquiv k).symm
  let P : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℚ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1
  have hP : P.det = 1 := by dsimp only [P]; simp
  rw [show M.det = (P * M * Pᵀ).det by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one]]
  congr 1
  have hM_blocks : M = Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
      (Matrix.of fun _ x ↦ oddCycleD1 k x) (Matrix.of fun x _ ↦ oddCycleD1 k x)
      (Matrix.of fun x y ↦ ((cycleGraph (2 * k + 1)).dist
        (oddCycleEquiv k (.inr x)) (oddCycleEquiv k (.inr y)) : ℚ)) := by
    ext (_ | x₁) (_ | x₂)
    · dsimp [M, oddCycleEquiv]; simp
    · dsimp [M, oddCycleEquiv]; exact dist_oddCycleEquiv_zero k x₂
    · dsimp [M, oddCycleEquiv]; rw [SimpleGraph.dist_comm]; exact dist_oddCycleEquiv_zero k x₁
    · rfl
  have hPt : Pᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) (Matrix.of fun _ _ ↦ -1) 0 1 := by
    ext (_ | _) (_ | _) <;> simp [P, eq_comm, Matrix.one_apply]
  dsimp only [P]
  rw [hM_blocks, hPt, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
  congr 1
  · ext _ x; simp
  · ext x _; simp
  · ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.of_apply, Matrix.zero_apply, neg_mul, one_mul]
    rw [oddCycleDp_eq_sub]; ring

private noncomputable def oddCycleS (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i m ↦ if m.val ≤ i.val then 1 else 0

private noncomputable def oddCycleSRev (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun j n ↦ if j.val ≤ n.val then 1 else 0

private noncomputable def oddCycleB (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun m n ↦ -(if m = n then 1 else 0) - (if m.val = n.val + 1 then 1 else 0)

private lemma oddCycleS_det (k : ℕ) : (oddCycleS k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
    simp only [oddCycleS, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]
    exact fun h ↦ absurd (OrderDual.toDual_lt_toDual.mp hij) (Nat.not_lt.mpr h)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [oddCycleS]

private lemma oddCycleSRev_det (k : ℕ) : (oddCycleSRev k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
    simp only [oddCycleSRev, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]
    exact fun h ↦ absurd hij (Nat.not_lt.mpr h)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [oddCycleSRev]

private lemma sum_fin_ite_Ico (k a c : ℕ) :
    (∑ m : Fin k, if a ≤ m.val ∧ m.val < c then (1 : ℚ) else 0) = ((min c k - a : ℕ) : ℚ) := by
  rw [Finset.sum_boole]
  have hcard := congrArg Finset.card (show (Finset.univ.filter fun m : Fin k ↦
      a ≤ m.val ∧ m.val < c).image Fin.val = Finset.Ico a (min c k) by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico, lt_min_iff]
    exact ⟨fun ⟨m, hm, hmx⟩ ↦ hmx ▸ ⟨hm.1, hm.2, m.isLt⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨x, h3⟩, ⟨h1, h2⟩, rfl⟩⟩)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
  exact_mod_cast hcard

private lemma sum_fin_ite_succ {k : ℕ} (j : Fin k) (f : Fin k → ℚ) :
    (∑ m : Fin k, (if m.val = j.val + 1 then (1 : ℚ) else 0) * f m) =
      if h : j.val + 1 < k then f ⟨j.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
    · simp
    · intro m _ hm; simp [show m.val ≠ j.val + 1 from fun h' ↦ hm (Fin.ext h')]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show m.val ≠ j.val + 1 from fun h' ↦ h (h' ▸ m.isLt)]

private lemma sum_fin_ite_pred {k : ℕ} (j : Fin k) (f : Fin k → ℚ) :
    (∑ m : Fin k, (if m.val + 1 = j.val then (1 : ℚ) else 0) * f m) =
      if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · simp [show j.val - 1 + 1 = j.val by omega]
    · intro m _ hm; have := Fin.ext_iff.ne.mp hm; dsimp at this
      simp [show m.val + 1 ≠ j.val by omega]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun m _ ↦ by simp [show m.val + 1 ≠ j.val by omega]

private lemma oddCycle_diagS_congr (k : ℕ) :
    let T_S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
      Matrix.fromBlocks (oddCycleS k) 0 0 (oddCycleSRev k)
    let A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
      Matrix.fromBlocks ((-2 : ℚ) • 1) (oddCycleB k) (oddCycleB k)ᵀ ((-2 : ℚ) • 1)
    T_S * A * T_Sᵀ = oddCycleDp k ∧ T_S *ᵥ (fun _ ↦ 1) = oddCycleD1 k := by
  intro T_S A
  have h11 : oddCycleS k * ((-2 : ℚ) • 1) * (oddCycleS k)ᵀ =
      Matrix.of fun i₁ i₂ : Fin k ↦ -2 * (min (i₁.val : ℚ) i₂.val + 1) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext i₁ i₂
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      oddCycleS, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ show (if m.val ≤ i₁.val then (1 : ℚ) else 0) *
        (if m.val ≤ i₂.val then 1 else 0) =
        if 0 ≤ m.val ∧ m.val < min i₁.val i₂.val + 1 then (1 : ℚ) else 0 by
      by_cases h1 : m.val ≤ i₁.val <;> by_cases h2 : m.val ≤ i₂.val <;> simp [h1, h2, le_min_iff],
      sum_fin_ite_Ico, Nat.min_eq_left (by omega : min i₁.val i₂.val + 1 ≤ k)]
    rcases le_total i₁.val i₂.val with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]; push_cast; ring
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]; push_cast; ring
  have h22 : oddCycleSRev k * ((-2 : ℚ) • 1) * (oddCycleSRev k)ᵀ =
      Matrix.of fun j₁ j₂ : Fin k ↦ -2 * ((k - max j₁.val j₂.val : ℕ) : ℚ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext j₁ j₂
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      oddCycleSRev, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ show (if j₁.val ≤ m.val then (1 : ℚ) else 0) *
        (if j₂.val ≤ m.val then 1 else 0) =
        if max j₁.val j₂.val ≤ m.val ∧ m.val < k then (1 : ℚ) else 0 by
      by_cases h1 : j₁.val ≤ m.val <;> by_cases h2 : j₂.val ≤ m.val <;>
        simp [h1, h2, m.isLt, max_le_iff], sum_fin_ite_Ico, min_self]
  have hSB : oddCycleS k * oddCycleB k = Matrix.of fun i x : Fin k ↦
      -(if x.val ≤ i.val then (1 : ℚ) else 0) - (if x.val + 1 ≤ i.val then 1 else 0) := by
    ext i x
    simp only [Matrix.mul_apply, oddCycleS, oddCycleB, Matrix.of_apply, mul_sub, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have s1 : (∑ m : Fin k, (if m.val ≤ i.val then (1 : ℚ) else 0) *
        if m = x then 1 else 0) = if x.val ≤ i.val then 1 else 0 := by simp
    have s2 : (∑ m : Fin k, (if m.val ≤ i.val then (1 : ℚ) else 0) *
        if m.val = x.val + 1 then 1 else 0) = if x.val + 1 ≤ i.val then 1 else 0 := by
      simp_rw [mul_comm (if _ ≤ _ then (1 : ℚ) else 0) _]
      rw [sum_fin_ite_succ]; split_ifs with h1 h2 h2 <;> first | rfl | omega
    rw [s1, s2]
  have h12 : oddCycleS k * oddCycleB k * (oddCycleSRev k)ᵀ = Matrix.of fun i j : Fin k ↦
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0 := by
    ext i j; rw [hSB]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, oddCycleSRev,
      sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have s1 : (∑ x : Fin k, (if x.val ≤ i.val then (1 : ℚ) else 0) *
        if j.val ≤ x.val then 1 else 0) = ((min (i.val + 1) k - j.val : ℕ) : ℚ) := by
      rw [← sum_fin_ite_Ico]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp <;> omega
    have s2 : (∑ x : Fin k, (if x.val + 1 ≤ i.val then (1 : ℚ) else 0) *
        if j.val ≤ x.val then 1 else 0) = ((min i.val k - j.val : ℕ) : ℚ) := by
      rw [← sum_fin_ite_Ico]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp <;> omega
    rw [s1, s2, Nat.min_eq_left (by omega : i.val + 1 ≤ k), Nat.min_eq_left i.isLt.le]
    split_ifs with h
    · rw [Nat.cast_sub (by omega : j.val ≤ i.val + 1), Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; norm_num
  have h21 : oddCycleSRev k * (oddCycleB k)ᵀ * (oddCycleS k)ᵀ = Matrix.of fun j i : Fin k ↦
      if j.val ≤ i.val then -(2 * ((i.val - j.val : ℕ) : ℚ) + 1) else 0 := by
    have ht := congrArg Matrix.transpose h12
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at ht
    rw [ht]; rfl
  refine ⟨?_, ?_⟩
  · dsimp only [T_S, A]
    rw [show T_Sᵀ = Matrix.fromBlocks (oddCycleS k)ᵀ 0 0 (oddCycleSRev k)ᵀ by
      dsimp only [T_S]; rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero],
      Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, h11, h12, h21, h22]
    ext (i₁ | j₁) (i₂ | j₂) <;> rfl
  · ext (i | j)
    · simp only [T_S, Matrix.mulVec, dotProduct, oddCycleS, oddCycleD1, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_one, add_zero,
        Fintype.sum_sum_type, Finset.sum_const_zero, Matrix.of_apply]
      have h := sum_fin_ite_Ico k 0 (i.val + 1)
      rw [Nat.min_eq_left i.isLt, Nat.sub_zero] at h; simpa [Nat.lt_succ_iff] using h
    · simp only [T_S, Matrix.mulVec, dotProduct, oddCycleSRev, oddCycleD1,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_one,
        zero_add, Fintype.sum_sum_type, Finset.sum_const_zero, Matrix.of_apply]
      have h := sum_fin_ite_Ico k j.val k
      rw [min_self] at h; simpa [Fin.isLt] using h

private noncomputable def oddCycleCk (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.tridiagonalMatrix (fun _ ↦ (1 / 2 : ℚ))
    (fun j ↦ if j + 1 = k then (-3 / 2 : ℚ) else -1) (fun _ ↦ (1 / 2 : ℚ)) k

private lemma oddCycle_schur_C (k : ℕ) :
    ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) + (1 / 2 : ℚ) • ((oddCycleB k)ᵀ * oddCycleB k) =
      oddCycleCk k := by
  ext j₁ j₂
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, oddCycleCk, Matrix.tridiagonalMatrix_apply]
  have hprod : (∑ m : Fin k, oddCycleB k m j₁ * oddCycleB k m j₂) =
      -oddCycleB k j₁ j₂ -
        (if h : j₁.val + 1 < k then oddCycleB k ⟨j₁.val + 1, h⟩ j₂ else 0) := by
    rw [Finset.sum_congr rfl fun m _ ↦ show oddCycleB k m j₁ * oddCycleB k m j₂ =
        -((if m = j₁ then (1 : ℚ) else 0) * oddCycleB k m j₂) -
        ((if m.val = j₁.val + 1 then (1 : ℚ) else 0) * oddCycleB k m j₂) by
          simp only [oddCycleB, Matrix.of_apply]; ring,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_fin_ite_succ]; simp
  rw [hprod]; simp only [oddCycleB, Matrix.of_apply]
  by_cases heq : j₁ = j₂
  · subst heq
    by_cases hlt : j₁.val + 1 < k
    · have hne1 : (⟨j₁.val + 1, hlt⟩ : Fin k) ≠ j₁ := Fin.ext_iff.ne.mpr (by simp)
      simp [hlt, show j₁.val + 1 ≠ k by omega, hne1]; norm_num
    · have hlast : j₁.val + 1 = k := by have := j₁.isLt; omega
      simp [hlast, show j₁.val ≠ k by omega]; norm_num
  · have hne : j₁.val ≠ j₂.val := Fin.val_injective.ne heq
    by_cases h12 : j₁.val + 1 = j₂.val
    · have hlt : j₁.val + 1 < k := h12 ▸ j₂.isLt
      simp [heq, hne, h12, show j₁.val ≠ j₂.val + 1 by omega]
    · by_cases hlt : j₁.val + 1 < k
      · have hmk : (⟨j₁.val + 1, hlt⟩ : Fin k) ≠ j₂ := Fin.ext_iff.ne.mpr (by dsimp; omega)
        by_cases h21 : j₂.val + 1 = j₁.val <;> simp [heq, hne, h12, h21, hlt, hmk]
      · by_cases h21 : j₂.val + 1 = j₁.val <;> simp [heq, hne, h12, h21, hlt]

private lemma oddCycle_schur_F (k : ℕ) (j : Fin k) :
    (1 : ℚ) + (1 / 2 : ℚ) * ∑ m : Fin k, oddCycleB k m j =
      if j.val + 1 = k then (1 / 2 : ℚ) else 0 := by
  have hsum : (∑ m : Fin k, oddCycleB k m j) = -(if j.val + 1 < k then (2 : ℚ) else 1) := by
    simp only [oddCycleB, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs := sum_fin_ite_succ j (fun _ ↦ (1 : ℚ)); simp only [mul_one] at hs
    rw [hs]; split_ifs <;> norm_num
  rw [hsum]
  by_cases h : j.val + 1 = k
  · simp [h]; norm_num
  · simp [h, show j.val + 1 < k by have := j.isLt; omega]

private lemma det_tridiag_neg_one (m : ℕ) :
    (Matrix.tridiagonalMatrix (fun _ ↦ (1 / 2 : ℚ)) (fun _ ↦ (-1 : ℚ))
      (fun _ ↦ (1 / 2 : ℚ)) m).det =
      (-1 : ℚ) ^ m * ((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ m := by
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun t ↦ (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ) / (2 : ℚ) ^ t)
    (by simp) (fun _ ↦ by norm_num) fun j _ ↦ ?_
  rw [pow_succ, pow_succ, pow_succ, pow_succ]; push_cast; field_simp; ring

private lemma det_oddCycleCk (k : ℕ) :
    (oddCycleCk k).det = (-1 : ℚ) ^ k * ((2 * k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
  rcases k with _ | _ | m
  · simp [oddCycleCk]
  · simp [oddCycleCk]
  · rw [oddCycleCk, Matrix.det_tridiagonalMatrix_add_two]
    have hsub : ∀ r ≤ m + 1, Matrix.tridiagonalMatrix (fun _ ↦ (1 / 2 : ℚ))
        (fun j ↦ if j + 1 = m + 2 then (-3 / 2 : ℚ) else -1) (fun _ ↦ (1 / 2 : ℚ)) r =
        Matrix.tridiagonalMatrix (fun _ ↦ (1 / 2 : ℚ)) (fun _ ↦ (-1 : ℚ))
          (fun _ ↦ (1 / 2 : ℚ)) r := fun r hr ↦ by
      ext i j; simp only [Matrix.tridiagonalMatrix_apply]
      split_ifs with h1 h2 <;> first | rfl | (have := i.isLt; omega)
    rw [show (if (m + 1) + 1 = m + 2 then (-3 / 2 : ℚ) else -1) = -3 / 2 by simp,
      hsub (m + 1) le_rfl, hsub m (Nat.le_succ m),
      det_tridiag_neg_one (m + 1), det_tridiag_neg_one m,
      show m + 2 = (m + 1) + 1 by rfl, pow_succ, pow_succ]
    push_cast; field_simp; ring

private lemma oddCycleCk_mulVec_w {k : ℕ} (hk : 1 ≤ k) :
    let w : Fin k → ℚ := fun j ↦ -((j.val + 1 : ℕ) : ℚ) / (2 * k + 1)
    (oddCycleCk k) *ᵥ w = fun j ↦ if j.val + 1 = k then (1 / 2 : ℚ) else 0 := by
  intro w; ext j
  simp only [Matrix.mulVec, dotProduct, oddCycleCk, Matrix.tridiagonalMatrix_apply, w]
  have hsplit : ∀ x : Fin k,
      (if j.val = x.val then (if j.val + 1 = k then (-3 / 2 : ℚ) else -1)
       else if j.val + 1 = x.val then 1 / 2
       else if j.val = x.val + 1 then 1 / 2 else 0) * (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1)) =
      (if x = j then (if j.val + 1 = k then (-3 / 2 : ℚ) else -1) else 0) *
        (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1)) +
      (if x.val = j.val + 1 then (1 : ℚ) else 0) *
        ((1 / 2 : ℚ) * (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1))) +
      (if x.val + 1 = j.val then (1 : ℚ) else 0) *
        ((1 / 2 : ℚ) * (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1))) := fun x ↦ by
    by_cases h1 : x = j
    · subst x; simp
    · have h1v : j.val ≠ x.val := fun h ↦ h1 (Fin.ext h.symm)
      split_ifs <;> first | omega | ring
  have s0 : (∑ x : Fin k, (if x = j then (if j.val + 1 = k then (-3 / 2 : ℚ) else -1) else 0) *
      (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1))) =
      (if j.val + 1 = k then (-3 / 2 : ℚ) else -1) * (-((j.val + 1 : ℕ) : ℚ) / (2 * k + 1)) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    s0, sum_fin_ite_succ j (fun x ↦ (1 / 2 : ℚ) * (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1))),
    sum_fin_ite_pred j (fun x ↦ (1 / 2 : ℚ) * (-((x.val + 1 : ℕ) : ℚ) / (2 * k + 1)))]
  have hne0 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have ht0 : (if j.val + 1 = k then (-3 / 2 : ℚ) else -1) * (-((j.val + 1 : ℕ) : ℚ) / (2 * k + 1)) =
      if j.val + 1 = k then (3 / 2 : ℚ) * (k : ℚ) / (2 * k + 1)
      else ((j.val + 1 : ℕ) : ℚ) / (2 * k + 1) := by
    split_ifs with h1
    · rw [show ((j.val + 1 : ℕ) : ℚ) = (k : ℚ) by exact_mod_cast h1]; ring
    · ring
  have ht1 : (if h : j.val + 1 < k then
      (1 / 2 : ℚ) * (-(((⟨j.val + 1, h⟩ : Fin k).val + 1 : ℕ) : ℚ) / (2 * k + 1)) else 0) =
      if j.val + 1 = k then 0 else -((j.val + 2 : ℕ) : ℚ) / (2 * (2 * k + 1)) := by
    have hjlt := j.isLt
    split_ifs with h1 h2 <;> first | omega | rfl | (dsimp only; field_simp [hne0])
  have ht2 : (if h : 0 < j.val then
      (1 / 2 : ℚ) * (-(((⟨j.val - 1, by omega⟩ : Fin k).val + 1 : ℕ) : ℚ) / (2 * k + 1)) else 0) =
      -(j.val : ℚ) / (2 * (2 * k + 1)) := by
    split_ifs with h3
    · dsimp only; rw [Nat.sub_add_cancel h3]; field_simp [hne0]
    · simp [show j.val = 0 by omega]
  rw [ht0, ht1, ht2]
  split_ifs with h1
  · rw [show (j.val : ℚ) = (k : ℚ) - 1 by
      have : (j.val + 1 : ℚ) = (k : ℚ) := by exact_mod_cast h1
      linarith]
    field_simp [hne0]; ring
  · push_cast; field_simp [hne0]; ring

private lemma det_oddCycle_core_rat (k : ℕ) :
    ((Matrix.fromBlocks ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) (oddCycleB k)
        (oddCycleB k)ᵀ ((-2 : ℚ) • 1)).det = (2 * k + 1 : ℚ)) ∧
    ((Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ (_ : Fin k ⊕ Fin k) ↦ (1 : ℚ))
        (Matrix.of fun (_ : Fin k ⊕ Fin k) _ ↦ (1 : ℚ))
        (Matrix.fromBlocks ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) (oddCycleB k)
          (oddCycleB k)ᵀ ((-2 : ℚ) • 1))).det = (k : ℚ) * (k + 1)) := by
  have h1 : (Matrix.fromBlocks ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) (oddCycleB k)
      (oddCycleB k)ᵀ ((-2 : ℚ) • 1)).det = (2 * k + 1 : ℚ) := by
    let L : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
      Matrix.fromBlocks 1 0 ((1 / 2 : ℚ) • (oddCycleB k)ᵀ) 1
    have hdet := congrArg Matrix.det (show L * Matrix.fromBlocks
        ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) (oddCycleB k) (oddCycleB k)ᵀ ((-2 : ℚ) • 1) =
        Matrix.fromBlocks ((-2 : ℚ) • 1) (oddCycleB k) 0 (oddCycleCk k) by
      dsimp only [L]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
      congr 1
      · simp [smul_smul]
      · rw [add_comm, Matrix.smul_mul]; exact oddCycle_schur_C k)
    rw [Matrix.det_mul, show L.det = 1 by dsimp only [L]; simp, one_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, det_oddCycleCk k] at hdet
    rw [hdet, show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]
    have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast; field_simp [h2]; ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Matrix.det_eq_zero_of_row_eq_zero (.inl () : Unit ⊕ (Fin 0 ⊕ Fin 0))]
  · let e : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin k ⊕ (Unit ⊕ Fin k) :=
      { toFun
        | .inl () => .inr (.inl ()) | .inr (.inl m) => .inl m | .inr (.inr j) => .inr (.inr j)
        invFun
        | .inl m => .inr (.inl m) | .inr (.inl ()) => .inl () | .inr (.inr j) => .inr (.inr j)
        left_inv := by rintro (_ | m | j) <;> rfl
        right_inv := by rintro (m | _ | j) <;> rfl }
    rw [← Matrix.det_reindex_self e]
    let R_blk : Matrix (Fin k) (Unit ⊕ Fin k) ℚ :=
      Matrix.of fun m x ↦ match x with | .inl _ => 1 | .inr j => oddCycleB k m j
    let T_blk : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ :=
      Matrix.fromBlocks (0 : Matrix Unit Unit ℚ) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) ((-2 : ℚ) • 1)
    rw [show (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ (_ : Fin k ⊕ Fin k) ↦ (1 : ℚ))
        (Matrix.of fun (_ : Fin k ⊕ Fin k) _ ↦ (1 : ℚ))
        (Matrix.fromBlocks ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) (oddCycleB k)
          (oddCycleB k)ᵀ ((-2 : ℚ) • 1))).reindex e e =
        Matrix.fromBlocks ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) R_blk R_blkᵀ T_blk by
      ext (m₁ | _ | j₁) (m₂ | _ | j₂) <;> simp [e, R_blk, T_blk]]
    let L₁ : Matrix (Fin k ⊕ (Unit ⊕ Fin k)) (Fin k ⊕ (Unit ⊕ Fin k)) ℚ :=
      Matrix.fromBlocks 1 0 ((1 / 2 : ℚ) • R_blkᵀ) 1
    let fvec : Fin k → ℚ := fun j ↦ if j.val + 1 = k then (1 / 2 : ℚ) else 0
    let M_schur : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ :=
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (k : ℚ) / 2)
        (Matrix.of fun _ j ↦ fvec j) (Matrix.of fun j _ ↦ fvec j) (oddCycleCk k)
    have hdet₁ := congrArg Matrix.det (show L₁ * Matrix.fromBlocks
        ((-2 : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) R_blk R_blkᵀ T_blk =
        Matrix.fromBlocks ((-2 : ℚ) • 1) R_blk 0 M_schur by
      dsimp only [L₁]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
      congr 1
      · simp [smul_smul]
      · have hC_eq := oddCycle_schur_C k
        ext (_ | j₁) (_ | j₂)
        · simp [T_blk, R_blk, M_schur, Matrix.mul_apply]; ring
        · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
            smul_eq_mul, T_blk, R_blk, M_schur, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, fvec]
          simpa [Finset.mul_sum, mul_assoc, add_comm] using oddCycle_schur_F k j₂
        · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
            smul_eq_mul, T_blk, R_blk, M_schur, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, fvec]
          simpa [Finset.mul_sum, mul_assoc, add_comm] using oddCycle_schur_F k j₁
        · have he := congrFun (congrFun hC_eq j₁) j₂
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
            smul_eq_mul, T_blk, R_blk, M_schur, Matrix.fromBlocks_apply₂₂, Matrix.of_apply] at he ⊢
          simpa [Finset.mul_sum, mul_assoc, add_comm] using he)
    rw [Matrix.det_mul, show L₁.det = 1 by dsimp only [L₁]; simp, one_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hdet₁
    rw [hdet₁]
    let w : Fin k → ℚ := fun j ↦ -((j.val + 1 : ℕ) : ℚ) / (2 * k + 1)
    let V : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 (Matrix.of fun j _ ↦ -w j) 1
    have hdet₂ := congrArg Matrix.det (show M_schur * V = Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ (k : ℚ) * (k + 1) / (2 * k + 1))
        (Matrix.of fun _ j ↦ fvec j) 0 (oddCycleCk k) by
      dsimp only [M_schur, V]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
      congr 1
      · ext _ _
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
        have hdot : (∑ j : Fin k, fvec j * -w j) = (k : ℚ) / (2 * (2 * k + 1)) := by
          rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
          · simp [fvec, w, Nat.sub_add_cancel hk, Nat.cast_sub hk]; field_simp; ring
          · intro j _ hj; have := Fin.ext_iff.ne.mp hj; dsimp at this
            simp [fvec, show j.val + 1 ≠ k by omega]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hdot]
        have hne0 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hne0]; ring
      · ext j _
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, fvec, w, add_comm, sub_eq_add_neg]
          using sub_eq_zero.mpr (congrFun (oddCycleCk_mulVec_w hk) j).symm)
    rw [Matrix.det_mul, show V.det = 1 by dsimp only [V]; simp, mul_one,
      Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ (k : ℚ) * (k + 1) / (2 * k + 1)),
      Matrix.of_apply, det_oddCycleCk k] at hdet₂
    rw [hdet₂, show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow]
    have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [h2, h2k]; ring_nf; rw [mul_comm k 2, pow_mul]; norm_num

private lemma oddCycle_det_rat (k : ℕ) :
    (oddCycleDp k).det = (2 * k + 1 : ℚ) ∧
      ((cycleGraph (2 * k + 1)).distanceMatrix ℚ).det = (k : ℚ) * (k + 1) := by
  have hcongr := oddCycle_diagS_congr k
  let T_S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks (oddCycleS k) 0 0 (oddCycleSRev k)
  let A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks ((-2 : ℚ) • 1) (oddCycleB k) (oddCycleB k)ᵀ ((-2 : ℚ) • 1)
  have hTS_det : T_S.det = 1 := by
    dsimp only [T_S]; rw [Matrix.det_fromBlocks_zero₁₂, oddCycleS_det, oddCycleSRev_det, mul_one]
  have hcore := det_oddCycle_core_rat k
  refine ⟨?_, ?_⟩
  · rw [← hcongr.1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTS_det, one_mul, mul_one]
    exact hcore.1
  · rw [← Matrix.det_reindex_self (oddCycleEquiv k).symm, oddCycle_reduce_dp k]
    let Q : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℚ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 0 T_S
    have hQ_det : Q.det = 1 := by
      dsimp only [Q]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, hTS_det, mul_one]
    have hQmul : Q * Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ (_ : Fin k ⊕ Fin k) ↦ (1 : ℚ))
        (Matrix.of fun (_ : Fin k ⊕ Fin k) _ ↦ (1 : ℚ)) A * Qᵀ =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
          (Matrix.of fun _ x ↦ oddCycleD1 k x)
          (Matrix.of fun x _ ↦ oddCycleD1 k x) (oddCycleDp k) := by
      rw [show Qᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 0 T_Sᵀ by
        ext (_ | _) (_ | _) <;> rfl]
      dsimp only [Q]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
      congr 1
      · ext _ x; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hcongr.2 x
      · ext x _; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hcongr.2 x
      · exact hcongr.1
    rw [← hQmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det, one_mul, mul_one]
    exact hcore.2

private lemma det_distanceMatrix_cast {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : ℤ) (h : (G.distanceMatrix ℚ).det = (c : ℚ)) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (c : R) := by
  have hZ : (G.distanceMatrix ℤ).det = c := by
    apply Int.cast_injective (α := ℚ)
    have hd := (Int.castRingHom ℚ).map_det (G.distanceMatrix ℤ)
    rw [show (Int.castRingHom ℚ).mapMatrix (G.distanceMatrix ℤ) = G.distanceMatrix ℚ by
      ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, distanceMatrix_apply], h] at hd
    exact hd
  have hdR := (Int.castRingHom R).map_det (G.distanceMatrix ℤ)
  rw [show (Int.castRingHom R).mapMatrix (G.distanceMatrix ℤ) = G.distanceMatrix R by
    ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, distanceMatrix_apply], hZ] at hdR
  simpa using hdR.symm

/-- Distance-matrix determinant of an odd cycle `cycleGraph (2 * k + 1)` equals `k * (k + 1)`
over every commutative ring `R`. -/
theorem det_distanceMatrix_cycleGraph_attachPendantPaths_odd_zero (k : ℕ) (R : Type*)
    [CommRing R] :
    ((cycleGraph (2 * k + 1)).distanceMatrix R).det = (k : R) * (k + 1) := by
  simpa using det_distanceMatrix_cast (cycleGraph (2 * k + 1)) (k * (k + 1))
    (by rw [(oddCycle_det_rat k).2]; push_cast; ring) R

/-- Distance-matrix determinant of attaching `n + 1` pendant vertices along a path at vertex `0`
of an odd cycle `cycleGraph (2 * k + 1)`, over any commutative ring `R`. -/
theorem det_distanceMatrix_cycleGraph_attachPendantPaths_odd_succ (k n : ℕ) (R : Type*)
    [CommRing R] :
    (((cycleGraph (2 * k + 1)).attachPendantPaths 0 (n + 1) 0).distanceMatrix R).det =
      -(2 * (k : R) * (k + 1) + ((n + 1 : ℕ) : R) * (2 * k + 1)) * (-2 : R) ^ n := by
  have hC : (cycleGraph (2 * k + 1)).Connected := connected_cycleGraph' (by omega)
  have hx0 : (((cycleGraph (2 * k + 1)).attachPendantPaths 0 0 0).distanceMatrix R).det =
      (k : R) * (k + 1) := by
    rw [(attachPendantPathsZeroZeroIso (cycleGraph (2 * k + 1)) 0).det_distanceMatrix_eq R]
    exact det_distanceMatrix_cycleGraph_attachPendantPaths_odd_zero k R
  have hx1_rat : (((cycleGraph (2 * k + 1)).attachPendantPaths 0 1 0).distanceMatrix ℚ).det =
      -(2 * (k : ℚ) * (k + 1) + (2 * k + 1)) := by
    rw [det_distanceMatrix_attachPendantPaths_one_eq hC 0 ℚ]
    let e : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Empty) ≃ Unit ⊕ Fin (2 * k + 1) :=
      { toFun
        | .inl i => if i.val = 0 then .inr (oddCycleEquiv k (.inl ())) else .inl ()
        | .inr (.inl x) => .inr (oddCycleEquiv k (.inr x)) | .inr (.inr y) => Empty.elim y
        invFun
        | .inl () => .inl 1
        | .inr v => match (oddCycleEquiv k).symm v with
          | .inl () => .inl 0 | .inr x => .inr (.inl x)
        left_inv := by rintro (i | (x | y)) <;> [fin_cases i <;> simp; simp; exact Empty.elim y]
        right_inv := by
          rintro (_ | v)
          · rfl
          · have hv := (oddCycleEquiv k).apply_symm_apply v
            rw [← hv]; cases (oddCycleEquiv k).symm v <;> simp }
    rw [← Matrix.det_reindex_self e.symm]
    let M : Matrix (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Empty))
        (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Empty)) ℚ :=
      (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℚ))
        (Matrix.of fun (_ : Unit) (_ : Fin (2 * k + 1)) ↦ 1)
        (Matrix.of fun (_ : Fin (2 * k + 1)) (_ : Unit) ↦ 1)
        ((cycleGraph (2 * k + 1)).distanceMatrix ℚ)).reindex e.symm e.symm
    let K : Matrix ((Fin k ⊕ Fin k) ⊕ Empty) (Fin 2) ℚ :=
      Matrix.of fun _ i ↦ if i = 0 then -1 else 0
    let P : Matrix (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Empty))
        (Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Empty)) ℚ := Matrix.fromBlocks 1 0 K 1
    have hP : P.det = 1 := by dsimp only [P]; simp
    have hPM : P * M * Pᵀ = Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1)
        (Matrix.of fun i x ↦ if i = 0 then Sum.elim (oddCycleD1 k) Empty.elim x else 0)
        (Matrix.of fun x j ↦ if j = 0 then Sum.elim (oddCycleD1 k) Empty.elim x else 0)
        (Matrix.fromBlocks (oddCycleDp k) 0 0 (0 : Matrix Empty Empty ℚ)) := by
      have hM_eq : M = Matrix.fromBlocks
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : ℚ) else -2) else 1)
          (Matrix.of fun i x ↦ match x with
            | .inl y => if i = 0 then oddCycleD1 k y else 1 | .inr z => Empty.elim z)
          (Matrix.of fun x j ↦ match x with
            | .inl y => if j = 0 then oddCycleD1 k y else 1 | .inr z => Empty.elim z)
          (Matrix.fromBlocks
            (Matrix.of fun x y ↦ ((cycleGraph (2 * k + 1)).dist
              (oddCycleEquiv k (.inr x)) (oddCycleEquiv k (.inr y)) : ℚ))
            0 0 (0 : Matrix Empty Empty ℚ)) := by
        ext (i₁ | (x₁ | y₁)) (i₂ | (x₂ | y₂))
        all_goals try exact Empty.elim y₁
        all_goals try exact Empty.elim y₂
        · fin_cases i₁ <;> fin_cases i₂ <;> simp [M, e, oddCycleEquiv]
        · rcases i₁ with ⟨_ | _ | i₁, hi₁⟩
          · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, distanceMatrix_apply, ↓reduceIte]
            exact dist_oddCycleEquiv_zero k x₂
          · simp [M, e]
          · omega
        · rcases i₂ with ⟨_ | _ | i₂, hi₂⟩
          · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, distanceMatrix_apply, ↓reduceIte]
            rw [SimpleGraph.dist_comm]; exact dist_oddCycleEquiv_zero k x₁
          · simp [M, e]
          · omega
        · rfl
      dsimp only [P]
      rw [hM_eq, show Pᵀ = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Kᵀ 0 1 by
        ext (i | _) (j | _) <;> simp [P, eq_comm, Matrix.one_apply], Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.one_mul]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
      congr 1
      · ext i (x | z)
        · rcases i with ⟨_ | _ | i, hi⟩ <;> simp [Matrix.mul_apply, K]
        · exact Empty.elim z
      · ext (x | z) j
        · rcases j with ⟨_ | _ | j, hj⟩ <;> simp [Matrix.mul_apply, K]
        · exact Empty.elim z
      · ext (x₁ | z₁) (x₂ | z₂)
        all_goals try exact Empty.elim z₁
        all_goals try exact Empty.elim z₂
        simp [Matrix.mul_apply, K, Fin.sum_univ_two, oddCycleDp_eq_sub]; ring
    change M.det = _
    rw [show M.det = (P * M * Pᵀ).det by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one],
      hPM, det_fromBlocks_wedge_pendant]
    have hempty : (0 : Matrix Empty Empty ℚ).det = 1 := Matrix.det_isEmpty
    have hW0 : (Matrix.fromBlocks (0 : Matrix Unit Unit ℚ)
        (Matrix.of fun _ x ↦ Sum.elim (oddCycleD1 k) Empty.elim x)
        (Matrix.of fun x _ ↦ Sum.elim (oddCycleD1 k) Empty.elim x)
        (Matrix.fromBlocks (oddCycleDp k) 0 0 (0 : Matrix Empty Empty ℚ))).det =
        (k : ℚ) * (k + 1) := by
      rw [det_fromBlocks_wedge_zero, hempty, mul_one,
        Matrix.det_eq_zero_of_row_eq_zero (.inl () : Unit ⊕ Empty) (fun j ↦ by
          rcases j with _ | y
          · simp
          · exact y.elim),
        zero_mul, add_zero, ← oddCycle_reduce_dp k, Matrix.det_reindex_self]
      exact (oddCycle_det_rat k).2
    rw [hW0, (oddCycle_det_rat k).1, hempty, mul_one]; ring
  have hx1 : (((cycleGraph (2 * k + 1)).attachPendantPaths 0 1 0).distanceMatrix R).det =
      -(2 * (k : R) * (k + 1) + (2 * k + 1)) := by
    simpa using det_distanceMatrix_cast ((cycleGraph (2 * k + 1)).attachPendantPaths 0 1 0)
      (-(2 * (k : ℤ) * (k + 1) + (2 * k + 1))) (by rw [hx1_rat]; push_cast; ring) R
  have hx2 : (((cycleGraph (2 * k + 1)).attachPendantPaths 0 2 0).distanceMatrix R).det =
      -(2 * (k : R) * (k + 1) + 2 * (2 * k + 1)) * (-2 : R) := by
    rw [det_distanceMatrix_attachPendantPaths_add_two hC 0 0 R, hx1, hx0]; ring
  induction n using Nat.twoStepInduction with
  | zero => simpa using hx1
  | one => simpa using hx2
  | more j ih0 ih1 =>
    rw [show j + 2 + 1 = (j + 1) + 1 + 1 by rfl,
      det_distanceMatrix_attachPendantPaths_add_two hC 0 (j + 1) R, ih1, ih0, pow_succ, pow_succ]
    push_cast; ring

/-- **Bapat–Kirkland–Neumann formula for odd cycles with a pendant path**: over any field `K`
with `2 ≠ 0`, `det D((C_{2k+1})_{n,0}) = (k(k + 1) + n(2k + 1)/2) (-2)^n`. -/
theorem det_distanceMatrix_cycleGraph_attachPendantPaths_odd (k n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (((cycleGraph (2 * k + 1)).attachPendantPaths 0 n 0).distanceMatrix K).det =
      ((k : K) * (k + 1) + (n : K) * (2 * k + 1) / 2) * (-2 : K) ^ n := by
  cases n with
  | zero =>
    rw [(attachPendantPathsZeroZeroIso (cycleGraph (2 * k + 1)) 0).det_distanceMatrix_eq K,
      det_distanceMatrix_cycleGraph_attachPendantPaths_odd_zero k K]; simp
  | succ m =>
    rw [det_distanceMatrix_cycleGraph_attachPendantPaths_odd_succ k m K, pow_succ]
    push_cast; field_simp [h2]

end OddCycles

/-! ### 5. Bapat–Kirkland–Neumann Unicyclic Determinant Theorems and Witnesses -/

section UnicyclicAndWitnesses

private lemma IsUnicyclic.exists_cycleGraph_embedding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G)
    {m : ℕ} (hm : γ.length = m) :
    Nonempty (cycleGraph m ↪g G) := by
  classical
  subst hm
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk]
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let f : Fin c.length → V := fun i ↦ c.getVert i.val
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt) (Nat.le_sub_one_of_lt j.isLt) hij)
  have h1val : (1 : Fin c.length).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ i : Fin c.length, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 < c.length
    · simpa [f, Fin.val_add, h1val, Nat.mod_eq_of_lt hlast] using c.adj_getVert_succ i.isLt
    · have hi1 : i + 1 = 0 := by
        ext; rw [Fin.val_add, h1val]; simp [show i.val + 1 = c.length by omega]
      have hget : c.getVert c.length = c.getVert 0 := by rw [Walk.getVert_length, Walk.getVert_zero]
      simpa [f, hi1, ← hget, show i.val + 1 = c.length by omega] using c.adj_getVert_succ i.isLt
  have hconc := Walk.concat_dropLast (c.adj_penultimate hc.not_nil)
  have hlen_drop : c.dropLast.length = c.length - 1 := by
    have := congrArg Walk.length hconc; rw [Walk.length_concat] at this; omega
  have hpen_eq : c.penultimate = c.getVert (c.length - 1) := by
    rw [← c.dropLast.getVert_length, hlen_drop, Walk.getVert_dropLast (by omega)]
  have he_mem : s(c.penultimate, u) ∈ (SimpleCycle.ofWalk c hc).edges := by
    rw [SimpleCycle.mem_edges_ofWalk_iff, ← congrArg Walk.edges hconc, Walk.edges_concat]; simp
  have he_notMem_drop : ∀ e ∈ c.dropLast.edges, e ∉ ({s(c.penultimate, u)} : Set (Sym2 V)) := by
    have hnodup := hc.isTrail.edges_nodup
    rw [← congrArg Walk.edges hconc, Walk.edges_concat, List.nodup_concat] at hnodup
    exact fun e he hmem ↦ hnodup.1 (Set.mem_singleton_iff.mp hmem ▸ he)
  have hT_del : (G.deleteEdges {s(c.penultimate, u)}).IsTree := hG.deleteEdge_isTree_of_mem he_mem
  let p_del := c.dropLast.toDeleteEdges {s(c.penultimate, u)} he_notMem_drop
  have hp_del_path : p_del.IsPath :=
    Walk.IsPath.toDeleteEdges G {s(c.penultimate, u)} hc.isPath_dropLast he_notMem_drop
  have hp_map' : p_del.map (Hom.ofLE (G.deleteEdges_le _)) = c.dropLast :=
    Walk.mapLe_toDeleteEdges_eq _ _
  have hp_del_len : p_del.length = c.length - 1 := by
    rw [← Walk.length_map (Hom.ofLE (G.deleteEdges_le _)) p_del, hp_map']; exact hlen_drop
  have hp_del_getVert : ∀ k : ℕ, k < c.length → p_del.getVert k = c.getVert k := fun k hk ↦ by
    have hmap : (p_del.map (Hom.ofLE (G.deleteEdges_le _))).getVert k = p_del.getVert k :=
      Walk.getVert_map (Hom.ofLE _) p_del k
    rw [← hmap, hp_map', Walk.getVert_dropLast hk]
  refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ⟨fun hadj ↦ ?_, fun hab ↦ ?_⟩⟩⟩
  · wlog hlt : i.val < j.val generalizing i j
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · obtain rfl := Fin.ext heq.symm; exact absurd hadj (G.loopless.irrefl _)
      · exact (this hadj.symm hgt).symm
    by_cases hwrap : i.val = 0 ∧ j.val = c.length - 1
    · have hj_eq : j + 1 = 0 := by
        ext; rw [Fin.val_add, h1val, hwrap.2, Nat.sub_add_cancel (by omega : 1 ≤ c.length),
          Nat.mod_self]; rfl
      have hi_eq : i = 0 := Fin.ext hwrap.1; rw [hi_eq, ← hj_eq]
      exact (TauCeti.cycleGraph_adj_add_one hlen3 j).symm
    · have hne_edge : s(f i, f j) ≠ s(c.penultimate, u) := by
        intro heq
        have hf0 : f 0 = u := c.getVert_zero
        have hfl : f ⟨c.length - 1, by omega⟩ = c.penultimate := hpen_eq.symm
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi' := congrArg Fin.val (hinj (h1.trans hfl.symm))
          have hj' := congrArg Fin.val (hinj (h2.trans hf0.symm)); dsimp only at hi' hj'; omega
        · exact hwrap ⟨congrArg Fin.val (hinj (h1.trans hf0.symm)),
            congrArg Fin.val (hinj (h2.trans hfl.symm))⟩
      have hadj_del : (G.deleteEdges {s(c.penultimate, u)}).Adj (p_del.getVert i.val)
          (p_del.getVert j.val) := by
        rw [hp_del_getVert i.val i.isLt, hp_del_getVert j.val j.isLt]
        exact deleteEdges_adj.mpr ⟨hadj, hne_edge⟩
      have hnot : ¬ i.val + 1 < j.val := fun hgt ↦
        hT_del.isAcyclic.not_adj_getVert_of_add_one_lt hp_del_path hgt (by omega) hadj_del
      rw [show j = i + 1 by ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega]
      exact TauCeti.cycleGraph_adj_add_one hlen3 i
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · exact hadj_succ i
    · exact (hadj_succ j).symm

private lemma card_edgeFinset_cycleGraph' {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hsum := (cycleGraph (r + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (r + 3), (cycleGraph (r + 3)).degree v = 2 := fun _ ↦
    cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega

/-- **Bapat–Kirkland–Neumann vanishing theorem**: any unicyclic graph whose unique simple cycle has
even length has `det D(G) = 0` over every commutative ring `R`. -/
theorem det_distanceMatrix_isUnicyclic_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (γ : SimpleCycle G) (heven : Even γ.length) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = 0 := by
  classical
  have hlen3 : 3 ≤ γ.length := γ.three_le_length
  obtain ⟨k, hk_eq⟩ := heven; have hlen_eq : γ.length = 2 * k := by omega
  obtain ⟨e⟩ := hG.exists_cycleGraph_embedding γ hlen_eq
  have hEdge : G.edgeFinset.card + Fintype.card (Fin (2 * k)) =
      (cycleGraph (2 * k)).edgeFinset.card + Fintype.card V := by
    rw [hG.2, card_edgeFinset_cycleGraph' (by omega), Fintype.card_fin, add_comm]
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [det_distanceMatrix_eq_attachPendantPaths_of_embedding hG.1 (connected_cycleGraph' (by omega))
    e hEdge ⟨0, by omega⟩ R, Fintype.card_fin]
  exact det_distanceMatrix_cycleGraph_attachPendantPaths_even (by omega) (Fintype.card V - 2 * k) R

/-- **Bapat–Kirkland–Neumann theorem for odd-cycle unicyclic graphs**: if `G` is unicyclic with
unique simple cycle of length `2 * k + 1`, then over any field `K` with `2 ≠ 0`,
`det D(G) = (k(k + 1) + (|V| - (2k + 1))(2k + 1)/2) (-2)^{|V| - (2k + 1)}`. -/
theorem det_distanceMatrix_isUnicyclic_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (γ : SimpleCycle G) {k : ℕ} (hlen : γ.length = 2 * k + 1)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (G.distanceMatrix K).det =
      ((k : K) * (k + 1) + ((Fintype.card V - (2 * k + 1) : ℕ) : K) * (2 * k + 1) / 2) *
        (-2 : K) ^ (Fintype.card V - (2 * k + 1)) := by
  classical
  have hlen3 : 3 ≤ γ.length := γ.three_le_length
  obtain ⟨e⟩ := hG.exists_cycleGraph_embedding γ hlen
  have hEdge : G.edgeFinset.card + Fintype.card (Fin (2 * k + 1)) =
      (cycleGraph (2 * k + 1)).edgeFinset.card + Fintype.card V := by
    rw [hG.2, card_edgeFinset_cycleGraph' (by omega), Fintype.card_fin, add_comm]
  rw [det_distanceMatrix_eq_attachPendantPaths_of_embedding hG.1 (connected_cycleGraph' (by omega))
    e hEdge 0 K, Fintype.card_fin]
  exact det_distanceMatrix_cycleGraph_attachPendantPaths_odd k (Fintype.card V - (2 * k + 1)) h2

/-- Concrete Graham–Pollack witness on `pathGraph 4` over `ℤ`: `det D(P_4) = -12`. -/
theorem det_distanceMatrix_pathGraph_four : ((pathGraph 4).distanceMatrix ℤ).det = -12 := by
  rw [det_distanceMatrix_pathGraph (by decide) ℤ]; norm_num

/-- Concrete Bapat–Kirkland–Neumann witness on `cycleGraph 3` over `ℤ`: `det D(C_3) = 2`. -/
theorem det_distanceMatrix_cycleGraph_three : ((cycleGraph 3).distanceMatrix ℤ).det = 2 := by
  rw [det_distanceMatrix_cycleGraph_attachPendantPaths_odd_zero 1 ℤ]; norm_num

/-- Concrete even-cycle witness on `cycleGraph 4` over `ℤ`: `det D(C_4) = 0`. -/
theorem det_distanceMatrix_cycleGraph_four : ((cycleGraph 4).distanceMatrix ℤ).det = 0 :=
  det_distanceMatrix_cycleGraph_even (k := 2) (by decide) ℤ

/-- Negative witness showing `Connected` is essential in
`det_distanceMatrix_attachPendantPaths_one_indep`: on the disconnected graph `K₁ ⊕g K₂`,
attaching one pendant vertex at `.inl 0` yields determinant `1` whereas attaching at `.inr 0`
yields determinant `0`. -/
theorem not_det_distanceMatrix_attachPendantPaths_indep_disconnected :
    let G := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))
    ((G.attachPendantPaths (.inl 0) 1 0).distanceMatrix ℤ).det ≠
      ((G.attachPendantPaths (.inr 0) 1 0).distanceMatrix ℤ).det := by
  intro G
  let G₁ := G.attachPendantPaths (.inl 0) 1 0
  let G₂ := G.attachPendantPaths (.inr 0) 1 0
  have hdet2 : (G₂.distanceMatrix ℤ).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero (.inl (.inl 0)) fun y ↦ ?_
    simp only [distanceMatrix_apply, Nat.cast_eq_zero, dist_eq_zero_iff_eq_or_not_reachable]
    by_cases hy : y = .inl (.inl 0)
    · exact .inl hy.symm
    · refine .inr fun ⟨p⟩ ↦ hy ?_
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        rcases z with (a | b) | i | j <;>
          first | exact Fin.elim0 j | simp [G₂, G, attachPendantPaths_adj_inl_inr_inl] at hadj
  let e : Fin 2 ⊕ Fin 2 ≃ (Fin 1 ⊕ Fin 2) ⊕ Fin 1 ⊕ Fin 0 :=
    { toFun
      | .inl 0 => .inl (.inl 0) | .inl 1 => .inr (.inl 0)
      | .inr 0 => .inl (.inr 0) | .inr 1 => .inl (.inr 1)
      invFun
      | .inl (.inl _) => .inl 0 | .inl (.inr j) => .inr j
      | .inr (.inl _) => .inl 1 | .inr (.inr j) => Fin.elim0 j
      left_inv := by rintro (i | j) <;> [fin_cases i <;> rfl; fin_cases j <;> rfl]
      right_inv := by
        rintro ((i | j) | ⟨k, hk⟩ | l)
        · fin_cases i; rfl
        · fin_cases j <;> rfl
        · obtain rfl : k = 0 := by omega
          rfl
        · exact Fin.elim0 l }
  let P : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 ⊕ Fin 0 → Prop
    | .inl (.inl _) => True | .inr _ => True | .inl (.inr _) => False
  have hP_adj : ∀ a b, G₁.Adj a b → (P a ↔ P b) := by
    rintro ((a₁ | b₁) | i₁ | j₁) ((a₂ | b₂) | i₂ | j₂) h <;>
      first | exact Fin.elim0 j₁ | exact Fin.elim0 j₂ | simp_all [G₁, G, P]
  have hP_walk : ∀ {a b} (p : G₁.Walk a b), P a ↔ P b := fun p ↦ by
    induction p with | nil => rfl | cons h _ ih => exact (hP_adj _ _ h).trans ih
  have hreach_inl : ∀ {x y : Fin 2}, ¬ G₁.Reachable (e (.inl x)) (e (.inr y)) :=
    fun {x y} ⟨p⟩ ↦ by have := hP_walk p; fin_cases x <;> fin_cases y <;> simp [e, P] at this
  have hM1 : ((G₁.distanceMatrix ℤ).reindex e.symm e.symm) =
      Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℤ) else 1) 0 0
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℤ) else 1) := by
    ext (i₁ | j₁) (i₂ | j₂)
    · by_cases hij : i₁ = i₂
      · subst hij; simp
      · have hadj : G₁.Adj (e (.inl i₁)) (e (.inl i₂)) := by
          fin_cases i₁ <;> fin_cases i₂ <;> simp [G₁, G, e] at hij ⊢
        simp [hij, G₁.dist_eq_one_iff_adj.mpr hadj]
    · simp [edist_eq_top_of_not_reachable (hreach_inl (x := i₁) (y := j₂)), dist]
    · simp [edist_eq_top_of_not_reachable (fun h ↦ hreach_inl h.symm :
        ¬ G₁.Reachable (e (.inr j₁)) (e (.inl i₂))), dist]
    · by_cases hij : j₁ = j₂
      · subst hij; simp
      · have hadj : G₁.Adj (e (.inr j₁)) (e (.inr j₂)) := by
          fin_cases j₁ <;> fin_cases j₂ <;> simp [G₁, G, e] at hij ⊢
        simp [hij, G₁.dist_eq_one_iff_adj.mpr hadj]
  rw [show (G₁.distanceMatrix ℤ).det = 1 by
    rw [← Matrix.det_reindex_self e.symm, hM1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
    norm_num, hdet2]
  decide

end UnicyclicAndWitnesses

end SimpleGraph
