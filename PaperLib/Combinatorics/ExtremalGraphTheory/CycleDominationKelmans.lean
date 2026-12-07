module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ2

/-!
# Kelmans Edge-Switching and `2`-Connectivity Helpers for Longest `(x, y)`-Paths

This module provides the structural preliminaries for the Li–Ning (2020) strengthening of the
Erdős–Gallai `(x, y)`-path theorem used to discharge the small-separator regime (`2 * |M| ≤ q + 1`)
of Nikoghosyan (2009) Theorem 2:

1. `kelmansGraph G u v`: the Kelmans edge-switching graph `G[u → v]` transferring edges from `u` to
   `v`, together with:
   - `kelmansGraph_degree_eq_of_ne`: degrees outside `{u, v}` are preserved.
   - `kelmansGraph_sum_sq_degree_gt`: the sum of squared degrees strictly increases whenever
     `N[u] ⊈ N[v]` and `N[v] ⊈ N[u]`.
   - `exists_isPath_of_kelmansGraph`: every `(x, y)`-path of length `≥ k` in `G[u → v]` lifts to an
     `(x, y)`-path of length `≥ k` in `G` (for `u ∉ {x, y}` and `G.Adj u v`).
2. `2`-connectivity preservation lemmas (Lemma 3.2 of Li–Ning):
   - `exists_adj_inner_of_end_block_erase`
   - `isVertexConnected_two_of_adj_end_blocks`
   - `isVertexConnected_two_insert_of_adj_end_blocks`
   - `isVertexConnected_two_of_two_cut_add_edge`
   - `isVertexConnected_two_erase_of_isClique_neighborFinset`
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*}

/-! ### 1. Kelmans edge-switching graph `G[u → v]` -/

/-- The Kelmans edge-switching graph `G[u → v]`: for `G.Adj u v`, every neighbor `w ∈ N(u) \ N[v]`
has its edge `uw` replaced by `vw`, while all other edges are unchanged. -/
def kelmansGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      ((a = v ∧ b ≠ u ∧ (G.Adj v b ∨ G.Adj u b)) ∨
       (b = v ∧ a ≠ u ∧ (G.Adj v a ∨ G.Adj u a)) ∨
       (a = u ∧ b ≠ v ∧ G.Adj u b ∧ G.Adj v b) ∨
       (b = u ∧ a ≠ v ∧ G.Adj u a ∧ G.Adj v a) ∨
       (a = u ∧ b = v ∧ G.Adj u v) ∨
       (a = v ∧ b = u ∧ G.Adj u v) ∨
       (a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ G.Adj a b))
  symm := ⟨by
    intro a b ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.2.1, h5.1, h5.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.2.1, h6.1, h6.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h7.2.2.1, h7.2.2.2.1, h7.1, h7.2.1, h7.2.2.2.2.symm⟩)))))⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

lemma kelmansGraph_adj_uv {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (kelmansGraph G u v).Adj u v :=
  ⟨huv.ne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, huv⟩))))⟩

lemma kelmansGraph_adj_v_iff {G : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmansGraph G u v).Adj v w ↔ G.Adj v w ∨ G.Adj u w := by
  constructor
  · rintro ⟨_, h⟩
    rcases h with ⟨_, _, h⟩ | ⟨rfl, _, _⟩ | ⟨hvu, _, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, hvv, _⟩
    · exact h
    · exact (hwv rfl).elim
    · exact (huv hvu.symm).elim
    · exact (hwu rfl).elim
    · exact (hwv rfl).elim
    · exact (hwu rfl).elim
    · exact (hvv rfl).elim
  · intro h
    exact ⟨hwv.symm, Or.inl ⟨rfl, hwu, h⟩⟩

lemma kelmansGraph_adj_u_iff {G : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmansGraph G u v).Adj u w ↔ G.Adj u w ∧ G.Adj v w := by
  constructor
  · rintro ⟨_, h⟩
    rcases h with ⟨huv', _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, h⟩ | ⟨rfl, _, _⟩ |
      ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨huu, _⟩
    · exact (huv huv').elim
    · exact (hwv rfl).elim
    · exact h
    · exact (hwu rfl).elim
    · exact (hwv rfl).elim
    · exact (hwu rfl).elim
    · exact (huu rfl).elim
  · intro h
    exact ⟨hwu.symm, Or.inr (Or.inr (Or.inl ⟨rfl, hwv, h⟩))⟩

lemma kelmansGraph_adj_other_iff {G : SimpleGraph V} {u v a b : V}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (kelmansGraph G u v).Adj a b ↔ G.Adj a b := by
  constructor
  · rintro ⟨_, h⟩
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, hab⟩
    · exact (hav rfl).elim
    · exact (hbv rfl).elim
    · exact (hau rfl).elim
    · exact (hbu rfl).elim
    · exact (hau rfl).elim
    · exact (hav rfl).elim
    · exact hab
  · intro hab
    exact ⟨hab.ne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hau, hav, hbu, hbv, hab⟩)))))⟩

lemma kelmansGraph_degree_eq_of_ne [Fintype V] {G : SimpleGraph V}
    {u v w : V} [DecidableRel G.Adj] [DecidableRel (kelmansGraph G u v).Adj]
    (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmansGraph G u v).degree w = G.degree w := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let S := ((G.neighborFinset w).erase u).erase v
  have hS_eq : (((kelmansGraph G u v).neighborFinset w).erase u).erase v = S := by
    ext z
    simp only [S, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hzv, hzu, hzw⟩
      exact ⟨hzv, hzu, (kelmansGraph_adj_other_iff hwu hwv hzu hzv).mp hzw⟩
    · rintro ⟨hzv, hzu, hzw⟩
      exact ⟨hzv, hzu, (kelmansGraph_adj_other_iff hwu hwv hzu hzv).mpr hzw⟩
  have hsplit : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (H.neighborFinset w).card =
        (((H.neighborFinset w).erase u).erase v).card +
        (if H.Adj w u then 1 else 0) + (if H.Adj w v then 1 else 0) := by
    intro H _
    have h1 : (H.neighborFinset w).card =
        ((H.neighborFinset w).erase u).card + (if H.Adj w u then 1 else 0) := by
      by_cases h : H.Adj w u
      · have hm : u ∈ H.neighborFinset w := (H.mem_neighborFinset w u).mpr h
        simp only [h, ↓reduceIte]; rw [Finset.card_erase_add_one hm]
      · have hm : u ∉ H.neighborFinset w := fun hm ↦ h ((H.mem_neighborFinset w u).mp hm)
        simp only [h, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hm]
    have h2 : ((H.neighborFinset w).erase u).card =
        (((H.neighborFinset w).erase u).erase v).card + (if H.Adj w v then 1 else 0) := by
      by_cases h : H.Adj w v
      · have hm : v ∈ (H.neighborFinset w).erase u :=
          Finset.mem_erase.mpr ⟨huv.ne', (H.mem_neighborFinset w v).mpr h⟩
        simp only [h, ↓reduceIte]; rw [Finset.card_erase_add_one hm]
      · have hm : v ∉ (H.neighborFinset w).erase u :=
          fun hm ↦ h ((H.mem_neighborFinset w v).mp (Finset.mem_of_mem_erase hm))
        simp only [h, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hm]
    omega
  rw [hsplit (kelmansGraph G u v), hsplit G, hS_eq]
  have hwu_iff : (kelmansGraph G u v).Adj w u ↔ G.Adj u w ∧ G.Adj v w := by
    rw [adj_comm, kelmansGraph_adj_u_iff huv.ne hwu hwv]
  have hwv_iff : (kelmansGraph G u v).Adj w v ↔ G.Adj v w ∨ G.Adj u w := by
    rw [adj_comm, kelmansGraph_adj_v_iff huv.ne hwu hwv]
  by_cases h1 : G.Adj w u <;> by_cases h2 : G.Adj w v
  · have h1' : (kelmansGraph G u v).Adj w u := hwu_iff.mpr ⟨h1.symm, h2.symm⟩
    have h2' : (kelmansGraph G u v).Adj w v := hwv_iff.mpr (Or.inl h2.symm)
    simp [S, h1, h2, h1', h2']
  · have h1' : ¬ (kelmansGraph G u v).Adj w u := fun h ↦ h2 (hwu_iff.mp h).2.symm
    have h2' : (kelmansGraph G u v).Adj w v := hwv_iff.mpr (Or.inr h1.symm)
    simp [S, h1, h2, h1', h2']
  · have h1' : ¬ (kelmansGraph G u v).Adj w u := fun h ↦ h1 (hwu_iff.mp h).1.symm
    have h2' : (kelmansGraph G u v).Adj w v := hwv_iff.mpr (Or.inl h2.symm)
    simp [S, h1, h2, h1', h2']
  · have h1' : ¬ (kelmansGraph G u v).Adj w u := fun h ↦ h1 (hwu_iff.mp h).1.symm
    have h2' : ¬ (kelmansGraph G u v).Adj w v := fun h ↦
      (hwv_iff.mp h).elim (fun hc ↦ h2 hc.symm) (fun hc ↦ h1 hc.symm)
    simp [S, h1, h2, h1', h2']

lemma kelmansGraph_degree_u_v [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} [DecidableRel G.Adj] [DecidableRel (kelmansGraph G u v).Adj]
    (huv : G.Adj u v) :
    let C := G.neighborFinset u ∩ G.neighborFinset v
    let A := (G.neighborFinset u).erase v \ G.neighborFinset v
    let B := (G.neighborFinset v).erase u \ G.neighborFinset u
    G.degree u = C.card + 1 + A.card ∧
    G.degree v = C.card + 1 + B.card ∧
    (kelmansGraph G u v).degree u = C.card + 1 ∧
    (kelmansGraph G u v).degree v = C.card + 1 + A.card + B.card := by
  intro C A B
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hC_sub_u : C ⊆ (G.neighborFinset u).erase v := fun w hw ↦ by
    obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwv).ne', hwu⟩
  have hC_sub_v : C ⊆ (G.neighborFinset v).erase u := fun w hw ↦ by
    obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hwu).ne', hwv⟩
  have hA_eq : A = (G.neighborFinset u).erase v \ C := by
    ext w; simp only [A, C, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase]; tauto
  have hB_eq : B = (G.neighborFinset v).erase u \ C := by
    ext w; simp only [B, C, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase]; tauto
  have hdu : G.degree u = C.card + 1 + A.card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_erase_add_one hv_mem,
      ← Finset.card_sdiff_add_card_eq_card hC_sub_u, ← hA_eq]; omega
  have hdv : G.degree v = C.card + 1 + B.card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_erase_add_one hu_mem,
      ← Finset.card_sdiff_add_card_eq_card hC_sub_v, ← hB_eq]; omega
  have hN'u : (kelmansGraph G u v).neighborFinset u = insert v C := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, C, Finset.mem_inter]
    by_cases hwv : w = v
    · subst hwv; simp [kelmansGraph_adj_uv huv]
    · by_cases hwu : w = u
      · subst hwu; simp [hwv]
      · simp [hwv, kelmansGraph_adj_u_iff huv.ne hwu hwv]
  have hv_notC : v ∉ C := fun h ↦ G.loopless.irrefl v
    ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).2)
  have hd'u : (kelmansGraph G u v).degree u = C.card + 1 := by
    rw [← card_neighborFinset_eq_degree, hN'u, Finset.card_insert_of_notMem hv_notC]
  have hN'v : (kelmansGraph G u v).neighborFinset v = insert u (C ∪ A ∪ B) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
      C, A, B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase]
    by_cases hwu : w = u
    · subst hwu; simp [(kelmansGraph_adj_uv huv).symm]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu]
      · rw [kelmansGraph_adj_v_iff huv.ne hwu hwv]
        simp only [hwu, hwv, false_or, ne_eq, not_false_eq_true, true_and]
        tauto
  have hCA : Disjoint C A := by rw [hA_eq]; exact disjoint_sdiff_self_right
  have hCAB : Disjoint (C ∪ A) B := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwnu := (Finset.mem_sdiff.mp hw2).2
    rcases Finset.mem_union.mp hw1 with h | h
    · exact hwnu (Finset.mem_inter.mp h).1
    · exact hwnu (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2
  have hu_notCAB : u ∉ C ∪ A ∪ B := by
    simp only [Finset.mem_union, C, A, B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase,
      mem_neighborFinset]
    rintro ((⟨h, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨h, _⟩, _⟩)
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl u h
    · exact h rfl
  have hd'v : (kelmansGraph G u v).degree v = C.card + 1 + A.card + B.card := by
    rw [← card_neighborFinset_eq_degree, hN'v, Finset.card_insert_of_notMem hu_notCAB,
      Finset.card_union_of_disjoint hCAB, Finset.card_union_of_disjoint hCA]
    omega
  exact ⟨hdu, hdv, hd'u, hd'v⟩

/-- The sum of squared degrees strictly increases under `G[u → v]` whenever `G.Adj u v`,
`N(u) \ N[v]` is nonempty, and `N(v) \ N[u]` is nonempty. -/
theorem kelmansGraph_sum_sq_degree_gt [Fintype V] {G : SimpleGraph V}
    {u v : V} [DecidableRel G.Adj] [DecidableRel (kelmansGraph G u v).Adj]
    (huv : G.Adj u v)
    (hu_ext : ∃ w : V, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)
    (hv_ext : ∃ w : V, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) :
    ∑ w : V, G.degree w ^ 2 < ∑ w : V, (kelmansGraph G u v).degree w ^ 2 := by
  classical
  obtain ⟨hdu, hdv, hd'u, hd'v⟩ := kelmansGraph_degree_u_v huv
  have hA_pos : 1 ≤ ((G.neighborFinset u).erase v \ G.neighborFinset v).card := by
    rcases hu_ext with ⟨w, huw, hwv, hnvw⟩
    exact Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩,
        fun h ↦ hnvw ((G.mem_neighborFinset v w).mp h)⟩⟩
  have hB_pos : 1 ≤ ((G.neighborFinset v).erase u \ G.neighborFinset u).card := by
    rcases hv_ext with ⟨w, hvw, hwu, hnuw⟩
    exact Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hvw⟩,
        fun h ↦ hnuw ((G.mem_neighborFinset u w).mp h)⟩⟩
  have hsplit : ∀ (f : V → ℕ),
      ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)
    have h2 := Finset.add_sum_erase (Finset.univ.erase u) f
      (Finset.mem_erase.mpr ⟨huv.ne', Finset.mem_univ v⟩)
    omega
  rw [hsplit (fun w ↦ G.degree w ^ 2), hsplit (fun w ↦ (kelmansGraph G u v).degree w ^ 2)]
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (kelmansGraph G u v).degree w ^ 2 =
      ∑ w ∈ (Finset.univ.erase u).erase v, G.degree w ^ 2 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [kelmansGraph_degree_eq_of_ne huv (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      (Finset.mem_erase.mp hw).1]
  rw [hrest]
  nlinarith

/-- Helper: lift a path in `kelmansGraph G u v` that avoids `v` directly into `G`. -/
private lemma lift_path_avoid_v {G : SimpleGraph V} {u v a b : V}
    (p : (kelmansGraph G u v).Walk a b) (hp : p.IsPath) (hv : v ∉ p.support) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  | @cons a c b hac rest ih =>
    have hav : a ≠ v := fun h ↦
      hv ((congrArg (· ∈ (Walk.cons hac rest).support) h).mp List.mem_cons_self)
    have hcv : c ≠ v := fun h ↦
      hv (List.mem_cons_of_mem _ ((congrArg (· ∈ rest.support) h).mp rest.start_mem_support))
    have hrest_v : v ∉ rest.support := fun h ↦ hv (List.mem_cons_of_mem _ h)
    have hacG : G.Adj a c := by
      by_cases hau : a = u
      · have h1 : (kelmansGraph G u v).Adj u c := hau ▸ hac
        have h2 : u ≠ v := hau ▸ hav
        exact hau.symm ▸ ((kelmansGraph_adj_u_iff h2 h1.ne' hcv).mp h1).1
      · by_cases hcu : c = u
        · have h1 : (kelmansGraph G u v).Adj u a := hcu ▸ hac.symm
          have h2 : u ≠ v := hcu ▸ hcv
          exact hcu.symm ▸ ((kelmansGraph_adj_u_iff h2 hau hav).mp h1).1.symm
        · exact (kelmansGraph_adj_other_iff hau hav hcu hcv).mp hac
    obtain ⟨q, hqp, hqs⟩ := ih hp.of_cons hrest_v
    have ha_not : a ∉ q.support := by
      rw [hqs]
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    exact ⟨Walk.cons hacG q, Walk.IsPath.cons hqp ha_not, by rw [Walk.support_cons, hqs]; rfl⟩

/-- Helper: if `p : (kelmansGraph G u v).Walk a b` is a path of length `≥ 1` whose only visit to
`v` is at its start `a = v`, and `p` avoids `u`, then removing the first step gives a path in `G`
starting at `c` with `G.Adj v c ∨ G.Adj u c`. -/
private lemma split_after_v {G : SimpleGraph V} {u v b : V}
    (p : (kelmansGraph G u v).Walk v b) (hp : p.IsPath) (hpos : 1 ≤ p.length)
    (hu : u ∉ p.support) :
    ∃ (c : V) (q : G.Walk c b),
      (G.Adj v c ∨ G.Adj u c) ∧ q.IsPath ∧ q.support = p.support.tail ∧
      v ∉ q.support ∧ u ∉ q.support ∧ q.length + 1 = p.length := by
  obtain ⟨c, hvc, tail, hdef⟩ := walk_cons_of_pos p hpos
  have hp' : (Walk.cons hvc tail).IsPath := hdef ▸ hp
  have hnd := hp'.support_nodup
  rw [Walk.support_cons, List.nodup_cons] at hnd
  have huv_ne : u ≠ v := fun h ↦ hu (h ▸ p.start_mem_support)
  have hcu : c ≠ u := fun h ↦ hu (by
    rw [hdef, Walk.support_cons]
    exact List.mem_cons_of_mem _ (h ▸ tail.start_mem_support))
  have hcv : c ≠ v := hvc.ne'
  obtain ⟨q, hqp, hqs⟩ := lift_path_avoid_v tail hp'.of_cons hnd.1
  have htail_len : tail.length + 1 = p.length := by
    have := congrArg Walk.length hdef; rw [Walk.length_cons] at this; omega
  have hq_len : q.length = tail.length := by
    have h1 := Walk.length_support q; have h2 := Walk.length_support tail
    rw [hqs] at h1; omega
  refine ⟨c, q, (kelmansGraph_adj_v_iff huv_ne hcu hcv).mp hvc, hqp, ?_, ?_, ?_, by omega⟩
  · rw [hqs, hdef, Walk.support_cons]; rfl
  · rw [hqs]; exact hnd.1
  · rw [hqs]; intro h; exact hu (by rw [hdef, Walk.support_cons]; exact List.mem_cons_of_mem _ h)

/-- Helper: lift a path in `kelmansGraph G u v` whose vertices avoid `v` except possibly at `b = v`
into `G`, assuming `u ∉ p.support` and `1 ≤ p.length`. -/
private lemma split_before_v {G : SimpleGraph V} {u v a : V}
    (p : (kelmansGraph G u v).Walk a v) (hp : p.IsPath) (hpos : 1 ≤ p.length)
    (hu : u ∉ p.support) :
    ∃ (c : V) (q : G.Walk a c),
      (G.Adj c v ∨ G.Adj c u) ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support ∧ z ≠ v) ∧
      v ∉ q.support ∧ u ∉ q.support ∧ q.length + 1 = p.length := by
  have hrev_u : u ∉ p.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  obtain ⟨c, q, hadj, hqp, hqs, hqv, hqu, hql⟩ :=
    split_after_v p.reverse hp.reverse (by rw [Walk.length_reverse]; exact hpos) hrev_u
  refine ⟨c, q.reverse, hadj.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
    hqp.reverse, fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    have hmem : z ∈ p.reverse.support := List.mem_of_mem_tail (hqs ▸ hz)
    rw [Walk.support_reverse, List.mem_reverse] at hmem
    exact ⟨hmem, fun hEq ↦ hqv (hEq ▸ hz)⟩
  · rwa [Walk.support_reverse, List.mem_reverse]
  · rwa [Walk.support_reverse, List.mem_reverse]
  · rw [Walk.length_reverse]; rw [Walk.length_reverse] at hql; exact hql

/-- **Li–Ning Lemma 3.1(ii) (Kelmans path lifting)**: if `u ∉ {x, y}`, `G.Adj u v`, and
`kelmansGraph G u v` has a simple `(x, y)`-path of length `≥ k`, then `G` also has a simple
`(x, y)`-path of length `≥ k`. -/
theorem exists_isPath_of_kelmansGraph {G : SimpleGraph V}
    {x y u v : V} (hux : u ≠ x) (huy : u ≠ y) (huv : G.Adj u v)
    {k : ℕ} (P : (kelmansGraph G u v).Walk x y) (hP : P.IsPath) (hk : k ≤ P.length) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ k ≤ Q.length := by
  classical
  by_cases hvP : v ∉ P.support
  · obtain ⟨Q, hQp, hQs⟩ := lift_path_avoid_v P hP hvP
    have hQl : Q.length = P.length := by
      have h1 := Walk.length_support Q; have h2 := Walk.length_support P
      rw [hQs] at h1; omega
    exact ⟨Q, hQp, by omega⟩
  · push Not at hvP
    -- Helper to split `P` at `v` into `P1 : x → v` and `P2 : v → y`.
    let P1 := P.takeUntil v hvP
    let P2 := P.dropUntil v hvP
    have hP12 : P1.append P2 = P := Walk.take_spec P hvP
    have hP1p : P1.IsPath := hP.takeUntil hvP
    have hP2p : P2.IsPath := hP.dropUntil hvP
    have hP12_len : P1.length + P2.length = P.length := by
      rw [← Walk.length_append, hP12]
    have hP12_disj : ∀ z ∈ P1.support, z ∈ P2.support → z = v := by
      intro z hz1 hz2
      by_contra hne
      have hnd := hP.support_nodup
      rw [← hP12, Walk.support_append, List.nodup_append] at hnd
      have hP2_eq : P2.support = v :: P2.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil P2)).symm
        rwa [Walk.head_support] at h
      rw [hP2_eq, List.mem_cons] at hz2
      exact hnd.2.2 z hz1 z (hz2.resolve_left hne) rfl
    by_cases huP : u ∉ P.support
    · -- Case 1: `u ∉ P.support`!
      have huP1 : u ∉ P1.support := fun h ↦ huP (Walk.support_takeUntil_subset_support P hvP h)
      have huP2 : u ∉ P2.support := fun h ↦ huP (Walk.support_dropUntil_subset_support P hvP h)
      by_cases hvx : v = x
      · subst hvx
        have hP1_len0 : P1.length = 0 := by
          by_contra hpos
          have hnd := hP1p.support_nodup
          obtain ⟨c, _, tail, hdef⟩ := walk_cons_of_pos P1 (by omega)
          rw [hdef, Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 tail.end_mem_support
        by_cases hlen0 : P2.length = 0
        · have hxy : v = y := Walk.eq_of_length_eq_zero hlen0
          subst hxy; exact ⟨.nil, Walk.IsPath.nil, by omega⟩
        · obtain ⟨c, q2, hadj, hq2p, _, hq2v, hq2u, hq2l⟩ :=
            split_after_v P2 hP2p (by omega) huP2
          rcases hadj with hvc | huc
          · exact ⟨Walk.cons hvc q2, Walk.IsPath.cons hq2p hq2v, by rw [Walk.length_cons]; omega⟩
          · exact ⟨Walk.cons huv.symm (Walk.cons huc q2),
              Walk.IsPath.cons (Walk.IsPath.cons hq2p hq2u) (by simp [huv.ne', hq2v]),
              by simp; omega⟩
      · by_cases hvy : v = y
        · subst hvy
          have hP1_pos : 1 ≤ P1.length := by
            by_contra h0; exact hvx (Walk.eq_of_length_eq_zero (p := P1) (by omega)).symm
          have hP2_len0 : P2.length = 0 := by
            by_contra hpos
            obtain ⟨c, _, tail, hdef⟩ := walk_cons_of_pos P2 (by omega)
            have hnd := (hdef ▸ hP2p).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 tail.end_mem_support
          obtain ⟨c, q1, hadj, hq1p, _, hq1v, hq1u, hq1l⟩ :=
            split_before_v P1 hP1p hP1_pos huP1
          rcases hadj with hcv | hcu
          · exact ⟨(Walk.cons hcv.symm q1.reverse).reverse,
              (Walk.IsPath.cons hq1p.reverse
                (by rwa [Walk.support_reverse, List.mem_reverse])).reverse,
              by rw [Walk.length_reverse, Walk.length_cons, Walk.length_reverse]; omega⟩
          · exact ⟨(Walk.cons huv.symm (Walk.cons hcu.symm q1.reverse)).reverse,
              (Walk.IsPath.cons (Walk.IsPath.cons hq1p.reverse
                (by rwa [Walk.support_reverse, List.mem_reverse]))
                (by simp [huv.ne', Walk.support_reverse, hq1v])).reverse,
              by simp; omega⟩
        · -- `v ∉ {x, y}` and `u ∉ P.support`!
          have hP1_pos : 1 ≤ P1.length := by
            by_contra h0; exact hvx (Walk.eq_of_length_eq_zero (p := P1) (by omega)).symm
          have hP2_pos : 1 ≤ P2.length := by
            by_contra h0; exact hvy (Walk.eq_of_length_eq_zero (p := P2) (by omega))
          obtain ⟨c1, q1, hadj1, hq1p, hq1sub, hq1v, hq1u, hq1l⟩ :=
            split_before_v P1 hP1p hP1_pos huP1
          obtain ⟨c2, q2, hadj2, hq2p, hq2s, hq2v, hq2u, hq2l⟩ :=
            split_after_v P2 hP2p hP2_pos huP2
          have hq12_disj : ∀ z ∈ q1.support, z ∉ q2.support := fun z hz1 hz2 ↦
            (hq1sub z hz1).2 (hP12_disj z (hq1sub z hz1).1
              (List.mem_of_mem_tail (hq2s ▸ hz2)))
          rcases hadj1 with hc1v | hc1u <;> rcases hadj2 with hvc2 | huc2
          · let W : G.Walk x y := q1.append (Walk.cons hc1v (Walk.cons hvc2 q2))
            have hWp : W.IsPath := walk_append_isPath hq1p
              (Walk.IsPath.cons (Walk.IsPath.cons hq2p hq2v)
                (by simp [hc1v.ne, hq12_disj c1 q1.end_mem_support]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | rfl | hz2
                · rfl
                · exact (hq1v hz1).elim
                · exact (hq12_disj z hz1 hz2).elim
            exact ⟨W, hWp, by simp [W, Walk.length_append]; omega⟩
          · let W : G.Walk x y :=
              q1.append (Walk.cons hc1v (Walk.cons huv.symm (Walk.cons huc2 q2)))
            have hWp : W.IsPath := walk_append_isPath hq1p
              (Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons hq2p hq2u)
                (by simp [huv.ne', hq2v]))
                (by simp [hc1v.ne, show c1 ≠ u from fun h ↦ hq1u (h ▸ q1.end_mem_support),
                  hq12_disj c1 q1.end_mem_support]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | rfl | rfl | hz2
                · rfl
                · exact (hq1v hz1).elim
                · exact (hq1u hz1).elim
                · exact (hq12_disj z hz1 hz2).elim
            exact ⟨W, hWp, by simp [W, Walk.length_append]; omega⟩
          · let W : G.Walk x y :=
              q1.append (Walk.cons hc1u (Walk.cons huv (Walk.cons hvc2 q2)))
            have hWp : W.IsPath := walk_append_isPath hq1p
              (Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons hq2p hq2v)
                (by simp [huv.ne, hq2u]))
                (by simp [hc1u.ne, show c1 ≠ v from fun h ↦ hq1v (h ▸ q1.end_mem_support),
                  hq12_disj c1 q1.end_mem_support]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | rfl | rfl | hz2
                · rfl
                · exact (hq1u hz1).elim
                · exact (hq1v hz1).elim
                · exact (hq12_disj z hz1 hz2).elim
            exact ⟨W, hWp, by simp [W, Walk.length_append]; omega⟩
          · let W : G.Walk x y := q1.append (Walk.cons hc1u (Walk.cons huc2 q2))
            have hWp : W.IsPath := walk_append_isPath hq1p
              (Walk.IsPath.cons (Walk.IsPath.cons hq2p hq2u)
                (by simp [hc1u.ne, hq12_disj c1 q1.end_mem_support]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | rfl | hz2
                · rfl
                · exact (hq1u hz1).elim
                · exact (hq12_disj z hz1 hz2).elim
            exact ⟨W, hWp, by simp [W, Walk.length_append]; omega⟩
    · -- Case 2: `u ∈ P.support`! Without loss of generality, `x, v, u, y` appear in order along `P`
      -- (otherwise reverse `P`, lift, and reverse back).
      push Not at huP
      have hlift_ord : ∀ {a b : V} (Q : (kelmansGraph G u v).Walk a b),
          Q.IsPath → u ≠ a → u ≠ b →
          (hvQ : v ∈ Q.support) → u ∈ (Q.dropUntil v hvQ).support →
          ∃ R : G.Walk a b, R.IsPath ∧ Q.length ≤ R.length := by
        intro a b Q hQ hua hub hvQ huQ2
        let Q1 := Q.takeUntil v hvQ
        let Q2 := Q.dropUntil v hvQ
        let Qm := Q2.takeUntil u huQ2
        let Q3 := Q2.dropUntil u huQ2
        have hQ12 : Q1.append Q2 = Q := Walk.take_spec Q hvQ
        have hQm3 : Qm.append Q3 = Q2 := Walk.take_spec Q2 huQ2
        have hQ1p : Q1.IsPath := hQ.takeUntil hvQ
        have hQ2p : Q2.IsPath := hQ.dropUntil hvQ
        have hQmp : Qm.IsPath := hQ2p.takeUntil huQ2
        have hQ3p : Q3.IsPath := hQ2p.dropUntil huQ2
        have hlen_tot : Q1.length + Qm.length + Q3.length = Q.length := by
          have h1 : Q1.length + Q2.length = Q.length := by rw [← Walk.length_append, hQ12]
          have h2 : Qm.length + Q3.length = Q2.length := by rw [← Walk.length_append, hQm3]
          omega
        -- Disjointness facts among `Q1`, `Qm`, `Q3`:
        have hQ1_Q2 : ∀ z ∈ Q1.support, z ∈ Q2.support → z = v := by
          intro z hz1 hz2; by_contra hne
          have hnd := hQ.support_nodup; rw [← hQ12, Walk.support_append, List.nodup_append] at hnd
          have h2 : Q2.support = v :: Q2.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil Q2)).symm
            rwa [Walk.head_support] at h
          rw [h2, List.mem_cons] at hz2
          exact hnd.2.2 z hz1 z (hz2.resolve_left hne) rfl
        have hQm_Q3 : ∀ z ∈ Qm.support, z ∈ Q3.support → z = u := by
          intro z hz1 hz2; by_contra hne
          have hnd := hQ2p.support_nodup; rw [← hQm3, Walk.support_append, List.nodup_append] at hnd
          have h2 : Q3.support = u :: Q3.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil Q3)).symm
            rwa [Walk.head_support] at h
          rw [h2, List.mem_cons] at hz2
          exact hnd.2.2 z hz1 z (hz2.resolve_left hne) rfl
        have hv_notQ3 : v ∉ Q3.support := fun h ↦
          huv.ne' (hQm_Q3 v Qm.start_mem_support h)
        have hu_notQ1 : u ∉ Q1.support := fun h ↦
          huv.ne (hQ1_Q2 u h (Walk.support_takeUntil_subset_support Q2 huQ2 Qm.end_mem_support))
        -- Lift `Q3 : u → b` directly into `G` (since `v ∉ Q3.support`)!
        obtain ⟨R3, hR3p, hR3s⟩ := lift_path_avoid_v Q3 hQ3p hv_notQ3
        have hR3l : R3.length = Q3.length := by
          have h1 := Walk.length_support R3; have h2 := Walk.length_support Q3
          rw [hR3s] at h1; omega
        have hQ3_pos : 1 ≤ Q3.length := by
          by_contra h0; exact hub (Walk.eq_of_length_eq_zero (p := Q3) (by omega))
        obtain ⟨u_plus, hu_up, R3t, hR3_def⟩ := walk_cons_of_pos R3 (by omega)
        have hR3t_p : R3t.IsPath := (hR3_def ▸ hR3p).of_cons
        have hR3t_l : R3t.length + 1 = Q3.length := by
          have := congrArg Walk.length hR3_def; rw [Walk.length_cons] at this; omega
        have hR3t_in : ∀ z ∈ R3t.support, z ∈ Q3.support ∧ z ≠ u := fun z hz ↦ by
          have hz1 : z ∈ R3.support := by
            rw [hR3_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          refine ⟨hR3s ▸ hz1, fun hEq ↦ ?_⟩
          have hnd := (hR3_def ▸ hR3p).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
        have hv_up : G.Adj v u_plus := by
          have hup_ne_u : u_plus ≠ u := hu_up.ne'
          have hup_ne_v : u_plus ≠ v :=
            fun h ↦ hv_notQ3 (h ▸ (hR3t_in u_plus R3t.start_mem_support).1)
          have hup_Q3 : (kelmansGraph G u v).Adj u u_plus := by
            have h1 : (kelmansGraph G u v).Adj (Q3.getVert 0) (Q3.getVert 1) :=
              Q3.adj_getVert_succ (i := 0) (by omega)
            rw [Walk.getVert_zero] at h1
            have h2 : Q3.getVert 1 = u_plus := by
              have hsupp : Q3.support = u :: R3t.support := by
                rw [← hR3s, hR3_def, Walk.support_cons]
              have hgv := Walk.getVert_eq_support_getElem Q3 (n := 1) (by omega)
              rw [hgv]; simp only [hsupp, List.getElem_cons_succ]
              rw [← List.head_eq_getElem_zero (Walk.support_ne_nil R3t), Walk.head_support]
            rwa [h2] at h1
          exact ((kelmansGraph_adj_u_iff huv.ne hup_ne_u hup_ne_v).mp hup_Q3).2
        -- Split `Qm : v → u` (`1 ≤ Qm.length`):
        have hQm_pos : 1 ≤ Qm.length := by
          by_contra h0; exact huv.ne' (Walk.eq_of_length_eq_zero (p := Qm) (by omega))
        obtain ⟨v_plus, hv_vp, Qmt, hQm_def⟩ := walk_cons_of_pos Qm hQm_pos
        have hQmt_p : Qmt.IsPath := (hQm_def ▸ hQmp).of_cons
        have hv_notQmt : v ∉ Qmt.support := by
          have hnd := (hQm_def ▸ hQmp).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
        obtain ⟨Rmt, hRmtp, hRmts⟩ := lift_path_avoid_v Qmt hQmt_p hv_notQmt
        have hQmt_len : Qmt.length = Rmt.length := by
          have h1 := Walk.length_support Rmt; have h2 := Walk.length_support Qmt
          rw [hRmts] at h1; omega
        have hRmtl : Rmt.length + 1 = Qm.length := by
          have h3 := congrArg Walk.length hQm_def; rw [Walk.length_cons] at h3; omega
        have hRmt_in : ∀ z ∈ Rmt.support, z ∈ Qm.support ∧ z ≠ v := fun z hz ↦ by
          refine ⟨by rw [hQm_def, Walk.support_cons]; exact List.mem_cons_of_mem _ (hRmts ▸ hz),
            fun hEq ↦ hv_notQmt (hRmts ▸ (hEq ▸ hz))⟩
        have hv_vp_G : G.Adj v v_plus ∨ G.Adj u v_plus := by
          by_cases hvp_u : v_plus = u
          · subst hvp_u; exact Or.inl huv.symm
          · exact (kelmansGraph_adj_v_iff huv.ne hvp_u hv_vp.ne').mp hv_vp
        -- If `1 ≤ Rmt.length`, split the last edge `u_minus — u` of `Rmt` (`G.Adj v u_minus`).
        have hRmt_split_last : 1 ≤ Rmt.length →
            ∃ (u_minus : V) (Rmm : G.Walk v_plus u_minus),
              G.Adj u_minus u ∧ G.Adj u_minus v ∧ Rmm.IsPath ∧
              (∀ z ∈ Rmm.support, z ∈ Rmt.support ∧ z ≠ u) ∧
              Rmm.length + 1 = Rmt.length := fun hpos ↦ by
          obtain ⟨u_minus, hu_um, Rmm_rev, hrev_def⟩ :=
            walk_cons_of_pos Rmt.reverse (by rw [Walk.length_reverse]; exact hpos)
          have hRmm_p : Rmm_rev.reverse.IsPath := (hrev_def ▸ hRmtp.reverse).of_cons.reverse
          have hRmm_in : ∀ z ∈ Rmm_rev.reverse.support, z ∈ Rmt.support ∧ z ≠ u := fun z hz ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hz
            have hz1 : z ∈ Rmt.reverse.support := by
              rw [hrev_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
            rw [Walk.support_reverse, List.mem_reverse] at hz1
            refine ⟨hz1, fun hEq ↦ ?_⟩
            have hnd := (hrev_def ▸ hRmtp.reverse).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
          have hum_ne_v : u_minus ≠ v :=
            (hRmt_in u_minus (hRmm_in u_minus Rmm_rev.reverse.end_mem_support).1).2
          have hum_ne_u : u_minus ≠ u := hu_um.ne'
          have hum_Qmt : (kelmansGraph G u v).Adj u u_minus := by
            have hQrev_pos : 1 ≤ Qmt.reverse.length := by
              rw [Walk.length_reverse]; omega
            have h1 := Qmt.reverse.adj_getVert_succ (i := 0) (by omega)
            rw [Walk.getVert_zero] at h1
            have hsupp : Qmt.reverse.support = u :: Rmm_rev.support := by
              rw [Walk.support_reverse, ← hRmts, ← Walk.support_reverse,
                hrev_def, Walk.support_cons]
            have hgv := Walk.getVert_eq_support_getElem Qmt.reverse (n := 1) (by omega)
            have h2 : Qmt.reverse.getVert 1 = u_minus := by
              rw [hgv]; simp only [hsupp, List.getElem_cons_succ]
              rw [← List.head_eq_getElem_zero (Walk.support_ne_nil Rmm_rev), Walk.head_support]
            rwa [h2] at h1
          have hv_um := ((kelmansGraph_adj_u_iff huv.ne hum_ne_u hum_ne_v).mp hum_Qmt).2
          have hlen : Rmm_rev.reverse.length + 1 = Rmt.length := by
            have := congrArg Walk.length hrev_def
            rw [Walk.length_reverse, Walk.length_cons] at this
            rw [Walk.length_reverse]; omega
          exact ⟨u_minus, Rmm_rev.reverse, hu_um.symm, hv_um.symm, hRmm_p, hRmm_in, hlen⟩
        -- Disjointness between `Rmt` and `R3` (meet only at `u`):
        have hRmt_R3 : ∀ z ∈ Rmt.support, z ∈ R3.support → z = u := fun z h1 h2 ↦
          hQm_Q3 z (hRmt_in z h1).1 (hR3s ▸ h2)
        by_cases hva : v = a
        · subst hva
          have hQ1_len0 : Q1.length = 0 := by
            by_contra hpos
            obtain ⟨_, _, tail, hdef⟩ := walk_cons_of_pos Q1 (by omega)
            have hnd := (hdef ▸ hQ1p).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 tail.end_mem_support
          rcases hv_vp_G with hv_vpG | hu_vpG
          · -- `G.Adj v v_plus`: `v — Rmt — R3` is already a path in `G`!
            let W : G.Walk v b := (Walk.cons hv_vpG Rmt).append R3
            have hWp : W.IsPath := walk_append_isPath
              (Walk.IsPath.cons hRmtp (fun h ↦ (hRmt_in v h).2 rfl)) hR3p
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz1
                rcases hz1 with rfl | hz1
                · exact (hv_notQ3 (hR3s ▸ hz2)).elim
                · exact hRmt_R3 z hz1 hz2
            exact ⟨W, hWp, by simp [W, Walk.length_append]; omega⟩
          · -- `G.Adj u v_plus` (so `v_plus ≠ u`, hence `1 ≤ Rmt.length`!):
            have hRmt_pos : 1 ≤ Rmt.length := by
              by_contra h0
              exact hu_vpG.ne (Walk.eq_of_length_eq_zero (p := Rmt) (by omega)).symm
            obtain ⟨u_minus, Rmm, _, hum_v, hRmmp, hRmm_in, hRmml⟩ := hRmt_split_last hRmt_pos
            -- `v — u_minus — Rmm.reverse — v_plus — u — R3`:
            let W1 : G.Walk v u :=
              (Walk.cons hum_v.symm Rmm.reverse).append (Walk.cons hu_vpG.symm .nil)
            have hW1p : W1.IsPath := walk_append_isPath
              (Walk.IsPath.cons hRmmp.reverse (fun h ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at h
                exact (hRmt_in v (hRmm_in v h).1).2 rfl))
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hu_vpG.ne']))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | hEq
                · rfl
                · rw [Walk.support_cons, List.mem_cons] at hz1
                  rcases hz1 with hEq2 | hz1
                  · exact (huv.ne (hEq.symm.trans hEq2)).elim
                  · rw [Walk.support_reverse, List.mem_reverse] at hz1
                    exact ((hRmm_in z hz1).2 hEq).elim
            let W : G.Walk v b := W1.append R3
            have hWp : W.IsPath := walk_append_isPath hW1p hR3p fun z hz1 hz2 ↦ by
              rw [Walk.support_append, List.mem_append] at hz1
              rcases hz1 with hz1 | hz1
              · rw [Walk.support_cons, List.mem_cons] at hz1
                rcases hz1 with rfl | hz1
                · exact (hv_notQ3 (hR3s ▸ hz2)).elim
                · rw [Walk.support_reverse, List.mem_reverse] at hz1
                  exact hRmt_R3 z (hRmm_in z hz1).1 hz2
              · have hm := List.mem_of_mem_tail hz1
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl
                · exact hRmt_R3 z Rmt.start_mem_support hz2
                · rfl
            exact ⟨W, hWp, by simp [W, W1, Walk.length_append, Walk.length_reverse]; omega⟩
        · -- `v ≠ a`: split `Q1 : a → v` (`1 ≤ Q1.length`, `u ∉ Q1.support`)!
          have hQ1_pos : 1 ≤ Q1.length := by
            by_contra h0; exact hva (Walk.eq_of_length_eq_zero (p := Q1) (by omega)).symm
          obtain ⟨v_minus, R1, hadj1, hR1p, hR1sub, hR1v, hR1u, hR1l⟩ :=
            split_before_v Q1 hQ1p hQ1_pos hu_notQ1
          have hR1_Q2 : ∀ z ∈ R1.support, z ∉ Q2.support := fun z hz1 hz2 ↦
            (hR1sub z hz1).2 (hQ1_Q2 z (hR1sub z hz1).1 hz2)
          have hR1_Rmt : ∀ z ∈ R1.support, z ∉ Rmt.support := fun z hz1 hz2 ↦
            hR1_Q2 z hz1 (Walk.support_takeUntil_subset_support Q2 huQ2 (hRmt_in z hz2).1)
          have hR1_R3 : ∀ z ∈ R1.support, z ∉ R3.support := fun z hz1 hz2 ↦
            hR1_Q2 z hz1 (Walk.support_dropUntil_subset_support Q2 huQ2 (hR3s ▸ hz2))
          rcases hadj1 with hvm_v | hvm_u <;> rcases hv_vp_G with hv_vpG | hu_vpG
          · -- `G.Adj v_minus v` and `G.Adj v v_plus`: `R1 — v — Rmt — R3`!
            let W1 : G.Walk a u := R1.append (Walk.cons hvm_v (Walk.cons hv_vpG Rmt))
            have hW1p : W1.IsPath := walk_append_isPath hR1p
              (Walk.IsPath.cons (Walk.IsPath.cons hRmtp (fun h ↦ (hRmt_in v h).2 rfl))
                (by simp [hvm_v.ne, hR1_Rmt v_minus R1.end_mem_support]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | rfl | hz2
                · rfl
                · exact (hR1v hz1).elim
                · exact (hR1_Rmt z hz1 hz2).elim
            let W : G.Walk a b := W1.append R3
            have hWp : W.IsPath := walk_append_isPath hW1p hR3p fun z hz1 hz2 ↦ by
              rw [Walk.support_append, List.mem_append] at hz1
              rcases hz1 with hz1 | hz1
              · exact (hR1_R3 z hz1 hz2).elim
              · have hm := List.mem_of_mem_tail hz1
                simp only [Walk.support_cons, List.mem_cons] at hm
                rcases hm with rfl | rfl | hm
                · exact (hR1_R3 z R1.end_mem_support hz2).elim
                · exact (hv_notQ3 (hR3s ▸ hz2)).elim
                · exact hRmt_R3 z hm hz2
            exact ⟨W, hWp, by simp [W, W1, Walk.length_append]; omega⟩
          · -- `G.Adj v_minus v` and `G.Adj u v_plus` (`1 ≤ Rmt.length`):
            -- `R1 — v — u_minus — Rmm.reverse — v_plus — u — R3`!
            have hRmt_pos : 1 ≤ Rmt.length := by
              by_contra h0
              exact hu_vpG.ne (Walk.eq_of_length_eq_zero (p := Rmt) (by omega)).symm
            obtain ⟨u_minus, Rmm, _, hum_v, hRmmp, hRmm_in, hRmml⟩ := hRmt_split_last hRmt_pos
            let W0 : G.Walk v u :=
              (Walk.cons hum_v.symm Rmm.reverse).append (Walk.cons hu_vpG.symm .nil)
            have hW0p : W0.IsPath := walk_append_isPath
              (Walk.IsPath.cons hRmmp.reverse (fun h ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at h
                exact (hRmt_in v (hRmm_in v h).1).2 rfl))
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hu_vpG.ne']))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | hEq
                · rfl
                · rw [Walk.support_cons, List.mem_cons] at hz1
                  rcases hz1 with hEq2 | hz1
                  · exact (huv.ne (hEq.symm.trans hEq2)).elim
                  · rw [Walk.support_reverse, List.mem_reverse] at hz1
                    exact ((hRmm_in z hz1).2 hEq).elim
            have hW0_in : ∀ z ∈ W0.support, z = v ∨ z ∈ Rmt.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with hz | hz
              · rw [Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact Or.inl rfl
                · rw [Walk.support_reverse, List.mem_reverse] at hz
                  exact Or.inr (hRmm_in z hz).1
              · have hm := List.mem_of_mem_tail hz
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl
                · exact Or.inr Rmt.start_mem_support
                · exact Or.inr Rmt.end_mem_support
            let W1 : G.Walk a u := R1.append (Walk.cons hvm_v W0)
            have hW1p : W1.IsPath := walk_append_isPath hR1p
              (Walk.IsPath.cons hW0p fun h ↦ (hW0_in v_minus h).elim
                (fun hEq ↦ hR1v (hEq ▸ R1.end_mem_support))
                (hR1_Rmt v_minus R1.end_mem_support))
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | hz2
                · rfl
                · exact ((hW0_in z hz2).elim (fun hEq ↦ hR1v (hEq ▸ hz1)) (hR1_Rmt z hz1)).elim
            let W : G.Walk a b := W1.append R3
            have hWp : W.IsPath := walk_append_isPath hW1p hR3p fun z hz1 hz2 ↦ by
              rw [Walk.support_append, List.mem_append] at hz1
              rcases hz1 with hz1 | hz1
              · exact (hR1_R3 z hz1 hz2).elim
              · have hm := List.mem_of_mem_tail hz1
                rw [Walk.support_cons, List.mem_cons] at hm
                rcases hm with rfl | hm
                · exact (hR1_R3 z R1.end_mem_support hz2).elim
                · rcases hW0_in z hm with rfl | hm
                  · exact (hv_notQ3 (hR3s ▸ hz2)).elim
                  · exact hRmt_R3 z hm hz2
            exact ⟨W, hWp, by simp [W, W1, W0, Walk.length_append, Walk.length_reverse]; omega⟩
          · -- `G.Adj v_minus u` and `G.Adj v v_plus`:
            -- `R1 — u — Rmt.reverse — v_plus — v — u_plus — R3t`!
            let W0 : G.Walk u v := Rmt.reverse.append (Walk.cons hv_vpG.symm .nil)
            have hW0p : W0.IsPath := walk_append_isPath hRmtp.reverse
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv_vpG.ne']))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | hEq
                · rfl
                · rw [Walk.support_reverse, List.mem_reverse] at hz1
                  exact ((hRmt_in z hz1).2 hEq).elim
            have hW0_in : ∀ z ∈ W0.support, z = v ∨ z ∈ Rmt.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with hz | hz
              · rw [Walk.support_reverse, List.mem_reverse] at hz; exact Or.inr hz
              · have hm := List.mem_of_mem_tail hz
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl
                · exact Or.inr Rmt.start_mem_support
                · exact Or.inl rfl
            let W1 : G.Walk a v := R1.append (Walk.cons hvm_u W0)
            have hW1p : W1.IsPath := walk_append_isPath hR1p
              (Walk.IsPath.cons hW0p fun h ↦ (hW0_in v_minus h).elim
                (fun hEq ↦ hR1v (hEq ▸ R1.end_mem_support))
                (hR1_Rmt v_minus R1.end_mem_support))
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | hz2
                · rfl
                · exact ((hW0_in z hz2).elim (fun hEq ↦ hR1v (hEq ▸ hz1)) (hR1_Rmt z hz1)).elim
            let W : G.Walk a b := W1.append (Walk.cons hv_up R3t)
            have hWp : W.IsPath := walk_append_isPath hW1p
              (Walk.IsPath.cons hR3t_p fun h ↦ hv_notQ3 (hR3t_in v h).1)
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | hz2
                · rfl
                · rw [Walk.support_append, List.mem_append] at hz1
                  rcases hz1 with hz1 | hz1
                  · exact (hR1_R3 z hz1 (hR3s ▸ (hR3t_in z hz2).1)).elim
                  · have hm := List.mem_of_mem_tail hz1
                    rw [Walk.support_cons, List.mem_cons] at hm
                    rcases hm with rfl | hm
                    · exact (hR1_R3 z R1.end_mem_support (hR3s ▸ (hR3t_in _ hz2).1)).elim
                    · rcases hW0_in z hm with hEq | hm
                      · exact (hv_notQ3 (hEq ▸ (hR3t_in z hz2).1)).elim
                      · exact ((hR3t_in z hz2).2 (hRmt_R3 z hm (hR3s ▸ (hR3t_in z hz2).1))).elim
            exact ⟨W, hWp, by simp [W, W1, W0, Walk.length_append, Walk.length_reverse]; omega⟩
          · -- `G.Adj v_minus u` and `G.Adj u v_plus` (`1 ≤ Rmt.length`):
            -- `R1 — u — v_plus — Rmm — u_minus — v — u_plus — R3t`!
            have hRmt_pos : 1 ≤ Rmt.length := by
              by_contra h0
              exact hu_vpG.ne (Walk.eq_of_length_eq_zero (p := Rmt) (by omega)).symm
            obtain ⟨u_minus, Rmm, _, hum_v, hRmmp, hRmm_in, hRmml⟩ := hRmt_split_last hRmt_pos
            let W0 : G.Walk u v := (Walk.cons hu_vpG Rmm).append (Walk.cons hum_v .nil)
            have hW0p : W0.IsPath := walk_append_isPath
              (Walk.IsPath.cons hRmmp (fun h ↦ (hRmm_in u h).2 rfl))
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hum_v.ne]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | hEq
                · rfl
                · rw [Walk.support_cons, List.mem_cons] at hz1
                  rcases hz1 with hEq2 | hz1
                  · exact (huv.ne' (hEq.symm.trans hEq2)).elim
                  · exact ((hRmt_in z (hRmm_in z hz1).1).2 hEq).elim
            have hW0_in : ∀ z ∈ W0.support, z = v ∨ z ∈ Rmt.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with hz | hz
              · rw [Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact Or.inr Rmt.end_mem_support
                · exact Or.inr (hRmm_in z hz).1
              · have hm := List.mem_of_mem_tail hz
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hm
                rcases hm with hEq | rfl
                · exact Or.inr (hEq ▸ (hRmm_in u_minus Rmm.end_mem_support).1)
                · exact Or.inl rfl
            let W1 : G.Walk a v := R1.append (Walk.cons hvm_u W0)
            have hW1p : W1.IsPath := walk_append_isPath hR1p
              (Walk.IsPath.cons hW0p fun h ↦ (hW0_in v_minus h).elim
                (fun hEq ↦ hR1v (hEq ▸ R1.end_mem_support))
                (hR1_Rmt v_minus R1.end_mem_support))
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | hz2
                · rfl
                · exact ((hW0_in z hz2).elim (fun hEq ↦ hR1v (hEq ▸ hz1)) (hR1_Rmt z hz1)).elim
            let W : G.Walk a b := W1.append (Walk.cons hv_up R3t)
            have hWp : W.IsPath := walk_append_isPath hW1p
              (Walk.IsPath.cons hR3t_p fun h ↦ hv_notQ3 (hR3t_in v h).1)
              fun z hz1 hz2 ↦ by
                rw [Walk.support_cons, List.mem_cons] at hz2
                rcases hz2 with rfl | hz2
                · rfl
                · rw [Walk.support_append, List.mem_append] at hz1
                  rcases hz1 with hz1 | hz1
                  · exact (hR1_R3 z hz1 (hR3s ▸ (hR3t_in z hz2).1)).elim
                  · have hm := List.mem_of_mem_tail hz1
                    rw [Walk.support_cons, List.mem_cons] at hm
                    rcases hm with rfl | hm
                    · exact (hR1_R3 z R1.end_mem_support (hR3s ▸ (hR3t_in _ hz2).1)).elim
                    · rcases hW0_in z hm with hEq | hm
                      · exact (hv_notQ3 (hEq ▸ (hR3t_in z hz2).1)).elim
                      · exact ((hR3t_in z hz2).2 (hRmt_R3 z hm (hR3s ▸ (hR3t_in z hz2).1))).elim
            exact ⟨W, hWp, by simp [W, W1, W0, Walk.length_append]; omega⟩
      by_cases hu_after : u ∈ P2.support
      · obtain ⟨R, hRp, hRl⟩ := hlift_ord P hP hux huy hvP hu_after
        exact ⟨R, hRp, hk.trans hRl⟩
      · have hv_rev : v ∈ P.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
        have hu_P1 : u ∈ P1.support := by
          rw [← hP12, Walk.support_append, List.mem_append] at huP
          exact huP.resolve_right fun h ↦ hu_after (List.mem_of_mem_tail h)
        have hu_rev2 : u ∈ (P.reverse.dropUntil v hv_rev).support := by
          have htake_sub : ∀ {a b c : V} (W1 : (kelmansGraph G u v).Walk a b)
              (W2 : (kelmansGraph G u v).Walk b c) (h1 : v ∈ W1.support)
              (h12 : v ∈ (W1.append W2).support),
              ∀ z ∈ ((W1.append W2).takeUntil v h12).support, z ∈ W1.support := by
            intro a b c W1 W2
            induction W1 with
            | @nil w0 =>
              intro h1 h12 z hz
              have hEq : v = w0 := by simpa using h1
              subst hEq
              simp only [Walk.nil_append] at hz
              have htake : W2.takeUntil v h12 = .nil := by
                cases W2 <;> simp [Walk.takeUntil]
              rw [htake] at hz
              simpa using hz
            | @cons a d b had rest ih =>
              intro h1 h12 z hz
              by_cases hav : a = v
              · subst hav
                have htake : ((Walk.cons had rest).append W2).takeUntil a h12 = .nil := by
                  simp [Walk.cons_append]
                rw [htake] at hz
                have : z = a := by simpa using hz
                subst this; exact List.mem_cons_self
              · have h1' : v ∈ rest.support := by
                  simp only [Walk.support_cons, List.mem_cons] at h1
                  exact h1.resolve_left (Ne.symm hav)
                have h12' : v ∈ (rest.append W2).support := by
                  simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at h12
                  exact h12.resolve_left (Ne.symm hav)
                have hcons : ((Walk.cons had rest).append W2).takeUntil v h12 =
                    Walk.cons had ((rest.append W2).takeUntil v h12') := by
                  simp [Walk.cons_append, Walk.takeUntil, hav]
                rw [hcons, Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih W2 h1' h12' z hz)
          have hrev : P2.reverse.append P1.reverse = P.reverse := by
            rw [← Walk.reverse_append, hP12]
          have hu_not_take : u ∉ (P.reverse.takeUntil v hv_rev).support := by
            have hgen : ∀ (W : (kelmansGraph G u v).Walk y x) (hvW : v ∈ W.support),
                W = P2.reverse.append P1.reverse → u ∉ (W.takeUntil v hvW).support := by
              intro W hvW hEq hu_t
              subst hEq
              have hu_P2r : u ∈ P2.reverse.support :=
                htake_sub P2.reverse P1.reverse P2.reverse.end_mem_support hvW u hu_t
              rw [Walk.support_reverse, List.mem_reverse] at hu_P2r
              exact hu_after hu_P2r
            exact hgen P.reverse hv_rev hrev.symm
          have hu_rev : u ∈ P.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact huP
          rw [← Walk.take_spec P.reverse hv_rev, Walk.support_append, List.mem_append] at hu_rev
          exact List.mem_of_mem_tail (hu_rev.resolve_left hu_not_take)
        obtain ⟨R, hRp, hRl⟩ := hlift_ord P.reverse hP.reverse huy hux hv_rev hu_rev2
        exact ⟨R.reverse, hRp.reverse, by
          rw [Walk.length_reverse]; rw [Walk.length_reverse] at hRl; omega⟩

/-! ### 2. `2`-connectivity preservation lemmas (Li–Ning Lemma 3.2) -/

/-- **Lemma 3.2(v)**: If `G` is `2`-connected, `|V| ≥ 4`, and `N_G(v)` is a clique, then `G - v`
is `2`-connected. -/
theorem isVertexConnected_two_erase_of_isClique_neighborFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Fintype.card V)
    {v : V} (hclique : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, a ≠ b → G.Adj a b) :
    (G.induce ({v}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 3 ≤ Fintype.card ({v}ᶜ : Set V))
  · intro s hs a b
    -- Image `sV ⊆ V` has `sV.encard < 2`, so `G - sV` is connected!
    let sV : Set V := Subtype.val '' s
    have hsV_lt : sV.encard < 2 := lt_of_le_of_lt (Set.encard_image_le _ _) hs
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hsV_lt
      ⟨a.1.1, fun ⟨x, hx, hEq⟩ ↦ a.2 (Subtype.ext hEq ▸ hx)⟩
      ⟨b.1.1, fun ⟨x, hx, hEq⟩ ↦ b.2 (Subtype.ext hEq ▸ hx)⟩
    let pG : G.Walk a.1.1 b.1.1 := p.toPath.1.map (Embedding.induce (G := G) sVᶜ).toHom
    have hpG_p : pG.IsPath := p.toPath.2.map Subtype.val_injective
    have hpG_sV : ∀ z ∈ pG.support, z ∉ sV := fun z hz ↦ by
      obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz; exact y.2
    -- Lift a walk in `G` avoiding `v` and `sV` to `(G.induce {v}ᶜ).induce sᶜ`.
    have hlift : ∀ (w : G.Walk a.1.1 b.1.1),
        v ∉ w.support → (∀ z ∈ w.support, z ∉ sV) →
        ((G.induce ({v}ᶜ : Set V)).induce sᶜ).Reachable a b := fun w hwv hwsV ↦ by
      suffices ∀ {c d : V} (wc : G.Walk c d) (hc : c ≠ v) (hd : d ≠ v)
          (hcs : (⟨c, hc⟩ : ({v}ᶜ : Set V)) ∉ s) (hds : (⟨d, hd⟩ : ({v}ᶜ : Set V)) ∉ s),
          v ∉ wc.support → (∀ z ∈ wc.support, z ∉ sV) →
          ((G.induce ({v}ᶜ : Set V)).induce sᶜ).Reachable
            ⟨⟨c, hc⟩, hcs⟩ ⟨⟨d, hd⟩, hds⟩ from
        this w a.1.2 b.1.2 a.2 b.2 hwv hwsV
      intro c d wc
      induction wc with
      | nil => intro _ _ _ _ _ _; exact Reachable.refl _
      | @cons c e d hce rest ih =>
        intro hc hd hcs hds hwv hwsV
        have hev : e ≠ v := fun h ↦ hwv (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        have hes : (⟨e, hev⟩ : ({v}ᶜ : Set V)) ∉ s := fun h ↦
          hwsV e (List.mem_cons_of_mem _ rest.start_mem_support) ⟨⟨e, hev⟩, h, rfl⟩
        exact (Adj.reachable (show ((G.induce ({v}ᶜ : Set V)).induce sᶜ).Adj
          ⟨⟨c, hc⟩, hcs⟩ ⟨⟨e, hev⟩, hes⟩ from hce)).trans
          (ih hev hd hes hds (fun h ↦ hwv (List.mem_cons_of_mem _ h))
            (fun z hz ↦ hwsV z (List.mem_cons_of_mem _ hz)))
    by_cases hv_in : v ∉ pG.support
    · exact hlift pG hv_in hpG_sV
    · push Not at hv_in
      -- `pG` visits `v` with predecessor `c1 ∈ N(v)` and successor `c2 ∈ N(v)`; shortcut `c1 — c2`!
      let p1 := pG.takeUntil v hv_in
      let p2 := pG.dropUntil v hv_in
      have hp1_pos : 1 ≤ p1.length := by
        by_contra h0; exact a.1.2 (Walk.eq_of_length_eq_zero (p := p1) (by omega))
      have hp2_pos : 1 ≤ p2.length := by
        by_contra h0; exact b.1.2 (Walk.eq_of_length_eq_zero (p := p2) (by omega)).symm
      obtain ⟨c1, hvc1, p1t, hdef1⟩ :=
        walk_cons_of_pos p1.reverse (by rw [Walk.length_reverse]; exact hp1_pos)
      obtain ⟨c2, hvc2, p2t, hdef2⟩ := walk_cons_of_pos p2 hp2_pos
      have hc1_ne_c2 : c1 ≠ c2 := fun hEq ↦ by
        have hnd := hpG_p.support_nodup
        rw [← Walk.take_spec pG hv_in, Walk.support_append, List.nodup_append] at hnd
        have hc1_p1 : c1 ∈ p1.support := by
          have : c1 ∈ p1.reverse.support := by
            rw [hdef1, Walk.support_cons]; exact List.mem_cons_of_mem _ p1t.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hc2_p2t : c2 ∈ p2.support.tail := by
          rw [hdef2, Walk.support_cons]; exact p2t.start_mem_support
        exact hnd.2.2 c1 hc1_p1 c2 (hEq ▸ hc2_p2t) hEq
      have hc1c2 : G.Adj c1 c2 :=
        hclique c1 ((G.mem_neighborFinset v c1).mpr hvc1)
          c2 ((G.mem_neighborFinset v c2).mpr hvc2) hc1_ne_c2
      let w : G.Walk a.1.1 b.1.1 := p1t.reverse.append (Walk.cons hc1c2 p2t)
      have hv_not_p1t : v ∉ p1t.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        have hp1r : p1.reverse.IsPath := (hpG_p.takeUntil hv_in).reverse
        have hnd := (hdef1 ▸ hp1r).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hv_not_p2t : v ∉ p2t.support := by
        have hp2p : p2.IsPath := hpG_p.dropUntil hv_in
        have hnd := (hdef2 ▸ hp2p).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      refine hlift w (fun h ↦ ?_) (fun z hz ↦ hpG_sV z ?_)
      · rw [Walk.support_append, List.mem_append] at h
        rcases h with h | h
        · exact hv_not_p1t h
        · have hm := List.mem_of_mem_tail h
          rw [Walk.support_cons, List.mem_cons] at hm
          exact hm.elim (fun hEq ↦ hvc1.ne hEq) hv_not_p2t
      · rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [Walk.support_reverse, List.mem_reverse] at hz
          have h1 : z ∈ p1.reverse.support := by
            rw [hdef1, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          rw [Walk.support_reverse, List.mem_reverse] at h1
          exact Walk.support_takeUntil_subset_support pG hv_in h1
        · have hm := List.mem_of_mem_tail hz
          rw [Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm
          · have h1 : z ∈ p1.reverse.support := by
              rw [hdef1, Walk.support_cons]; exact List.mem_cons_of_mem _ p1t.start_mem_support
            rw [Walk.support_reverse, List.mem_reverse] at h1
            exact Walk.support_takeUntil_subset_support pG hv_in h1
          · exact Walk.support_dropUntil_subset_support pG hv_in
              (show z ∈ p2.support by
                rw [hdef2, Walk.support_cons]; exact List.mem_cons_of_mem _ hm)

/-- **Lemma 3.2(iv)**: If `G` is `2`-connected, `{x, y}` is a `2`-cut (or arbitrary pair), and `S`
is a nonempty union of connected components of `G - {x, y}` (i.e., `S` is disjoint from `{x, y}`
and closed under adjacency outside `{x, y}`), then `G[S ∪ {x, y}] + xy` is `2`-connected. -/
theorem isVertexConnected_two_of_two_cut_add_edge
    [DecidableEq V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    {S : Finset V} (hS_ne : S.Nonempty) (hxS : x ∉ S) (hyS : y ∉ S)
    (hS_closed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ x → b ≠ y → b ∈ S) :
    let U : Finset V := insert x (insert y S)
    let G' : SimpleGraph (U : Set V) :=
      (G.induce (U : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(⟨x, Finset.mem_insert_self _ _⟩,
        ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
    G'.IsVertexConnected 2 := by
  classical
  intro U G'
  have hxU : x ∈ U := Finset.mem_insert_self _ _
  have hyU : y ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hU_card : 3 ≤ U.card := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxS]),
      Finset.card_insert_of_notMem hyS]
    have := hS_ne.card_pos; omega
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hU_card
  · intro s hs a b
    let sV : Set V := Subtype.val '' s
    have hsV_lt : sV.encard < 2 := lt_of_le_of_lt (Set.encard_image_le _ _) hs
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hsV_lt
      ⟨a.1.1, fun ⟨w, hw, hEq⟩ ↦ a.2 (Subtype.ext hEq ▸ hw)⟩
      ⟨b.1.1, fun ⟨w, hw, hEq⟩ ↦ b.2 (Subtype.ext hEq ▸ hw)⟩
    let pG : G.Walk a.1.1 b.1.1 := p.toPath.1.map (Embedding.induce (G := G) sVᶜ).toHom
    have hpG_sV : ∀ z ∈ pG.support, z ∉ sV := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := mem_support_map_induce_menger hz; exact w.2
    -- Induction on `pG.length`: whenever `pG` leaves `U`, it exits via `x` or `y` and re-enters
    -- via the other of `{x, y}`, which we shortcut using the added edge `xy`!
    suffices ∀ (n : ℕ) {c d : (sᶜ : Set (U : Set V))} (w : G.Walk c.1.1 d.1.1),
        w.length ≤ n → (∀ z ∈ w.support, z ∉ sV) → (G'.induce sᶜ).Reachable c d from
      this pG.length pG le_rfl hpG_sV
    intro n
    induction n with
    | zero =>
      intro c d w hw _
      have hEq : c.1.1 = d.1.1 := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
      have hcd : c = d := Subtype.ext (Subtype.ext hEq)
      rw [hcd]
    | succ n ih =>
      intro c d w hw hwsV
      by_cases hw0 : w.length = 0
      · have hEq : c.1.1 = d.1.1 := Walk.eq_of_length_eq_zero hw0
        have hcd : c = d := Subtype.ext (Subtype.ext hEq)
        rw [hcd]
      · obtain ⟨e, hce, rest, hdef⟩ := walk_cons_of_pos w (by omega)
        have hrest_le : rest.length ≤ n := by
          have := congrArg Walk.length hdef; rw [Walk.length_cons] at this; omega
        have hrest_sV : ∀ z ∈ rest.support, z ∉ sV := fun z hz ↦
          hwsV z (by rw [hdef, Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
        by_cases heU : e ∈ U
        · have hes : (⟨e, heU⟩ : (U : Set V)) ∉ s := fun h ↦
            hrest_sV e rest.start_mem_support ⟨⟨e, heU⟩, h, rfl⟩
          have hadj : (G'.induce sᶜ).Adj c ⟨⟨e, heU⟩, hes⟩ := Or.inl hce
          exact hadj.reachable.trans (ih rest hrest_le hrest_sV)
        · -- `e ∉ U`, so `c.1.1 ∈ {x, y}` (by `hS_closed`!). Find first return of `rest` to `U`.
          have hc_xy : c.1.1 = x ∨ c.1.1 = y := by
            have hcU := c.1.2
            rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at hcU
            rcases hcU with h | h | hS
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              have hex : e ≠ x := fun h ↦ heU (h ▸ hxU)
              have hey : e ≠ y := fun h ↦ heU (h ▸ hyU)
              exact heU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (hS_closed c.1.1 hS e hce hex hey)))
          have hexU : ∃ z ∈ rest.support, z ∈ U := ⟨d.1.1, rest.end_mem_support, d.1.2⟩
          obtain ⟨z, hz_supp, hzU, hz_first⟩ := exists_first_mem_walk rest (fun z ↦ z ∈ U) hexU
          let rest2 := rest.dropUntil z hz_supp
          have hrest2_le : rest2.length ≤ n :=
            (Walk.length_dropUntil_le_length rest hz_supp).trans hrest_le
          have hrest2_sV : ∀ w' ∈ rest2.support, w' ∉ sV := fun w' hw' ↦
            hrest_sV w' (Walk.support_dropUntil_subset_support rest hz_supp hw')
          have hzs : (⟨z, hzU⟩ : (U : Set V)) ∉ s := fun h ↦
            hrest_sV z hz_supp ⟨⟨z, hzU⟩, h, rfl⟩
          -- The vertex before `z` on `rest` is outside `U`, so `z ∈ {x, y}`!
          have hz_xy : z = x ∨ z = y := by
            have hpre_pos : 1 ≤ (rest.takeUntil z hz_supp).length := by
              by_contra h0
              exact heU
                ((Walk.eq_of_length_eq_zero (p := rest.takeUntil z hz_supp) (by omega)) ▸ hzU)
            obtain ⟨z_pre, hzzpre, _, hdef'⟩ := walk_cons_of_pos
              (rest.takeUntil z hz_supp).reverse (by rw [Walk.length_reverse]; exact hpre_pos)
            have hzpre_in : z_pre ∈ (rest.takeUntil z hz_supp).support := by
              have h1 : z_pre ∈ (rest.takeUntil z hz_supp).reverse.support := by
                rw [hdef', Walk.support_cons]
                exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
              rwa [Walk.support_reverse, List.mem_reverse] at h1
            have hzpre_notU : z_pre ∉ U := fun h ↦
              hzzpre.ne' (hz_first z_pre hzpre_in h)
            rw [Finset.mem_insert, Finset.mem_insert] at hzU
            rcases hzU with h | h | hS
            · exact Or.inl h
            · exact Or.inr h
            · exfalso
              exact hzpre_notU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (hS_closed z hS z_pre hzzpre (fun h ↦ hzpre_notU (h ▸ hxU))
                  (fun h ↦ hzpre_notU (h ▸ hyU)))))
          have hcz : (G'.induce sᶜ).Reachable c ⟨⟨z, hzU⟩, hzs⟩ := by
            by_cases hEq : c.1.1 = z
            · have : c = ⟨⟨z, hzU⟩, hzs⟩ := Subtype.ext (Subtype.ext hEq)
              rw [this]
            · have hadj : (G'.induce sᶜ).Adj c ⟨⟨z, hzU⟩, hzs⟩ := by
                refine Or.inr ⟨?_, fun h ↦ hEq (congrArg Subtype.val h)⟩
                change s(c.1, (⟨z, hzU⟩ : (U : Set V))) ∈
                  ({s(⟨x, hxU⟩, ⟨y, hyU⟩)} : Set (Sym2 (U : Set V)))
                rw [Set.mem_singleton_iff]
                rcases hc_xy with hcx | hcy <;> rcases hz_xy with hzx | hzy
                · exact (hEq (hcx.trans hzx.symm)).elim
                · congr 1 <;> ext <;> simp [hcx, hzy]
                · rw [Sym2.eq_swap]; congr 1 <;> ext <;> simp [hcy, hzx]
                · exact (hEq (hcy.trans hzy.symm)).elim
              exact hadj.reachable
          exact hcz.trans (ih rest2 hrest2_le hrest2_sV)

/-- **Lemma 3.2(i)**: If `G` is `2`-connected and `B ⊆ V \ {u}` is an end-block of `G - u` with
cut-vertex `c ∈ B` (so `B \ {c}` is nonempty and closed under `G`-adjacency outside `{u}`), then
`u` has at least one neighbor in `B \ {c}`. -/
theorem exists_adj_inner_of_end_block_erase
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {u c : V}
    {B : Finset V} (huB : u ∉ B) (hcB : c ∈ B) (hB2 : ∃ w ∈ B, w ≠ c)
    (hB_closed : ∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B) :
    ∃ w ∈ B, w ≠ c ∧ G.Adj u w := by
  classical
  by_contra hno
  push Not at hno
  rcases hB2 with ⟨w₀, hw₀B, hw₀c⟩
  have huc : u ≠ c := fun h ↦ huB (h ▸ hcB)
  have hpre := (isVertexConnected_iff.mp h2).2 (s := {c}) (by rw [Set.encard_singleton]; decide)
  obtain ⟨p⟩ := hpre ⟨w₀, hw₀c⟩ ⟨u, huc⟩
  let pG : G.Walk w₀ u := p.map (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom
  have hc_not : c ∉ pG.support := fun h ↦ by
    obtain ⟨z, _, hzc⟩ := mem_support_map_induce_menger h; exact z.2 hzc
  -- Induction along `pG`: every vertex of `pG` lies in `B \ {c}`, contradicting `u ∉ B`!
  have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ B → c ∉ q.support → b ∈ B := by
    intro a b q
    induction q with
    | nil => intro ha _; exact ha
    | @cons a d b had rest ih =>
      intro ha hc
      have hac : a ≠ c := fun h ↦ hc (h ▸ List.mem_cons_self)
      have hdu : d ≠ u := fun h ↦ hno a ha hac (h ▸ had.symm)
      exact ih (hB_closed a ha hac d had hdu) (fun h ↦ hc (List.mem_cons_of_mem _ h))
  exact huB (hstay pG hw₀B hc_not)

/-- **Kelmans `2`-connectivity**: if `G` is `2`-connected, `G.Adj u v`, and every vertex in
`V \ {u, v}` can reach some common neighbor in `N_G(u) ∩ N_G(v)` within `G - {u, v}`, then
`kelmansGraph G u v` is `2`-connected. -/
theorem isVertexConnected_two_kelmansGraph {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {u v : V} (huv : G.Adj u v)
    (hreach_common : ∀ (w : V) (hwu : w ≠ u) (hwv : w ≠ v),
      ∃ (a : V) (hua : G.Adj u a) (hva : G.Adj v a),
        (G.induce ({u, v}ᶜ : Set V)).Reachable
          ⟨w, by simp [hwu, hwv]⟩
          ⟨a, by simp [hua.ne', hva.ne']⟩) :
    (kelmansGraph G u v).IsVertexConnected 2 := by
  classical
  let G' := kelmansGraph G u v
  -- Lift a walk in `G - {u, v}` to `G' - s` (when `s ⊆ {u, v}`).
  have hlift_uv : ∀ {s : Set V} (hs : s ⊆ ({u, v} : Set V)) {a b : V}
      (ha : a ≠ u ∧ a ≠ v) (hb : b ≠ u ∧ b ≠ v),
      (G.induce ({u, v}ᶜ : Set V)).Reachable
        ⟨a, by simp [ha.1, ha.2]⟩ ⟨b, by simp [hb.1, hb.2]⟩ →
      (G'.induce sᶜ).Reachable
        ⟨a, fun h ↦ (hs h).elim (fun e ↦ ha.1 e) (fun e ↦ ha.2 e)⟩
        ⟨b, fun h ↦ (hs h).elim (fun e ↦ hb.1 e) (fun e ↦ hb.2 e)⟩ := by
    intro s hs a b ha hb ⟨w⟩
    suffices ∀ {x y : ({u, v}ᶜ : Set V)} (p : (G.induce ({u, v}ᶜ : Set V)).Walk x y),
        (G'.induce sᶜ).Reachable ⟨x.1, fun h ↦ x.2 (hs h)⟩ ⟨y.1, fun h ↦ y.2 (hs h)⟩ from
      this w
    intro x y p
    induction p with
    | nil => exact Reachable.refl _
    | @cons x z y hxz rest ih =>
      have hxu : x.1 ≠ u := fun h ↦ x.2 (Or.inl h)
      have hxv : x.1 ≠ v := fun h ↦ x.2 (Or.inr h)
      have hzu : z.1 ≠ u := fun h ↦ z.2 (Or.inl h)
      have hzv : z.1 ≠ v := fun h ↦ z.2 (Or.inr h)
      have hadj : (G'.induce sᶜ).Adj ⟨x.1, fun h ↦ x.2 (hs h)⟩ ⟨z.1, fun h ↦ z.2 (hs h)⟩ :=
        (kelmansGraph_adj_other_iff hxu hxv hzu hzv).mpr hxz
      exact hadj.reachable.trans ih
  rw [isVertexConnected_iff]
  refine ⟨(isVertexConnected_iff.mp h2).1, fun s hs a b ↦ ?_⟩
  by_cases hemp : s = ∅
  · subst hemp
    -- Connectedness: every vertex reaches `v` (via `u — v` or via a common neighbor `a`!).
    have hto_v : ∀ x : (∅ᶜ : Set V), (G'.induce (∅ : Set V)ᶜ).Reachable x ⟨v, by simp⟩ := by
      intro x
      by_cases hxv : x.1 = v
      · have : x = ⟨v, by simp⟩ := Subtype.ext hxv; rw [this]
      · by_cases hxu : x.1 = u
        · have : x = ⟨u, by simp⟩ := Subtype.ext hxu
          rw [this]; exact Adj.reachable (kelmansGraph_adj_uv huv)
        · obtain ⟨c, huc, hvc, hrc⟩ := hreach_common x.1 hxu hxv
          have h1 := hlift_uv (Set.empty_subset _) ⟨hxu, hxv⟩ ⟨huc.ne', hvc.ne'⟩ hrc
          have h2 : (G'.induce (∅ : Set V)ᶜ).Adj ⟨c, by simp⟩ ⟨v, by simp⟩ :=
            ((kelmansGraph_adj_v_iff huv.ne huc.ne' hvc.ne').mpr (Or.inl hvc)).symm
          exact h1.trans h2.reachable
    exact (hto_v a).trans (hto_v b).symm
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hs_eq : s = {z} := by
      ext w; simp only [Set.mem_singleton_iff]
      constructor
      · intro hw; by_contra hne
        have hle : ({z, w} : Set V).encard ≤ s.encard :=
          Set.encard_le_encard (Set.pair_subset hz hw)
        rw [Set.encard_pair (Ne.symm hne)] at hle; exact not_lt_of_ge hle hs
      · rintro rfl; exact hz
    subst hs_eq
    by_cases hzu : z = u
    · subst hzu
      have hto_v : ∀ x : ({z}ᶜ : Set V),
          (G'.induce ({z}ᶜ : Set V)).Reachable x ⟨v, huv.ne'⟩ := by
        intro x
        by_cases hxv : x.1 = v
        · have : x = ⟨v, huv.ne'⟩ := Subtype.ext hxv; rw [this]
        · obtain ⟨c, huc, hvc, hrc⟩ := hreach_common x.1 x.2 hxv
          have h1 := hlift_uv (Set.singleton_subset_iff.mpr (Or.inl rfl))
            ⟨x.2, hxv⟩ ⟨huc.ne', hvc.ne'⟩ hrc
          have h2 : (G'.induce ({z}ᶜ : Set V)).Adj ⟨c, huc.ne'⟩ ⟨v, huv.ne'⟩ :=
            ((kelmansGraph_adj_v_iff huv.ne huc.ne' hvc.ne').mpr (Or.inl hvc)).symm
          exact h1.trans h2.reachable
      exact (hto_v a).trans (hto_v b).symm
    · by_cases hzv : z = v
      · subst hzv
        have hto_u : ∀ x : ({z}ᶜ : Set V),
            (G'.induce ({z}ᶜ : Set V)).Reachable x ⟨u, huv.ne⟩ := by
          intro x
          by_cases hxu : x.1 = u
          · have : x = ⟨u, huv.ne⟩ := Subtype.ext hxu; rw [this]
          · obtain ⟨c, huc, hvc, hrc⟩ := hreach_common x.1 hxu x.2
            have h1 := hlift_uv (Set.singleton_subset_iff.mpr (Or.inr rfl))
              ⟨hxu, x.2⟩ ⟨huc.ne', hvc.ne'⟩ hrc
            have h2 : (G'.induce ({z}ᶜ : Set V)).Adj ⟨c, hvc.ne'⟩ ⟨u, huv.ne⟩ :=
              ((kelmansGraph_adj_u_iff huv.ne huc.ne' hvc.ne').mpr ⟨huc, hvc⟩).symm
            exact h1.trans h2.reachable
        exact (hto_u a).trans (hto_u b).symm
      · -- `z ∉ {u, v}`: take any walk in `G - z` and rewrite each step in `G' - z` via `u — v`!
        obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hs a b
        have huv' : (G'.induce ({z}ᶜ : Set V)).Adj ⟨u, Ne.symm hzu⟩ ⟨v, Ne.symm hzv⟩ :=
          kelmansGraph_adj_uv huv
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y w hxy rest ih =>
          have hstep : (G'.induce ({z}ᶜ : Set V)).Reachable x y := by
            by_cases hxu : x.1 = u
            · have hx_eq : x = ⟨u, Ne.symm hzu⟩ := Subtype.ext hxu
              rw [hx_eq]
              by_cases hyv : y.1 = v
              · have hy_eq : y = ⟨v, Ne.symm hzv⟩ := Subtype.ext hyv
                rw [hy_eq]; exact huv'.reachable
              · have hyu : y.1 ≠ u := fun h ↦ hxy.ne (Subtype.ext (hxu.trans h.symm))
                have hvy : (G'.induce ({z}ᶜ : Set V)).Adj ⟨v, Ne.symm hzv⟩ y :=
                  (kelmansGraph_adj_v_iff huv.ne hyu hyv).mpr (Or.inr (hxu ▸ hxy))
                exact huv'.reachable.trans hvy.reachable
            · by_cases hxv : x.1 = v
              · have hx_eq : x = ⟨v, Ne.symm hzv⟩ := Subtype.ext hxv
                rw [hx_eq]
                by_cases hyu : y.1 = u
                · have hy_eq : y = ⟨u, Ne.symm hzu⟩ := Subtype.ext hyu
                  rw [hy_eq]; exact huv'.symm.reachable
                · have hyv : y.1 ≠ v := fun h ↦ hxy.ne (Subtype.ext (hxv.trans h.symm))
                  have hvy : (G'.induce ({z}ᶜ : Set V)).Adj ⟨v, Ne.symm hzv⟩ y :=
                    (kelmansGraph_adj_v_iff huv.ne hyu hyv).mpr (Or.inl (hxv ▸ hxy))
                  exact hvy.reachable
              · by_cases hyu : y.1 = u
                · have hy_eq : y = ⟨u, Ne.symm hzu⟩ := Subtype.ext hyu
                  rw [hy_eq]
                  have hxv' : (G'.induce ({z}ᶜ : Set V)).Adj x ⟨v, Ne.symm hzv⟩ :=
                    ((kelmansGraph_adj_v_iff huv.ne hxu hxv).mpr (Or.inr (hyu ▸ hxy.symm))).symm
                  exact hxv'.reachable.trans huv'.symm.reachable
                · by_cases hyv : y.1 = v
                  · have hy_eq : y = ⟨v, Ne.symm hzv⟩ := Subtype.ext hyv
                    rw [hy_eq]
                    have hxv' : (G'.induce ({z}ᶜ : Set V)).Adj x ⟨v, Ne.symm hzv⟩ :=
                      ((kelmansGraph_adj_v_iff huv.ne hxu hxv).mpr (Or.inl (hyv ▸ hxy.symm))).symm
                    exact hxv'.reachable
                  · exact Adj.reachable ((kelmansGraph_adj_other_iff hxu hxv hyu hyv).mpr hxy)
          exact hstep.trans ih

end PaperLib.SimpleGraph
