module

public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.JordanCurve.Path

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Degree-Two Graph Walks, Grid Paths, and Winding Enclosure

Combinatorial graph-walk extraction and geometric helpers on the unit square `[0, 1] × [0, 1] ⊆ ℂ`
and closed annuli `{z : ℂ | r₁ ≤ ‖z‖ ≤ r₂}`:

1. **Finite degree-`≤ 2` graph walk extraction**:
   - `exists_simple_path_of_unique_deg_one`: in a finite simple graph whose only odd-degree
     vertices are two degree-1 endpoints `u ≠ w` (all others of degree `0` or `2`), there is a
     simple (`Nodup`) path from `u` to `w`.
   - `exists_odd_edge_cycle_of_deg_zero_or_two`: in a finite simple graph with all degrees in
     `{0, 2}` and an odd number of edges satisfying a predicate `P`, there is a simple cycle
     containing an odd number of `P`-edges.
2. **Compact separation, unit square, annulus map, and integer-grid paths**:
   - `unitSquare`, `openUnitSquare`, `closedAnnulus`, `openAnnulus`, and the polar covering map
     `annulusMap` with norm, periodicity, fiber, and Lipschitz-style distance bounds.
   - `exists_pos_dist_of_isCompact_disjoint`: positive distance between disjoint compact subsets
     of `ℂ`.
   - `exists_path_of_intGrid_chain`: builds an injective piecewise-linear `Path` in `ℂ` from a
     `Nodup` chain of `IntGridAdj`-adjacent integer lattice points.
3. **Winding enclosure (`mem_jordanInside_of_degree_ne_zero`)**:
   - A closed path `γ` tracing a Jordan curve in `ℂ \ {0}` whose normalized direction loop in
     `Circle` has nonzero degree encloses `0` in `jordanInside (range γ)`.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology unitInterval

namespace TopologicalSpace

/-! ### 1. Finite Degree-`≤ 2` Simple Path and Odd-Edge Cycle Extraction -/

section DegreeTwoGraphs

variable {V : Type*} [Fintype V]

private lemma card_neighborFinset_le_two_imp_mem_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b c : V} (hdeg : G.degree v ≤ 2) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  classical
  by_contra h
  push Not at h
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h.2.symm]
    · simp [hab, h.1.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

private lemma exists_other_neighbor_of_degree_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a : V} (hdeg : G.degree v = 2) (ha : G.Adj v a) :
    ∃ b : V, G.Adj v b ∧ b ≠ a := by
  classical
  have hmem : a ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v a).mpr ha
  have hcard : ((G.neighborFinset v).erase a).card = 1 := by
    have := Finset.card_erase_add_one hmem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase a).card)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hb
  exact ⟨b, hb.2, hb.1⟩

private lemma exists_neighbor_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdeg : G.degree v = 1) : ∃ b : V, G.Adj v b := by
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mp hb⟩

private lemma eq_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hdeg : G.degree v = 1) (ha : G.Adj v a) (hb : G.Adj v b) : a = b := by
  classical
  by_contra hab
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have hle := Finset.card_le_card hsub
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

private lemma list_head?_eq_some_getElem {α : Type*} {L : List α} (h : 0 < L.length) :
    L.head? = some (L[0]'h) := by
  cases L with
  | nil => simp at h
  | cons a tl => rfl

private lemma list_getLast?_eq_some_getElem {α : Type*} {L : List α} (h : 0 < L.length) :
    L.getLast? = some (L[L.length - 1]'(by omega)) := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]

/-- A nodup adjacent chain in a graph where all interior vertices have degree `≤ 2` and the start
vertex `u` has degree `1` cannot revisit any earlier vertex when extended by a non-backtracking
edge. -/
private lemma notMem_of_nonbacktracking_deg_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hlen : 2 ≤ L.length)
    (hdeg_mid : ∀ i : Fin L.length, 0 < i.val → i.val + 1 < L.length → G.degree L[i] ≤ 2)
    (hdeg_head : G.degree (L[0]'(by omega)) = 1)
    {y : V} (hy_adj : G.Adj (L[L.length - 1]'(by omega)) y)
    (hy_ne_prev : y ≠ L[L.length - 2]'(by omega)) :
    y ∉ L := by
  intro hmem
  obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hmem
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : G.Adj (L[0]'(by omega)) (L[1]'(by omega)) :=
      List.isChain_iff_getElem.mp hch 0 (by omega)
    have h2 : G.Adj (L[0]'(by omega)) (L[L.length - 1]'(by omega)) := by
      rw [hLi]; exact (G.adj_comm _ _).mp hy_adj
    have heq : L[1]'(by omega) = L[L.length - 1]'(by omega) :=
      eq_of_degree_eq_one hdeg_head h1 h2
    have hidx : (1 : ℕ) = L.length - 1 :=
      (List.Nodup.getElem_inj_iff hnd).mp heq
    apply hy_ne_prev
    rw [← hLi]
    congr 1
    omega
  · by_cases hilast : i = L.length - 1
    · subst hilast
      exact G.ne_of_adj (hLi ▸ hy_adj) rfl
    · have himid : 0 < i ∧ i + 1 < L.length := by omega
      have hL1 : G.Adj L[i] (L[i - 1]'(by omega)) :=
        (G.adj_comm _ _).mp (List.isChain_iff_getElem.mp hch (i - 1) (by omega) |> fun h ↦ by
          have : i - 1 + 1 = i := by omega
          simpa [this] using h)
      have hL2 : G.Adj L[i] (L[i + 1]'(by omega)) :=
        List.isChain_iff_getElem.mp hch i (by omega)
      have hL3 : G.Adj L[i] (L[L.length - 1]'(by omega)) := by
        rw [hLi]; exact (G.adj_comm _ _).mp hy_adj
      have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'(by omega) := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      rcases card_neighborFinset_le_two_imp_mem_pair (hdeg_mid ⟨i, hi⟩ himid.1 himid.2)
          hL1 hL2 hL3 hne12 with h | h
      · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      · have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
        apply hy_ne_prev
        rw [← hLi]
        congr 1
        omega

/-- In a finite simple graph whose only odd-degree vertices are two degree-1 vertices `u ≠ w`
(all others having degree `0` or `2`), there is a simple (`Nodup`) path from `u` to `w`. -/
theorem exists_simple_path_of_unique_deg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (huw : u ≠ w) (hu : G.degree u = 1) (hw : G.degree w = 1)
    (hmid : ∀ v, v ≠ u → v ≠ w → G.degree v = 0 ∨ G.degree v = 2) :
    ∃ L : List V, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some w ∧
      2 ≤ L.length ∧ L.IsChain G.Adj := by
  classical
  have hdeg_le : ∀ v, G.degree v ≤ 2 := fun v ↦ by
    by_cases h1 : v = u
    · subst h1; omega
    · by_cases h2 : v = w
      · subst h2; omega
      · rcases hmid v h1 h2 with h | h <;> omega
  -- Helper: extend any valid nodup chain starting at `u` of length ≥ 2 until it hits `w`.
  suffices hstep : ∀ k (L : List V), Fintype.card V - L.length ≤ k →
      L.Nodup → L.head? = some u → 2 ≤ L.length → L.IsChain G.Adj →
      ∃ L' : List V, L'.Nodup ∧ L'.head? = some u ∧ L'.getLast? = some w ∧
        2 ≤ L'.length ∧ L'.IsChain G.Adj by
    obtain ⟨v₁, hv₁⟩ := exists_neighbor_of_degree_eq_one hu
    have huv₁ : u ≠ v₁ := G.ne_of_adj hv₁
    exact hstep (Fintype.card V) [u, v₁] (Nat.sub_le _ _)
      (by simp [huv₁]) rfl (by simp) (by simp [hv₁])
  intro k
  induction k with
  | zero =>
    intro L hk hnd hhead hlen hch
    have hcard_le : L.length ≤ Fintype.card V := List.Nodup.length_le_card hnd
    have hfull : L.length = Fintype.card V := by omega
    have hmem_w : w ∈ L := by
      have hto : L.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hfull])
      exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ w)
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hmem_w
    have hi_last : i = L.length - 1 := by
      by_contra hne
      by_cases hi0 : i = 0
      · subst hi0
        have : L.head? = some (L[0]'(by omega)) := list_head?_eq_some_getElem (by omega)
        rw [hhead, Option.some.injEq] at this
        exact huw (this.trans hLi)
      · have h1 : G.Adj L[i] (L[i - 1]'(by omega)) :=
          (G.adj_comm _ _).mp (by
            have h := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
            have : i - 1 + 1 = i := by omega
            simpa [this] using h)
        have h2 : G.Adj L[i] (L[i + 1]'(by omega)) :=
          List.isChain_iff_getElem.mp hch i (by omega)
        have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'(by omega) := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        exact hne12 (eq_of_degree_eq_one (hLi ▸ hw) h1 h2)
    refine ⟨L, hnd, hhead, ?_, hlen, hch⟩
    rw [list_getLast?_eq_some_getElem (by omega)]
    congr 1
    simpa [hi_last] using hLi
  | succ k ih =>
    intro L hk hnd hhead hlen hch
    set x := L[L.length - 1]'(by omega) with hx_def
    by_cases hxw : x = w
    · refine ⟨L, hnd, hhead, ?_, hlen, hch⟩
      rw [list_getLast?_eq_some_getElem (by omega)]
      exact congrArg some hxw
    · have hxu : x ≠ u := by
        intro h
        have h0 : L[0]'(by omega) = u := by
          have := list_head?_eq_some_getElem (L := L) (by omega)
          rw [hhead, Option.some.injEq] at this; exact this.symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans h0.symm)
        omega
      set prev := L[L.length - 2]'(by omega) with hprev_def
      have hadj_prev : G.Adj x prev := by
        have h := List.isChain_iff_getElem.mp hch (L.length - 2) (by omega)
        have : L.length - 2 + 1 = L.length - 1 := by omega
        exact (G.adj_comm _ _).mp (by simpa [this, hx_def, hprev_def] using h)
      have hdeg_x : G.degree x = 2 := by
        rcases hmid x hxu hxw with h0 | h2
        · exfalso
          have hpos : 0 < G.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr
              ⟨prev, (SimpleGraph.mem_neighborFinset G x prev).mpr hadj_prev⟩
          omega
        · exact h2
      obtain ⟨y, hy_adj, hy_ne⟩ := exists_other_neighbor_of_degree_eq_two hdeg_x hadj_prev
      have h0_eq : L[0]'(by omega) = u := by
        have := list_head?_eq_some_getElem (L := L) (by omega)
        rw [hhead, Option.some.injEq] at this; exact this.symm
      have hy_notMem : y ∉ L :=
        notMem_of_nonbacktracking_deg_le_two hnd hch hlen (fun i _ _ ↦ hdeg_le _)
          (h0_eq ▸ hu) hy_adj hy_ne
      have hnd' : (L ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton y, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hy_notMem (h ▸ ha)⟩
      have hhead' : (L ++ [y]).head? = some u := by
        rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega)), hhead]
      have hch' : (L ++ [y]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
        rw [list_getLast?_eq_some_getElem (by omega), Option.mem_some_iff] at ha
        rw [List.head?_cons, Option.mem_some_iff] at hb
        subst ha; subst hb; exact hy_adj
      exact ih (L ++ [y]) (by simp; omega) hnd' hhead' (by simp; omega) hch'

/-- In a finite graph where every vertex has degree `0` or `2`, starting from any edge `u — v`
produces a simple cycle of length `≥ 3` containing `u — v`. -/
private lemma exists_simple_cycle_of_edge_deg_zero_or_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 2) {u v : V} (huv : G.Adj u v) :
    ∃ (L : List V) (hlen : 3 ≤ L.length), L.Nodup ∧
      ∀ i : Fin L.length, G.Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  classical
  have hdeg_le : ∀ x, G.degree x ≤ 2 := fun x ↦ by rcases hdeg x with h | h <;> omega
  have hdeg_pos_eq_two : ∀ {x y : V}, G.Adj x y → G.degree x = 2 := fun {x y} hxy ↦ by
    rcases hdeg x with h0 | h2
    · exfalso
      have : 0 < G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hxy⟩
      omega
    · exact h2
  suffices hstep : ∀ k (L : List V), Fintype.card V - L.length ≤ k →
      L.Nodup → 2 ≤ L.length → L.IsChain G.Adj →
      ∃ (L' : List V) (hlen' : 3 ≤ L'.length), L'.Nodup ∧
        ∀ i : Fin L'.length,
          G.Adj (L'[i]) (L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega))) by
    exact hstep (Fintype.card V) [u, v] (Nat.sub_le _ _)
      (by simp [G.ne_of_adj huv]) (by simp) (by simp [huv])
  intro k
  induction k with
  | zero =>
    intro L hk hnd hlen hch
    have hcard_le : L.length ≤ Fintype.card V := List.Nodup.length_le_card hnd
    have hfull : L.length = Fintype.card V := by omega
    set x := L[L.length - 1]'(by omega) with hx_def
    set prev := L[L.length - 2]'(by omega) with hprev_def
    have hadj_prev : G.Adj x prev := by
      have h := List.isChain_iff_getElem.mp hch (L.length - 2) (by omega)
      have : L.length - 2 + 1 = L.length - 1 := by omega
      exact (G.adj_comm _ _).mp (by simpa [this, hx_def, hprev_def] using h)
    obtain ⟨y, hy_adj, hy_ne⟩ :=
      exists_other_neighbor_of_degree_eq_two (hdeg_pos_eq_two hadj_prev) hadj_prev
    have hy_mem : y ∈ L := by
      have hto : L.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hfull])
      exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ y)
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hy_mem
    have hi0 : i = 0 := by
      by_contra hne0
      by_cases hilast : i = L.length - 1
      · subst hilast; exact G.ne_of_adj (hLi ▸ hy_adj) rfl
      · have hL1 : G.Adj L[i] (L[i - 1]'(by omega)) :=
          (G.adj_comm _ _).mp (by
            have h := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
            have hi' : i - 1 + 1 = i := by omega
            simpa [hi'] using h)
        have hL2 : G.Adj L[i] (L[i + 1]'(by omega)) :=
          List.isChain_iff_getElem.mp hch i (by omega)
        have hL3 : G.Adj L[i] x := by rw [hLi]; exact (G.adj_comm _ _).mp hy_adj
        have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'(by omega) := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        rcases card_neighborFinset_le_two_imp_mem_pair (hdeg_le _) hL1 hL2 hL3 hne12 with h | h
        · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
        · have := (List.Nodup.getElem_inj_iff hnd).mp h
          apply hy_ne; rw [← hLi]; congr 1; omega
    subst hi0
    have hlen3 : 3 ≤ L.length := by
      by_contra hlt
      have h2 : L.length = 2 := by omega
      apply hy_ne; rw [← hLi]; congr 1; omega
    refine ⟨L, hlen3, hnd, fun j ↦ ?_⟩
    by_cases hj : j.val + 1 < L.length
    · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt hj
      simpa [hmod] using List.isChain_iff_getElem.mp hch j.val hj
    · have hj_last : j.val = L.length - 1 := by omega
      have hmod : (L.length - 1 + 1) % L.length = 0 := by
        have : L.length - 1 + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      simpa [hj_last, hmod, hLi] using hy_adj
  | succ k ih =>
    intro L hk hnd hlen hch
    set x := L[L.length - 1]'(by omega) with hx_def
    set prev := L[L.length - 2]'(by omega) with hprev_def
    have hadj_prev : G.Adj x prev := by
      have h := List.isChain_iff_getElem.mp hch (L.length - 2) (by omega)
      have : L.length - 2 + 1 = L.length - 1 := by omega
      exact (G.adj_comm _ _).mp (by simpa [this, hx_def, hprev_def] using h)
    obtain ⟨y, hy_adj, hy_ne⟩ :=
      exists_other_neighbor_of_degree_eq_two (hdeg_pos_eq_two hadj_prev) hadj_prev
    by_cases hy_mem : y ∈ L
    · obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hy_mem
      have hi0 : i = 0 := by
        by_contra hne0
        by_cases hilast : i = L.length - 1
        · subst hilast; exact G.ne_of_adj (hLi ▸ hy_adj) rfl
        · have hL1 : G.Adj L[i] (L[i - 1]'(by omega)) :=
            (G.adj_comm _ _).mp (by
              have h := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
              have hi' : i - 1 + 1 = i := by omega
              simpa [hi'] using h)
          have hL2 : G.Adj L[i] (L[i + 1]'(by omega)) :=
            List.isChain_iff_getElem.mp hch i (by omega)
          have hL3 : G.Adj L[i] x := by rw [hLi]; exact (G.adj_comm _ _).mp hy_adj
          have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'(by omega) := fun heq ↦ by
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          rcases card_neighborFinset_le_two_imp_mem_pair (hdeg_le _) hL1 hL2 hL3 hne12 with h | h
          · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
          · have := (List.Nodup.getElem_inj_iff hnd).mp h
            apply hy_ne; rw [← hLi]; congr 1; omega
      subst hi0
      have hlen3 : 3 ≤ L.length := by
        by_contra hlt
        have h2 : L.length = 2 := by omega
        apply hy_ne; rw [← hLi]; congr 1; omega
      refine ⟨L, hlen3, hnd, fun j ↦ ?_⟩
      by_cases hj : j.val + 1 < L.length
      · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt hj
        simpa [hmod] using List.isChain_iff_getElem.mp hch j.val hj
      · have hj_last : j.val = L.length - 1 := by omega
        have hmod : (L.length - 1 + 1) % L.length = 0 := by
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        simpa [hj_last, hmod, hLi] using hy_adj
    · have hnd' : (L ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton y, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hy_mem (h ▸ ha)⟩
      have hch' : (L ++ [y]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
        rw [list_getLast?_eq_some_getElem (by omega), Option.mem_some_iff] at ha
        rw [List.head?_cons, Option.mem_some_iff] at hb
        subst ha; subst hb; exact hy_adj
      exact ih (L ++ [y]) (by simp; omega) hnd' (by simp; omega) hch'

/-- In a finite simple graph with all degrees in `{0, 2}` and an odd number of edges satisfying
`P`, there exists a simple cycle containing an odd number of `P`-edges. -/
theorem exists_odd_edge_cycle_of_deg_zero_or_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 2)
    (P : Sym2 V → Prop) [DecidablePred P]
    (hodd : Odd (G.edgeFinset.filter P).card) :
    ∃ (L : List V) (hlen : 3 ≤ L.length), L.Nodup ∧
      (∀ i : Fin L.length,
        G.Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ∧
      Odd ((Finset.univ : Finset (Fin L.length)).filter
        (fun i ↦ P s(L[i], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))).card := by
  classical
  suffices hrec : ∀ m (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
      Odd (G.edgeFinset.filter P).card →
      ∃ (L : List V) (hlen : 3 ≤ L.length), L.Nodup ∧
        (∀ i : Fin L.length,
          G.Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ∧
        Odd ((Finset.univ : Finset (Fin L.length)).filter
          (fun i ↦ P s(L[i], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))).card by
    exact hrec G.edgeFinset.card G le_rfl hdeg hodd
  intro m
  induction m with
  | zero =>
    intro G _ hm _ hodd
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    simp [hempty] at hodd
  | succ m ih =>
    intro G _ hm hdeg hodd
    have hpos : 0 < (G.edgeFinset.filter P).card := by
      rcases hodd with ⟨k, hk⟩; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he.1
      obtain ⟨L, hlen, hnd, hcyc⟩ := exists_simple_cycle_of_edge_deg_zero_or_two G hdeg huv
      let edgeOf : Fin L.length → Sym2 V :=
        fun i ↦ s(L[i], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))
      have hinj : Function.Injective edgeOf := by
        intro i j hij
        have heq := Sym2.eq_iff.mp hij
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
        · have h1' := (List.Nodup.getElem_inj_iff hnd).mp h1
          have h2' := (List.Nodup.getElem_inj_iff hnd).mp h2
          by_cases hi : i.val + 1 < L.length <;> by_cases hj : j.val + 1 < L.length
          · rw [Nat.mod_eq_of_lt hj] at h1'; rw [Nat.mod_eq_of_lt hi] at h2'; omega
          · have hj' : j.val + 1 = L.length := by omega
            rw [hj', Nat.mod_self] at h1'; rw [Nat.mod_eq_of_lt hi] at h2'; omega
          · have hi' : i.val + 1 = L.length := by omega
            rw [Nat.mod_eq_of_lt hj] at h1'; rw [hi', Nat.mod_self] at h2'; omega
          · have hi' : i.val + 1 = L.length := by omega
            have hj' : j.val + 1 = L.length := by omega
            rw [hj', Nat.mod_self] at h1'; rw [hi', Nat.mod_self] at h2'; omega
      let EL : Finset (Sym2 V) := Finset.univ.image edgeOf
      have hEL_sub : EL ⊆ G.edgeFinset := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (SimpleGraph.mem_edgeFinset).mpr (hcyc i)
      have hcard_filter :
          (EL.filter P).card = (Finset.univ.filter (fun i ↦ P (edgeOf i))).card := by
        rw [show EL.filter P = (Finset.univ.filter (fun i ↦ P (edgeOf i))).image edgeOf by
          ext x
          simp only [EL, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hP⟩; exact ⟨i, hP, rfl⟩
          · rintro ⟨i, hP, rfl⟩; exact ⟨⟨i, rfl⟩, hP⟩]
        exact Finset.card_image_of_injective _ hinj
      by_cases hEL_odd : Odd (EL.filter P).card
      · exact ⟨L, hlen, hnd, hcyc, hcard_filter ▸ hEL_odd⟩
      · have hEL_even : Even (EL.filter P).card := Nat.not_odd_iff_even.mp hEL_odd
        let G' : SimpleGraph V := G.deleteEdges (EL : Set (Sym2 V))
        have hG'_edge : G'.edgeFinset = G.edgeFinset \ EL := by
          ext x
          simp [G', SimpleGraph.mem_edgeFinset]
        have hEL_pos : 0 < EL.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          omega
        have hcard_lt : G'.edgeFinset.card < G.edgeFinset.card := by
          rw [hG'_edge, Finset.card_sdiff_of_subset hEL_sub]
          have hle := Finset.card_le_card hEL_sub
          omega
        have hdeg' : ∀ x, G'.degree x = 0 ∨ G'.degree x = 2 := by
          intro x
          by_cases hx : x ∈ L
          · left
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
            ext y
            simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
            intro hxy
            have hxyG : G.Adj x y := hxy.1
            have hxyNotEL : s(x, y) ∉ EL := fun h ↦ G.ne_of_adj hxyG (by simpa [h] using hxy.2)
            obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hx
            let iprev : Fin L.length := ⟨(i + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
            let inext : Fin L.length := ⟨(i + 1) % L.length, Nat.mod_lt _ (by omega)⟩
            have hadj_next : G.Adj x L[inext] := hLi ▸ hcyc ⟨i, hi⟩
            have hprev_succ : (iprev.val + 1) % L.length = i := by
              dsimp [iprev]
              by_cases hi0 : i = 0
              · subst hi0
                have hmod : (0 + L.length - 1) % L.length = L.length - 1 := by
                  rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rw [hmod]
                have : L.length - 1 + 1 = L.length := by omega
                rw [this, Nat.mod_self]
              · have : (i + L.length - 1) % L.length = i - 1 := by
                  have h1 : i + L.length - 1 = (i - 1) + L.length := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this]
                have : i - 1 + 1 = i := by omega
                rw [this, Nat.mod_eq_of_lt hi]
            have hadj_prev : G.Adj x L[iprev] := by
              have h := hcyc iprev
              have h' : L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = x := by
                simp only [hprev_succ]; exact hLi
              exact (G.adj_comm _ _).mp (h' ▸ h)
            have hne_pn : L[iprev] ≠ L[inext] := by
              intro heq
              have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
              dsimp [iprev, inext] at hidx
              by_cases hi0 : i = 0
              · subst hi0
                have h1 : (0 + L.length - 1) % L.length = L.length - 1 := by
                  rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have h2 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
                rw [h1, h2] at hidx; omega
              · have h1 : (i + L.length - 1) % L.length = i - 1 := by
                  have : i + L.length - 1 = (i - 1) + L.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1] at hidx
                by_cases hil : i + 1 = L.length
                · rw [hil, Nat.mod_self] at hidx; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega
            have hdeg_le : G.degree x ≤ 2 := by rcases hdeg x with h | h <;> omega
            rcases card_neighborFinset_le_two_imp_mem_pair hdeg_le hadj_prev hadj_next hxyG
                hne_pn with rfl | rfl
            · apply hxyNotEL
              refine Finset.mem_image.mpr ⟨iprev, Finset.mem_univ _, ?_⟩
              dsimp [edgeOf]
              rw [Sym2.eq_swap]
              congr 1
              simp only [hprev_succ]; exact hLi
            · apply hxyNotEL
              refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
              dsimp [edgeOf, inext]
              rw [hLi]
          · have hnb : G'.neighborFinset x = G.neighborFinset x := by
              ext y
              simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                Finset.mem_coe, and_iff_left_iff_imp]
              intro _ hmem
              obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
              have : x ∈ edgeOf i := by rw [hi]; exact Sym2.mem_mk_left x y
              rw [Sym2.mem_iff] at this
              rcases this with rfl | rfl
              · exact hx (List.getElem_mem _)
              · exact hx (List.getElem_mem _)
            have hdegeq : G'.degree x = G.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree, hnb]
            rw [hdegeq]; exact hdeg x
        have hodd' : Odd (G'.edgeFinset.filter P).card := by
          have hsplit : G'.edgeFinset.filter P = (G.edgeFinset.filter P) \ (EL.filter P) := by
            rw [hG'_edge]; ext x; simp; tauto
          have hsub' : EL.filter P ⊆ G.edgeFinset.filter P := Finset.filter_subset_filter P hEL_sub
          rw [hsplit, Finset.card_sdiff_of_subset hsub']
          rcases hodd with ⟨a, ha⟩
          rcases hEL_even with ⟨b, hb⟩
          have hle := Finset.card_le_card hsub'
          exact ⟨a - b, by omega⟩
        obtain ⟨L', hlen', hnd', hcyc', hoddL'⟩ := ih G' (by omega) hdeg' hodd'
        exact ⟨L', hlen', hnd', fun i ↦ (hcyc' i).1, hoddL'⟩

end DegreeTwoGraphs

/-! ### 2. Compact Separation, Unit Square, Annulus, and Grid Paths -/

section GeometryHelpers

/-- The closed unit square `[0, 1] × [0, 1]` inside `ℂ`. -/
def unitSquare : Set ℂ := {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

/-- The open unit square `(0, 1) × (0, 1)` inside `ℂ`. -/
def openUnitSquare : Set ℂ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

/-- The closed annulus `{z : ℂ | r₁ ≤ ‖z‖ ≤ r₂}`. -/
def closedAnnulus (r₁ r₂ : ℝ) : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}

/-- The open annulus `{z : ℂ | r₁ < ‖z‖ < r₂}`. -/
def openAnnulus (r₁ r₂ : ℝ) : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

@[simp]
theorem mem_unitSquare_iff {z : ℂ} :
    z ∈ unitSquare ↔ z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 := Iff.rfl

@[simp]
theorem mem_openUnitSquare_iff {z : ℂ} :
    z ∈ openUnitSquare ↔ z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1 := Iff.rfl

@[simp]
theorem mem_closedAnnulus_iff {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ closedAnnulus r₁ r₂ ↔ r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ := Iff.rfl

@[simp]
theorem mem_openAnnulus_iff {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ openAnnulus r₁ r₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := Iff.rfl

/-- Polar covering map sending `ℝ × [0, 1] ⊆ ℂ` onto `closedAnnulus r₁ r₂`. -/
def annulusMap (r₁ r₂ : ℝ) (z : ℂ) : ℂ :=
  ((r₁ + (r₂ - r₁) * z.im : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (z.re : ℂ))

theorem continuous_annulusMap (r₁ r₂ : ℝ) : Continuous (annulusMap r₁ r₂) := by
  unfold annulusMap
  fun_prop

theorem norm_annulusMap {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖annulusMap r₁ r₂ z‖ = r₁ + (r₂ - r₁) * z.im := by
  unfold annulusMap
  have hpos : 0 ≤ r₁ + (r₂ - r₁) * z.im := by nlinarith
  have hexp : ‖Complex.exp (2 * π * Complex.I * (z.re : ℂ))‖ = 1 := by
    have : (2 * π * Complex.I * (z.re : ℂ)) = ((2 * π * z.re : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, hexp, mul_one]

/-- Disjoint compact subsets of `ℂ` are separated by a positive distance. -/
theorem exists_pos_dist_of_isCompact_disjoint {A B : Set ℂ}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  by_cases hAe : A.Nonempty
  · by_cases hBe : B.Nonempty
    · obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
        (hA.prod hB).exists_isMinOn (hAe.prod hBe)
          (continuous_fst.dist continuous_snd).continuousOn
      have hne : a₀ ≠ b₀ := Disjoint.ne_of_mem hAB ha₀ hb₀
      refine ⟨dist a₀ b₀, dist_pos.mpr hne,
        fun a ha b hb ↦ hmin (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBe
      exact ⟨1, zero_lt_one, fun _ _ _ hb ↦ by simp [hBe] at hb⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAe
    exact ⟨1, zero_lt_one, fun _ ha _ _ ↦ by simp [hAe] at ha⟩

/-- Straight-line `Path` from `a` to `b` in `ℂ`. -/
def segPath (a b : ℂ) : Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem segPath_range (a b : ℂ) : range (segPath a b) = segment ℝ a b := by
  ext z
  simp only [mem_range, segPath, Path.coe_mk_mk, segment_eq_image']
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.1, t.2, ?_⟩
    simp [sub_smul, smul_sub]
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    simp [sub_smul, smul_sub]
    ring

theorem segPath_injective {a b : ℂ} (hab : a ≠ b) : Function.Injective (segPath a b) := by
  intro s t hst
  have h : ((t : ℝ) - (s : ℝ)) • (b - a) = 0 := by
    have h1 : (1 - (s : ℝ)) • a + (s : ℝ) • b = (1 - (t : ℝ)) • a + (t : ℝ) • b := hst
    calc ((t : ℝ) - (s : ℝ)) • (b - a)
        = ((1 - (t : ℝ)) • a + (t : ℝ) • b) - ((1 - (s : ℝ)) • a + (s : ℝ) • b) := by
          simp only [Complex.real_smul]; push_cast; ring
      _ = 0 := sub_eq_zero.mpr h1.symm
  rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  rcases h with hst' | hba
  · exact Subtype.ext hst'.symm
  · exact absurd hba.symm hab

/-- Concatenation of two injective paths whose ranges meet only at the join point is injective. -/
theorem path_trans_injective {X : Type*} [TopologicalSpace X] {a b c : X}
    {p : Path a b} {q : Path b c} (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : range p ∩ range q = {b}) : Function.Injective (p.trans q) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hp hst)
    exact Subtype.ext (by linarith)
  · have hmem : p ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ ∈ range p ∩ range q :=
      ⟨mem_range_self _, hst ▸ mem_range_self _⟩
    rw [hmeet, mem_singleton_iff] at hmem
    have hs1 : (⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ : I) = 1 :=
      hp (hmem.trans p.target.symm)
    have ht0 : (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : I) = 0 :=
      hq (hst.symm.trans (hmem.trans q.source.symm))
    have hs' : 2 * (s : ℝ) = 1 := congrArg Subtype.val hs1
    have ht' : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val ht0
    exact Subtype.ext (by linarith)
  · have hmem : p ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ ∈ range p ∩ range q :=
      ⟨mem_range_self _, hst.symm ▸ mem_range_self _⟩
    rw [hmeet, mem_singleton_iff] at hmem
    have ht1 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ : I) = 1 :=
      hp (hmem.trans p.target.symm)
    have hs0 : (⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩ : I) = 0 :=
      hq (hst.trans (hmem.trans q.source.symm))
    have ht' : 2 * (t : ℝ) = 1 := congrArg Subtype.val ht1
    have hs' : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val hs0
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hq hst)
    exact Subtype.ext (by linarith)

/-- Integer grid point embedded in `ℂ`. -/
def intGridPt (p : ℤ × ℤ) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

theorem intGridPt_injective : Function.Injective intGridPt := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [intGridPt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, add_im, mul_im, zero_add] at hre him
  exact Prod.ext (Int.cast_injective hre) (Int.cast_injective him)

/-- Two integer lattice points are unit-adjacent if their L1 distance is 1. -/
def IntGridAdj (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

private lemma unit_int_pair_eq_of_overlap {a₁ b₁ a₂ b₂ : ℤ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1)
    (h₁ : a₁ + 1 = b₁ ∨ b₁ + 1 = a₁) (h₂ : a₂ + 1 = b₂ ∨ b₂ + 1 = a₂)
    (heq : (1 - t₂) * (a₂ : ℝ) + t₂ * (b₂ : ℝ) = (1 - t₁) * (a₁ : ℝ) + t₁ * (b₁ : ℝ))
    (hopen : (0 < t₁ ∧ t₁ < 1) ∨ (0 < t₂ ∧ t₂ < 1)) :
    ({a₁, b₁} : Set ℤ) = {a₂, b₂} := by
  have hbounds : ∀ {a b : ℤ} {t : ℝ}, t ∈ Icc 0 1 → (a + 1 = b ∨ b + 1 = a) →
      ((min a b : ℤ) : ℝ) ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ ((max a b : ℤ) : ℝ) := by
    intro a b t ht hab
    rcases hab with rfl | rfl
    · have hmin : min a (a + 1) = a := min_eq_left (by omega)
      have hmax : max a (a + 1) = a + 1 := max_eq_right (by omega)
      rw [hmin, hmax]; push_cast; constructor <;> nlinarith [ht.1, ht.2]
    · have hmin : min (b + 1) b = b := min_eq_right (by omega)
      have hmax : max (b + 1) b = b + 1 := max_eq_left (by omega)
      rw [hmin, hmax]; push_cast; constructor <;> nlinarith [ht.1, ht.2]
  have hstrict : ∀ {a b : ℤ} {t : ℝ}, 0 < t → t < 1 → (a + 1 = b ∨ b + 1 = a) →
      ((min a b : ℤ) : ℝ) < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < ((max a b : ℤ) : ℝ) := by
    intro a b t ha hb hab
    rcases hab with rfl | rfl
    · have hmin : min a (a + 1) = a := min_eq_left (by omega)
      have hmax : max a (a + 1) = a + 1 := max_eq_right (by omega)
      rw [hmin, hmax]; push_cast; constructor <;> nlinarith
    · have hmin : min (b + 1) b = b := min_eq_right (by omega)
      have hmax : max (b + 1) b = b + 1 := max_eq_left (by omega)
      rw [hmin, hmax]; push_cast; constructor <;> nlinarith
  obtain ⟨hlo1, hhi1⟩ := hbounds ht₁ h₁
  obtain ⟨hlo2, hhi2⟩ := hbounds ht₂ h₂
  have hmin_eq : min a₁ b₁ = min a₂ b₂ := by
    have hlt : min a₁ b₁ < max a₂ b₂ ∧ min a₂ b₂ < max a₁ b₁ := by
      rcases hopen with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨hs1, hs2⟩ := hstrict ha hb h₁
        exact ⟨(Int.cast_lt (R := ℝ)).mp (by linarith),
               (Int.cast_lt (R := ℝ)).mp (by linarith)⟩
      · obtain ⟨hs1, hs2⟩ := hstrict ha hb h₂
        exact ⟨(Int.cast_lt (R := ℝ)).mp (by linarith),
               (Int.cast_lt (R := ℝ)).mp (by linarith)⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega
  ext k
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega

/-- Two unit segments of the integer grid `ℤ × ℤ` intersect only at shared endpoints. -/
theorem segment_intGridPt_inter {p₁ q₁ p₂ q₂ : ℤ × ℤ}
    (h₁ : IntGridAdj p₁ q₁) (h₂ : IntGridAdj p₂ q₂)
    (hne : ({p₁, q₁} : Set (ℤ × ℤ)) ≠ {p₂, q₂})
    {z : ℂ} (hz₁ : z ∈ segment ℝ (intGridPt p₁) (intGridPt q₁))
    (hz₂ : z ∈ segment ℝ (intGridPt p₂) (intGridPt q₂)) :
    (z = intGridPt p₁ ∨ z = intGridPt q₁) ∧ (z = intGridPt p₂ ∨ z = intGridPt q₂) := by
  rw [segment_eq_image] at hz₁ hz₂
  obtain ⟨t₁, ht₁, rfl⟩ := hz₁
  obtain ⟨t₂, ht₂, hzt⟩ := hz₂
  have hre0 := congrArg Complex.re hzt
  have him0 := congrArg Complex.im hzt
  simp only [intGridPt, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add] at hre0 him0
  have hre : (1 - t₂) * (p₂.1 : ℝ) + t₂ * (q₂.1 : ℝ) = (1 - t₁) * (p₁.1 : ℝ) + t₁ * (q₁.1 : ℝ) := by
    linarith
  have him : (1 - t₂) * (p₂.2 : ℝ) + t₂ * (q₂.2 : ℝ) = (1 - t₁) * (p₁.2 : ℝ) + t₁ * (q₁.2 : ℝ) := by
    linarith
  have ht_cases : ∀ {a b : ℤ} {t : ℝ}, t ∈ Icc 0 1 → (a + 1 = b ∨ b + 1 = a) →
      (t = 0 ∨ t = 1) ∨ ∀ n : ℤ, (1 - t) * (a : ℝ) + t * (b : ℝ) ≠ (n : ℝ) := by
    intro a b t ht hab
    by_cases h0 : t = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : t = 1
      · exact Or.inl (Or.inr h1)
      · right
        intro n hn
        have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
        rcases hab with rfl | rfl
        · push_cast at hn
          have hlin : (a : ℝ) + t = (n : ℝ) := by
            linarith [show (1 - t) * (a : ℝ) + t * ((a : ℝ) + 1) = (a : ℝ) + t by ring]
          have h1' : a < n := (Int.cast_lt (R := ℝ)).mp (by linarith)
          have h2' : n < a + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
          omega
        · push_cast at hn
          have hlin : (b : ℝ) + (1 - t) = (n : ℝ) := by
            linarith [show (1 - t) * ((b : ℝ) + 1) + t * (b : ℝ) = (b : ℝ) + (1 - t) by ring]
          have h1' : b < n := (Int.cast_lt (R := ℝ)).mp (by linarith)
          have h2' : n < b + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
          omega
  have hboth : (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1) := by
    rcases h₁ with ⟨hx₁, hy₁⟩ | ⟨hy₁, hx₁⟩ <;> rcases h₂ with ⟨hx₂, hy₂⟩ | ⟨hy₂, hx₂⟩
    · have hxeq : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by rw [← hx₁, ← hx₂] at hre; linarith
      have hxint : p₁.1 = p₂.1 := Int.cast_injective hxeq
      by_contra hnot
      have hopen : (0 < t₁ ∧ t₁ < 1) ∨ (0 < t₂ ∧ t₂ < 1) := by
        by_cases h1 : t₁ = 0 ∨ t₁ = 1
        · right
          have h2 : ¬ (t₂ = 0 ∨ t₂ = 1) := fun h ↦ hnot ⟨h1, h⟩
          push Not at h2
          exact ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h2.1), lt_of_le_of_ne ht₂.2 h2.2⟩
        · left
          push Not at h1
          exact ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h1.1), lt_of_le_of_ne ht₁.2 h1.2⟩
      have hy_same : ({p₁.2, q₁.2} : Set ℤ) = {p₂.2, q₂.2} :=
        unit_int_pair_eq_of_overlap ht₁ ht₂ hy₁ hy₂ him hopen
      apply hne
      ext ⟨a, b⟩
      simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
      have hb := Set.ext_iff.mp hy_same b
      simp only [mem_insert_iff, mem_singleton_iff] at hb
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases hb.mp (Or.inl rfl) with h | h
          · exact Or.inl ⟨hxint, h⟩
          · exact Or.inr ⟨hxint.trans hx₂, h⟩
        · rcases hb.mp (Or.inr rfl) with h | h
          · exact Or.inl ⟨hx₁.symm.trans hxint, h⟩
          · exact Or.inr ⟨hx₁.symm.trans (hxint.trans hx₂), h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases hb.mpr (Or.inl rfl) with h | h
          · exact Or.inl ⟨hxint.symm, h⟩
          · exact Or.inr ⟨hxint.symm.trans hx₁, h⟩
        · rcases hb.mpr (Or.inr rfl) with h | h
          · exact Or.inl ⟨hx₂.symm.trans hxint.symm, h⟩
          · exact Or.inr ⟨hx₂.symm.trans (hxint.symm.trans hx₁), h⟩
    · have hx_int : (1 - t₂) * (p₂.1 : ℝ) + t₂ * (q₂.1 : ℝ) = (p₁.1 : ℝ) := by
        rw [← hx₁] at hre; linarith
      have hy_int : (1 - t₁) * (p₁.2 : ℝ) + t₁ * (q₁.2 : ℝ) = (p₂.2 : ℝ) := by
        rw [← hy₂] at him; linarith
      exact ⟨(ht_cases ht₁ hy₁).resolve_right (fun h ↦ h p₂.2 hy_int),
             (ht_cases ht₂ hx₂).resolve_right (fun h ↦ h p₁.1 hx_int)⟩
    · have hx_int : (1 - t₁) * (p₁.1 : ℝ) + t₁ * (q₁.1 : ℝ) = (p₂.1 : ℝ) := by
        rw [← hx₂] at hre; linarith
      have hy_int : (1 - t₂) * (p₂.2 : ℝ) + t₂ * (q₂.2 : ℝ) = (p₁.2 : ℝ) := by
        rw [← hy₁] at him; linarith
      exact ⟨(ht_cases ht₁ hx₁).resolve_right (fun h ↦ h p₂.1 hx_int),
             (ht_cases ht₂ hy₂).resolve_right (fun h ↦ h p₁.2 hy_int)⟩
    · have hyeq : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by rw [← hy₁, ← hy₂] at him; linarith
      have hyint : p₁.2 = p₂.2 := Int.cast_injective hyeq
      by_contra hnot
      have hopen : (0 < t₁ ∧ t₁ < 1) ∨ (0 < t₂ ∧ t₂ < 1) := by
        by_cases h1 : t₁ = 0 ∨ t₁ = 1
        · right
          have h2 : ¬ (t₂ = 0 ∨ t₂ = 1) := fun h ↦ hnot ⟨h1, h⟩
          push Not at h2
          exact ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h2.1), lt_of_le_of_ne ht₂.2 h2.2⟩
        · left
          push Not at h1
          exact ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h1.1), lt_of_le_of_ne ht₁.2 h1.2⟩
      have hx_same : ({p₁.1, q₁.1} : Set ℤ) = {p₂.1, q₂.1} :=
        unit_int_pair_eq_of_overlap ht₁ ht₂ hx₁ hx₂ hre hopen
      apply hne
      ext ⟨a, b⟩
      simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
      have ha := Set.ext_iff.mp hx_same a
      simp only [mem_insert_iff, mem_singleton_iff] at ha
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases ha.mp (Or.inl rfl) with h | h
          · exact Or.inl ⟨h, hyint⟩
          · exact Or.inr ⟨h, hyint.trans hy₂⟩
        · rcases ha.mp (Or.inr rfl) with h | h
          · exact Or.inl ⟨h, hy₁.symm.trans hyint⟩
          · exact Or.inr ⟨h, hy₁.symm.trans (hyint.trans hy₂)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases ha.mpr (Or.inl rfl) with h | h
          · exact Or.inl ⟨h, hyint.symm⟩
          · exact Or.inr ⟨h, hyint.symm.trans hy₁⟩
        · rcases ha.mpr (Or.inr rfl) with h | h
          · exact Or.inl ⟨h, hy₂.symm.trans hyint.symm⟩
          · exact Or.inr ⟨h, hy₂.symm.trans (hyint.symm.trans hy₁)⟩
  constructor
  · rcases hboth.1 with rfl | rfl <;> simp
  · rw [← hzt]; rcases hboth.2 with rfl | rfl <;> simp

/-- Build an injective piecewise-linear `Path` in `ℂ` from a nodup chain of `IntGridAdj`-adjacent
lattice points, whose range is the exact union of its closed unit segments. -/
theorem exists_path_of_intGrid_chain :
    ∀ (L : List (ℤ × ℤ)), L.Nodup → L.IsChain IntGridAdj → ∀ (hlen : 2 ≤ L.length),
      ∃ γ : Path (intGridPt (L[0]'(by omega))) (intGridPt (L[L.length - 1]'(by omega))),
        Function.Injective γ ∧
        range γ = ⋃ (i : Fin (L.length - 1)),
          segment ℝ (intGridPt (L[i.val]'(by omega))) (intGridPt (L[i.val + 1]'(by omega))) := by
  intro L
  induction L with
  | nil => intro _ _ hlen; simp at hlen
  | cons a tl ih =>
    intro hnd hch hlen
    cases tl with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        have hab : IntGridAdj a b := by simpa using hch
        have hne : a ≠ b := by
          rcases hab with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> intro heq <;>
            [have := congrArg Prod.snd heq; have := congrArg Prod.snd heq;
             have := congrArg Prod.fst heq; have := congrArg Prod.fst heq] <;> omega
        refine ⟨segPath (intGridPt a) (intGridPt b),
          segPath_injective (fun h ↦ hne (intGridPt_injective h)), ?_⟩
        rw [segPath_range]
        ext z
        simp only [mem_iUnion, List.length_cons, List.length_nil]
        constructor
        · intro hz; exact ⟨⟨0, by omega⟩, hz⟩
        · rintro ⟨⟨i, hi⟩, hz⟩
          have : i = 0 := by omega
          subst this; exact hz
      | cons c rest' =>
        have hnd_tl : (b :: c :: rest').Nodup := (List.nodup_cons.mp hnd).2
        have ha_notMem : a ∉ b :: c :: rest' := (List.nodup_cons.mp hnd).1
        have hch_pair : IntGridAdj a b ∧ (b :: c :: rest').IsChain IntGridAdj := by
          simpa using hch
        obtain ⟨γ_tl, hγ_inj, hγ_rng⟩ := ih hnd_tl hch_pair.2 (by simp)
        have hne_ab : a ≠ b := fun h ↦ ha_notMem (h ▸ List.mem_cons_self)
        let γ : Path (intGridPt a) (intGridPt ((b :: c :: rest')[rest'.length + 1]'(by simp))) :=
          (segPath (intGridPt a) (intGridPt b)).trans γ_tl
        have hmeet : range (segPath (intGridPt a) (intGridPt b)) ∩ range γ_tl = {intGridPt b} := by
          ext z
          simp only [mem_inter_iff, segPath_range, hγ_rng, mem_iUnion, mem_singleton_iff]
          constructor
          · rintro ⟨hz₁, ⟨j, hz₂⟩⟩
            let p₂ := (b :: c :: rest')[j.val]'(by omega)
            let q₂ := (b :: c :: rest')[j.val + 1]'(by omega)
            have hadj₂ : IntGridAdj p₂ q₂ :=
              List.isChain_iff_getElem.mp hch_pair.2 j.val (by omega)
            have hne_set : ({a, b} : Set (ℤ × ℤ)) ≠ {p₂, q₂} := by
              intro heq
              have ha_in : a ∈ ({p₂, q₂} : Set (ℤ × ℤ)) := heq ▸ Or.inl rfl
              rcases ha_in with ha1 | ha2
              · exact ha_notMem (ha1 ▸ List.getElem_mem _)
              · exact ha_notMem (ha2 ▸ List.getElem_mem _)
            obtain ⟨hz_ab, hz_pq⟩ := segment_intGridPt_inter hch_pair.1 hadj₂ hne_set hz₁ hz₂
            rcases hz_ab with rfl | rfl
            · exfalso
              rcases hz_pq with h | h
              · exact ha_notMem (intGridPt_injective h ▸ List.getElem_mem _)
              · exact ha_notMem (intGridPt_injective h ▸ List.getElem_mem _)
            · rfl
          · rintro rfl
            refine ⟨right_mem_segment ℝ _ _, ⟨⟨0, by simp⟩, left_mem_segment ℝ _ _⟩⟩
        refine ⟨γ, path_trans_injective (segPath_injective fun h ↦ hne_ab (intGridPt_injective h))
          hγ_inj hmeet, ?_⟩
        rw [Path.trans_range, segPath_range, hγ_rng]
        ext z
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (hz | ⟨⟨j, hj⟩, hz⟩)
          · exact ⟨⟨0, by simp⟩, hz⟩
          · exact ⟨⟨j + 1, by simp at hj ⊢; omega⟩, hz⟩
        · rintro ⟨⟨j, hj⟩, hz⟩
          cases j with
          | zero => exact Or.inl hz
          | succ j' => exact Or.inr ⟨⟨j', by simp at hj ⊢; omega⟩, hz⟩

@[simp]
theorem intGridPt_re (p : ℤ × ℤ) : (intGridPt p).re = (p.1 : ℝ) := by
  simp [intGridPt]

@[simp]
theorem intGridPt_im (p : ℤ × ℤ) : (intGridPt p).im = (p.2 : ℝ) := by
  simp [intGridPt]

theorem annulusMap_add_int (r₁ r₂ : ℝ) (z : ℂ) (m : ℤ) :
    annulusMap r₁ r₂ (z + (m : ℝ)) = annulusMap r₁ r₂ z := by
  unfold annulusMap
  have him : (z + (m : ℝ)).im = z.im := by simp
  have hre : (z + (m : ℝ)).re = z.re + (m : ℝ) := by simp
  rw [him, hre]
  congr 1
  have harg : 2 * π * Complex.I * ((z.re + (m : ℝ) : ℝ) : ℂ) =
      2 * π * Complex.I * (z.re : ℂ) + (m : ℤ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem annulusMap_div_norm {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) {z : ℂ} (hz : 0 ≤ z.im) :
    annulusMap r₁ r₂ z / (‖annulusMap r₁ r₂ z‖ : ℂ) =
      Complex.exp (2 * π * Complex.I * (z.re : ℂ)) := by
  rw [norm_annulusMap h1 h12 hz]
  unfold annulusMap
  have hpos : (0 : ℝ) < r₁ + (r₂ - r₁) * z.im := by nlinarith
  have hne : ((r₁ + (r₂ - r₁) * z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact mul_div_cancel_left₀ _ hne

theorem annulusMap_eq_iff {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) {z w : ℂ}
    (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    annulusMap r₁ r₂ z = annulusMap r₁ r₂ w ↔ z.im = w.im ∧ ∃ m : ℤ, z.re = w.re + m := by
  constructor
  · intro heq
    have hnorm := congrArg norm heq
    rw [norm_annulusMap h1 h12 hz, norm_annulusMap h1 h12 hw] at hnorm
    have him : z.im = w.im := by nlinarith
    have hexp : Complex.exp (2 * π * Complex.I * (z.re : ℂ)) =
        Complex.exp (2 * π * Complex.I * (w.re : ℂ)) := by
      rw [← annulusMap_div_norm h1 h12 hz, ← annulusMap_div_norm h1 h12 hw, heq]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    refine ⟨him, m, ?_⟩
    have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * π * Complex.I) * (z.re : ℂ) =
        (2 * π * Complex.I) * ((w.re + (m : ℝ) : ℝ) : ℂ) := by
      push_cast; linear_combination hm
    have hcz : (z.re : ℂ) = ((w.re + (m : ℝ) : ℝ) : ℂ) := mul_left_cancel₀ h2pi hmul
    exact Complex.ofReal_injective hcz
  · rintro ⟨him, m, hre⟩
    have hzw : z = w + (m : ℝ) := Complex.ext (by simp [hre]) (by simp [him])
    rw [hzw, annulusMap_add_int]

theorem dist_annulusMap_le {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) {z w : ℂ}
    (hz : z.im ∈ Icc (0 : ℝ) 1) :
    dist (annulusMap r₁ r₂ z) (annulusMap r₁ r₂ w) ≤
      (4 * π * r₂) * |z.re - w.re| + (r₂ - r₁) * |z.im - w.im| := by
  unfold annulusMap
  rw [Complex.dist_eq]
  set rz : ℝ := r₁ + (r₂ - r₁) * z.im
  set rw_ : ℝ := r₁ + (r₂ - r₁) * w.im
  set ez : ℂ := Complex.exp (2 * π * Complex.I * (z.re : ℂ))
  set ew : ℂ := Complex.exp (2 * π * Complex.I * (w.re : ℂ))
  have hsplit : (rz : ℂ) * ez - (rw_ : ℂ) * ew =
      (rz : ℂ) * (ez - ew) + ((rz - rw_ : ℝ) : ℂ) * ew := by push_cast; ring
  rw [hsplit]
  have hrz_pos : 0 ≤ rz := by dsimp [rz]; nlinarith [hz.1]
  have hrz_le : rz ≤ r₂ := by dsimp [rz]; nlinarith [hz.2]
  have hew_norm : ‖ew‖ = 1 := by
    have : 2 * π * Complex.I * (w.re : ℂ) = ((2 * π * w.re : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [ew]; rw [this, Complex.norm_exp_ofReal_mul_I]
  have hez_sub : ‖ez - ew‖ ≤ 4 * π * |z.re - w.re| := by
    let θ : ℝ := π * (z.re - w.re)
    let m : ℝ := π * (z.re + w.re)
    have hfac : ez - ew =
        Complex.exp ((m : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      dsimp [ez, ew, θ, m]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have hθ : |θ| = π * |z.re - w.re| := by
      dsimp [θ]; rw [abs_mul, abs_of_pos Real.pi_pos]
    have hpi : 0 ≤ π * |z.re - w.re| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    linarith
  have hterm1 : ‖(rz : ℂ) * (ez - ew)‖ ≤ (4 * π * r₂) * |z.re - w.re| := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz_pos]
    calc rz * ‖ez - ew‖ ≤ r₂ * (4 * π * |z.re - w.re|) :=
          mul_le_mul hrz_le hez_sub (norm_nonneg _) (by linarith)
      _ = (4 * π * r₂) * |z.re - w.re| := by ring
  have hterm2 : ‖((rz - rw_ : ℝ) : ℂ) * ew‖ = (r₂ - r₁) * |z.im - w.im| := by
    rw [norm_mul, Complex.norm_real, hew_norm, mul_one, Real.norm_eq_abs]
    have hdiff : rz - rw_ = (r₂ - r₁) * (z.im - w.im) := by dsimp [rz, rw_]; ring
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < r₂ - r₁)]
  calc ‖(rz : ℂ) * (ez - ew) + ((rz - rw_ : ℝ) : ℂ) * ew‖
      ≤ ‖(rz : ℂ) * (ez - ew)‖ + ‖((rz - rw_ : ℝ) : ℂ) * ew‖ := norm_add_le _ _
    _ ≤ (4 * π * r₂) * |z.re - w.re| + (r₂ - r₁) * |z.im - w.im| := by linarith

/-- If a closed path `γ` tracing a Jordan curve in `ℂ \ {0}` has direction loop `u` in `Circle`
of nonzero degree, then `0` lies in `jordanInside (range γ)`. -/
theorem mem_jordanInside_of_degree_ne_zero {x : ℂ} (γ : Path x x)
    (hJ : IsJordanCurve (range γ))
    (h0 : ∀ t, γ t ≠ 0)
    {x₀ : Circle} (u : Path x₀ x₀)
    (hu : ∀ t, (u t : ℂ) = γ t / ‖γ t‖)
    (hdeg : Circle.degree u ≠ 0) :
    (0 : ℂ) ∈ jordanInside (range γ) := by
  by_contra hnot
  have hnot_range : (0 : ℂ) ∉ range γ := by
    rintro ⟨t, ht⟩
    exact h0 t ht
  have hnot_hull : (0 : ℂ) ∉ filledHull (range γ) := by
    intro hmem
    exact hnot (mem_jordanInside_iff.mpr ⟨hmem, hnot_range⟩)
  obtain ⟨e, -, -, heC⟩ := hJ.exists_homeomorph_image_sphere
  have hγ_hull : ∀ t, γ t ∈ filledHull (range γ) := fun t ↦
    subset_filledHull (mem_range_self t)
  have hH_mem : ∀ s t : I, e ((1 - (s : ℝ)) • e.symm (γ t)) ∈ filledHull (range γ) := by
    intro s t
    rw [← heC]
    refine ⟨(1 - (s : ℝ)) • e.symm (γ t), ?_, rfl⟩
    have hnorm : ‖e.symm (γ t)‖ ≤ 1 := by
      have hm : e.symm (γ t) ∈ closedBall (0 : ℂ) 1 := by
        have ht : γ t ∈ e '' closedBall 0 1 := heC.symm ▸ hγ_hull t
        obtain ⟨w, hw, hwe⟩ := ht
        rwa [← hwe, e.symm_apply_apply]
      simpa [mem_closedBall_zero_iff] using hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
    nlinarith [s.2.1, s.2.2, norm_nonneg (e.symm (γ t))]
  have hH_ne : ∀ s t : I, e ((1 - (s : ℝ)) • e.symm (γ t)) ≠ 0 :=
    fun s t h ↦ hnot_hull (h ▸ hH_mem s t)
  let H : I × I → ℂ := fun p ↦ e ((1 - (p.1 : ℝ)) • e.symm (γ p.2))
  have hH_cont : Continuous H :=
    e.continuous.comp <|
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e.symm.continuous.comp (γ.continuous.comp continuous_snd))
  let Ffun : I × I → Circle := fun p ↦
    ⟨H p / ‖H p‖, by
      change H p / ‖H p‖ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hH_ne p.1 p.2))]⟩
  have hF_cont : Continuous Ffun :=
    Continuous.subtype_mk
      (hH_cont.div (Complex.continuous_ofReal.comp hH_cont.norm)
        (fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hH_ne p.1 p.2)))) _
  let y₀ : Circle := Ffun (1, 0)
  have hdeg_eq : Circle.degree u = Circle.degree (Path.refl y₀) := by
    apply Circle.degree_eq_of_homotopy u (Path.refl y₀) ⟨Ffun, hF_cont⟩
    · intro t
      apply Subtype.ext
      change H (0, t) / ‖H (0, t)‖ = (u t : ℂ)
      rw [hu t]
      simp [H]
    · intro t
      apply Subtype.ext
      change H (1, t) / ‖H (1, t)‖ = H (1, 0) / ‖H (1, 0)‖
      simp [H]
    · intro s
      apply Subtype.ext
      change H (s, 0) / ‖H (s, 0)‖ = H (s, 1) / ‖H (s, 1)‖
      simp [H, γ.source, γ.target]
  rw [Circle.degree_refl] at hdeg_eq
  exact hdeg hdeg_eq

end GeometryHelpers

end TopologicalSpace
