module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.HPartition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.FinCases

/-!
# Vertical Paths, Tripods, Set Incidence, and Peeling Levels

This module develops the graph-theoretic machinery of vertical paths, tripods, set incidence, and
quotient-graph peeling decompositions introduced in the planar graph product structure and queue
layout literature (Dujmović, Joret, Micek, Morin, Ueckerdt, and Wood, 2020; Bekos, Gronemann, and
Raftopoulou, 2023). All definitions and theorems are universe-polymorphic, assume no finiteness on
the vertex sets unless explicitly stated (for `Finset`-valued layer intersections), and rely solely
on standard Lean axioms.

## Main definitions

* `SimpleGraph.IsVerticalPath`: a vertex subset `P : Set V` containing at most one vertex in each
  BFS layer `{v | G.dist root v = d}` from `root` and connected by walks inside `P` (equivalently,
  an induced geodesic path or ray in `G` visiting consecutive BFS layers).
* `SimpleGraph.Tripod`: a triple `path : Fin 3 → Set V` of vertex subsets representing the three
  branches of a tripod, with `Tripod.vertices`, `Tripod.IsVertical` (each branch is a vertical path
  and `τ.vertices` is connected in `G`), `Tripod.PairwiseDisjoint`, `Tripod.Nonempty`, and
  `Tripod.reorder`.
* `SimpleGraph.HPartition.hasLayeredWidth_three_of_tripods`: an $H$-partition whose bags are
  contained in vertical tripods has layered width at most `3`.
* `SimpleGraph.TouchesSet`, `SimpleGraph.MissesSet`: adjacency and non-adjacency between two
  vertex subsets in `G`.
* `SimpleGraph.Tripod.TouchesPath`, `SimpleGraph.Tripod.MissesPath`,
  `SimpleGraph.Tripod.TouchesAllPaths`, `SimpleGraph.Tripod.MissesSomePath`: incidence relations
  between a vertex subset `S : Set V` and the branches of a tripod `τ`, together with their behavior
  under `Tripod.reorder` and set unions.
* `SimpleGraph.peelingDist`, `SimpleGraph.peelingLevel`, `SimpleGraph.IsLevelEdge`,
  `SimpleGraph.IsBindingEdge`, `SimpleGraph.IsNextLevelComponent`: shortest-path peeling distance
  from a root vertex set `R : Set W`, level/binding edge classification, and connected components of
  the next peeling level `H.peelingLevel R (k + 1)`.

## Main results

* `SimpleGraph.isVerticalPath_iff_ncard_le_one`, `SimpleGraph.isVerticalPath_card_layer_le_one`,
  `SimpleGraph.IsVerticalPath.adj_iff_isInterLayer`,
  `SimpleGraph.IsVerticalPath.exists_path_of_dist_le`,
  `SimpleGraph.IsVerticalPath.exists_spanning_path_of_finite`,
  `SimpleGraph.isVerticalPath_of_walk`:
  characterizations of vertical paths via BFS-layer bounds and induced preconnectivity, layer
  convexity, exact adjacency characterization, and equivalence with simple geodesic paths in `G`.
* `SimpleGraph.Tripod.card_layer_le_three`, `SimpleGraph.Tripod.finset_card_layer_le_three`,
  `SimpleGraph.Tripod.IsVertical.connected_induce`,
  `SimpleGraph.HPartition.hasLayeredWidth_three_of_tripods`: every vertical tripod meets each BFS
  layer in a finite set of cardinality at most `3`, induces a connected subgraph when nonempty, and
  yields tripod partitions of layered width `3`.
* `SimpleGraph.Tripod.isVertical_reorder_iff`,
  `SimpleGraph.Tripod.not_missesSomePath_iff_touchesAllPaths`:
  invariance of tripod verticality under branch permutations and duality between missing a branch
  and touching all branches.
* `SimpleGraph.isLevelEdge_or_isBindingEdge_of_adj`,
  `SimpleGraph.exists_parent_of_peelingDist_eq_succ`,
  `SimpleGraph.isNextLevelComponent_iff_exists_connectedComponent`: level/binding dichotomy for
  edges of a connected graph, parent-vertex binding edges from peeling level `k`, and
  characterization of next-level components via induced connected components.
* `SimpleGraph.cycleFourTripod_isVertical`, `SimpleGraph.cycleFourTripod_nonempty`,
  `SimpleGraph.not_isVerticalPath_cycleFour_pair`,
  `SimpleGraph.not_isVertical_disconnectedCycleFourTripod`,
  `SimpleGraph.cycleFourNextLevel_isNextLevelComponent`: concrete positive and negative witnesses on
  `cycleGraph 4`.

## References

* V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt, and D. R. Wood (2020),
  *Planar graphs have bounded queue-number*, Journal of the ACM 67(4), Article 22.
* M. A. Bekos, M. Gronemann, and C. N. Raftopoulou (2023),
  *An improved upper bound on the queue number of planar graphs*, Algorithmica 85(2), 544–562.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ## Vertical Paths in BFS Layerings -/

section VerticalPath

/-- A vertex subset `P : Set V` is a *vertical path* in `G` rooted at `root : V` if `P` contains at
most one vertex in each BFS layer `{v | G.dist root v = d}` and any two vertices of `P` are joined
by a `G`-walk whose support stays in `P` (equivalently, `G.induce P` is preconnected).

Every vertical path is automatically an induced geodesic path (or ray) in `G` visiting consecutive
BFS layers: two vertices of `P` are adjacent in `G` if and only if their BFS distances from `root`
differ by `1`, and the BFS layers met by `P` form an interval in `ℕ`. -/
structure IsVerticalPath (G : SimpleGraph V) (root : V) (P : Set V) : Prop where
  /-- Two vertices in a vertical path lying in the same BFS layer are equal. -/
  eq_of_dist_eq : ∀ {u v : V}, u ∈ P → v ∈ P → G.dist root u = G.dist root v → u = v
  /-- Any two vertices in a vertical path are joined by a `G`-walk whose support stays in `P`. -/
  connected_in : ∀ ⦃u v : V⦄, u ∈ P → v ∈ P → ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ P

@[simp] theorem isVerticalPath_def (G : SimpleGraph V) (root : V) (P : Set V) :
    G.IsVerticalPath root P ↔
      (∀ ⦃u v : V⦄, u ∈ P → v ∈ P → G.dist root u = G.dist root v → u = v) ∧
        (∀ ⦃u v : V⦄, u ∈ P → v ∈ P → ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ P) :=
  ⟨fun h ↦ ⟨fun _ _ hu hv hd ↦ h.eq_of_dist_eq hu hv hd, h.connected_in⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun hu hv hd ↦ h1 hu hv hd, h2⟩⟩

/-- A connected subset (subpath) of a vertical path is a vertical path. -/
theorem IsVerticalPath.mono {G : SimpleGraph V} {root : V} {P Q : Set V}
    (hQ : G.IsVerticalPath root Q) (hPQ : P ⊆ Q)
    (hconn : ∀ ⦃u v : V⦄, u ∈ P → v ∈ P → ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ P) :
    G.IsVerticalPath root P :=
  ⟨fun hu hv hd ↦ hQ.eq_of_dist_eq (hPQ hu) (hPQ hv) hd, hconn⟩

/-- The empty set is a vertical path from any root. -/
theorem isVerticalPath_empty (G : SimpleGraph V) (root : V) : G.IsVerticalPath root ∅ :=
  ⟨fun hu ↦ False.elim hu, fun _ _ hu ↦ False.elim hu⟩

/-- Every singleton set is a vertical path from any root. -/
theorem isVerticalPath_singleton (G : SimpleGraph V) (root x : V) :
    G.IsVerticalPath root {x} := by
  refine ⟨by rintro u v rfl rfl _; rfl, ?_⟩
  rintro u v rfl rfl
  exact ⟨Walk.nil, fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz⟩

/-- The induced subgraph `G.induce P` of a vertical path `P` is preconnected. -/
theorem IsVerticalPath.preconnected_induce {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) : (G.induce P).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rcases hP.connected_in hu hv with ⟨w, hw⟩
  exact ⟨w.induce P fun z hz ↦ hw z hz⟩

/-- The induced subgraph `G.induce P` of a nonempty vertical path `P` is connected. -/
theorem IsVerticalPath.connected_induce {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) (hne : P.Nonempty) : (G.induce P).Connected := by
  have : Nonempty P := hne.to_subtype
  exact ⟨hP.preconnected_induce⟩

private lemma connected_in_of_preconnected_induce {G : SimpleGraph V} {P : Set V}
    (hconn : (G.induce P).Preconnected) :
    ∀ ⦃u v : V⦄, u ∈ P → v ∈ P → ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ P := by
  intro u v hu hv
  rcases hconn ⟨u, hu⟩ ⟨v, hv⟩ with ⟨w⟩
  refine ⟨w.map (SimpleGraph.Embedding.induce P).toHom, fun z hz ↦ ?_⟩
  change z ∈ (w.map (SimpleGraph.Embedding.induce P).toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  rcases hz with ⟨a, _, rfl⟩
  exact a.2

/-- A set `P` is a vertical path from `root` iff its intersection with every BFS layer is a
subsingleton and `G.induce P` is preconnected. -/
theorem isVerticalPath_iff_subsingleton_inter (G : SimpleGraph V) (root : V) (P : Set V) :
    G.IsVerticalPath root P ↔
      (∀ d : ℕ, (P ∩ {v | G.dist root v = d}).Subsingleton) ∧ (G.induce P).Preconnected := by
  refine ⟨fun hP ↦ ⟨fun d u hu v hv ↦ hP.eq_of_dist_eq hu.1 hv.1 (hu.2.trans hv.2.symm),
    hP.preconnected_induce⟩, ?_⟩
  rintro ⟨hsub, hconn⟩
  refine ⟨fun hu hv hd ↦ hsub (G.dist root _) ⟨hu, rfl⟩ ⟨hv, hd.symm⟩,
    connected_in_of_preconnected_induce hconn⟩

/-- Every BFS layer intersection of a vertical path is finite. -/
theorem IsVerticalPath.finite_inter_layer {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) (d : ℕ) : (P ∩ {v | G.dist root v = d}).Finite :=
  ((isVerticalPath_iff_subsingleton_inter G root P).mp hP).1 d |>.finite

/-- Every BFS layer intersection of a vertical path has cardinality at most `1`. -/
theorem IsVerticalPath.ncard_inter_layer_le_one {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) (d : ℕ) : (P ∩ {v | G.dist root v = d}).ncard ≤ 1 := by
  have : Finite (P ∩ {v | G.dist root v = d} : Set V) := (hP.finite_inter_layer d).to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mpr
    (((isVerticalPath_iff_subsingleton_inter G root P).mp hP).1 d)

/-- Characterization of `SimpleGraph.IsVerticalPath` via `Set.ncard` on BFS layers and induced
preconnectivity. -/
theorem isVerticalPath_iff_ncard_le_one (G : SimpleGraph V) (root : V) (P : Set V) :
    G.IsVerticalPath root P ↔
      (∀ d : ℕ, (P ∩ {v | G.dist root v = d}).Finite ∧ (P ∩ {v | G.dist root v = d}).ncard ≤ 1) ∧
        (G.induce P).Preconnected := by
  refine ⟨fun hP ↦ ⟨fun d ↦ ⟨hP.finite_inter_layer d, hP.ncard_inter_layer_le_one d⟩,
    hP.preconnected_induce⟩, fun ⟨h, hconn⟩ ↦ ?_⟩
  rw [isVerticalPath_iff_subsingleton_inter]
  refine ⟨fun d ↦ ?_, hconn⟩
  have : Finite (P ∩ {v | G.dist root v = d} : Set V) := (h d).1.to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mp (h d).2

/-- For a finite vertex type, a vertical path meets each BFS layer in at most `1` vertex. -/
theorem isVerticalPath_card_layer_le_one [Fintype V] {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) [DecidablePred (· ∈ P)] (d : ℕ) :
    (Finset.univ.filter (fun v : V ↦ v ∈ P ∧ G.dist root v = d)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro u v hu hv
  rw [Finset.mem_filter] at hu hv; exact hP.eq_of_dist_eq hu.2.1 hv.2.1 (hu.2.2.trans hv.2.2.symm)

/-- Every edge between vertices of a vertical path connects consecutive BFS layers. -/
theorem IsVerticalPath.isInterLayer_of_adj {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) (hadj : G.Adj u v) :
    G.IsInterLayer root u v := by
  rcases G.isIntraLayer_or_isInterLayer_of_adj root hadj with hintra | hinter
  · exact absurd (hP.eq_of_dist_eq hu hv hintra) (G.ne_of_adj hadj)
  · exact hinter

private lemma walk_exists_step_of_dist_lt {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {a b : V} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ P)
    {d : ℕ} (ha : G.dist root a ≤ d) (hb : d < G.dist root b) :
    ∃ x ∈ w.support, ∃ y ∈ w.support, G.Adj x y ∧ G.dist root x = d ∧ G.dist root y = d + 1 := by
  induction w with
  | nil => omega
  | @cons u v _ huv q ih =>
    have hu : u ∈ P := hw u (by simp)
    have hv : v ∈ P := hw v (by simp)
    have hq : ∀ z ∈ q.support, z ∈ P := fun z hz ↦ hw z (by simp [hz])
    by_cases hvd : G.dist root v ≤ d
    · rcases ih hq hvd hb with ⟨x, hx, y, hy, hxy, hxd, hyd⟩
      exact ⟨x, by simp [hx], y, by simp [hy], hxy, hxd, hyd⟩
    · have hinter := hP.isInterLayer_of_adj hu hv huv
      rw [isInterLayer_def] at hinter
      exact ⟨u, by simp, v, by simp, huv, by omega, by omega⟩

/-- Layer convexity: the BFS layers met by a vertical path form an interval in `ℕ`. -/
theorem IsVerticalPath.exists_mem_of_dist_between {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {u v : V} (hu : u ∈ P) (hv : v ∈ P)
    {d : ℕ} (h1 : G.dist root u ≤ d) (h2 : d ≤ G.dist root v) :
    ∃ z ∈ P, G.dist root z = d := by
  by_cases heq : d = G.dist root v
  · exact ⟨v, hv, heq.symm⟩
  · rcases hP.connected_in hu hv with ⟨w, hw⟩
    rcases walk_exists_step_of_dist_lt hP w hw h1 (by omega) with ⟨x, hx, _, _, _, hxd, _⟩
    exact ⟨x, hw x hx, hxd⟩

/-- Vertices of a vertical path lying in consecutive BFS layers are adjacent in `G`. -/
theorem IsVerticalPath.adj_of_dist_succ {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {u v : V} (hu : u ∈ P) (hv : v ∈ P)
    (hd : G.dist root u + 1 = G.dist root v) : G.Adj u v := by
  rcases hP.connected_in hu hv with ⟨w, hw⟩
  rcases walk_exists_step_of_dist_lt hP w hw le_rfl (by omega) with
    ⟨x, hx, y, hy, hxy, hxd, hyd⟩
  have hxu : x = u := hP.eq_of_dist_eq (hw x hx) hu hxd
  have hyv : y = v := hP.eq_of_dist_eq (hw y hy) hv (hyd.trans hd)
  exact hxu ▸ hyv ▸ hxy

/-- Exact induced-path adjacency characterization: two vertices of a vertical path are adjacent in
`G` if and only if their BFS distances from `root` differ by `1`. -/
theorem IsVerticalPath.adj_iff_isInterLayer {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    G.Adj u v ↔ G.IsInterLayer root u v := by
  refine ⟨hP.isInterLayer_of_adj hu hv, fun h ↦ ?_⟩
  rcases h with hd | hd
  · exact hP.adj_of_dist_succ hu hv hd
  · exact (hP.adj_of_dist_succ hv hu hd).symm

/-- Between any two vertices `u, v` of a vertical path with `G.dist root u ≤ G.dist root v`, there
is a simple path in `G` staying inside `P` (between their BFS layers) of exact length
`G.dist root v - G.dist root u`. -/
theorem IsVerticalPath.exists_path_of_dist_le {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) {u v : V} (hu : u ∈ P) (hv : v ∈ P)
    (hle : G.dist root u ≤ G.dist root v) :
    ∃ w : G.Walk u v, w.IsPath ∧ w.length = G.dist root v - G.dist root u ∧
      (∀ z ∈ w.support, z ∈ P ∧ G.dist root u ≤ G.dist root z ∧ G.dist root z ≤ G.dist root v) := by
  suffices ∀ k : ℕ, ∀ u ∈ P, G.dist root u ≤ G.dist root v →
      G.dist root v - G.dist root u = k →
      ∃ w : G.Walk u v, w.IsPath ∧ w.length = k ∧
        (∀ z ∈ w.support, z ∈ P ∧ G.dist root u ≤ G.dist root z ∧ G.dist root z ≤ G.dist root v) by
    exact this (G.dist root v - G.dist root u) u hu hle rfl
  intro k
  induction k with
  | zero =>
    intro u hu hle hdiff
    have heq : u = v := hP.eq_of_dist_eq hu hv (by omega)
    subst heq
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨hu, le_rfl, le_rfl⟩
  | succ k ih =>
    intro u hu hle hdiff
    rcases hP.exists_mem_of_dist_between hu hv (d := G.dist root u + 1) (by omega) (by omega) with
      ⟨u', hu', hdu'⟩
    have hadj : G.Adj u u' := hP.adj_of_dist_succ hu hu' hdu'.symm
    rcases ih u' hu' (by omega) (by omega) with ⟨w', hw'_path, hw'_len, hw'_supp⟩
    have hu_not_mem : u ∉ w'.support := fun hmem ↦ by
      have hge := (hw'_supp u hmem).2.1
      omega
    refine ⟨Walk.cons hadj w', Walk.IsPath.cons hw'_path hu_not_mem, by simp [hw'_len], ?_⟩
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hu, le_rfl, hle⟩
    · rcases hw'_supp z hz with ⟨hzP, hge, hle'⟩
      exact ⟨hzP, by omega, hle'⟩

/-- Every BFS-layer interval slice of a vertical path is a vertical path. -/
theorem IsVerticalPath.inter_Icc {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) (a b : ℕ) :
    G.IsVerticalPath root (P ∩ {v | a ≤ G.dist root v ∧ G.dist root v ≤ b}) := by
  refine hP.mono Set.inter_subset_left ?_
  intro u v hu hv
  rcases le_total (G.dist root u) (G.dist root v) with hle | hle
  · rcases hP.exists_path_of_dist_le hu.1 hv.1 hle with ⟨w, _, _, hw⟩
    refine ⟨w, fun z hz ↦ ?_⟩
    rcases hw z hz with ⟨hzP, hge, hle'⟩
    exact ⟨hzP, hu.2.1.trans hge, hle'.trans hv.2.2⟩
  · rcases hP.exists_path_of_dist_le hv.1 hu.1 hle with ⟨w, _, _, hw⟩
    refine ⟨w.reverse, fun z hz ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rcases hw z hz with ⟨hzP, hge, hle'⟩
    exact ⟨hzP, hv.2.1.trans hge, hle'.trans hu.2.2⟩

/-- Every finite nonempty vertical path is literally the vertex set of a simple path in `G` whose
length equals the difference of BFS distances of its endpoints. -/
theorem IsVerticalPath.exists_spanning_path_of_finite {G : SimpleGraph V} {root : V} {P : Set V}
    (hP : G.IsVerticalPath root P) (hfin : P.Finite) (hne : P.Nonempty) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = G.dist root b - G.dist root a ∧ P = {z | z ∈ p.support} := by
  have hs_ne : hfin.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  rcases Finset.exists_min_image hfin.toFinset (G.dist root) hs_ne with ⟨a, ha_mem, ha_min⟩
  rcases Finset.exists_max_image hfin.toFinset (G.dist root) hs_ne with ⟨b, hb_mem, hb_max⟩
  have ha : a ∈ P := hfin.mem_toFinset.mp ha_mem
  have hb : b ∈ P := hfin.mem_toFinset.mp hb_mem
  have hab : G.dist root a ≤ G.dist root b := ha_min b hb_mem
  rcases hP.exists_path_of_dist_le ha hb hab with ⟨p, hp_path, hp_len, hp_supp⟩
  refine ⟨a, ha, b, hb, p, hp_path, hp_len, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, fun hz ↦ (hp_supp z hz).1⟩
  have hza : G.dist root a ≤ G.dist root z := ha_min z (hfin.mem_toFinset.mpr hz)
  have hzb : G.dist root z ≤ G.dist root b := hb_max z (hfin.mem_toFinset.mpr hz)
  by_cases hzeq : G.dist root z = G.dist root b
  · have hzb_eq : z = b := hP.eq_of_dist_eq hz hb hzeq
    exact hzb_eq ▸ p.end_mem_support
  · rcases walk_exists_step_of_dist_lt hP p (fun x hx ↦ (hp_supp x hx).1) hza (by omega) with
      ⟨x, hx_supp, _, _, _, hxd, _⟩
    have hxz : x = z := hP.eq_of_dist_eq (hp_supp x hx_supp).1 hz hxd
    exact hxz ▸ hx_supp

/-- Conversely, the vertex set of any walk in `G` containing at most one vertex in each BFS layer
is a vertical path in `G` rooted at `root`. -/
theorem isVerticalPath_of_walk {G : SimpleGraph V} {root a b : V} (p : G.Walk a b)
    (hinj : ∀ u ∈ p.support, ∀ v ∈ p.support, G.dist root u = G.dist root v → u = v) :
    G.IsVerticalPath root {z | z ∈ p.support} := by
  classical
  refine ⟨fun hu hv hd ↦ hinj _ hu _ hv hd, fun u v hu hv ↦ ?_⟩
  refine ⟨(p.takeUntil u hu).reverse.append (p.takeUntil v hv), fun x hx ↦ ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp hx with hx1 | hx2
  · rw [Walk.support_reverse, List.mem_reverse] at hx1
    exact Walk.support_takeUntil_subset_support p hu hx1
  · exact Walk.support_takeUntil_subset_support p hv hx2

end VerticalPath

/-! ## Tripods and Layered Width -/

section Tripod

/-- A *tripod* `τ` in a graph with vertex type `V` consists of three branch sets
`path : Fin 3 → Set V`. -/
@[ext]
structure Tripod (V : Type*) where
  /-- The three vertical-path branches of the tripod, indexed by `Fin 3`. -/
  path : Fin 3 → Set V

namespace Tripod

/-- The total vertex set `V(τ) = ⋃ j : Fin 3, τ.path j` of a tripod `τ`. -/
def vertices (τ : Tripod V) : Set V := ⋃ j : Fin 3, τ.path j

theorem vertices_def (τ : Tripod V) : τ.vertices = ⋃ j : Fin 3, τ.path j := rfl

@[simp] theorem mem_vertices_iff (τ : Tripod V) (v : V) :
    v ∈ τ.vertices ↔ ∃ j : Fin 3, v ∈ τ.path j := Set.mem_iUnion

/-- Each branch `τ.path j` is a subset of `τ.vertices`. -/
theorem path_subset_vertices (τ : Tripod V) (j : Fin 3) : τ.path j ⊆ τ.vertices :=
  Set.subset_iUnion τ.path j

/-- A tripod `τ` is *vertical* (valid) in `G` from `root : V` if each of its three branches is a
vertical path in `G` rooted at `root` and its total vertex set `τ.vertices` is connected in `G`
(any two vertices of `τ.vertices` are joined by a `G`-walk whose support stays in `τ.vertices`). -/
structure IsVertical (G : SimpleGraph V) (root : V) (τ : Tripod V) : Prop where
  /-- Each of the three branches is a vertical path in `G` rooted at `root`. -/
  branch_vertical : ∀ j : Fin 3, G.IsVerticalPath root (τ.path j)
  /-- Any two vertices of `τ.vertices` are joined by a `G`-walk staying in `τ.vertices`. -/
  connected_in :
    ∀ ⦃u v : V⦄, u ∈ τ.vertices → v ∈ τ.vertices →
      ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ τ.vertices

@[simp] theorem isVertical_def (G : SimpleGraph V) (root : V) (τ : Tripod V) :
    τ.IsVertical G root ↔
      (∀ j : Fin 3, G.IsVerticalPath root (τ.path j)) ∧
        (∀ ⦃u v : V⦄, u ∈ τ.vertices → v ∈ τ.vertices →
          ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ τ.vertices) :=
  ⟨fun h ↦ ⟨h.branch_vertical, h.connected_in⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A tripod `τ` has *pairwise disjoint* branches if `τ.path j₁` and `τ.path j₂` are disjoint
whenever `j₁ ≠ j₂`. -/
def PairwiseDisjoint (τ : Tripod V) : Prop :=
  ∀ ⦃j₁ j₂ : Fin 3⦄, j₁ ≠ j₂ → Disjoint (τ.path j₁) (τ.path j₂)

@[simp] theorem pairwiseDisjoint_def (τ : Tripod V) :
    τ.PairwiseDisjoint ↔ ∀ ⦃j₁ j₂ : Fin 3⦄, j₁ ≠ j₂ → Disjoint (τ.path j₁) (τ.path j₂) :=
  Iff.rfl

/-- A tripod `τ` is *nonempty* if its total vertex set `τ.vertices` is nonempty. -/
def Nonempty (τ : Tripod V) : Prop := τ.vertices.Nonempty

@[simp] theorem nonempty_def (τ : Tripod V) : τ.Nonempty ↔ τ.vertices.Nonempty := Iff.rfl

/-- Characterization of `Tripod.Nonempty` in terms of its branches. -/
theorem nonempty_iff_exists_branch_nonempty (τ : Tripod V) :
    τ.Nonempty ↔ ∃ j : Fin 3, (τ.path j).Nonempty := by
  simp only [nonempty_def, vertices_def, Set.Nonempty, Set.mem_iUnion]
  exact ⟨fun ⟨v, j, hv⟩ ↦ ⟨j, v, hv⟩, fun ⟨j, v, hv⟩ ↦ ⟨v, j, hv⟩⟩

/-- The induced subgraph `G.induce τ.vertices` of a vertical tripod is preconnected. -/
theorem IsVertical.preconnected_induce {G : SimpleGraph V} {root : V} {τ : Tripod V}
    (hτ : τ.IsVertical G root) : (G.induce τ.vertices).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rcases hτ.connected_in hu hv with ⟨w, hw⟩
  exact ⟨w.induce τ.vertices fun z hz ↦ hw z hz⟩

/-- The induced subgraph `G.induce τ.vertices` of a nonempty vertical tripod is connected. -/
theorem IsVertical.connected_induce {G : SimpleGraph V} {root : V} {τ : Tripod V}
    (hτ : τ.IsVertical G root) (hne : τ.Nonempty) : (G.induce τ.vertices).Connected := by
  have : _root_.Nonempty τ.vertices := hne.to_subtype
  exact ⟨hτ.preconnected_induce⟩

/-- Every vertical tripod meets each BFS layer in a finite set of cardinality at most `3`. -/
theorem card_layer_le_three {G : SimpleGraph V} {root : V} {τ : Tripod V}
    (hτ : τ.IsVertical G root) (d : ℕ) :
    (τ.vertices ∩ {v | G.dist root v = d}).Finite ∧
      (τ.vertices ∩ {v | G.dist root v = d}).ncard ≤ 3 := by
  have heq : τ.vertices ∩ {v | G.dist root v = d} =
      ⋃ j : Fin 3, (τ.path j ∩ {v | G.dist root v = d}) := by rw [vertices_def, Set.iUnion_inter]
  rw [heq]; refine ⟨Set.finite_iUnion fun j ↦ (hτ.branch_vertical j).finite_inter_layer d, ?_⟩
  calc (⋃ j : Fin 3, (τ.path j ∩ {v | G.dist root v = d})).ncard
      ≤ ∑ j : Fin 3, (τ.path j ∩ {v | G.dist root v = d}).ncard :=
          Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _j : Fin 3, 1 :=
        Finset.sum_le_sum fun j _ ↦ (hτ.branch_vertical j).ncard_inter_layer_le_one d
    _ = 3 := by decide

/-- For a finite vertex type, every vertical tripod meets each BFS layer in at most `3` vertices. -/
theorem finset_card_layer_le_three [Fintype V] {G : SimpleGraph V} {root : V} {τ : Tripod V}
    (hτ : τ.IsVertical G root) [DecidablePred (· ∈ τ.vertices)] (d : ℕ) :
    (Finset.univ.filter (fun v : V ↦ v ∈ τ.vertices ∧ G.dist root v = d)).card ≤ 3 := by
  have hsub : Finset.univ.filter (fun v : V ↦ v ∈ τ.vertices ∧ G.dist root v = d) ⊆
      (Set.toFinite (τ.vertices ∩ {v | G.dist root v = d})).toFinset := by
    intro v hv; rw [Finset.mem_filter] at hv; exact (Set.Finite.mem_toFinset _).mpr ⟨hv.2.1, hv.2.2⟩
  calc (Finset.univ.filter (fun v : V ↦ v ∈ τ.vertices ∧ G.dist root v = d)).card
      ≤ (Set.toFinite (τ.vertices ∩ {v | G.dist root v = d})).toFinset.card :=
          Finset.card_le_card hsub
    _ = (τ.vertices ∩ {v | G.dist root v = d}).ncard := (Set.ncard_eq_toFinset_card _ _).symm
    _ ≤ 3 := (Tripod.card_layer_le_three hτ d).2

/-- Reorder the three branches of a tripod `τ` by a permutation `σ : Equiv.Perm (Fin 3)`. -/
def reorder (τ : Tripod V) (σ : Equiv.Perm (Fin 3)) : Tripod V where path j := τ.path (σ j)

@[simp] theorem reorder_apply (τ : Tripod V) (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (τ.reorder σ).path j = τ.path (σ j) := rfl

/-- Reordering the branches of a tripod preserves its total vertex set `V(τ)`. -/
@[simp] theorem vertices_reorder (τ : Tripod V) (σ : Equiv.Perm (Fin 3)) :
    (τ.reorder σ).vertices = τ.vertices := by
  ext v; simp only [mem_vertices_iff, reorder_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Reordering the branches of a tripod preserves verticality. -/
theorem isVertical_reorder_iff (G : SimpleGraph V) (root : V) (τ : Tripod V)
    (σ : Equiv.Perm (Fin 3)) : (τ.reorder σ).IsVertical G root ↔ τ.IsVertical G root := by
  simp only [isVertical_def, reorder_apply, vertices_reorder]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simpa using h1 (σ.symm j), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 (σ j), h2⟩⟩

/-- Reordering the branches of a tripod preserves pairwise disjointness. -/
theorem pairwiseDisjoint_reorder_iff (τ : Tripod V) (σ : Equiv.Perm (Fin 3)) :
    (τ.reorder σ).PairwiseDisjoint ↔ τ.PairwiseDisjoint := by
  simp only [pairwiseDisjoint_def, reorder_apply]
  exact ⟨fun h j₁ j₂ hne ↦ by simpa using h (σ.symm.injective.ne hne),
    fun h j₁ j₂ hne ↦ h (σ.injective.ne hne)⟩

/-- Reordering the branches of a tripod preserves nonemptiness. -/
theorem nonempty_reorder_iff (τ : Tripod V) (σ : Equiv.Perm (Fin 3)) :
    (τ.reorder σ).Nonempty ↔ τ.Nonempty := by simp [nonempty_def]

end Tripod

/-- An $H$-partition whose bags are contained in vertical tripods from `root` has layered width at
most `3` from `root`. -/
theorem HPartition.hasLayeredWidth_three_of_tripods {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (root : V) (τ : W → Tripod V)
    (hvalid : ∀ x : W, (τ x).IsVertical G root) (hbag : ∀ x : W, P.bag x ⊆ (τ x).vertices) :
    P.HasLayeredWidth root 3 := by
  rw [HPartition.hasLayeredWidth_def]; intro x d
  have hsub : P.bagLayerSet root x d ⊆ (τ x).vertices ∩ {v | G.dist root v = d} :=
    fun v hv ↦ ⟨hbag x hv.1, hv.2⟩
  rcases Tripod.card_layer_le_three (hvalid x) d with ⟨hfin, hcard⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- A bag of an $H$-partition equal to the vertex set of a nonempty vertical tripod induces a
connected subgraph of `G`. -/
theorem HPartition.connected_bag_of_tripod {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) {root : V} {x : W} {τ : Tripod V}
    (hvalid : τ.IsVertical G root) (hne : τ.Nonempty) (hbag : P.bag x = τ.vertices) :
    (G.induce (P.bag x)).Connected :=
  hbag ▸ hvalid.connected_induce hne

end Tripod

/-! ## Set Incidence and Tripod Path Incidence -/

section Incidence

/-- Two vertex sets `A, B : Set V` *touch* in `G` if some edge of `G` has one endpoint in `A`
and the other in `B`. -/
def TouchesSet (G : SimpleGraph V) (A B : Set V) : Prop := ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

@[simp] theorem touchesSet_def (G : SimpleGraph V) (A B : Set V) :
    G.TouchesSet A B ↔ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := Iff.rfl

/-- `SimpleGraph.TouchesSet` is symmetric in its two set arguments. -/
theorem TouchesSet.symm {G : SimpleGraph V} {A B : Set V} (h : G.TouchesSet A B) :
    G.TouchesSet B A := by rcases h with ⟨u, hu, v, hv, hadj⟩; exact ⟨v, hv, u, hu, hadj.symm⟩

/-- Monotonicity of `SimpleGraph.TouchesSet` in both arguments. -/
theorem TouchesSet.mono {G : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : G.TouchesSet A₁ B₁) : G.TouchesSet A₂ B₂ := by
  rcases h with ⟨u, hu, v, hv, hadj⟩; exact ⟨u, hA hu, v, hB hv, hadj⟩

/-- Two vertex sets `A, B : Set V` *miss* each other in `G` if no edge of `G` connects `A` to `B`.
-/
def MissesSet (G : SimpleGraph V) (A B : Set V) : Prop := ¬ G.TouchesSet A B

@[simp] theorem missesSet_def (G : SimpleGraph V) (A B : Set V) :
    G.MissesSet A B ↔ ¬ G.TouchesSet A B := Iff.rfl

/-- `SimpleGraph.MissesSet` is symmetric in its two set arguments. -/
theorem MissesSet.symm {G : SimpleGraph V} {A B : Set V} (h : G.MissesSet A B) :
    G.MissesSet B A := fun h' ↦ h h'.symm

/-- Antitonicity of `SimpleGraph.MissesSet` in both arguments. -/
theorem MissesSet.anti {G : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : G.MissesSet A₂ B₂) : G.MissesSet A₁ B₁ :=
  fun h' ↦ h (h'.mono hA hB)

namespace Tripod

/-- A vertex set `S : Set V` *touches* the `j`-th branch of tripod `τ` in `G`. -/
def TouchesPath (G : SimpleGraph V) (τ : Tripod V) (S : Set V) (j : Fin 3) : Prop :=
  G.TouchesSet S (τ.path j)

@[simp] theorem touchesPath_def (G : SimpleGraph V) (τ : Tripod V) (S : Set V) (j : Fin 3) :
    τ.TouchesPath G S j ↔ G.TouchesSet S (τ.path j) := Iff.rfl

/-- A vertex set `S : Set V` *misses* the `j`-th branch of tripod `τ` in `G`. -/
def MissesPath (G : SimpleGraph V) (τ : Tripod V) (S : Set V) (j : Fin 3) : Prop :=
  G.MissesSet S (τ.path j)

@[simp] theorem missesPath_def (G : SimpleGraph V) (τ : Tripod V) (S : Set V) (j : Fin 3) :
    τ.MissesPath G S j ↔ G.MissesSet S (τ.path j) := Iff.rfl

/-- A vertex set `S : Set V` *touches all* three branches of tripod `τ` in `G`. -/
def TouchesAllPaths (G : SimpleGraph V) (τ : Tripod V) (S : Set V) : Prop :=
  ∀ j : Fin 3, τ.TouchesPath G S j

@[simp] theorem touchesAllPaths_def (G : SimpleGraph V) (τ : Tripod V) (S : Set V) :
    τ.TouchesAllPaths G S ↔ ∀ j : Fin 3, τ.TouchesPath G S j := Iff.rfl

/-- A vertex set `S : Set V` *misses some* branch of tripod `τ` in `G`. -/
def MissesSomePath (G : SimpleGraph V) (τ : Tripod V) (S : Set V) : Prop :=
  ∃ j : Fin 3, τ.MissesPath G S j

@[simp] theorem missesSomePath_def (G : SimpleGraph V) (τ : Tripod V) (S : Set V) :
    τ.MissesSomePath G S ↔ ∃ j : Fin 3, τ.MissesPath G S j := Iff.rfl

/-- A set `S` fails to miss a branch of `τ` if and only if it touches all branches of `τ`. -/
theorem not_missesSomePath_iff_touchesAllPaths
    (G : SimpleGraph V) (τ : Tripod V) (S : Set V) :
    ¬ τ.MissesSomePath G S ↔ τ.TouchesAllPaths G S := by
  simp [missesSomePath_def, touchesAllPaths_def]

/-- A set `S` misses some branch of `τ` if and only if it does not touch all branches of `τ`. -/
theorem missesSomePath_iff_not_touchesAllPaths (G : SimpleGraph V) (τ : Tripod V) (S : Set V) :
    τ.MissesSomePath G S ↔ ¬ τ.TouchesAllPaths G S := by
  simp [missesSomePath_def, touchesAllPaths_def]

/-- Monotonicity of `Tripod.TouchesPath` in the set `S`. -/
theorem TouchesPath.mono {G : SimpleGraph V} {τ : Tripod V} {S₁ S₂ : Set V} {j : Fin 3}
    (hS : S₁ ⊆ S₂) (h : τ.TouchesPath G S₁ j) : τ.TouchesPath G S₂ j :=
  TouchesSet.mono hS Set.Subset.rfl h

/-- Antitonicity of `Tripod.MissesPath` in the set `S`. -/
theorem MissesPath.anti {G : SimpleGraph V} {τ : Tripod V} {S₁ S₂ : Set V} {j : Fin 3}
    (hS : S₁ ⊆ S₂) (h : τ.MissesPath G S₂ j) : τ.MissesPath G S₁ j :=
  MissesSet.anti hS Set.Subset.rfl h

/-- Antitonicity of `Tripod.MissesSomePath` in the set `S`. -/
theorem MissesSomePath.anti {G : SimpleGraph V} {τ : Tripod V} {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) (h : τ.MissesSomePath G S₂) : τ.MissesSomePath G S₁ := by
  rcases h with ⟨j, hj⟩; exact ⟨j, hj.anti hS⟩

theorem touchesPath_reorder (G : SimpleGraph V) (τ : Tripod V) (S : Set V)
    (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (τ.reorder σ).TouchesPath G S j ↔ τ.TouchesPath G S (σ j) := Iff.rfl

theorem missesPath_reorder (G : SimpleGraph V) (τ : Tripod V) (S : Set V)
    (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (τ.reorder σ).MissesPath G S j ↔ τ.MissesPath G S (σ j) := Iff.rfl

/-- Missing some branch is invariant under permuting the branches of `τ`. -/
theorem missesSomePath_reorder_iff (G : SimpleGraph V) (τ : Tripod V) (S : Set V)
    (σ : Equiv.Perm (Fin 3)) : (τ.reorder σ).MissesSomePath G S ↔ τ.MissesSomePath G S := by
  simp only [missesSomePath_def, missesPath_reorder]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Touching all branches is invariant under permuting the branches of `τ`. -/
theorem touchesAllPaths_reorder_iff (G : SimpleGraph V) (τ : Tripod V) (S : Set V)
    (σ : Equiv.Perm (Fin 3)) : (τ.reorder σ).TouchesAllPaths G S ↔ τ.TouchesAllPaths G S := by
  simp only [touchesAllPaths_def, touchesPath_reorder]
  exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩

/-- An indexed union of vertex sets touches a branch iff at least one member touches it. -/
theorem touchesPath_iUnion {ι : Sort*} (G : SimpleGraph V) (τ : Tripod V)
    (S : ι → Set V) (j : Fin 3) :
    τ.TouchesPath G (⋃ i, S i) j ↔ ∃ i, τ.TouchesPath G (S i) j := by
  simp only [touchesPath_def, touchesSet_def, Set.mem_iUnion]
  exact ⟨fun ⟨u, ⟨i, hui⟩, v, hv, hadj⟩ ↦ ⟨i, u, hui, v, hv, hadj⟩,
    fun ⟨i, u, hui, v, hv, hadj⟩ ↦ ⟨u, ⟨i, hui⟩, v, hv, hadj⟩⟩

/-- An indexed union of vertex sets misses a branch iff every member misses it. -/
theorem missesPath_iUnion {ι : Sort*} (G : SimpleGraph V) (τ : Tripod V)
    (S : ι → Set V) (j : Fin 3) :
    τ.MissesPath G (⋃ i, S i) j ↔ ∀ i, τ.MissesPath G (S i) j := by
  simp only [missesPath_def, missesSet_def, ← touchesPath_def, touchesPath_iUnion, not_exists]

/-- Binary union characterization for `Tripod.TouchesPath`. -/
theorem touchesPath_union (G : SimpleGraph V) (τ : Tripod V) (S₁ S₂ : Set V) (j : Fin 3) :
    τ.TouchesPath G (S₁ ∪ S₂) j ↔ τ.TouchesPath G S₁ j ∨ τ.TouchesPath G S₂ j := by
  simp only [touchesPath_def, touchesSet_def, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu | hu, v, hv, hadj⟩
    · exact Or.inl ⟨u, hu, v, hv, hadj⟩
    · exact Or.inr ⟨u, hu, v, hv, hadj⟩
  · rintro (⟨u, hu, v, hv, hadj⟩ | ⟨u, hu, v, hv, hadj⟩)
    · exact ⟨u, Or.inl hu, v, hv, hadj⟩
    · exact ⟨u, Or.inr hu, v, hv, hadj⟩

/-- Binary union characterization for `Tripod.MissesPath`. -/
theorem missesPath_union (G : SimpleGraph V) (τ : Tripod V) (S₁ S₂ : Set V) (j : Fin 3) :
    τ.MissesPath G (S₁ ∪ S₂) j ↔ τ.MissesPath G S₁ j ∧ τ.MissesPath G S₂ j := by
  simp only [missesPath_def, missesSet_def, ← touchesPath_def, touchesPath_union, not_or]

/-- If every set in a family misses a common branch `j` of `τ`, then their union misses `j`. -/
theorem missesSomePath_iUnion_of_forall_missesPath {ι : Sort*} (G : SimpleGraph V) (τ : Tripod V)
    (S : ι → Set V) (j : Fin 3) (h : ∀ i, τ.MissesPath G (S i) j) :
    τ.MissesSomePath G (⋃ i, S i) := ⟨j, (missesPath_iUnion G τ S j).mpr h⟩

/-- If `S ⊆ A ∪ B` and both `A` and `B` miss branch `j` of `τ`, then `S` misses some branch. -/
theorem missesSomePath_of_subset_union {G : SimpleGraph V} {τ : Tripod V} {S A B : Set V}
    {j : Fin 3} (hsub : S ⊆ A ∪ B) (hA : τ.MissesPath G A j) (hB : τ.MissesPath G B j) :
    τ.MissesSomePath G S := ⟨j, ((missesPath_union G τ A B j).mpr ⟨hA, hB⟩).anti hsub⟩

/-- Two-region obstruction: if `A, B ⊆ S` together touch every branch of `τ`, then `S` touches all
three branches of `τ`. -/
theorem touchesAllPaths_of_two_subsets {G : SimpleGraph V} {τ : Tripod V} {S A B : Set V}
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hcov : ∀ j : Fin 3, τ.TouchesPath G A j ∨ τ.TouchesPath G B j) :
    τ.TouchesAllPaths G S := by
  intro j; rcases hcov j with hA | hB
  · exact hA.mono hAS
  · exact hB.mono hBS

private lemma walk_exists_exit_edge {G : SimpleGraph V} {A B : Set V}
    {a b : V} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ B) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ A, ∃ y ∈ B \ A, G.Adj x y := by
  induction w with
  | nil => exact absurd ha hb
  | @cons u v _ huv q ih =>
    have hq : ∀ z ∈ q.support, z ∈ B := fun z hz ↦ hw z (by simp [hz])
    by_cases hv : v ∈ A
    · exact ih hq hv hb
    · exact ⟨u, ha, v, ⟨hw v (by simp), hv⟩, huv⟩

/-- In a vertical tripod with pairwise disjoint branches, any nonempty branch touches at least one
other branch whenever another branch is nonempty. -/
theorem IsVertical.touches_other_branch {G : SimpleGraph V} {root : V} {τ : Tripod V}
    (hτ : τ.IsVertical G root) (hdisj : τ.PairwiseDisjoint)
    {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂)
    (h1 : (τ.path j₁).Nonempty) (h2 : (τ.path j₂).Nonempty) :
    ∃ k : Fin 3, k ≠ j₁ ∧ τ.TouchesPath G (τ.path j₁) k := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  have hv_not : v ∉ τ.path j₁ := Set.disjoint_right.mp (hdisj hne) hv
  rcases hτ.connected_in (τ.path_subset_vertices j₁ hu) (τ.path_subset_vertices j₂ hv) with
    ⟨w, hw⟩
  rcases walk_exists_exit_edge w hw hu hv_not with ⟨x, hx, y, ⟨hy_vert, hy_not⟩, hxy⟩
  rcases (mem_vertices_iff τ y).mp hy_vert with ⟨k, hyk⟩
  refine ⟨k, fun hkj ↦ hy_not (hkj ▸ hyk), x, hx, y, hyk, hxy⟩

end Tripod

end Incidence

/-! ## Quotient Peeling Levels and Next-Level Components -/

section Peeling

/-- The *peeling distance* of a vertex `x : W` from a root vertex set `R : Set W` in a graph `H`,
defined as the minimum length `sInf {d : ℕ | ∃ r ∈ R, ∃ w : H.Walk r x, w.length = d}` of a walk
from `R` to `x` (defaulting to `0` when `x` is not reachable from `R`). -/
noncomputable def peelingDist (H : SimpleGraph W) (R : Set W) (x : W) : ℕ :=
  sInf {d : ℕ | ∃ r ∈ R, ∃ w : H.Walk r x, w.length = d}

theorem peelingDist_def (H : SimpleGraph W) (R : Set W) (x : W) :
    H.peelingDist R x = sInf {d : ℕ | ∃ r ∈ R, ∃ w : H.Walk r x, w.length = d} := rfl

/-- Every vertex in `R` has peeling distance `0` from `R`. -/
theorem peelingDist_eq_zero_of_mem {H : SimpleGraph W} {R : Set W} {r : W} (hr : r ∈ R) :
    H.peelingDist R r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨r, hr, Walk.nil, rfl⟩)

/-- Upper bound on `SimpleGraph.peelingDist` from an explicit walk starting in `R`. -/
theorem peelingDist_le_of_walk {H : SimpleGraph W} {R : Set W} {r x : W}
    (hr : r ∈ R) (w : H.Walk r x) : H.peelingDist R x ≤ w.length :=
  Nat.sInf_le ⟨r, hr, w, rfl⟩

/-- Along any edge `H.Adj x y`, if `x` is reachable from `R`, then
`H.peelingDist R y ≤ H.peelingDist R x + 1`. -/
theorem peelingDist_le_succ_of_adj {H : SimpleGraph W} {R : Set W} {x y : W}
    (hreach : ∃ r ∈ R, H.Reachable r x) (hadj : H.Adj x y) :
    H.peelingDist R y ≤ H.peelingDist R x + 1 := by
  have hne : {d : ℕ | ∃ r ∈ R, ∃ w : H.Walk r x, w.length = d}.Nonempty := by
    rcases hreach with ⟨r, hr, ⟨w⟩⟩; exact ⟨w.length, r, hr, w, rfl⟩
  rcases Nat.sInf_mem hne with ⟨r, hr, w, hw⟩
  have hle := peelingDist_le_of_walk hr (w.concat hadj)
  rw [Walk.length_concat, hw] at hle; exact hle

/-- The `k`-th *peeling level* `L_k = {x | H.peelingDist R x = k}` from `R` in `H`. -/
def peelingLevel (H : SimpleGraph W) (R : Set W) (k : ℕ) : Set W :=
  {x | H.peelingDist R x = k}

@[simp] theorem mem_peelingLevel_iff (H : SimpleGraph W) (R : Set W) (k : ℕ) (x : W) :
    x ∈ H.peelingLevel R k ↔ H.peelingDist R x = k := Iff.rfl

/-- An edge `H.Adj x y` is a *level edge* with respect to `R` if `x` and `y` lie on the same
peeling level. -/
def IsLevelEdge (H : SimpleGraph W) (R : Set W) (x y : W) : Prop :=
  H.Adj x y ∧ H.peelingDist R x = H.peelingDist R y

@[simp] theorem isLevelEdge_def (H : SimpleGraph W) (R : Set W) (x y : W) :
    H.IsLevelEdge R x y ↔ H.Adj x y ∧ H.peelingDist R x = H.peelingDist R y := Iff.rfl

/-- `SimpleGraph.IsLevelEdge` is symmetric. -/
theorem IsLevelEdge.symm {H : SimpleGraph W} {R : Set W} {x y : W}
    (h : H.IsLevelEdge R x y) : H.IsLevelEdge R y x := ⟨h.1.symm, h.2.symm⟩

/-- An edge `H.Adj x y` is a *binding edge* with respect to `R` if its endpoints lie on
consecutive peeling levels. -/
def IsBindingEdge (H : SimpleGraph W) (R : Set W) (x y : W) : Prop :=
  H.Adj x y ∧
    (H.peelingDist R x + 1 = H.peelingDist R y ∨ H.peelingDist R y + 1 = H.peelingDist R x)

@[simp] theorem isBindingEdge_def (H : SimpleGraph W) (R : Set W) (x y : W) :
    H.IsBindingEdge R x y ↔
      H.Adj x y ∧
        (H.peelingDist R x + 1 = H.peelingDist R y ∨ H.peelingDist R y + 1 = H.peelingDist R x) :=
  Iff.rfl

/-- `SimpleGraph.IsBindingEdge` is symmetric. -/
theorem IsBindingEdge.symm {H : SimpleGraph W} {R : Set W} {x y : W}
    (h : H.IsBindingEdge R x y) : H.IsBindingEdge R y x := ⟨h.1.symm, h.2.symm⟩

/-- For any edge `H.Adj x y` whose endpoints are reachable from `R`, the edge is either a level
edge or a binding edge with respect to `R`. -/
theorem isLevelEdge_or_isBindingEdge_of_adj {H : SimpleGraph W} {R : Set W} {x y : W}
    (hx : ∃ r ∈ R, H.Reachable r x) (hy : ∃ r ∈ R, H.Reachable r y) (hadj : H.Adj x y) :
    H.IsLevelEdge R x y ∨ H.IsBindingEdge R x y := by
  have hxy := peelingDist_le_succ_of_adj hx hadj
  have hyx := peelingDist_le_succ_of_adj hy hadj.symm
  by_cases heq : H.peelingDist R x = H.peelingDist R y
  · exact Or.inl ⟨hadj, heq⟩
  · refine Or.inr ⟨hadj, ?_⟩
    omega

/-- In a connected graph `H` with nonempty root set `R`, every edge is either a level edge or a
binding edge. -/
theorem isLevelEdge_or_isBindingEdge_of_connected {H : SimpleGraph W} (hconn : H.Connected)
    {R : Set W} (hR : R.Nonempty) {x y : W} (hadj : H.Adj x y) :
    H.IsLevelEdge R x y ∨ H.IsBindingEdge R x y := by
  rcases hR with ⟨r, hr⟩
  exact isLevelEdge_or_isBindingEdge_of_adj ⟨r, hr, hconn r x⟩ ⟨r, hr, hconn r y⟩ hadj

/-- Every vertex at peeling level `k + 1` has an adjacent parent vertex at peeling level `k`,
joined by a binding edge. -/
theorem exists_parent_of_peelingDist_eq_succ {H : SimpleGraph W} {R : Set W} {k : ℕ} {x : W}
    (hx : H.peelingDist R x = k + 1) :
    ∃ p ∈ H.peelingLevel R k, H.IsBindingEdge R p x := by
  have hne : {d : ℕ | ∃ r ∈ R, ∃ w : H.Walk r x, w.length = d}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : H.peelingDist R x = 0 := by rw [peelingDist_def, hempty]; exact Nat.sInf_empty
    omega
  rcases Nat.sInf_mem hne with ⟨r, hr, w, hw⟩
  have hw_len : w.reverse.length = k + 1 := by
    rw [Walk.length_reverse, hw, ← peelingDist_def, hx]
  cases hrev : w.reverse with
  | nil =>
    rw [hrev] at hw_len
    simp at hw_len
  | @cons _ p _ hxp q =>
    rw [hrev, Walk.length_cons] at hw_len
    have hle : H.peelingDist R p ≤ k := by
      have := peelingDist_le_of_walk hr q.reverse
      rw [Walk.length_reverse] at this
      omega
    have hge : k + 1 ≤ H.peelingDist R p + 1 := by
      have := peelingDist_le_succ_of_adj ⟨r, hr, ⟨q.reverse⟩⟩ hxp.symm
      omega
    have hp : H.peelingDist R p = k := by omega
    exact ⟨p, hp, hxp.symm, Or.inl (by omega)⟩

/-- A subset `C : Set W` is a *next-level component* at peeling level `k` from `R` in `H` if `C`
is nonempty, contained in `H.peelingLevel R (k + 1)`, connected by walks inside `C`, and closed
under `H`-adjacency within `H.peelingLevel R (k + 1)`. -/
structure IsNextLevelComponent (H : SimpleGraph W) (R : Set W) (k : ℕ) (C : Set W) : Prop where
  /-- The component is nonempty. -/
  nonempty : C.Nonempty
  /-- Every vertex of `C` lies on peeling level `k + 1`. -/
  subset_nextLevel : ∀ ⦃x : W⦄, x ∈ C → H.peelingDist R x = k + 1
  /-- Any two vertices in `C` are joined by an `H`-walk whose support stays in `C`. -/
  connected_in : ∀ ⦃x y : W⦄, x ∈ C → y ∈ C → ∃ w : H.Walk x y, ∀ z ∈ w.support, z ∈ C
  /-- `C` is closed under adjacency within peeling level `k + 1`. -/
  closed_in_nextLevel : ∀ ⦃x y : W⦄, x ∈ C → H.peelingDist R y = k + 1 → H.Adj x y → y ∈ C

/-- Every next-level component is contained in `H.peelingLevel R (k + 1)`. -/
theorem IsNextLevelComponent.subset_peelingLevel {H : SimpleGraph W} {R : Set W} {k : ℕ}
    {C : Set W} (hC : H.IsNextLevelComponent R k C) : C ⊆ H.peelingLevel R (k + 1) :=
  fun _ hx ↦ hC.subset_nextLevel hx

/-- Every next-level component at peeling level `k` is adjacent via a binding edge to some parent
vertex in peeling level `k`. -/
theorem IsNextLevelComponent.exists_parent_adj {H : SimpleGraph W} {R : Set W} {k : ℕ}
    {C : Set W} (hC : H.IsNextLevelComponent R k C) :
    ∃ p ∈ H.peelingLevel R k, ∃ x ∈ C, H.IsBindingEdge R p x := by
  rcases hC.nonempty with ⟨x, hx⟩
  rcases exists_parent_of_peelingDist_eq_succ (hC.subset_nextLevel hx) with ⟨p, hp, hbind⟩
  exact ⟨p, hp, x, hx, hbind⟩

private lemma walk_mem_of_closed {H : SimpleGraph W} {s C : Set W}
    (hclosed : ∀ ⦃x y : W⦄, x ∈ C → y ∈ s → H.Adj x y → y ∈ C)
    {a b : s} (w : (H.induce s).Walk a b) (ha : a.1 ∈ C) : b.1 ∈ C := by
  induction w with
  | nil => exact ha
  | @cons u v _ huv q ih => exact ih (hclosed ha v.2 huv)

private lemma walk_support_mem_supp {G : SimpleGraph W} (D : G.ConnectedComponent)
    {a b : W} (w : G.Walk a b) (ha : a ∈ D.supp) : ∀ z ∈ w.support, z ∈ D.supp := by
  induction w with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons u v _ huv q ih =>
    intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih (D.mem_supp_of_adj_mem_supp ha huv) z hz

/-- Characterization of `SimpleGraph.IsNextLevelComponent` as the vertex image of a connected
component of `H.induce (H.peelingLevel R (k + 1))`. -/
theorem isNextLevelComponent_iff_exists_connectedComponent
    (H : SimpleGraph W) (R : Set W) (k : ℕ) (C : Set W) :
    H.IsNextLevelComponent R k C ↔
      ∃ D : (H.induce (H.peelingLevel R (k + 1))).ConnectedComponent,
        C = Subtype.val '' D.supp := by
  let s := H.peelingLevel R (k + 1)
  constructor
  · intro hC
    rcases hC.nonempty with ⟨x₀, hx₀⟩
    refine ⟨(H.induce s).connectedComponentMk ⟨x₀, hC.subset_nextLevel hx₀⟩, ?_⟩
    ext y
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · intro hy
      refine ⟨⟨y, hC.subset_nextLevel hy⟩, ?_, rfl⟩
      rcases hC.connected_in hx₀ hy with ⟨w, hw⟩
      exact ConnectedComponent.sound
        (Walk.reachable (w.induce s fun z hz ↦ hC.subset_nextLevel (hw z hz))).symm
    · rintro ⟨⟨y, hys⟩, hreach, rfl⟩
      rcases ConnectedComponent.exact hreach.symm with ⟨w⟩
      exact walk_mem_of_closed (fun a b ha hb hadj ↦ hC.closed_in_nextLevel ha hb hadj) w hx₀
  · rintro ⟨D, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases D.nonempty_supp with ⟨x, hx⟩; exact ⟨x.1, x, hx, rfl⟩
    · rintro x ⟨⟨x, hxs⟩, _, rfl⟩; exact hxs
    · rintro x y ⟨⟨x, hxs⟩, hx, rfl⟩ ⟨⟨y, hys⟩, hy, rfl⟩
      rcases D.reachable_of_mem_supp hx hy with ⟨w⟩
      refine ⟨w.map (SimpleGraph.Embedding.induce s).toHom, fun z hz ↦ ?_⟩
      change z ∈ (w.map (SimpleGraph.Embedding.induce s).toHom).support at hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨u, hu, rfl⟩
      exact ⟨u, walk_support_mem_supp D w hx u hu, rfl⟩
    · rintro x y ⟨⟨x, hxs⟩, hx, rfl⟩ hy hadj
      exact ⟨⟨y, hy⟩, D.mem_supp_of_adj_mem_supp hx (SimpleGraph.induce_adj.mpr hadj), rfl⟩

end Peeling

/-! ## Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma cycleFour_dist_zero :
    (cycleGraph 4).dist 0 0 = 0 ∧ (cycleGraph 4).dist 0 1 = 1 ∧
    (cycleGraph 4).dist 0 2 = 2 ∧ (cycleGraph 4).dist 0 3 = 1 := by
  have hd0 : (cycleGraph 4).dist 0 0 = 0 := SimpleGraph.dist_self
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have hd1 : (cycleGraph 4).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
  have hd3 : (cycleGraph 4).dist 0 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h03
  have hd2_le : (cycleGraph 4).dist 0 2 ≤ 2 :=
    (cycleGraph 4).dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have hd2_gt : 1 < (cycleGraph 4).dist 0 2 :=
    (SimpleGraph.connected_cycleGraph_add_one (n := 3)).one_lt_dist_of_ne_of_not_adj
      (by decide) (by decide)
  exact ⟨hd0, hd1, by omega, hd3⟩

/-- An explicit nontrivial tripod in `cycleGraph 4` rooted at `0` with branches
`{0, 1}`, `{2}`, and `{3}`. -/
def cycleFourTripod : Tripod (Fin 4) where
  path
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2}
    | ⟨2, _⟩ => {3}

/-- `cycleFourTripod` is a vertical tripod in `cycleGraph 4` rooted at `0`. -/
theorem cycleFourTripod_isVertical : cycleFourTripod.IsVertical (cycleGraph 4) 0 := by
  rcases cycleFour_dist_zero with ⟨hd0, hd1, hd2, hd3⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  refine ⟨?_, ?_⟩
  · intro j; fin_cases j
    · refine ⟨?_, ?_⟩
      · rintro u v (rfl | rfl) (rfl | rfl) hd <;> first | rfl | omega
      · rintro u v (rfl | rfl) (rfl | rfl)
        · exact ⟨Walk.nil, fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz
            exact Or.inl hz⟩
        · exact ⟨Walk.cons h01 Walk.nil, fun z hz ↦ by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz⟩
        · exact ⟨Walk.cons h01.symm Walk.nil, fun z hz ↦ by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz.symm⟩
        · exact ⟨Walk.nil, fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz
            exact Or.inr hz⟩
    · exact isVerticalPath_singleton (cycleGraph 4) 0 2
    · exact isVerticalPath_singleton (cycleGraph 4) 0 3
  · intro u v _ _
    rcases (SimpleGraph.connected_cycleGraph_add_one (n := 3)) u v with ⟨w⟩
    refine ⟨w, fun z _ ↦ ?_⟩
    fin_cases z
    · exact (Tripod.mem_vertices_iff cycleFourTripod 0).mpr ⟨0, Or.inl rfl⟩
    · exact (Tripod.mem_vertices_iff cycleFourTripod 1).mpr ⟨0, Or.inr rfl⟩
    · exact (Tripod.mem_vertices_iff cycleFourTripod 2).mpr ⟨1, rfl⟩
    · exact (Tripod.mem_vertices_iff cycleFourTripod 3).mpr ⟨2, rfl⟩

/-- `cycleFourTripod` is nonempty (its vertex set is all of `Fin 4`). -/
theorem cycleFourTripod_nonempty : cycleFourTripod.Nonempty :=
  ⟨0, Tripod.mem_vertices_iff cycleFourTripod 0 |>.mpr ⟨0, Or.inl rfl⟩⟩

/-- `cycleFourTripod` has pairwise disjoint branches. -/
theorem cycleFourTripod_pairwiseDisjoint : cycleFourTripod.PairwiseDisjoint := by
  intro j₁ j₂ hne; rw [Set.disjoint_iff]; intro v ⟨hv₁, hv₂⟩
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [cycleFourTripod]

/-- Any permutation of `cycleFourTripod` remains vertical, nonempty, and pairwise disjoint. -/
theorem cycleFourTripod_reorder_properties (σ : Equiv.Perm (Fin 3)) :
    (cycleFourTripod.reorder σ).IsVertical (cycleGraph 4) 0 ∧
    (cycleFourTripod.reorder σ).Nonempty ∧
    (cycleFourTripod.reorder σ).PairwiseDisjoint :=
  ⟨(Tripod.isVertical_reorder_iff _ _ _ σ).mpr cycleFourTripod_isVertical,
   (Tripod.nonempty_reorder_iff _ σ).mpr cycleFourTripod_nonempty,
   (Tripod.pairwiseDisjoint_reorder_iff _ σ).mpr cycleFourTripod_pairwiseDisjoint⟩

/-- Negative witness: `{0, 2}` in `cycleGraph 4` has at most one vertex in each BFS layer from `0`
(layers `0` and `2`), yet is not a vertical path because it skips layer `1` and is disconnected. -/
theorem not_isVerticalPath_cycleFour_pair :
    ¬ (cycleGraph 4).IsVerticalPath 0 ({0, 2} : Set (Fin 4)) := by
  intro hP
  rcases cycleFour_dist_zero with ⟨hd0, hd1, hd2, hd3⟩
  rcases hP.exists_mem_of_dist_between (u := 0) (v := 2) (Or.inl rfl) (Or.inr rfl) (d := 1)
    (by omega) (by omega) with ⟨z, rfl | rfl, hzd⟩ <;> omega

/-- A triple of vertical paths `{0}`, `{2}`, and `∅` in `cycleGraph 4` whose union `{0, 2}` is
disconnected. -/
def disconnectedCycleFourTripod : Tripod (Fin 4) where
  path
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {2}
    | ⟨2, _⟩ => ∅

/-- Negative witness: `disconnectedCycleFourTripod` has vertical branches, yet fails
`Tripod.IsVertical` because its vertex set `{0, 2}` is disconnected in `cycleGraph 4`. -/
theorem not_isVertical_disconnectedCycleFourTripod :
    ¬ disconnectedCycleFourTripod.IsVertical (cycleGraph 4) 0 := by
  intro hτ
  have h0 : (0 : Fin 4) ∈ disconnectedCycleFourTripod.vertices :=
    (Tripod.mem_vertices_iff _ 0).mpr ⟨0, rfl⟩
  have h2 : (2 : Fin 4) ∈ disconnectedCycleFourTripod.vertices :=
    (Tripod.mem_vertices_iff _ 2).mpr ⟨1, rfl⟩
  rcases hτ.connected_in h0 h2 with ⟨w, hw⟩
  cases w with
  | @cons _ v _ h0v _ =>
    have hv : v ∈ disconnectedCycleFourTripod.vertices := hw v (by simp)
    rcases (Tripod.mem_vertices_iff _ v).mp hv with ⟨j, hj⟩
    fin_cases j
    · simp only [disconnectedCycleFourTripod, Set.mem_singleton_iff] at hj
      subst hj
      exact (cycleGraph 4).ne_of_adj h0v rfl
    · simp only [disconnectedCycleFourTripod, Set.mem_singleton_iff] at hj
      subst hj
      exact (by decide : ¬ (cycleGraph 4).Adj 0 2) h0v
    · exact False.elim hj

/-- For a singleton root set `{r}`, peeling distance coincides with graph distance `H.dist r x`. -/
theorem peelingDist_singleton (H : SimpleGraph W) (r x : W) :
    H.peelingDist {r} x = H.dist r x := by
  rw [peelingDist_def, SimpleGraph.dist_eq_sInf]
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨r', hr', w, rfl⟩; rw [Set.mem_singleton_iff] at hr'; subst hr'; exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨r, Set.mem_singleton r, w, rfl⟩

/-- In `cycleGraph 4` with root set `{0}`, the singleton `{2}` is a next-level component at
peeling level `1` (i.e., at peeling distance `2` from `{0}`). -/
theorem cycleFourNextLevel_isNextLevelComponent :
    (cycleGraph 4).IsNextLevelComponent {0} 1 {2} := by
  rcases cycleFour_dist_zero with ⟨hd0, hd1, hd2, hd3⟩
  refine ⟨⟨2, Set.mem_singleton 2⟩, ?_, ?_, ?_⟩
  · rintro x rfl; rw [peelingDist_singleton]; exact hd2
  · rintro x y rfl rfl
    exact ⟨Walk.nil, fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz⟩
  · rintro x y rfl hy _
    rw [peelingDist_singleton] at hy
    fin_cases y
    · exact absurd (hy.symm.trans hd0) (by decide)
    · exact absurd (hy.symm.trans hd1) (by decide)
    · exact Set.mem_singleton 2
    · exact absurd (hy.symm.trans hd3) (by decide)

end Witnesses

end SimpleGraph
