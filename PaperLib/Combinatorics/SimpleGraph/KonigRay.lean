/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.WeightedGraph.Metric

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# König's Infinity Dichotomy, Ray Subgraphs, Star Graphs, and Countable-Degree Graphs

This module develops (under standard Lean axioms) theory for ray subgraphs, rayless graphs, star
graphs, König's
infinity dichotomy for arbitrary connected simple graphs and connected subgraphs, and countability
of connected graphs with countable vertex neighborhoods.

## Main declarations

- `SimpleGraph.isTree_natRayGraph`: the canonical infinite half-line graph
  `SimpleGraph.natRayGraph` is a tree.
- `SimpleGraph.raySubgraph`, `SimpleGraph.raySubgraphIsoNatRayGraph`,
  `SimpleGraph.isTree_coe_raySubgraph`, `SimpleGraph.raySubgraph_edgeSet`: the ray subgraph
  associated to a `SimpleGraph.IsRay` sequence, its isomorphism with `SimpleGraph.natRayGraph`,
  and its tree and edge-set characterizations.
- `SimpleGraph.Subgraph.IsRay`, `SimpleGraph.Subgraph.isRay_iff_exists_injective_verts_edgeSet`,
  `SimpleGraph.IsRayless`, `SimpleGraph.isRayless_iff_forall_not_subgraph_isRay`,
  `SimpleGraph.IsRayless.of_finite`: subgraph-level ray predicate and rayless graphs.
- `SimpleGraph.IsStar`, `SimpleGraph.isStar_iff_exists_center_adj_iff`,
  `SimpleGraph.Subgraph.IsStar`, `SimpleGraph.Subgraph.isStar_iff_exists_center`,
  `SimpleGraph.fullStarSubgraph`, `SimpleGraph.isStar_fullStarSubgraph`,
  `SimpleGraph.infinite_verts_fullStarSubgraph_iff`: star graphs, star subgraphs, and full star
  subgraphs centered at a vertex.
- `SimpleGraph.Connected.exists_infinite_neighborSet_or_exists_isRay`,
  `SimpleGraph.Connected.infinite_iff_exists_isRay_or_exists_isStar_infinite`,
  `SimpleGraph.Subgraph.Connected.infinite_verts_iff_exists_isRay_or_exists_isStar_infinite`:
  König's infinity dichotomy for connected graphs and connected subgraphs.
- `SimpleGraph.Connected.countable_of_forall_countable_neighborSet`: every connected graph in
  which every vertex has a countable neighborhood has a countable vertex type.
- `SimpleGraph.not_isRayless_natRayGraph`, `SimpleGraph.not_isStar_natRayGraph`,
  `SimpleGraph.optionNatStarGraph`, `SimpleGraph.isStar_optionStarGraph`,
  `SimpleGraph.isRayless_optionStarGraph`, `SimpleGraph.infinite_neighborSet_optionStarGraph_none`:
  concrete nontrivial positive and negative witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Canonical Ray Graph, Ray Subgraphs, and Rayless Graphs -/

section RaySubgraphs

variable {V : Type*}

/-- The canonical infinite half-line graph `SimpleGraph.natRayGraph` is a tree. -/
theorem isTree_natRayGraph : natRayGraph.IsTree :=
  ⟨natRayGraph_connected, isAcyclic_of_forall_adj_le_eq (id : ℕ → ℕ) fun _ _ _ hu hw hle₁ hle₂ ↦ by
    rw [natRayGraph_adj] at hu hw
    dsimp only [id_eq] at hle₁ hle₂
    omega⟩

/-- The ray subgraph of `G` traced by a ray `r : ℕ → V`, with vertex set `Set.range r` and edges
connecting consecutive vertices `r n` and `r (n + 1)`. -/
def raySubgraph (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) : G.Subgraph where
  verts := Set.range r
  Adj u v := ∃ n : ℕ, (u = r n ∧ v = r (n + 1)) ∨ (v = r n ∧ u = r (n + 1))
  adj_sub := by
    rintro u v ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hr.2 n
    · exact (hr.2 n).symm
  edge_vert := by
    rintro u v ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨n, rfl⟩
    · exact ⟨n + 1, rfl⟩
  symm := ⟨by
    rintro u v ⟨n, h | h⟩
    · exact ⟨n, Or.inr h⟩
    · exact ⟨n, Or.inl h⟩⟩

/-- Definitional expansion of `SimpleGraph.raySubgraph`. -/
lemma raySubgraph_def (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    G.raySubgraph hr =
      { verts := Set.range r
        Adj := fun u v ↦ ∃ n : ℕ, (u = r n ∧ v = r (n + 1)) ∨ (v = r n ∧ u = r (n + 1))
        adj_sub := (G.raySubgraph hr).adj_sub
        edge_vert := (G.raySubgraph hr).edge_vert
        symm := (G.raySubgraph hr).symm } := rfl

/-- The vertex set of `G.raySubgraph hr` is `Set.range r`. -/
@[simp, grind =]
lemma raySubgraph_verts (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    (G.raySubgraph hr).verts = Set.range r := rfl

/-- Adjacency characterization in `G.raySubgraph hr`. -/
@[simp, grind =]
lemma raySubgraph_adj (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) (u v : V) :
    (G.raySubgraph hr).Adj u v ↔
      ∃ n : ℕ, (u = r n ∧ v = r (n + 1)) ∨ (v = r n ∧ u = r (n + 1)) := Iff.rfl

/-- Canonical graph isomorphism between `(G.raySubgraph hr).coe` and `SimpleGraph.natRayGraph`. -/
noncomputable def raySubgraphIsoNatRayGraph (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    (G.raySubgraph hr).coe ≃g natRayGraph :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective
        (fun n : ℕ ↦ (⟨r n, n, rfl⟩ : (G.raySubgraph hr).verts))
        ⟨fun _ _ h ↦ hr.1 (congrArg Subtype.val h), fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
      map_rel_iff' := fun {m n} ↦ by
        change (G.raySubgraph hr).Adj (r m) (r n) ↔ natRayGraph.Adj m n
        rw [raySubgraph_adj, natRayGraph_adj]
        constructor
        · rintro ⟨k, ⟨hm, hn⟩ | ⟨hn, hm⟩⟩
          · exact Or.inl (by rw [hr.1 hm, hr.1 hn])
          · exact Or.inr (by rw [hr.1 hn, hr.1 hm])
        · rintro (rfl | rfl)
          · exact ⟨m, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨n, Or.inr ⟨rfl, rfl⟩⟩ }

/-- Evaluating the inverse of `SimpleGraph.raySubgraphIsoNatRayGraph` at `n` returns `r n`. -/
lemma raySubgraphIsoNatRayGraph_symm_apply (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r)
    (n : ℕ) : ((G.raySubgraphIsoNatRayGraph hr).symm n : V) = r n := rfl

/-- Evaluating `SimpleGraph.raySubgraphIsoNatRayGraph` at the `n`-th ray vertex returns `n`. -/
lemma raySubgraphIsoNatRayGraph_apply_mk (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r)
    (n : ℕ) : G.raySubgraphIsoNatRayGraph hr ⟨r n, n, rfl⟩ = n :=
  (G.raySubgraphIsoNatRayGraph hr).apply_symm_apply n

/-- Every ray subgraph is a tree when coerced to a simple graph. -/
theorem isTree_coe_raySubgraph (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    (G.raySubgraph hr).coe.IsTree :=
  (G.raySubgraphIsoNatRayGraph hr).isTree_iff.mpr isTree_natRayGraph

/-- The edge set of `G.raySubgraph hr` consists precisely of the pairs `s(r n, r (n + 1))`. -/
theorem raySubgraph_edgeSet (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    (G.raySubgraph hr).edgeSet = {e | ∃ n, e = s(r n, r (n + 1))} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [Subgraph.mem_edgeSet, raySubgraph_adj]
    simp only [Set.mem_ofPred_eq, Sym2.eq_iff]
    exact exists_congr fun _ ↦ or_congr_right and_comm

/-- A subgraph `R` of `G` is a *ray* if it equals `G.raySubgraph hr` for some `hr : G.IsRay r`. -/
def Subgraph.IsRay {G : SimpleGraph V} (R : G.Subgraph) : Prop :=
  ∃ (r : ℕ → V) (hr : G.IsRay r), R = G.raySubgraph hr

/-- Definitional expansion of `SimpleGraph.Subgraph.IsRay`. -/
lemma Subgraph.isRay_def {G : SimpleGraph V} (R : G.Subgraph) :
    R.IsRay = (∃ (r : ℕ → V) (hr : G.IsRay r), R = G.raySubgraph hr) := rfl

/-- Characterization of `SimpleGraph.Subgraph.IsRay`. -/
@[simp, grind =]
lemma Subgraph.isRay_iff {G : SimpleGraph V} (R : G.Subgraph) :
    R.IsRay ↔ ∃ (r : ℕ → V) (hr : G.IsRay r), R = G.raySubgraph hr := Iff.rfl

/-- Every `G.raySubgraph hr` satisfies `SimpleGraph.Subgraph.IsRay`. -/
theorem Subgraph.isRay_raySubgraph (G : SimpleGraph V) {r : ℕ → V} (hr : G.IsRay r) :
    (G.raySubgraph hr).IsRay :=
  ⟨r, hr, rfl⟩

/-- Every ray subgraph is a tree. -/
theorem Subgraph.IsRay.isTree {G : SimpleGraph V} {R : G.Subgraph} (hR : R.IsRay) :
    R.coe.IsTree := by
  rcases hR with ⟨r, hr, rfl⟩
  exact G.isTree_coe_raySubgraph hr

/-- Every ray subgraph is isomorphic to `SimpleGraph.natRayGraph`. -/
theorem Subgraph.IsRay.nonempty_iso_natRayGraph {G : SimpleGraph V} {R : G.Subgraph}
    (hR : R.IsRay) : Nonempty (R.coe ≃g natRayGraph) := by
  rcases hR with ⟨r, hr, rfl⟩
  exact ⟨G.raySubgraphIsoNatRayGraph hr⟩

/-- Every ray subgraph has infinitely many vertices. -/
theorem Subgraph.IsRay.infinite_verts {G : SimpleGraph V} {R : G.Subgraph} (hR : R.IsRay) :
    R.verts.Infinite := by
  rcases hR with ⟨r, hr, rfl⟩
  rw [raySubgraph_verts]
  exact Set.infinite_range_of_injective hr.1

/-- A subgraph `R` is a ray iff its vertex set and edge set are enumerated by an injective sequence
`r : ℕ → V` as `Set.range r` and `{e | ∃ n, e = s(r n, r (n + 1))}`. -/
theorem Subgraph.isRay_iff_exists_injective_verts_edgeSet {G : SimpleGraph V} {R : G.Subgraph} :
    R.IsRay ↔
      ∃ r : ℕ → V, Function.Injective r ∧ R.verts = Set.range r ∧
        R.edgeSet = {e | ∃ n, e = s(r n, r (n + 1))} := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr.1, G.raySubgraph_verts hr, G.raySubgraph_edgeSet hr⟩
  · rintro ⟨r, hinj, hverts, hedge⟩
    have hr : G.IsRay r :=
      ⟨hinj, fun n ↦ R.adj_sub (Subgraph.mem_edgeSet.mp (by rw [hedge]; exact ⟨n, rfl⟩))⟩
    refine ⟨r, hr, ?_⟩
    ext v
    · rw [hverts, raySubgraph_verts]
    · rename_i w
      rw [← Subgraph.mem_edgeSet, hedge, raySubgraph_adj]
      simp only [Set.mem_ofPred_eq, Sym2.eq_iff]
      exact exists_congr fun _ ↦ or_congr_right and_comm

/-- A simple graph `G` is *rayless* if it admits no ray `r : ℕ → V`. -/
def IsRayless (G : SimpleGraph V) : Prop :=
  ¬ ∃ r : ℕ → V, G.IsRay r

/-- Definitional expansion of `SimpleGraph.IsRayless`. -/
lemma isRayless_def (G : SimpleGraph V) :
    G.IsRayless = ¬ ∃ r : ℕ → V, G.IsRay r := rfl

/-- Characterization of `SimpleGraph.IsRayless`. -/
@[simp, grind =]
lemma isRayless_iff (G : SimpleGraph V) :
    G.IsRayless ↔ ¬ ∃ r : ℕ → V, G.IsRay r := Iff.rfl

/-- A graph is rayless iff none of its subgraphs is a ray. -/
theorem isRayless_iff_forall_not_subgraph_isRay (G : SimpleGraph V) :
    G.IsRayless ↔ ∀ R : G.Subgraph, ¬ R.IsRay :=
  ⟨fun h _ ⟨r, hr, _⟩ ↦ h ⟨r, hr⟩, fun h ⟨r, hr⟩ ↦ h (G.raySubgraph hr) ⟨r, hr, rfl⟩⟩

/-- Every simple graph on a finite vertex type is rayless. -/
theorem IsRayless.of_finite {G : SimpleGraph V} [Finite V] : G.IsRayless := by
  rintro ⟨r, hr⟩
  have : Finite ℕ := Finite.of_injective r hr.1
  exact not_finite ℕ

end RaySubgraphs

/-! ### 2. Star Graphs and Star Subgraphs -/

section StarGraphs

variable {V : Type*}

/-- A simple graph `G` is a *star graph* if it is a tree admitting a center vertex `c` adjacent to
every other vertex. -/
def IsStar (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∃ c : V, ∀ v : V, v ≠ c → G.Adj c v

/-- Definitional expansion of `SimpleGraph.IsStar`. -/
lemma isStar_def (G : SimpleGraph V) :
    G.IsStar = (G.IsTree ∧ ∃ c : V, ∀ v : V, v ≠ c → G.Adj c v) := rfl

/-- Characterization of `SimpleGraph.IsStar`. -/
@[simp, grind =]
lemma isStar_iff (G : SimpleGraph V) :
    G.IsStar ↔ G.IsTree ∧ ∃ c : V, ∀ v : V, v ≠ c → G.Adj c v := Iff.rfl

/-- Every star graph is a tree. -/
theorem IsStar.isTree {G : SimpleGraph V} (hG : G.IsStar) : G.IsTree := hG.1

/-- A simple graph is a star graph iff there exists a center `c` whose incident edges are precisely
all edges of the graph. -/
theorem isStar_iff_exists_center_adj_iff {G : SimpleGraph V} :
    G.IsStar ↔ ∃ c : V, ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c) := by
  constructor
  · rintro ⟨hT, c, hc⟩
    refine ⟨c, fun u v ↦ ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, huc⟩ ↦ ?_⟩⟩
    · by_contra hnc
      push Not at hnc
      obtain ⟨huc, hvc⟩ := hnc
      let q : G.Walk c v := Walk.cons (hc u huc) (Walk.cons hadj Walk.nil)
      have hq : q.IsPath := by
        rw [Walk.isPath_def]
        simp [q, huc.symm, hvc.symm, hadj.ne]
      exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hq (i := 0) (j := 2)
        (by omega) (by simp [q]) (hc v hvc)
    · rcases huc with rfl | rfl
      · exact hc v hne.symm
      · exact (hc u hne).symm
  · rintro ⟨c, hc⟩
    have hreach : ∀ v : V, G.Reachable c v := fun v ↦ by
      by_cases hv : v = c
      · exact hv ▸ Reachable.rfl
      · exact ((hc c v).mpr ⟨Ne.symm hv, Or.inl rfl⟩).reachable
    have hconn : G.Connected :=
      @Connected.mk _ G (fun u v ↦ (hreach u).symm.trans (hreach v)) ⟨c⟩
    have hacyc : G.IsAcyclic := by
      classical
      refine isAcyclic_of_forall_adj_le_eq (fun v : V ↦ if v = c then (0 : ℕ) else 1)
        fun v u w hvu hvw hle₁ hle₂ ↦ ?_
      by_cases hv : v = c
      · simp only [hv, ↓reduceIte] at hle₁ hle₂
        have hu : u = c := by split_ifs at hle₁ with h <;> [exact h; omega]
        have hw : w = c := by split_ifs at hle₂ with h <;> [exact h; omega]
        exact hu.trans hw.symm
      · have hu : u = c := ((hc v u).mp hvu).2.resolve_left hv
        have hw : w = c := ((hc v w).mp hvw).2.resolve_left hv
        exact hu.trans hw.symm
    exact ⟨⟨hconn, hacyc⟩, c, fun v hv ↦ (hc c v).mpr ⟨hv.symm, Or.inl rfl⟩⟩

/-- A subgraph `S` of `G` is a *star subgraph* if its coerced simple graph `S.coe` is a star
graph. -/
def Subgraph.IsStar {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  S.coe.IsStar

/-- Definitional expansion of `SimpleGraph.Subgraph.IsStar`. -/
lemma Subgraph.isStar_def {G : SimpleGraph V} (S : G.Subgraph) :
    S.IsStar = S.coe.IsStar := rfl

/-- Characterization of `SimpleGraph.Subgraph.IsStar`. -/
@[simp, grind =]
lemma Subgraph.isStar_iff {G : SimpleGraph V} (S : G.Subgraph) :
    S.IsStar ↔ S.coe.IsStar := Iff.rfl

/-- Every star subgraph is a tree when coerced to a simple graph. -/
theorem Subgraph.IsStar.isTree {G : SimpleGraph V} {S : G.Subgraph} (hS : S.IsStar) :
    S.coe.IsTree := hS.1

/-- A subgraph `S` is a star subgraph iff it contains a center vertex `c ∈ S.verts` such that the
edges of `S` are precisely the pairs between `c` and the other vertices of `S`. -/
theorem Subgraph.isStar_iff_exists_center {G : SimpleGraph V} {S : G.Subgraph} :
    S.IsStar ↔
      ∃ c ∈ S.verts, ∀ u v : V,
        S.Adj u v ↔ u ∈ S.verts ∧ v ∈ S.verts ∧ u ≠ v ∧ (u = c ∨ v = c) := by
  rw [Subgraph.isStar_iff, isStar_iff_exists_center_adj_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨c, hc, fun u v ↦ ⟨fun hadj ↦ ?_, fun ⟨hu, hv, hne, huc⟩ ↦ ?_⟩⟩
    · have hu := S.edge_vert hadj
      have hv := S.edge_vert hadj.symm
      obtain ⟨hne, huc⟩ := (h ⟨u, hu⟩ ⟨v, hv⟩).mp hadj
      exact ⟨hu, hv, fun heq ↦ hne (Subtype.ext heq),
        huc.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    · exact (h ⟨u, hu⟩ ⟨v, hv⟩).mpr
        ⟨fun heq ↦ hne (congrArg Subtype.val heq), huc.imp Subtype.ext Subtype.ext⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨⟨c, hc⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    change S.Adj u v ↔ _
    rw [h u v]
    simp only [hu, hv, true_and, ne_eq, Subtype.mk.injEq]

/-- The full star subgraph of `G` centered at `c`, consisting of `c`, all neighbors of `c`, and all
edges of `G` incident to `c`. -/
def fullStarSubgraph (G : SimpleGraph V) (c : V) : G.Subgraph where
  verts := insert c (G.neighborSet c)
  Adj u v := (u = c ∧ G.Adj c v) ∨ (v = c ∧ G.Adj c u)
  adj_sub := by
    rintro u v (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h
    · exact h.symm
  edge_vert := by
    rintro u v (⟨hu, _⟩ | ⟨_, h⟩)
    · rw [hu]
      exact Set.mem_insert c _
    · exact Set.mem_insert_of_mem c h
  symm := ⟨by
    rintro u v (h | h)
    · exact Or.inr h
    · exact Or.inl h⟩

/-- Definitional expansion of `SimpleGraph.fullStarSubgraph`. -/
lemma fullStarSubgraph_def (G : SimpleGraph V) (c : V) :
    G.fullStarSubgraph c =
      { verts := insert c (G.neighborSet c)
        Adj := fun u v ↦ (u = c ∧ G.Adj c v) ∨ (v = c ∧ G.Adj c u)
        adj_sub := (G.fullStarSubgraph c).adj_sub
        edge_vert := (G.fullStarSubgraph c).edge_vert
        symm := (G.fullStarSubgraph c).symm } := rfl

/-- The vertex set of `G.fullStarSubgraph c` is `insert c (G.neighborSet c)`. -/
@[simp, grind =]
lemma fullStarSubgraph_verts (G : SimpleGraph V) (c : V) :
    (G.fullStarSubgraph c).verts = insert c (G.neighborSet c) := rfl

/-- Adjacency characterization in `G.fullStarSubgraph c`. -/
@[simp, grind =]
lemma fullStarSubgraph_adj (G : SimpleGraph V) (c : V) (u v : V) :
    (G.fullStarSubgraph c).Adj u v ↔ (u = c ∧ G.Adj c v) ∨ (v = c ∧ G.Adj c u) := Iff.rfl

/-- Every full star subgraph `G.fullStarSubgraph c` is a star subgraph. -/
theorem isStar_fullStarSubgraph (G : SimpleGraph V) (c : V) :
    (G.fullStarSubgraph c).IsStar := by
  rw [Subgraph.isStar_iff_exists_center]
  refine ⟨c, Set.mem_insert c _, fun u v ↦ ⟨?_, ?_⟩⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨by rw [hu]; exact Set.mem_insert c _,
        Set.mem_insert_of_mem c hv, hu ▸ hv.ne, Or.inl hu⟩
    · exact ⟨Set.mem_insert_of_mem c hu,
        by rw [hv]; exact Set.mem_insert c _, hv ▸ hu.ne', Or.inr hv⟩
  · rintro ⟨hu, hv, hne, huc | hvc⟩
    · exact Or.inl ⟨huc, (Set.mem_insert_iff.mp hv).resolve_left (huc ▸ hne.symm)⟩
    · exact Or.inr ⟨hvc, (Set.mem_insert_iff.mp hu).resolve_left (hvc ▸ hne)⟩

/-- The full star subgraph centered at `c` has infinitely many vertices iff `G.neighborSet c` is
infinite. -/
theorem infinite_verts_fullStarSubgraph_iff (G : SimpleGraph V) (c : V) :
    (G.fullStarSubgraph c).verts.Infinite ↔ (G.neighborSet c).Infinite := by
  rw [fullStarSubgraph_verts]
  exact not_iff_not.mpr Set.finite_insert

end StarGraphs

/-! ### 3. König's Infinity Dichotomy -/

section KonigDichotomy

variable {V : Type*}

private lemma isPath_of_append_left {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} {q : G.Walk v z} (hpq : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_def] at hpq ⊢
  have hsub : List.Sublist p.support (p.append q).support := by
    rw [Walk.support_append]
    exact List.sublist_append_left p.support q.support.tail
  exact hpq.sublist hsub

/-- **König's Infinity Dichotomy**: every infinite connected simple graph has either a vertex with
infinitely many neighbors or a ray. -/
theorem Connected.exists_infinite_neighborSet_or_exists_isRay {G : SimpleGraph V}
    (hG : G.Connected) [Infinite V] :
    (∃ v : V, (G.neighborSet v).Infinite) ∨ (∃ r : ℕ → V, G.IsRay r) := by
  classical
  by_cases hdeg : ∃ v : V, (G.neighborSet v).Infinite
  · exact Or.inl hdeg
  · right
    push Not at hdeg
    obtain ⟨v₀⟩ := hG.nonempty
    let Ext : ∀ {v : V}, G.Walk v₀ v → Set V := fun p ↦
      {y : V | ∃ q : G.Walk _ y, (p.append q).IsPath}
    have hbase : (Ext (Walk.nil : G.Walk v₀ v₀)).Infinite := by
      refine Set.infinite_univ.mono fun y _ ↦ ?_
      obtain ⟨q⟩ := hG v₀ y
      exact ⟨q.bypass, q.bypass_isPath⟩
    have hstep : ∀ {v : V} (p : G.Walk v₀ v), p.IsPath → (Ext p).Infinite →
        ∃ (u : V) (hadj : G.Adj v u), (p.concat hadj).IsPath ∧ (Ext (p.concat hadj)).Infinite := by
      intro v p _ hp_inf
      have hdiff : (Ext p \ {v}).Infinite := hp_inf.sdiff (Set.finite_singleton v)
      have hsub : Ext p \ {v} ⊆
          ⋃ u : G.neighborSet v, Ext (p.concat ((G.mem_neighborSet v u.1).mp u.2)) := by
        rintro y ⟨⟨q, hq_path⟩, hyv⟩
        cases q with
        | nil => exact absurd rfl hyv
        | cons hadj q' =>
          rename_i u
          refine Set.mem_iUnion.mpr ⟨⟨u, (G.mem_neighborSet v u).mpr hadj⟩, ⟨q', ?_⟩⟩
          rw [Walk.concat_eq_append, ← Walk.append_assoc]
          exact hq_path
      have hunion_inf :
          (⋃ u : G.neighborSet v, Ext (p.concat ((G.mem_neighborSet v u.1).mp u.2))).Infinite :=
        hdiff.mono hsub
      have : Finite (G.neighborSet v) := (hdeg v).to_subtype
      obtain ⟨u, hu_inf⟩ :
          ∃ u : G.neighborSet v, (Ext (p.concat ((G.mem_neighborSet v u.1).mp u.2))).Infinite := by
        by_contra! hall
        exact hunion_inf (Set.finite_iUnion hall)
      obtain ⟨_, q', hq'_path⟩ := hu_inf.nonempty
      exact ⟨u.1, (G.mem_neighborSet v u.1).mp u.2, isPath_of_append_left hq'_path, hu_inf⟩
    let State := {s : Σ v : V, G.Walk v₀ v // s.2.IsPath ∧ (Ext s.2).Infinite}
    let nextVert (s : State) : V := (hstep s.1.2 s.2.1 s.2.2).choose
    let nextAdj (s : State) : G.Adj s.1.1 (nextVert s) :=
      (hstep s.1.2 s.2.1 s.2.2).choose_spec.choose
    let next (s : State) : State :=
      ⟨⟨nextVert s, s.1.2.concat (nextAdj s)⟩,
        (hstep s.1.2 s.2.1 s.2.2).choose_spec.choose_spec⟩
    let seq : ℕ → State :=
      Nat.rec ⟨⟨v₀, Walk.nil⟩, Walk.IsPath.nil, hbase⟩ fun _ s ↦ next s
    let r : ℕ → V := fun n ↦ (seq n).1.1
    have hsupport_step : ∀ n : ℕ,
        (seq (n + 1)).1.2.support = (seq n).1.2.support ++ [r (n + 1)] := fun n ↦
      Walk.support_concat (seq n).1.2 (nextAdj (seq n))
    have hmem_support : ∀ {m n : ℕ}, m ≤ n → r m ∈ (seq n).1.2.support := by
      intro m n hmn
      induction n with
      | zero =>
        have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm
        exact Walk.end_mem_support _
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
        · exact Walk.end_mem_support _
        · rw [hsupport_step n]
          exact List.mem_append_left _ (ih (Nat.lt_succ_iff.mp hlt))
    have hnot_mem_support : ∀ n : ℕ, r (n + 1) ∉ (seq n).1.2.support := fun n hmem ↦ by
      have hnd : (seq (n + 1)).1.2.support.Nodup := (seq (n + 1)).2.1.support_nodup
      rw [hsupport_step n, List.nodup_append] at hnd
      exact hnd.2.2 (r (n + 1)) hmem (r (n + 1)) (List.mem_singleton_self _) rfl
    have hlt_ne : ∀ {a b : ℕ}, a < b → r a ≠ r b := by
      intro a b hab h
      cases b with
      | zero => omega
      | succ b => exact hnot_mem_support b (h ▸ hmem_support (Nat.lt_succ_iff.mp hab))
    refine ⟨r, fun a b hab ↦ ?_, fun n ↦ nextAdj (seq n)⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hlt_ne hlt)
    · rfl
    · exact absurd hab.symm (hlt_ne hgt)

/-- A connected simple graph is infinite iff it contains either a ray subgraph or an infinite star
subgraph. -/
theorem Connected.infinite_iff_exists_isRay_or_exists_isStar_infinite {G : SimpleGraph V}
    (hG : G.Connected) :
    Infinite V ↔
      (∃ R : G.Subgraph, R.IsRay) ∨ (∃ S : G.Subgraph, S.IsStar ∧ S.verts.Infinite) := by
  constructor
  · intro hinf
    rcases hG.exists_infinite_neighborSet_or_exists_isRay with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact Or.inr ⟨G.fullStarSubgraph c, G.isStar_fullStarSubgraph c,
        (G.infinite_verts_fullStarSubgraph_iff c).mpr hc⟩
    · exact Or.inl ⟨G.raySubgraph hr, Subgraph.isRay_raySubgraph G hr⟩
  · rintro (⟨R, hR⟩ | ⟨S, _, hSinf⟩)
    · have : Infinite R.verts := hR.infinite_verts.to_subtype
      exact Infinite.of_injective (Subtype.val : R.verts → V) Subtype.val_injective
    · have : Infinite S.verts := hSinf.to_subtype
      exact Infinite.of_injective (Subtype.val : S.verts → V) Subtype.val_injective

/-- A connected subgraph `H` of `G` has infinitely many vertices iff `H` contains either a ray
subgraph or an infinite star subgraph. -/
theorem Subgraph.Connected.infinite_verts_iff_exists_isRay_or_exists_isStar_infinite
    {G : SimpleGraph V} {H : G.Subgraph} (hH : H.Connected) :
    H.verts.Infinite ↔
      (∃ R : G.Subgraph, R ≤ H ∧ R.IsRay) ∨
        (∃ S : G.Subgraph, S ≤ H ∧ S.IsStar ∧ S.verts.Infinite) := by
  constructor
  · intro hinf
    have : Infinite H.verts := hinf.to_subtype
    rcases hH.coe.infinite_iff_exists_isRay_or_exists_isStar_infinite.mp inferInstance with
      ⟨R', r', hr', rfl⟩ | ⟨S', hS', hS'inf⟩
    · left
      let r : ℕ → V := fun n ↦ (r' n : V)
      have hr : G.IsRay r :=
        ⟨Subtype.val_injective.comp hr'.1, fun n ↦ H.adj_sub (hr'.2 n)⟩
      refine ⟨G.raySubgraph hr, ⟨?_, ?_⟩, Subgraph.isRay_raySubgraph G hr⟩
      · rintro _ ⟨n, rfl⟩
        exact (r' n).2
      · rintro u v ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hr'.2 n
        · exact (hr'.2 n).symm
    · right
      refine ⟨Subgraph.coeSubgraph S', Subgraph.coeSubgraph_le S', ?_, ?_⟩
      · rw [Subgraph.isStar_iff_exists_center] at hS' ⊢
        rcases hS' with ⟨⟨c, hcH⟩, hcS', hc⟩
        refine ⟨c, ⟨⟨c, hcH⟩, hcS', rfl⟩, fun u v ↦ ?_⟩
        rw [Subgraph.coeSubgraph_adj]
        constructor
        · rintro ⟨huH, hvH, hadj⟩
          obtain ⟨huS', hvS', hne, huc⟩ := (hc ⟨u, huH⟩ ⟨v, hvH⟩).mp hadj
          exact ⟨⟨⟨u, huH⟩, huS', rfl⟩, ⟨⟨v, hvH⟩, hvS', rfl⟩,
            fun heq ↦ hne (Subtype.ext heq),
            huc.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
        · rintro ⟨⟨⟨u, huH⟩, huS', rfl⟩, ⟨⟨v, hvH⟩, hvS', rfl⟩, hne, huc⟩
          refine ⟨huH, hvH, (hc ⟨u, huH⟩ ⟨v, hvH⟩).mpr ⟨huS', hvS', ?_, ?_⟩⟩
          · exact fun heq ↦ hne (congrArg Subtype.val heq)
          · exact huc.imp Subtype.ext Subtype.ext
      · rw [Subgraph.verts_coeSubgraph]
        exact hS'inf.image Subtype.val_injective.injOn
  · rintro (⟨R, hle, hR⟩ | ⟨S, hle, _, hSinf⟩)
    · exact hR.infinite_verts.mono hle.1
    · exact hSinf.mono hle.1

end KonigDichotomy

/-! ### 4. Countable-Degree Connected Graphs -/

section CountableDegree

variable {V : Type*}

/-- Every connected simple graph in which every vertex has a countable neighborhood has a countable
vertex type. -/
theorem Connected.countable_of_forall_countable_neighborSet {G : SimpleGraph V}
    (hG : G.Connected) (hdeg : ∀ v : V, (G.neighborSet v).Countable) : Countable V := by
  obtain ⟨v₀⟩ := hG.nonempty
  let layer : ℕ → Set V := Nat.rec {v₀} fun _ s ↦ ⋃ u ∈ s, G.neighborSet u
  have hlayer_countable : ∀ n : ℕ, (layer n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton v₀
    | succ n ih => exact ih.biUnion fun u _ ↦ hdeg u
  have hwalk : ∀ {u v : V} (p : G.Walk u v) (n : ℕ), u ∈ layer n → v ∈ layer (n + p.length) := by
    intro u v p
    induction p with
    | nil => intro n hu; exact hu
    | cons hadj q ih =>
      intro n hu
      have hmem : _ ∈ layer (n + 1) := Set.mem_biUnion hu hadj
      have hlen : n + (Walk.cons hadj q).length = (n + 1) + q.length := by
        simp only [Walk.length_cons]
        omega
      rw [hlen]
      exact ih (n + 1) hmem
  have huniv : (Set.univ : Set V) ⊆ ⋃ n : ℕ, layer n := fun v _ ↦ by
    obtain ⟨p⟩ := hG v₀ v
    exact Set.mem_iUnion.mpr ⟨p.length, by simpa using hwalk p 0 (Set.mem_singleton v₀)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hlayer_countable).mono huniv)

end CountableDegree

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Negative rayless witness: `SimpleGraph.natRayGraph` is not rayless. -/
theorem not_isRayless_natRayGraph : ¬ natRayGraph.IsRayless :=
  fun h ↦ h ⟨id, Function.injective_id, fun _ ↦ Or.inl rfl⟩

/-- Negative star witness: `SimpleGraph.natRayGraph` is not a star graph. -/
theorem not_isStar_natRayGraph : ¬ natRayGraph.IsStar := by
  intro h
  obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp h
  have hadj : natRayGraph.Adj (c + 1) (c + 2) := Or.inl rfl
  obtain ⟨_, h1 | h2⟩ := (hc (c + 1) (c + 2)).mp hadj <;> omega

/-- The countably infinite star graph on `Option ℕ`, with center `none` adjacent to every leaf
`some n`. -/
def optionNatStarGraph : SimpleGraph (Option ℕ) where
  Adj u v := u ≠ v ∧ (u = none ∨ v = none)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `SimpleGraph.optionNatStarGraph`. -/
@[simp, grind =]
lemma optionNatStarGraph_adj (u v : Option ℕ) :
    optionNatStarGraph.Adj u v ↔ u ≠ v ∧ (u = none ∨ v = none) := Iff.rfl

/-- Positive star witness: `SimpleGraph.optionNatStarGraph` is a star graph. -/
theorem isStar_optionStarGraph : optionNatStarGraph.IsStar :=
  isStar_iff_exists_center_adj_iff.mpr ⟨none, fun _ _ ↦ Iff.rfl⟩

/-- Positive rayless witness: `SimpleGraph.optionNatStarGraph` is rayless. -/
theorem isRayless_optionStarGraph : optionNatStarGraph.IsRayless := by
  rintro ⟨r, hinj, hadj⟩
  obtain ⟨_, h0 | h1⟩ := (optionNatStarGraph_adj _ _).mp (hadj 0) <;>
    obtain ⟨_, h2 | h3⟩ := (optionNatStarGraph_adj _ _).mp (hadj 2)
  · have := hinj (h0.trans h2.symm); omega
  · have := hinj (h0.trans h3.symm); omega
  · have := hinj (h1.trans h2.symm); omega
  · have := hinj (h1.trans h3.symm); omega

/-- The center `none` of `SimpleGraph.optionNatStarGraph` has infinitely many neighbors. -/
theorem infinite_neighborSet_optionStarGraph_none :
    (optionNatStarGraph.neighborSet none).Infinite := by
  refine (Set.infinite_range_of_injective (Option.some_injective ℕ)).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨by simp, Or.inl rfl⟩

end Witnesses

end SimpleGraph
