module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.PathCover.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.Hall.Finite
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Vertex-Disjoint Path Covers and Lovász's Nontrivial Path Cover Criterion

This module develops vertex-disjoint path covers and nontrivial path covers on canonical
`SimpleGraph V` carriers, establishes spanning-subgraph characterizations via indexed disjoint
unions of path graphs (including the `{P_2, P_3}`-refinement and degree-`[1, 2]` spanning forests),
and proves Lovász's isolated-vertex criterion for nontrivial path covers in Lean with standard
axioms.

## Main declarations

- **Path subgraphs and vertex-disjoint path covers**:
  `SimpleGraph.Walk.IsPath.ncard_verts_toSubgraph`,
  `SimpleGraph.Walk.IsPath.one_le_length_iff_two_le_ncard_verts_toSubgraph`,
  `SimpleGraph.Adj.isPathSubgraph_subgraphOfAdj`,
  `SimpleGraph.IsPathSubgraph.nonempty_iso_pathGraph`,
  `SimpleGraph.Subgraph.exists_isPath_one_le_length_iff`, `SimpleGraph.IsDisjointPathCover`,
  `SimpleGraph.isDisjointPathCover_singletons`,
  `SimpleGraph.isDisjointPathCover_coe_iff_isPathSubgraphPartition`,
  `SimpleGraph.IsDisjointPathCover.mono`, `SimpleGraph.IsDisjointPathCover.map_iso`,
  `SimpleGraph.IsNontrivialPathCover`, `SimpleGraph.isNontrivialPathCover_iff_two_le_ncard`,
  `SimpleGraph.HasNontrivialPathCover`, `SimpleGraph.HasNontrivialPathCover.mono`,
  `SimpleGraph.Iso.hasNontrivialPathCover_iff`,
  `SimpleGraph.HasNontrivialPathCover.of_induce_compl`.
- **Spanning-subgraph bridges and `{2, 3}`-refinement**: `SimpleGraph.IsTwoThreePathCover`,
  `SimpleGraph.hasNontrivialPathCover_iff_exists_isTwoThreePathCover`,
  `SimpleGraph.hasNontrivialPathCover_sigmaGraph`,
  `SimpleGraph.hasNontrivialPathCover_sigmaGraph_pathGraph`,
  `SimpleGraph.hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph`,
  `SimpleGraph.hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph_two_or_three`,
  `SimpleGraph.hasNontrivialPathCover_of_isAcyclic_degree`,
  `SimpleGraph.hasNontrivialPathCover_iff_exists_isAcyclic_degree`.
- **Isolated vertices and Lovász's criterion**: `SimpleGraph.isolatedVerts'`,
  `SimpleGraph.deletedIsolatedCard`, `SimpleGraph.deletedIsolatedCard_eq_ncard`,
  `SimpleGraph.deletedIsolatedCard_coe_eq_card`, `SimpleGraph.Iso.deletedIsolatedCard_preimage`,
  `SimpleGraph.HasNontrivialPathCover.deletedIsolatedCard_le`,
  `SimpleGraph.hasNontrivialPathCover_iff_forall_deletedIsolatedCard_le`,
  `SimpleGraph.hasNontrivialPathCover_iff_forall_finset_deletedIsolatedCard_le`.
- **Path graphs, complete bipartite graphs, and concrete witnesses**:
  `SimpleGraph.hasNontrivialPathCover_pathGraph_iff`,
  `SimpleGraph.not_hasNontrivialPathCover_pathGraph_one`,
  `SimpleGraph.deletedIsolatedCard_completeBipartiteGraph_range_inl`,
  `SimpleGraph.deletedIsolatedCard_completeBipartiteGraph_range_inr`,
  `SimpleGraph.not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt`,
  `SimpleGraph.not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt_left`,
  `SimpleGraph.hasNontrivialPathCover_completeBipartiteGraph_of_le_two_mul`,
  `SimpleGraph.hasNontrivialPathCover_completeBipartiteGraph_iff`, and `[Nontrivial]` witnesses
  `SimpleGraph.hasNontrivialPathCover_top_fin3`, `SimpleGraph.not_hasNontrivialPathCover_bot_fin2`,
  `SimpleGraph.hasNontrivialPathCover_completeBipartiteGraph_two_four`,
  `SimpleGraph.not_hasNontrivialPathCover_completeBipartiteGraph_two_five`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Path Subgraphs, Path Covers, and Nontrivial Path Covers -/

section PathSubgraphsAndCovers

variable {V W : Type*}

/-- The vertex set of `p.toSubgraph` for a simple path `p` has cardinality `p.length + 1`. -/
theorem Walk.IsPath.ncard_verts_toSubgraph {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.toSubgraph.verts.ncard = p.length + 1 := by
  classical
  have heq : p.toSubgraph.verts = (p.support.toFinset : Set V) := by ext; simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

/-- A simple path has length at least `1` if and only if its subgraph has at least `2` vertices. -/
theorem Walk.IsPath.one_le_length_iff_two_le_ncard_verts_toSubgraph {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : 1 ≤ p.length ↔ 2 ≤ p.toSubgraph.verts.ncard := by
  rw [hp.ncard_verts_toSubgraph]; omega

/-- The single-edge subgraph associated to an adjacency `h : G.Adj u v` is a path subgraph. -/
theorem Adj.isPathSubgraph_subgraphOfAdj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsPathSubgraph G (G.subgraphOfAdj h) :=
  h.toSubgraph_toWalk ▸ IsPathSubgraph.of_isPath h.isPath_toWalk

theorem IsPathSubgraph.verts_finite {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsPathSubgraph G P) : P.verts.Finite := by
  obtain ⟨_, _, p, _, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp hP
  exact Walk.verts_toSubgraph p ▸ p.support.finite_toSet

theorem IsPathSubgraph.verts_nonempty {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsPathSubgraph G P) : P.verts.Nonempty := by
  obtain ⟨u, _, p, _, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp hP
  exact ⟨u, p.start_mem_verts_toSubgraph⟩

theorem IsPathSubgraph.connected {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsPathSubgraph G P) : P.Connected := by
  obtain ⟨_, _, p, _, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp hP
  exact p.toSubgraph_connected

/-- Every path subgraph `P` of `G` is isomorphic as a graph to `pathGraph P.verts.ncard`. -/
theorem IsPathSubgraph.nonempty_iso_pathGraph {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsPathSubgraph G P) : Nonempty (P.coe ≃g pathGraph P.verts.ncard) := by
  classical
  obtain ⟨_, _, p, hp, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp hP
  rw [hp.ncard_verts_toSubgraph]; exact ⟨hp.pathGraphIsoToSubgraph.symm⟩

/-- A subgraph `P` is the subgraph of a path of length at least `1` if and only if `P` is a path
subgraph with at least `2` vertices. -/
theorem Subgraph.exists_isPath_one_le_length_iff {G : SimpleGraph V} {P : G.Subgraph} :
    (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ 1 ≤ p.length ∧ P = p.toSubgraph) ↔
      IsPathSubgraph G P ∧ 2 ≤ P.verts.ncard := by
  constructor
  · rintro ⟨u, v, p, hp, hlen, rfl⟩
    exact ⟨IsPathSubgraph.of_isPath hp,
      hp.one_le_length_iff_two_le_ncard_verts_toSubgraph.mp hlen⟩
  · rintro ⟨hP, hcard⟩
    obtain ⟨u, v, p, hp, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp hP
    exact ⟨u, v, p, hp, hp.one_le_length_iff_two_le_ncard_verts_toSubgraph.mpr hcard, rfl⟩

/-- A family `𝒞` of subgraphs of `G` is a **vertex-disjoint path cover** of `G` if every member
of `𝒞` is a path subgraph, distinct members of `𝒞` have disjoint vertex sets, and their vertex
sets cover `V`. -/
def IsDisjointPathCover (G : SimpleGraph V) (𝒞 : Set G.Subgraph) : Prop :=
  (∀ P ∈ 𝒞, IsPathSubgraph G P) ∧
    𝒞.Pairwise (fun P Q ↦ Disjoint P.verts Q.verts) ∧ ⋃ P ∈ 𝒞, P.verts = Set.univ

theorem isDisjointPathCover_def (G : SimpleGraph V) (𝒞 : Set G.Subgraph) :
    G.IsDisjointPathCover 𝒞 =
      ((∀ P ∈ 𝒞, IsPathSubgraph G P) ∧
        𝒞.Pairwise (fun P Q ↦ Disjoint P.verts Q.verts) ∧ ⋃ P ∈ 𝒞, P.verts = Set.univ) := rfl

@[simp, grind =]
theorem isDisjointPathCover_iff {G : SimpleGraph V} {𝒞 : Set G.Subgraph} :
    G.IsDisjointPathCover 𝒞 ↔
      (∀ P ∈ 𝒞, IsPathSubgraph G P) ∧
        𝒞.Pairwise (fun P Q ↦ Disjoint P.verts Q.verts) ∧ ⋃ P ∈ 𝒞, P.verts = Set.univ := Iff.rfl

theorem IsDisjointPathCover.isPathSubgraph {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsDisjointPathCover 𝒞) {P : G.Subgraph} (hP : P ∈ 𝒞) : IsPathSubgraph G P :=
  h𝒞.1 P hP

theorem IsDisjointPathCover.pairwise_disjoint {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsDisjointPathCover 𝒞) : 𝒞.Pairwise (fun P Q ↦ Disjoint P.verts Q.verts) := h𝒞.2.1

theorem IsDisjointPathCover.iUnion_verts {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsDisjointPathCover 𝒞) : ⋃ P ∈ 𝒞, P.verts = Set.univ := h𝒞.2.2

/-- Compatibility bridge on finite sets of subgraphs: a `Finset` of subgraphs forms a
vertex-disjoint path cover (`IsDisjointPathCover`) if and only if it is a path partition
(`IsPathSubgraphPartition`) in the sense of `PaperLib.Combinatorics.SimpleGraph.PathCover.Defs`. -/
theorem isDisjointPathCover_coe_iff_isPathSubgraphPartition {G : SimpleGraph V}
    {P : Finset G.Subgraph} :
    G.IsDisjointPathCover (P : Set G.Subgraph) ↔ IsPathSubgraphPartition G P := by
  rw [isDisjointPathCover_iff, isPathSubgraphPartition_iff, isPathCover_iff]
  constructor
  · rintro ⟨hpath, hdisj, hunion⟩
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ hpath H hH⟩, hdisj⟩
    have hv : v ∈ ⋃ Q ∈ (P : Set G.Subgraph), Q.verts := by rw [hunion]; trivial
    obtain ⟨Q, hQ, hvQ⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨Q, hQ, hvQ⟩
  · rintro ⟨⟨hcov, hpath⟩, hdisj⟩
    refine ⟨fun H hH ↦ hpath H hH, hdisj, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    obtain ⟨H, hH, hvH⟩ := hcov v
    exact Set.mem_iUnion₂.mpr ⟨H, hH, hvH⟩

/-- Every graph admits the trivial vertex-disjoint path cover by single-vertex paths. -/
theorem isDisjointPathCover_singletons (G : SimpleGraph V) :
    G.IsDisjointPathCover (Set.range G.singletonSubgraph) := by
  refine ⟨?_, ?_, Set.eq_univ_iff_forall.mpr fun v ↦
    Set.mem_iUnion₂.mpr ⟨G.singletonSubgraph v, ⟨v, rfl⟩, by simp⟩⟩
  · rintro _ ⟨v, rfl⟩; exact isPathSubgraph_singletonSubgraph v
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    simpa [singletonSubgraph_verts] using
      Set.disjoint_singleton.mpr fun h ↦ hne (congrArg G.singletonSubgraph h)

/-- A family `𝒞` of subgraphs of `G` is a **nontrivial path cover** of `G` if `𝒞` is a
vertex-disjoint path cover of `G` and every path in `𝒞` has length at least `1` (equivalently, at
least `2` vertices). -/
def IsNontrivialPathCover (G : SimpleGraph V) (𝒞 : Set G.Subgraph) : Prop :=
  G.IsDisjointPathCover 𝒞 ∧
    ∀ P ∈ 𝒞, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ 1 ≤ p.length ∧ P = p.toSubgraph

theorem isNontrivialPathCover_def (G : SimpleGraph V) (𝒞 : Set G.Subgraph) :
    G.IsNontrivialPathCover 𝒞 =
      (G.IsDisjointPathCover 𝒞 ∧
        ∀ P ∈ 𝒞, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ 1 ≤ p.length ∧ P = p.toSubgraph) := rfl

@[simp, grind =]
theorem isNontrivialPathCover_iff {G : SimpleGraph V} {𝒞 : Set G.Subgraph} :
    G.IsNontrivialPathCover 𝒞 ↔
      G.IsDisjointPathCover 𝒞 ∧
        ∀ P ∈ 𝒞, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ 1 ≤ p.length ∧ P = p.toSubgraph :=
  Iff.rfl

theorem IsNontrivialPathCover.isDisjointPathCover {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsNontrivialPathCover 𝒞) : G.IsDisjointPathCover 𝒞 := h𝒞.1

/-- Vertex-cardinality characterization of `SimpleGraph.IsNontrivialPathCover`: every member of a
nontrivial path cover has at least `2` vertices. -/
theorem isNontrivialPathCover_iff_two_le_ncard {G : SimpleGraph V} {𝒞 : Set G.Subgraph} :
    G.IsNontrivialPathCover 𝒞 ↔
      G.IsDisjointPathCover 𝒞 ∧ ∀ P ∈ 𝒞, 2 ≤ P.verts.ncard := by
  rw [isNontrivialPathCover_iff]
  exact and_congr_right fun hcov ↦ forall₂_congr fun P hP ↦
    Subgraph.exists_isPath_one_le_length_iff.trans (and_iff_right (hcov.isPathSubgraph hP))

/-- A graph `G` **admits a nontrivial path cover** if there exists a family `𝒞` satisfying
`G.IsNontrivialPathCover 𝒞`. -/
def HasNontrivialPathCover (G : SimpleGraph V) : Prop := ∃ 𝒞, G.IsNontrivialPathCover 𝒞

theorem hasNontrivialPathCover_def (G : SimpleGraph V) :
    G.HasNontrivialPathCover = ∃ 𝒞, G.IsNontrivialPathCover 𝒞 := rfl

@[simp, grind =]
theorem hasNontrivialPathCover_iff {G : SimpleGraph V} :
    G.HasNontrivialPathCover ↔ ∃ 𝒞, G.IsNontrivialPathCover 𝒞 := Iff.rfl

/-- Any graph on an empty vertex type admits the empty nontrivial path cover. -/
theorem hasNontrivialPathCover_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.HasNontrivialPathCover :=
  ⟨∅, ⟨⟨by simp, Set.pairwise_empty _, Set.eq_univ_iff_forall.mpr fun v ↦ (IsEmpty.false v).elim⟩,
    by simp⟩⟩

private lemma isPath_map_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath :=
  (Walk.isPath_def _).mpr (Walk.support_map f p ▸ hp.support_nodup.map hf)

private lemma IsDisjointPathCover.map_bijective {G : SimpleGraph V} {G' : SimpleGraph W}
    {𝒞 : Set G.Subgraph} (h𝒞 : G.IsDisjointPathCover 𝒞) (f : G →g G')
    (hf : Function.Bijective f) :
    G'.IsDisjointPathCover (Subgraph.map f '' 𝒞) := by
  refine ⟨?_, ?_, Set.eq_univ_iff_forall.mpr fun w ↦ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨u, v, p, hp, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp (h𝒞.isPathSubgraph hP)
    exact (Walk.toSubgraph_map f p) ▸ IsPathSubgraph.of_isPath (isPath_map_of_injective f hf.1 hp)
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    rw [Subgraph.map_verts, Subgraph.map_verts]
    exact Set.disjoint_image_of_injective hf.1
      (h𝒞.pairwise_disjoint hP hQ fun h ↦ hne (congrArg _ h))
  · obtain ⟨v, rfl⟩ := hf.2 w
    have hv : v ∈ ⋃ P ∈ 𝒞, P.verts := by rw [h𝒞.iUnion_verts]; trivial
    obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp hv
    exact Set.mem_iUnion₂.mpr ⟨P.map f, ⟨P, hP, rfl⟩, ⟨v, hvP, rfl⟩⟩

private lemma IsNontrivialPathCover.map_bijective {G : SimpleGraph V} {G' : SimpleGraph W}
    {𝒞 : Set G.Subgraph} (h𝒞 : G.IsNontrivialPathCover 𝒞) (f : G →g G')
    (hf : Function.Bijective f) : G'.IsNontrivialPathCover (Subgraph.map f '' 𝒞) := by
  rw [isNontrivialPathCover_iff_two_le_ncard] at h𝒞 ⊢
  refine ⟨h𝒞.1.map_bijective f hf, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [Subgraph.map_verts, Set.ncard_image_of_injective P.verts hf.1]; exact h𝒞.2 P hP

/-- Pushing a vertex-disjoint path cover forward along a spanning-subgraph inclusion `H ≤ G`. -/
theorem IsDisjointPathCover.mono {H G : SimpleGraph V} {𝒞 : Set H.Subgraph}
    (h𝒞 : H.IsDisjointPathCover 𝒞) (hHG : H ≤ G) :
    G.IsDisjointPathCover (Subgraph.map (Hom.ofLE hHG) '' 𝒞) :=
  h𝒞.map_bijective (Hom.ofLE hHG) Function.bijective_id

/-- Pushing a nontrivial path cover forward along a spanning-subgraph inclusion `H ≤ G`. -/
theorem IsNontrivialPathCover.mono {H G : SimpleGraph V} {𝒞 : Set H.Subgraph}
    (h𝒞 : H.IsNontrivialPathCover 𝒞) (hHG : H ≤ G) :
    G.IsNontrivialPathCover (Subgraph.map (Hom.ofLE hHG) '' 𝒞) :=
  h𝒞.map_bijective (Hom.ofLE hHG) Function.bijective_id

/-- Monotonicity of `SimpleGraph.HasNontrivialPathCover` under spanning-subgraph inclusion
`H ≤ G`. -/
theorem HasNontrivialPathCover.mono {H G : SimpleGraph V}
    (hH : H.HasNontrivialPathCover) (hHG : H ≤ G) : G.HasNontrivialPathCover := by
  obtain ⟨_, h𝒞⟩ := hH; exact ⟨_, h𝒞.mono hHG⟩

/-- Transporting a vertex-disjoint path cover along a graph isomorphism `e : G ≃g G'`. -/
theorem IsDisjointPathCover.map_iso {G : SimpleGraph V} {G' : SimpleGraph W} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsDisjointPathCover 𝒞) (e : G ≃g G') :
    G'.IsDisjointPathCover (Subgraph.map e.toHom '' 𝒞) :=
  h𝒞.map_bijective e.toHom e.bijective

/-- Transporting a nontrivial path cover along a graph isomorphism `e : G ≃g G'`. -/
theorem IsNontrivialPathCover.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    {𝒞 : Set G.Subgraph} (h𝒞 : G.IsNontrivialPathCover 𝒞) (e : G ≃g G') :
    G'.IsNontrivialPathCover (Subgraph.map e.toHom '' 𝒞) :=
  h𝒞.map_bijective e.toHom e.bijective

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasNontrivialPathCover`. -/
theorem Iso.hasNontrivialPathCover_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.HasNontrivialPathCover ↔ G'.HasNontrivialPathCover :=
  ⟨fun ⟨_, h𝒞⟩ ↦ ⟨_, h𝒞.map_iso e⟩, fun ⟨_, h𝒞'⟩ ↦ ⟨_, h𝒞'.map_iso e.symm⟩⟩

end PathSubgraphsAndCovers

/-! ### 2. Spanning-Subgraph Bridges and the `{2, 3}`-Refinement -/

section SigmaBridgeAndRefinement

variable {V : Type*}

private def pathGraphSpanningWalk :
    ∀ (m n : ℕ) (hm : m + 1 ≤ n), (pathGraph n).Walk ⟨0, by omega⟩ ⟨m, hm⟩
  | 0, _, _ => Walk.nil
  | m + 1, n, hm =>
    (pathGraphSpanningWalk m n (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

private lemma mem_support_pathGraphSpanningWalk :
    ∀ (m n : ℕ) (hm : m + 1 ≤ n) (x : Fin n),
      x ∈ (pathGraphSpanningWalk m n hm).support ↔ x.val ≤ m
  | 0, _, _, x => by
    simp only [pathGraphSpanningWalk, Walk.support_nil, List.mem_singleton, Fin.ext_iff]; omega
  | m + 1, n, hm, x => by
    rw [pathGraphSpanningWalk, Walk.support_concat, List.mem_append, List.mem_singleton,
      mem_support_pathGraphSpanningWalk m n (by omega), Fin.ext_iff]
    dsimp
    omega

private lemma length_pathGraphSpanningWalk :
    ∀ (m n : ℕ) (hm : m + 1 ≤ n), (pathGraphSpanningWalk m n hm).length = m
  | 0, _, _ => rfl
  | m + 1, n, hm => by
    rw [pathGraphSpanningWalk, Walk.length_concat, length_pathGraphSpanningWalk m n (by omega)]

private lemma isPath_pathGraphSpanningWalk :
    ∀ (m n : ℕ) (hm : m + 1 ≤ n), (pathGraphSpanningWalk m n hm).IsPath
  | 0, _, _ => Walk.IsPath.nil
  | m + 1, n, hm => by
    rw [Walk.isPath_def, pathGraphSpanningWalk, Walk.support_concat]
    refine List.nodup_append.mpr ⟨(isPath_pathGraphSpanningWalk m n (by omega)).support_nodup,
      List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    rw [mem_support_pathGraphSpanningWalk] at hx
    intro heq
    have hval : x.val = m + 1 := by simpa using congrArg Fin.val heq
    omega

/-- Every path graph `pathGraph n` with `2 ≤ n` admits a nontrivial path cover (consisting of a
single spanning path). -/
theorem hasNontrivialPathCover_pathGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).HasNontrivialPathCover := by
  let p := pathGraphSpanningWalk (n - 1) n (by omega)
  have hp : p.IsPath := isPath_pathGraphSpanningWalk (n - 1) n (by omega)
  have hverts : p.toSubgraph.verts = Set.univ := by
    ext x; rw [Walk.mem_verts_toSubgraph, mem_support_pathGraphSpanningWalk]
    have := x.isLt; simp only [Set.mem_univ, iff_true]; omega
  refine ⟨{p.toSubgraph}, ⟨⟨?_, Set.pairwise_singleton _ _, ?_⟩, ?_⟩⟩
  · rintro _ rfl; exact IsPathSubgraph.of_isPath hp
  · rw [Set.biUnion_singleton, hverts]
  · rintro _ rfl; exact ⟨_, _, p, hp, by rw [length_pathGraphSpanningWalk]; omega, rfl⟩

/-- Any indexed disjoint union `sigmaGraph H` whose summands all admit nontrivial path covers
itself admits a nontrivial path cover. -/
theorem hasNontrivialPathCover_sigmaGraph {ι : Type*} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} (hH : ∀ i, (H i).HasNontrivialPathCover) :
    (sigmaGraph H).HasNontrivialPathCover := by
  classical
  choose 𝒞 h𝒞 using hH
  let emb : ∀ i, H i →g sigmaGraph H := fun i ↦ ⟨Sigma.mk i, fun hadj ↦ ⟨rfl, hadj⟩⟩
  have hemb_inj : ∀ i, Function.Injective (emb i) := fun _ ↦ sigma_mk_injective
  let 𝒟 : Set (sigmaGraph H).Subgraph := ⋃ i : ι, Subgraph.map (emb i) '' 𝒞 i
  refine ⟨𝒟, ?_⟩
  rw [isNontrivialPathCover_iff_two_le_ncard]
  refine ⟨⟨?_, ?_, Set.eq_univ_iff_forall.mpr fun ⟨i, u⟩ ↦ ?_⟩, ?_⟩
  · intro R hR
    obtain ⟨i, P, hP, rfl⟩ : ∃ i, ∃ P ∈ 𝒞 i, P.map (emb i) = R := by simpa [𝒟] using hR
    obtain ⟨a, b, p, hp, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp
      (((isNontrivialPathCover_iff_two_le_ncard.mp (h𝒞 i)).1).isPathSubgraph hP)
    exact (Walk.toSubgraph_map (emb i) p) ▸
      IsPathSubgraph.of_isPath (isPath_map_of_injective _ (hemb_inj i) hp)
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨i₁, P₁, hP₁, rfl⟩ : ∃ i₁, ∃ P₁ ∈ 𝒞 i₁, P₁.map (emb i₁) = R₁ := by simpa [𝒟] using hR₁
    obtain ⟨i₂, P₂, hP₂, rfl⟩ : ∃ i₂, ∃ P₂ ∈ 𝒞 i₂, P₂.map (emb i₂) = R₂ := by simpa [𝒟] using hR₂
    by_cases hi : i₁ = i₂
    · subst hi; rw [Subgraph.map_verts, Subgraph.map_verts]
      exact Set.disjoint_image_of_injective (hemb_inj i₁)
        (((isNontrivialPathCover_iff_two_le_ncard.mp (h𝒞 i₁)).1).pairwise_disjoint hP₁ hP₂
          fun h ↦ hne (congrArg _ h))
    · rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, heq⟩; exact hi (congrArg Sigma.fst heq).symm
  · have hmem : u ∈ ⋃ P ∈ 𝒞 i, P.verts := by
      rw [((isNontrivialPathCover_iff_two_le_ncard.mp (h𝒞 i)).1).iUnion_verts]; trivial
    obtain ⟨P, hP, hu⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨P.map (emb i), Set.mem_iUnion.mpr ⟨i, ⟨P, hP, rfl⟩⟩, ⟨u, hu, rfl⟩⟩
  · intro R hR
    obtain ⟨i, P, hP, rfl⟩ : ∃ i, ∃ P ∈ 𝒞 i, P.map (emb i) = R := by simpa [𝒟] using hR
    rw [Subgraph.map_verts, Set.ncard_image_of_injective P.verts (hemb_inj i)]
    exact (isNontrivialPathCover_iff_two_le_ncard.mp (h𝒞 i)).2 P hP

/-- If `G.induce S` and `G.induce Sᶜ` both admit nontrivial path covers, then `G` admits a
nontrivial path cover. -/
theorem HasNontrivialPathCover.of_induce_compl {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).HasNontrivialPathCover) (hSc : (G.induce Sᶜ).HasNontrivialPathCover) :
    G.HasNontrivialPathCover := by
  classical
  let W : Bool → Type _ | true => S | false => (Sᶜ : Set V)
  let H : ∀ b, SimpleGraph (W b) | true => G.induce S | false => G.induce Sᶜ
  have hsig : (sigmaGraph H).HasNontrivialPathCover :=
    hasNontrivialPathCover_sigmaGraph fun b ↦ by
      cases b
      · exact hSc
      · exact hS
  let e : (Σ b : Bool, W b) ≃ V :=
    { toFun := fun x ↦ match x with | ⟨true, v⟩ => v.1 | ⟨false, v⟩ => v.1
      invFun := fun v ↦ if hv : v ∈ S then ⟨true, ⟨v, hv⟩⟩ else ⟨false, ⟨v, hv⟩⟩
      left_inv := by
        rintro ⟨_ | _, ⟨v, hv⟩⟩
        · simp [show v ∉ S from hv]
        · simp [hv]
      right_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv] }
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ (sigmaGraph H).Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ (sigmaGraph H).loopless.irrefl _ h⟩ }
  have hiso : sigmaGraph H ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change (sigmaGraph H).Adj (e.symm (e x)) (e.symm (e y)) ↔ (sigmaGraph H).Adj x y
        simp }
  have hle : G' ≤ G := by
    intro u v huv
    change (sigmaGraph H).Adj (e.symm u) (e.symm v) at huv
    have hu : e (e.symm u) = u := e.apply_symm_apply u
    have hv : e (e.symm v) = v := e.apply_symm_apply v
    rcases hx : e.symm u with ⟨b₁, x⟩
    rcases hy : e.symm v with ⟨b₂, y⟩
    rw [hx] at hu huv
    rw [hy] at hv huv
    obtain ⟨hb, hadj⟩ := huv
    cases hb
    cases b₁ <;> (subst hu; subst hv; exact hadj)
  exact ((hiso.hasNontrivialPathCover_iff).mp hsig).mono hle

/-- An indexed disjoint union of path graphs of orders at least `2` admits a nontrivial path
cover. -/
theorem hasNontrivialPathCover_sigmaGraph_pathGraph {ι : Type*} {len : ι → ℕ}
    (hlen : ∀ i, 2 ≤ len i) :
    (sigmaGraph fun i : ι ↦ pathGraph (len i)).HasNontrivialPathCover :=
  hasNontrivialPathCover_sigmaGraph fun i ↦ hasNontrivialPathCover_pathGraph_of_two_le (hlen i)

/-- A family `𝒞` of subgraphs of `G` is a **`{2, 3}`-path cover** if `𝒞` is a path cover of `G` in
which every path has `2` or `3` vertices (i.e., is isomorphic to `P_2` or `P_3`). -/
def IsTwoThreePathCover (G : SimpleGraph V) (𝒞 : Set G.Subgraph) : Prop :=
  G.IsDisjointPathCover 𝒞 ∧ ∀ P ∈ 𝒞, P.verts.ncard = 2 ∨ P.verts.ncard = 3

theorem isTwoThreePathCover_def (G : SimpleGraph V) (𝒞 : Set G.Subgraph) :
    G.IsTwoThreePathCover 𝒞 =
      (G.IsDisjointPathCover 𝒞 ∧ ∀ P ∈ 𝒞, P.verts.ncard = 2 ∨ P.verts.ncard = 3) := rfl

@[simp, grind =]
theorem isTwoThreePathCover_iff {G : SimpleGraph V} {𝒞 : Set G.Subgraph} :
    G.IsTwoThreePathCover 𝒞 ↔
      G.IsDisjointPathCover 𝒞 ∧ ∀ P ∈ 𝒞, P.verts.ncard = 2 ∨ P.verts.ncard = 3 := Iff.rfl

theorem IsTwoThreePathCover.isNontrivialPathCover {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsTwoThreePathCover 𝒞) : G.IsNontrivialPathCover 𝒞 := by
  rw [isNontrivialPathCover_iff_two_le_ncard]
  exact ⟨h𝒞.1, fun P hP ↦ by rcases h𝒞.2 P hP with h2 | h3 <;> omega⟩

private lemma exists_two_three_subpaths_of_isPath {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → 1 ≤ p.length →
      ∃ 𝒮 : Set G.Subgraph,
        (∀ Q ∈ 𝒮, IsPathSubgraph G Q ∧ (Q.verts.ncard = 2 ∨ Q.verts.ncard = 3)) ∧
          𝒮.Pairwise (fun Q₁ Q₂ ↦ Disjoint Q₁.verts Q₂.verts) ∧
          ⋃ Q ∈ 𝒮, Q.verts = p.toSubgraph.verts
  | _, _, Walk.nil, _, hlen => by simp at hlen
  | _, _, Walk.cons h₁ Walk.nil, hp, _ => by
    refine ⟨{(Walk.cons h₁ Walk.nil).toSubgraph}, ?_, Set.pairwise_singleton _ _, by simp⟩
    rintro _ rfl
    exact ⟨IsPathSubgraph.of_isPath hp, Or.inl (by rw [hp.ncard_verts_toSubgraph]; rfl)⟩
  | _, _, Walk.cons h₁ (Walk.cons h₂ Walk.nil), hp, _ => by
    refine ⟨{(Walk.cons h₁ (Walk.cons h₂ Walk.nil)).toSubgraph}, ?_,
      Set.pairwise_singleton _ _, by simp⟩
    rintro _ rfl
    exact ⟨IsPathSubgraph.of_isPath hp, Or.inr (by rw [hp.ncard_verts_toSubgraph]; rfl)⟩
  | u, _, @Walk.cons _ _ _ a _ h₁ (@Walk.cons _ _ _ _ _ _ (Walk.cons h₃ q')), hp, _ => by
    let q := Walk.cons h₃ q'
    have hnodup : (u :: a :: q.support).Nodup := hp.support_nodup
    have hua : u ∉ a :: q.support := (List.nodup_cons.mp hnodup).1
    have haq : a ∉ q.support := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
    have hq_path : q.IsPath :=
      (Walk.isPath_def q).mpr (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2
    obtain ⟨𝒮_q, h𝒮_prop, h𝒮_disj, h𝒮_union⟩ :=
      exists_two_three_subpaths_of_isPath q hq_path (by simp [q])
    let P₀ : G.Subgraph := (Walk.cons h₁ Walk.nil).toSubgraph
    have hP₀_path : (Walk.cons h₁ Walk.nil).IsPath := h₁.isPath_toWalk
    have hP₀_verts : P₀.verts = {u, a} := by ext x; simp [P₀]
    have hdisj_P₀ : Disjoint P₀.verts q.toSubgraph.verts := by
      rw [hP₀_verts, Walk.verts_toSubgraph, Set.disjoint_left]
      rintro x (rfl | rfl) hxq
      · exact hua (List.mem_cons_of_mem a hxq)
      · exact haq hxq
    refine ⟨insert P₀ 𝒮_q, ?_, ?_, ?_⟩
    · rintro Q (rfl | hQ)
      · exact ⟨IsPathSubgraph.of_isPath hP₀_path,
          Or.inl (by rw [hP₀_path.ncard_verts_toSubgraph]; rfl)⟩
      · exact h𝒮_prop Q hQ
    · refine h𝒮_disj.insert fun Q hQ _ ↦ ?_
      have hd := Disjoint.mono_right (h𝒮_union ▸ Set.subset_biUnion_of_mem hQ) hdisj_P₀
      exact ⟨hd, hd.symm⟩
    · rw [Set.biUnion_insert, h𝒮_union, hP₀_verts]; ext x; simp [q, or_assoc]

/-- Every graph `G` admits a nontrivial path cover if and only if `G` admits a `{2, 3}`-path cover
(cutting every longer path into vertex-disjoint copies of `P_2` and `P_3`). -/
theorem hasNontrivialPathCover_iff_exists_isTwoThreePathCover (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔ ∃ 𝒞, G.IsTwoThreePathCover 𝒞 := by
  refine ⟨?_, fun ⟨𝒞, h𝒞⟩ ↦ ⟨𝒞, h𝒞.isNontrivialPathCover⟩⟩
  rintro ⟨𝒞, h𝒞_cov, h𝒞_len⟩
  classical
  have hsplit : ∀ P : 𝒞, ∃ 𝒮 : Set G.Subgraph,
      (∀ Q ∈ 𝒮, IsPathSubgraph G Q ∧ (Q.verts.ncard = 2 ∨ Q.verts.ncard = 3)) ∧
        𝒮.Pairwise (fun Q₁ Q₂ ↦ Disjoint Q₁.verts Q₂.verts) ∧
        ⋃ Q ∈ 𝒮, Q.verts = P.1.verts := fun ⟨P, hP⟩ ↦ by
    obtain ⟨_, _, p, hp, hlen, rfl⟩ := h𝒞_len P hP
    exact exists_two_three_subpaths_of_isPath p hp hlen
  choose 𝒮 h𝒮_prop h𝒮_disj h𝒮_union using hsplit
  refine ⟨⋃ P : 𝒞, 𝒮 P, ⟨?_, ?_, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩, ?_⟩
  · intro Q hQ; obtain ⟨P, hQP⟩ := Set.mem_iUnion.mp hQ; exact (h𝒮_prop P Q hQP).1
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨P₁, hQ₁P⟩ := Set.mem_iUnion.mp hQ₁
    obtain ⟨P₂, hQ₂P⟩ := Set.mem_iUnion.mp hQ₂
    by_cases hP : P₁ = P₂
    · subst hP; exact h𝒮_disj P₁ hQ₁P hQ₂P hne
    · exact Disjoint.mono (h𝒮_union P₁ ▸ Set.subset_biUnion_of_mem hQ₁P)
        (h𝒮_union P₂ ▸ Set.subset_biUnion_of_mem hQ₂P)
        (h𝒞_cov.pairwise_disjoint P₁.2 P₂.2 (Subtype.coe_ne_coe.mpr hP))
  · have hv : v ∈ ⋃ P ∈ 𝒞, P.verts := by rw [h𝒞_cov.iUnion_verts]; trivial
    obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp hv
    rw [← h𝒮_union ⟨P, hP⟩] at hvP
    obtain ⟨Q, hQ, hvQ⟩ := Set.mem_iUnion₂.mp hvP
    exact Set.mem_iUnion₂.mpr ⟨Q, Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hQ⟩, hvQ⟩
  · intro Q hQ; obtain ⟨P, hQP⟩ := Set.mem_iUnion.mp hQ; exact (h𝒮_prop P Q hQP).2

private lemma finite_of_isDisjointPathCover [Finite V] {G : SimpleGraph V} {𝒞 : Set G.Subgraph}
    (h𝒞 : G.IsDisjointPathCover 𝒞) : Finite 𝒞 := by
  let pick : 𝒞 → V :=
    fun P ↦ (SimpleGraph.IsPathSubgraph.verts_nonempty (h𝒞.isPathSubgraph P.2)).some
  have hpick : ∀ P : 𝒞, pick P ∈ P.1.verts :=
    fun P ↦ (SimpleGraph.IsPathSubgraph.verts_nonempty (h𝒞.isPathSubgraph P.2)).some_mem
  refine Finite.of_injective pick fun P₁ P₂ heq ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp (h𝒞.pairwise_disjoint P₁.2 P₂.2 (Subtype.coe_ne_coe.mpr hne))
    (hpick P₁) (by rw [heq]; exact hpick P₂)

private lemma exists_le_iso_sigmaGraph_of_isDisjointPathCover [Finite V] {G : SimpleGraph V}
    {𝒞 : Set G.Subgraph} (h𝒞 : G.IsDisjointPathCover 𝒞) :
    ∃ (G' : SimpleGraph V) (k : ℕ) (e𝒞 : Fin k ≃ 𝒞),
      G' ≤ G ∧ Nonempty (G' ≃g sigmaGraph fun i : Fin k ↦ pathGraph (e𝒞 i).1.verts.ncard) := by
  classical
  have := finite_of_isDisjointPathCover h𝒞
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  let G' : SimpleGraph V := ⨆ P ∈ 𝒞, P.spanningCoe
  have hG'_le : G' ≤ G := iSup₂_le fun P _ ↦ P.spanningCoe_le
  have hG'_adj : ∀ x y : V, G'.Adj x y ↔ ∃ P ∈ 𝒞, P.Adj x y := fun x y ↦ by
    simp [G', SimpleGraph.iSup_adj]
  have hexists : ∀ v : V, ∃ P : 𝒞, v ∈ P.1.verts := fun v ↦ by
    have hv : v ∈ ⋃ P ∈ 𝒞, P.verts := by rw [h𝒞.iUnion_verts]; trivial
    obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp hv; exact ⟨⟨P, hP⟩, hvP⟩
  have hP_uniq : ∀ {P₁ P₂ : 𝒞} {v : V}, v ∈ P₁.1.verts → v ∈ P₂.1.verts → P₁ = P₂ := by
    intro P₁ P₂ v hv₁ hv₂; by_contra hne
    exact Set.disjoint_left.mp
      (h𝒞.pairwise_disjoint P₁.2 P₂.2 (Subtype.coe_ne_coe.mpr hne)) hv₁ hv₂
  let equivSigma : (Σ P : 𝒞, P.1.verts) ≃ V :=
    { toFun := fun x ↦ x.2.1
      invFun := fun v ↦ ⟨(hexists v).choose, ⟨v, (hexists v).choose_spec⟩⟩
      left_inv := fun ⟨P, ⟨v, hv⟩⟩ ↦ by
        cases hP_uniq (hexists v).choose_spec hv; rfl
      right_inv := fun _ ↦ rfl }
  let iso₁ : (sigmaGraph fun P : 𝒞 ↦ P.1.coe) ≃g G' :=
    { toEquiv := equivSigma
      map_rel_iff' := by
        rintro ⟨P₁, ⟨x, hx⟩⟩ ⟨P₂, ⟨y, hy⟩⟩
        change G'.Adj x y ↔ (sigmaGraph fun P : 𝒞 ↦ P.1.coe).Adj ⟨P₁, ⟨x, hx⟩⟩ ⟨P₂, ⟨y, hy⟩⟩
        rw [hG'_adj]
        refine ⟨fun ⟨Q, hQ, hxy⟩ ↦ ?_, fun ⟨hP, hxy⟩ ↦ by cases hP; exact ⟨P₁.1, P₁.2, hxy⟩⟩
        have hQ₁ : (⟨Q, hQ⟩ : 𝒞) = P₁ := hP_uniq (Q.edge_vert hxy) hx
        have hQ₂ : (⟨Q, hQ⟩ : 𝒞) = P₂ := hP_uniq (Q.edge_vert hxy.symm) hy
        cases hQ₁; cases hQ₂; exact ⟨rfl, hxy⟩ }
  let k := Fintype.card 𝒞
  let e𝒞 : Fin k ≃ 𝒞 := (Fintype.equivFin 𝒞).symm
  let fIso : ∀ i : Fin k, (e𝒞 i).1.coe ≃g pathGraph (e𝒞 i).1.verts.ncard :=
    fun i ↦
      (SimpleGraph.IsPathSubgraph.nonempty_iso_pathGraph (h𝒞.isPathSubgraph (e𝒞 i).2)).some
  let iso₂ : (sigmaGraph fun i : Fin k ↦ (e𝒞 i).1.coe) ≃g sigmaGraph (fun P : 𝒞 ↦ P.1.coe) :=
    sigmaGraphCongrIso e𝒞 fun _ ↦ Iso.refl
  let iso₃ : (sigmaGraph fun i : Fin k ↦ (e𝒞 i).1.coe) ≃g
      sigmaGraph (fun i : Fin k ↦ pathGraph (e𝒞 i).1.verts.ncard) :=
    sigmaGraphCongrIso (Equiv.refl (Fin k)) fIso
  exact ⟨G', k, e𝒞, hG'_le, ⟨iso₁.symm.trans (iso₂.symm.trans iso₃)⟩⟩

/-- On a finite vertex type, `G` admits a nontrivial path cover if and only if `G` contains a
spanning subgraph `G' ≤ G` isomorphic to a finite disjoint union of path graphs of orders at least
`2`. -/
theorem hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph [Finite V]
    (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔
      ∃ (G' : SimpleGraph V) (k : ℕ) (len : Fin k → ℕ),
        G' ≤ G ∧ (∀ i, 2 ≤ len i) ∧
          Nonempty (G' ≃g sigmaGraph fun i : Fin k ↦ pathGraph (len i)) := by
  constructor
  · rintro ⟨𝒞, h𝒞⟩
    rw [isNontrivialPathCover_iff_two_le_ncard] at h𝒞
    obtain ⟨G', k, e𝒞, hle, ⟨eIso⟩⟩ := exists_le_iso_sigmaGraph_of_isDisjointPathCover h𝒞.1
    exact ⟨G', k, fun i ↦ (e𝒞 i).1.verts.ncard, hle, fun i ↦ h𝒞.2 (e𝒞 i).1 (e𝒞 i).2, ⟨eIso⟩⟩
  · rintro ⟨G', k, len, hle, hlen, ⟨eIso⟩⟩
    exact ((eIso.hasNontrivialPathCover_iff).mpr
      (hasNontrivialPathCover_sigmaGraph_pathGraph hlen)).mono hle

/-- `{2, 3}`-refinement of the spanning-subgraph bridge: on a finite vertex type, `G` admits a
nontrivial path cover if and only if `G` contains a spanning subgraph `G' ≤ G` isomorphic to a
finite disjoint union of copies of `pathGraph 2` and `pathGraph 3` (a `{P_2, P_3}`-factor). -/
theorem hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph_two_or_three [Finite V]
    (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔
      ∃ (G' : SimpleGraph V) (k : ℕ) (len : Fin k → ℕ),
        G' ≤ G ∧ (∀ i, len i = 2 ∨ len i = 3) ∧
          Nonempty (G' ≃g sigmaGraph fun i : Fin k ↦ pathGraph (len i)) := by
  constructor
  · intro hG
    obtain ⟨𝒞, h𝒞⟩ := (hasNontrivialPathCover_iff_exists_isTwoThreePathCover G).mp hG
    obtain ⟨G', k, e𝒞, hle, ⟨eIso⟩⟩ := exists_le_iso_sigmaGraph_of_isDisjointPathCover h𝒞.1
    exact ⟨G', k, fun i ↦ (e𝒞 i).1.verts.ncard, hle, fun i ↦ h𝒞.2 (e𝒞 i).1 (e𝒞 i).2, ⟨eIso⟩⟩
  · rintro ⟨G', k, len, hle, hlen, ⟨eIso⟩⟩
    refine (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph G).mpr
      ⟨G', k, len, hle, fun i ↦ ?_, ⟨eIso⟩⟩
    rcases hlen i with h2 | h3 <;> omega

/-- Every finite spanning forest `F ≤ G` whose vertex degrees all lie in `{1, 2}` yields a
nontrivial path cover of `G`. -/
theorem hasNontrivialPathCover_of_isAcyclic_degree [Fintype V] {F G : SimpleGraph V}
    [DecidableRel F.Adj] (hFG : F ≤ G) (hacyc : F.IsAcyclic)
    (hdeg : ∀ v, 1 ≤ F.degree v ∧ F.degree v ≤ 2) : G.HasNontrivialPathCover := by
  classical
  have hcomp_cov : ∀ c : F.ConnectedComponent, c.toSimpleGraph.HasNontrivialPathCover := by
    intro c
    have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
    let hemb : c.toSimpleGraph ↪g F :=
      ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {x y} ↦ (c.toSimpleGraph_adj x.2 y.2).symm⟩
    have htree : c.toSimpleGraph.IsTree := ⟨hconn, hacyc.comap hemb.toHom hemb.injective⟩
    have hdeg_eq : ∀ x : c, c.toSimpleGraph.degree x = F.degree x.1 := by
      intro x
      rw [← c.toSimpleGraph.ncard_neighborSet, ← F.ncard_neighborSet]
      have himg : Subtype.val '' c.toSimpleGraph.neighborSet x = F.neighborSet x.1 := by
        ext w; simp only [Set.mem_image, mem_neighborSet]
        refine ⟨fun ⟨y, hxy, hwy⟩ ↦ hwy ▸ (c.toSimpleGraph_adj x.2 y.2).mp hxy, fun hxw ↦ ?_⟩
        have hwc : w ∈ c := (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hxw).symm.trans x.2)
        exact ⟨⟨w, hwc⟩, (c.toSimpleGraph_adj x.2 hwc).mpr hxw, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    obtain ⟨eIso⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two
      fun x ↦ (hdeg_eq x).trans_le (hdeg x.1).2
    obtain ⟨x₀⟩ := hconn.nonempty
    have hpos : 0 < c.toSimpleGraph.degree x₀ := by
      have := (hdeg x₀.1).1; rw [← hdeg_eq x₀] at this; omega
    obtain ⟨y₀, hy₀⟩ := (c.toSimpleGraph.degree_pos_iff_exists_adj x₀).mp hpos
    exact (eIso.hasNontrivialPathCover_iff).mpr (hasNontrivialPathCover_pathGraph_of_two_le
      (Fintype.one_lt_card_iff.mpr ⟨x₀, y₀, c.toSimpleGraph.ne_of_adj hy₀⟩))
  exact ((F.connectedComponentSigmaIso.hasNontrivialPathCover_iff).mpr
    (hasNontrivialPathCover_sigmaGraph hcomp_cov)).mono hFG

/-- On a finite vertex type, `G` admits a nontrivial path cover if and only if `G` contains an
acyclic spanning subgraph `F ≤ G` whose vertex degrees all lie in `{1, 2}`. -/
theorem hasNontrivialPathCover_iff_exists_isAcyclic_degree [Finite V] (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔
      ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
        ∀ v, 1 ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ 2 := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hG
    obtain ⟨F, k, len, hle, hlen, ⟨eIso⟩⟩ :=
      (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph_two_or_three G).mp hG
    let S := sigmaGraph fun i : Fin k ↦ pathGraph (len i)
    have hS_acyc : S.IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq (fun x : Σ i : Fin k, Fin (len i) ↦ x.2.val) ?_
      rintro ⟨i, x⟩ ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ ⟨h₁, hadj₁⟩ ⟨h₂, hadj₂⟩ hle₁ hle₂
      cases h₁; cases h₂
      simp only [pathGraph_adj] at hadj₁ hadj₂ hle₁ hle₂
      exact congrArg (Sigma.mk i) (Fin.ext (by omega))
    refine ⟨F, hle, hS_acyc.comap eIso.toHom eIso.injective, fun v ↦ ?_⟩
    have hnbr : eIso '' F.neighborSet v = S.neighborSet (eIso v) := by
      ext x; simp only [Set.mem_image, mem_neighborSet]
      exact ⟨by rintro ⟨w, hvw, rfl⟩; exact eIso.map_adj_iff.mpr hvw,
        fun hx ↦ ⟨eIso.symm x, eIso.map_adj_iff.mp (by simpa using hx), eIso.apply_symm_apply x⟩⟩
    rw [← Set.ncard_image_of_injective _ eIso.injective, hnbr]
    rcases eIso v with ⟨i, u⟩
    have hfib : S.neighborSet ⟨i, u⟩ = Sigma.mk i '' (pathGraph (len i)).neighborSet u := by
      ext ⟨j, w⟩; simp only [S, sigmaGraph_adj_mk, mem_neighborSet, Set.mem_image]
      exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨w, hadj, rfl⟩,
        fun ⟨w', hw', heq⟩ ↦ by cases heq; exact ⟨rfl, hw'⟩⟩
    rw [hfib, Set.ncard_image_of_injective _ sigma_mk_injective,
      (pathGraph (len i)).ncard_neighborSet]
    have hdeg_path : ∀ {m : ℕ}, (m = 2 ∨ m = 3) →
        ∀ u : Fin m, 1 ≤ (pathGraph m).degree u ∧ (pathGraph m).degree u ≤ 2 := by
      rintro _ (rfl | rfl) <;> decide
    exact hdeg_path (hlen i) u
  · rintro ⟨F, hFG, hacyc, hdeg⟩
    exact hasNontrivialPathCover_of_isAcyclic_degree hFG hacyc fun v ↦ by
      simpa [F.ncard_neighborSet] using hdeg v

end SigmaBridgeAndRefinement

/-! ### 3. Isolated Vertices and Lovász's Nontrivial Path Cover Theorem -/

section LovaszCriterion

variable {V W : Type*}

/-- The set of isolated vertices of `G`, i.e., vertices adjacent to no vertex in `G`. -/
def isolatedVerts' (G : SimpleGraph V) : Set V := {v : V | ∀ w, ¬ G.Adj v w}

@[simp, grind =]
theorem mem_isolatedVerts {G : SimpleGraph V} {v : V} :
    v ∈ G.isolatedVerts' ↔ ∀ w, ¬ G.Adj v w := Iff.rfl

theorem mem_isolatedVerts_iff_neighborSet_eq_empty {G : SimpleGraph V} {v : V} :
    v ∈ G.isolatedVerts' ↔ G.neighborSet v = ∅ := by simp [Set.eq_empty_iff_forall_notMem]

theorem mem_isolatedVerts_iff_degree_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ G.isolatedVerts' ↔ G.degree v = 0 := by
  rw [mem_isolatedVerts, ← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  simp [mem_neighborFinset]

/-- The number of isolated vertices remaining in `G - S`, i.e., in
`((⊤ : G.Subgraph).deleteVerts S).coe`. -/
noncomputable def deletedIsolatedCard (G : SimpleGraph V) (S : Set V) : ℕ :=
  (((⊤ : G.Subgraph).deleteVerts S).coe.isolatedVerts').ncard

theorem deletedIsolatedCard_def (G : SimpleGraph V) (S : Set V) :
    G.deletedIsolatedCard S = (((⊤ : G.Subgraph).deleteVerts S).coe.isolatedVerts').ncard := rfl

/-- Explicit neighborhood characterization of `SimpleGraph.deletedIsolatedCard`: an isolated vertex
of `G - S` is a vertex `v ∉ S` whose `G`-neighborhood is contained in `S`. -/
theorem deletedIsolatedCard_eq_ncard (G : SimpleGraph V) (S : Set V) :
    G.deletedIsolatedCard S = {v : V | v ∉ S ∧ G.neighborSet v ⊆ S}.ncard := by
  rw [deletedIsolatedCard_def]
  have himg : Subtype.val '' (((⊤ : G.Subgraph).deleteVerts S).coe.isolatedVerts') =
      {v : V | v ∉ S ∧ G.neighborSet v ⊆ S} := by
    ext v; simp only [Set.mem_image, mem_isolatedVerts, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, _, huS⟩, hiso, rfl⟩
      refine ⟨huS, fun w huw ↦ ?_⟩
      by_contra hwS
      exact hiso ⟨w, Set.mem_univ w, hwS⟩
        (Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ u, huS, Set.mem_univ w, hwS, huw⟩)
    · rintro ⟨hvS, hsub⟩
      exact ⟨⟨v, Set.mem_univ v, hvS⟩,
        fun ⟨w, _, hwS⟩ hadj ↦ hwS (hsub (Subgraph.deleteVerts_adj.mp hadj).2.2.2.2), rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- `Finset` characterization of `SimpleGraph.deletedIsolatedCard` on a finite decidable graph. -/
theorem deletedIsolatedCard_coe_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.deletedIsolatedCard (S : Set V) =
      (Finset.univ.filter fun v ↦ v ∉ S ∧ G.neighborFinset v ⊆ S).card := by
  rw [deletedIsolatedCard_eq_ncard]
  have heq : {v : V | v ∉ (S : Set V) ∧ G.neighborSet v ⊆ (S : Set V)} =
      ((Finset.univ.filter fun v ↦ v ∉ S ∧ G.neighborFinset v ⊆ S : Finset V) : Set V) := by
    ext v; simp [Set.subset_def, Finset.subset_iff]
  rw [heq, Set.ncard_coe_finset]

/-- Graph isomorphisms preserve `SimpleGraph.deletedIsolatedCard` under preimage. -/
theorem Iso.deletedIsolatedCard_preimage {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (S : Set W) : G.deletedIsolatedCard (e ⁻¹' S) = G'.deletedIsolatedCard S := by
  rw [deletedIsolatedCard_eq_ncard, deletedIsolatedCard_eq_ncard]
  have himg : e '' {v : V | v ∉ e ⁻¹' S ∧ G.neighborSet v ⊆ e ⁻¹' S} =
      {w : W | w ∉ S ∧ G'.neighborSet w ⊆ S} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨hvS, hsub⟩, rfl⟩
      exact ⟨hvS, fun z hwz ↦ by
        simpa using hsub (e.map_adj_iff.mp (by simpa using hwz) : G.Adj v (e.symm z))⟩
    · rintro ⟨hwS, hsub⟩
      refine ⟨e.symm w, ⟨by simpa using hwS, fun u hwu ↦ ?_⟩, e.apply_symm_apply w⟩
      have hwu' : G'.Adj w (e u) := by simpa using e.map_adj_iff.mpr hwu
      exact hsub hwu'
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- **Necessity in Lovász's Nontrivial Path Cover Theorem**: if a finite graph `G` admits a
nontrivial path cover, then deleting any vertex set `S` leaves at most `2 * S.ncard` isolated
vertices. -/
theorem HasNontrivialPathCover.deletedIsolatedCard_le [Finite V] {G : SimpleGraph V}
    (hG : G.HasNontrivialPathCover) (S : Set V) :
    G.deletedIsolatedCard S ≤ 2 * S.ncard := by
  classical
  cases nonempty_fintype V
  obtain ⟨𝒞, h𝒞⟩ := (hasNontrivialPathCover_iff_exists_isTwoThreePathCover G).mp hG
  have := finite_of_isDisjointPathCover h𝒞.1
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  let I : Set V := {v : V | v ∉ S ∧ G.neighborSet v ⊆ S}
  rw [deletedIsolatedCard_eq_ncard]
  change I.ncard ≤ 2 * S.ncard
  have hpart : ∀ T : Set V, T.ncard = ∑ P : 𝒞, (T ∩ P.1.verts).ncard := fun T ↦ by
    let f : 𝒞 → Finset V := fun P ↦ (T ∩ P.1.verts).toFinset
    have hunion : Finset.univ.biUnion f = T.toFinset := by
      ext v
      simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
        Set.mem_inter_iff]
      refine ⟨fun ⟨_, hvT, _⟩ ↦ hvT, fun hvT ↦ ?_⟩
      have hv : v ∈ ⋃ P ∈ 𝒞, P.verts := by rw [h𝒞.1.iUnion_verts]; trivial
      obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp hv
      exact ⟨⟨P, hP⟩, hvT, hvP⟩
    have hdisj : (↑(Finset.univ : Finset 𝒞) : Set 𝒞).PairwiseDisjoint f := by
      intro P₁ _ P₂ _ hne
      change Disjoint (f P₁) (f P₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂; rw [Set.mem_toFinset] at hv₁ hv₂
      exact Set.disjoint_left.mp
        (h𝒞.1.pairwise_disjoint P₁.2 P₂.2 (Subtype.coe_ne_coe.mpr hne)) hv₁.2 hv₂.2
    have hcardT : T.ncard = T.toFinset.card := by
      simpa using Set.ncard_coe_finset T.toFinset
    have hcardP : ∀ P : 𝒞, (T ∩ P.1.verts).ncard = (f P).card := fun P ↦ by
      simpa [f] using Set.ncard_coe_finset (f P)
    rw [hcardT, ← hunion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun P _ ↦ (hcardP P).symm
  have hpiece : ∀ P : 𝒞, (I ∩ P.1.verts).ncard ≤ 2 * (S ∩ P.1.verts).ncard := fun P ↦ by
    have hP_card : P.1.verts.ncard ≤ 3 := by rcases h𝒞.2 P.1 P.2 with h2 | h3 <;> omega
    by_cases hSP : (S ∩ P.1.verts).Nonempty
    · have hs_pos : 1 ≤ (S ∩ P.1.verts).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hSP
      have hdisj_IS : Disjoint (I ∩ P.1.verts) (S ∩ P.1.verts) :=
        Set.disjoint_left.mpr fun _ hvI hvS ↦ hvI.1.1 hvS.1
      have hsum : (I ∩ P.1.verts).ncard + (S ∩ P.1.verts).ncard ≤ P.1.verts.ncard := by
        rw [← Set.ncard_union_eq hdisj_IS]
        exact Set.ncard_le_ncard
          (Set.union_subset Set.inter_subset_right Set.inter_subset_right) (Set.toFinite _)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hSP
      have hIP : I ∩ P.1.verts = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro v ⟨hvI, hvP⟩
        obtain ⟨_, _, p, _, hlen, hPeq⟩ :=
          (isNontrivialPathCover_iff.mp h𝒞.isNontrivialPathCover).2 P.1 P.2
        have hv_supp : v ∈ p.support := (Walk.mem_verts_toSubgraph p).mp (hPeq ▸ hvP)
        obtain ⟨e, he, hve⟩ :=
          (Walk.mem_support_iff_exists_mem_edges_of_not_nil
            (Walk.not_nil_iff_lt_length.mpr hlen)).mp hv_supp
        refine Sym2.ind (fun x y he hve ↦ ?_) e he hve
        have hxy_sub : p.toSubgraph.Adj x y := Walk.adj_toSubgraph_iff_mem_edges.mpr he
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact Set.notMem_empty y
            (hSP ▸ ⟨hvI.2 hxy_sub.adj_sub, hPeq ▸ p.toSubgraph.edge_vert hxy_sub.symm⟩)
        · exact Set.notMem_empty x
            (hSP ▸ ⟨hvI.2 hxy_sub.adj_sub.symm, hPeq ▸ p.toSubgraph.edge_vert hxy_sub⟩)
      simp [hIP, hSP]
  calc
    I.ncard = ∑ P : 𝒞, (I ∩ P.1.verts).ncard := hpart I
    _ ≤ ∑ P : 𝒞, 2 * (S ∩ P.1.verts).ncard := Finset.sum_le_sum fun P _ ↦ hpiece P
    _ = 2 * ∑ P : 𝒞, (S ∩ P.1.verts).ncard := (Finset.mul_sum _ _ _).symm
    _ = 2 * S.ncard := by rw [← hpart S]

private lemma exists_adj_map_indegree_le_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hlov : ∀ S : Set V, G.deletedIsolatedCard S ≤ 2 * S.ncard) :
    ∃ g : V → V, (∀ v, G.Adj v (g v)) ∧
      ∀ w, (Finset.univ.filter fun v ↦ g v = w).card ≤ 2 := by
  classical
  let nbr : V → Finset V := fun u ↦ G.neighborFinset u
  let t : V → Finset (V × Fin 2) := fun u ↦ nbr u ×ˢ Finset.univ
  have hHall : ∀ X : Finset V, X.card ≤ (X.biUnion t).card := by
    intro X
    let X₀ : Finset V := X.filter fun x ↦ Disjoint (nbr x) X
    let X₁ : Finset V := X.filter fun x ↦ ¬ Disjoint (nbr x) X
    have hX_split : X.card = X₀.card + X₁.card := (Finset.card_filter_add_card_filter_not _).symm
    let S : Finset V := X₀.biUnion nbr
    have hS_sub : S ⊆ X.biUnion nbr := fun z hz ↦ by
      obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hx).1, hzx⟩
    have hX₁_sub : X₁ ⊆ X.biUnion nbr := fun x hx ↦ by
      rw [Finset.mem_filter, Finset.not_disjoint_iff] at hx
      obtain ⟨y, hyN, hyX⟩ := hx.2
      exact Finset.mem_biUnion.mpr
        ⟨y, hyX, (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hyN).symm⟩
    have hdisj_SX₁ : Disjoint S X₁ := Finset.disjoint_left.mpr fun z hzS hzX₁ ↦ by
      obtain ⟨x, hx₀, hzx⟩ := Finset.mem_biUnion.mp hzS
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hx₀).2 hzx (Finset.mem_filter.mp hzX₁).1
    have hSX₁_le : S.card + X₁.card ≤ (X.biUnion nbr).card :=
      (Finset.card_union_of_disjoint hdisj_SX₁).symm.trans_le
        (Finset.card_le_card (Finset.union_subset hS_sub hX₁_sub))
    have hX₀_iso : (X₀ : Set V) ⊆ {v : V | v ∉ (S : Set V) ∧ G.neighborSet v ⊆ (S : Set V)} := by
      intro x hx₀; rw [Finset.mem_coe, Finset.mem_filter] at hx₀
      refine ⟨fun hxS ↦ ?_, fun w hxw ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr hx₀, (G.mem_neighborFinset x w).mpr hxw⟩)⟩
      rw [Finset.mem_coe, Finset.mem_biUnion] at hxS; obtain ⟨y, hy₀, hyx⟩ := hxS
      exact Finset.disjoint_left.mp hx₀.2
        ((G.mem_neighborFinset x y).mpr ((G.mem_neighborFinset y x).mp hyx).symm)
        (Finset.mem_filter.mp hy₀).1
    have hX₀_le : X₀.card ≤ 2 * S.card := by
      have h1 : X₀.card ≤ {v : V | v ∉ (S : Set V) ∧ G.neighborSet v ⊆ (S : Set V)}.ncard := by
        rw [← Set.ncard_coe_finset X₀]; exact Set.ncard_le_ncard hX₀_iso (Set.toFinite _)
      have h2 := hlov (S : Set V)
      rw [deletedIsolatedCard_eq_ncard, Set.ncard_coe_finset] at h2; exact h1.trans h2
    have hbi_eq : X.biUnion t = (X.biUnion nbr) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨v, j⟩; simp [t, Finset.mem_biUnion]
    have hbi_card : (X.biUnion t).card = 2 * (X.biUnion nbr).card := by
      rw [hbi_eq, Finset.card_product, Finset.card_fin, mul_comm]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨fun v ↦ (f v).1, fun v ↦ ?_, fun w ↦ ?_⟩
  · have hmem := hf_mem v
    simp only [t, nbr, Finset.mem_product, Finset.mem_univ, and_true, mem_neighborFinset] at hmem
    exact hmem
  · have hinj : Finset.image f (Finset.univ.filter fun v ↦ (f v).1 = w) ⊆
        {w} ×ˢ (Finset.univ : Finset (Fin 2)) := by
      rintro ⟨p₁, p₂⟩ hp; obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hp
      have hp₁ : p₁ = w := (congrArg Prod.fst heq).symm.trans (Finset.mem_filter.mp hv).2
      subst hp₁; exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hinj
    rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_product, Finset.card_singleton,
      Finset.card_fin] at hcard

private def stepOpt {α : Type*} (step : α → Option α) : Option α → Option α
  | none => none
  | some a => step a

private def stepRun {α : Type*} (step : α → Option α) : ℕ → Option α → ℕ
  | 0, _ => 0
  | _, none => 0
  | k + 1, some a => 1 + stepRun step k (step a)

private lemma stepRun_eq_of_iterate_none {α : Type*} (step : α → Option α) :
    ∀ {k k' : ℕ} {x : Option α}, k ≤ k' → (stepOpt step)^[k] x = none →
      stepRun step k' x = stepRun step k x
  | 0, k', none, _, _ => by cases k' <;> rfl
  | 0, _, some _, _, hnone => by simp at hnone
  | _ + 1, 0, _, hle, _ => by omega
  | _ + 1, _ + 1, none, _, _ => rfl
  | k + 1, _ + 1, some _, hle, hnone => by
    rw [Function.iterate_succ_apply] at hnone
    simp only [stepRun, stepOpt] at hnone ⊢
    rw [stepRun_eq_of_iterate_none step (by omega) hnone]

private lemma stepOpt_iterate_eq_some_iff {α : Type*} {g : α → α} {P : α → Prop}
    [DecidablePred P] :
    ∀ (k : ℕ) (a b : α),
      (stepOpt (fun x ↦ if P x then none else some (g x)))^[k] (some a) = some b ↔
        b = g^[k] a ∧ ∀ j < k, ¬ P (g^[j] a)
  | 0, a, b => by simp [eq_comm]
  | k + 1, a, b => by
    rw [Function.iterate_succ_apply]; simp only [stepOpt]
    split_ifs with hPa
    · have hnone : ∀ m : ℕ,
          (stepOpt (fun x ↦ if P x then none else some (g x)))^[m] none = none := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply, stepOpt, ih]
      rw [hnone k]; simp only [reduceCtorEq, false_iff, not_and, not_forall, not_not]
      exact fun _ ↦ ⟨0, Nat.zero_lt_succ k, hPa⟩
    · rw [stepOpt_iterate_eq_some_iff k (g a) b]
      constructor
      · rintro ⟨rfl, hj⟩
        refine ⟨by rw [← Function.iterate_succ_apply], fun j hj' ↦ ?_⟩
        rcases j with _ | j
        · exact hPa
        · rw [Function.iterate_succ_apply]; exact hj j (Nat.lt_of_succ_lt_succ hj')
      · rintro ⟨hb, hj⟩
        refine ⟨by rwa [← Function.iterate_succ_apply], fun j hj' ↦ ?_⟩
        simpa [Function.iterate_succ_apply] using hj (j + 1) (Nat.succ_lt_succ hj')

private lemma hasNontrivialPathCover_of_functional_base [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {g : V → V} (hg : ∀ x, H.Adj x (g x))
    (hindeg : ∀ y, (Finset.univ.filter fun x ↦ g x = y).card ≤ 2)
    (hsurj_im : ∀ u ∈ Finset.univ.image g, ∃ x ∈ Finset.univ.image g, g x = u) :
    H.HasNontrivialPathCover := by
  classical
  let S : Finset V := Finset.univ.image g
  have hg_mem_S : ∀ x : V, g x ∈ S := fun x ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)
  have hg_iter_S : ∀ {s : V}, s ∈ S → ∀ k : ℕ, g^[k] s ∈ S := by
    rintro s hs (_ | k)
    · exact hs
    · rw [Function.iterate_succ_apply']; exact hg_mem_S _
  let gS : S → S := fun s ↦ ⟨g s.1, hg_mem_S s.1⟩
  have hgS_bij : Function.Bijective gS :=
    Finite.surjective_iff_bijective.mp fun ⟨u, hu⟩ ↦
      let ⟨x, hx, hgx⟩ := hsurj_im u hu; ⟨⟨x, hx⟩, Subtype.ext hgx⟩
  have hgS_inj : ∀ {a b : V}, a ∈ S → b ∈ S → g a = g b → a = b := by
    intro a b ha hb hab
    exact congrArg Subtype.val (hgS_bij.1 (Subtype.ext hab : gS ⟨a, ha⟩ = gS ⟨b, hb⟩))
  have hgS_iter_inj : ∀ (k : ℕ) {a b : V}, a ∈ S → b ∈ S → g^[k] a = g^[k] b → a = b := by
    intro k; induction k with
    | zero => intro _ _ _ _ h; exact h
    | succ k ih =>
      intro a b ha hb h; rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      exact hgS_inj ha hb (ih (hg_mem_S a) (hg_mem_S b) h)
  have hmul_per : ∀ {s : V} {m : ℕ}, g^[m] s = s → ∀ q : ℕ, g^[m * q] s = s := by
    intro s m hms q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hms]
  have hperiodic : ∀ s ∈ S, ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ g^[m] s = s := by
    intro s hs
    obtain ⟨i₁, i₂, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) ↦ g^[i.1] s) (by simp)
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this i₂ i₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    refine ⟨i₂.1 - i₁.1, by omega, by omega, hgS_iter_inj i₁.1 (hg_iter_S hs _) hs ?_⟩
    rw [← Function.iterate_add_apply, show i₁.1 + (i₂.1 - i₁.1) = i₂.1 by omega]; exact heq.symm
  let B : Set V := {s : V | s ∈ S ∧ ∃ x, x ∉ S ∧ g x = s}
  let enc : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let orb : V → Set V := fun s ↦ {t : V | ∃ k : ℕ, g^[k] s = t}
  have horb_symm : ∀ {s t : V}, s ∈ S → t ∈ orb s → orb t = orb s := by
    intro s t hs ⟨k, hkt⟩; subst hkt; ext z
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j + k, by rw [Function.iterate_add_apply]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨m, hm_pos, -, hms⟩ := hperiodic s hs
      have hle : k ≤ m * k := Nat.le_mul_of_pos_left k hm_pos
      refine ⟨j + m * k - k, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega),
        Function.iterate_add_apply, hmul_per hms k]
  let D : Set V := B ∪ {d : V | d ∈ S ∧ Disjoint (orb d) B ∧ ∀ t ∈ orb d, enc d ≤ enc t}
  have horb_meets_D : ∀ s ∈ S, ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card V ∧ g^[k] s ∈ D := by
    intro s hs
    have hexD : ∃ k₀ : ℕ, g^[k₀] s ∈ D := by
      by_cases hdisj : Disjoint (orb s) B
      · obtain ⟨d, hd_mem, hd_min⟩ :=
          (orb s).toFinset.exists_min_image enc ⟨s, Set.mem_toFinset.mpr ⟨0, rfl⟩⟩
        obtain ⟨k, rfl⟩ := Set.mem_toFinset.mp hd_mem
        have horb_eq : orb (g^[k] s) = orb s := horb_symm hs ⟨k, rfl⟩
        exact ⟨k, Or.inr ⟨hg_iter_S hs k, horb_eq ▸ hdisj,
          fun t ht ↦ hd_min t (Set.mem_toFinset.mpr (horb_eq ▸ ht))⟩⟩
      · obtain ⟨_, ⟨k, rfl⟩, hbB⟩ := Set.not_disjoint_iff.mp hdisj; exact ⟨k, Or.inl hbB⟩
    obtain ⟨k₀, hk₀D⟩ := hexD
    obtain ⟨m, hm_pos, hm_le, hms⟩ := hperiodic s hs
    have hmod_eq : g^[k₀ % m] s = g^[k₀] s := by
      conv_rhs => rw [← Nat.div_add_mod k₀ m, add_comm, Function.iterate_add_apply, hmul_per hms]
    by_cases hzero : k₀ % m = 0
    · refine ⟨m, hm_pos, hm_le, ?_⟩
      rw [hms]
      have h0 : g^[0] s ∈ D := by rwa [← hzero, hmod_eq]
      exact h0
    · have hlt : k₀ % m < m := Nat.mod_lt k₀ hm_pos
      exact ⟨k₀ % m, by omega, by omega, hmod_eq.symm ▸ hk₀D⟩
  have hD_minus_B_next : ∀ d ∈ D, d ∉ B → g d ∉ D := by
    rintro d (hdB | ⟨hdS, hdisj, hmin⟩) hnotB
    · exact absurd hdB hnotB
    · have horb_gd : orb (g d) = orb d := horb_symm hdS ⟨1, rfl⟩
      rintro (hgdB | ⟨_, _, hmin_gd⟩)
      · exact Set.disjoint_left.mp hdisj ⟨1, rfl⟩ hgdB
      · exact H.ne_of_adj (hg d)
          (enc.injective (le_antisymm (hmin_gd d (horb_gd ▸ ⟨0, rfl⟩)) (hmin (g d) ⟨1, rfl⟩))).symm
  let P : V → Prop := fun w ↦ w ∈ S ∧ g w ∈ D
  let step : V → Option V := fun w ↦ if P w then none else some (g w)
  have hstep_inj : ∀ {a₁ a₂ b : V}, step a₁ = some b → step a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b ha₁ ha₂; simp only [step] at ha₁ ha₂
    split_ifs at ha₁ with hP₁; split_ifs at ha₂ with hP₂
    have hga₁ : g a₁ = b := Option.some.inj ha₁
    have hga₂ : g a₂ = b := Option.some.inj ha₂
    have hbS : b ∈ S := hga₁ ▸ hg_mem_S a₁
    by_cases hbD : b ∈ D
    · have ha₁_notS : a₁ ∉ S := fun hS₁ ↦ hP₁ ⟨hS₁, hga₁ ▸ hbD⟩
      have ha₂_notS : a₂ ∉ S := fun hS₂ ↦ hP₂ ⟨hS₂, hga₂ ▸ hbD⟩
      obtain ⟨s₀, hs₀, hgs₀⟩ := hsurj_im b hbS
      by_contra hne
      have hsub : ({s₀, a₁, a₂} : Finset V) ⊆ Finset.univ.filter (fun x ↦ g x = b) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
      have hcard3 : ({s₀, a₁, a₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ ha₁_notS (h ▸ hs₀), fun h ↦ ha₂_notS (h ▸ hs₀)⟩
      have hle := (Finset.card_le_card hsub).trans (hindeg b); omega
    · have hb_notB : b ∉ B := fun hbB ↦ hbD (Set.subset_union_left hbB)
      exact hgS_inj (by by_contra h; exact hb_notB ⟨hbS, a₁, h, hga₁⟩)
        (by by_contra h; exact hb_notB ⟨hbS, a₂, h, hga₂⟩) (hga₁.trans hga₂.symm)
  let N := Fintype.card V + 2
  have hterm : ∀ w : V, (stepOpt step)^[N] (some w) = none := by
    intro w; by_contra hne
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨-, hj_notP⟩ := (stepOpt_iterate_eq_some_iff N w z).mp hz
    obtain ⟨k, hk_pos, hk_le, hkD⟩ := horb_meets_D (g w) (hg_mem_S w)
    have hgkw_eq : g^[k] w = g^[k - 1] (g w) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
    have hg_gkw : g (g^[k] w) = g^[k] (g w) := by
      rw [hgkw_eq, ← Function.iterate_succ_apply' g (k - 1) (g w), Nat.succ_eq_add_one,
        show k - 1 + 1 = k by omega]
    exact hj_notP k (by omega) ⟨hgkw_eq ▸ hg_iter_S (hg_mem_S w) (k - 1), hg_gkw ▸ hkD⟩
  let height : V → ℕ := fun w ↦ stepRun step (N + 1) (some w)
  have hheight_step : ∀ {a b : V}, step a = some b → height a = 1 + height b := by
    intro a b hab; change 1 + stepRun step N (step a) = 1 + stepRun step (N + 1) (some b)
    rw [hab, stepRun_eq_of_iterate_none step (Nat.le_succ N) (hterm b)]
  let F : SimpleGraph V :=
    { Adj := fun a b ↦ step a = some b ∨ step b = some a
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a ha ↦ by rcases ha with h | h <;> { have := hheight_step h; omega }⟩ }
  have hFH : F ≤ H := by
    rintro a b (hab | hba)
    · simp only [step] at hab; split_ifs at hab; exact Option.some.inj hab ▸ hg a
    · simp only [step] at hba; split_ifs at hba; exact (Option.some.inj hba ▸ hg b).symm
  have hF_acyc : F.IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq height fun v u w hvu hvw _ _ ↦
      Option.some.inj
        ((hvu.resolve_right fun h ↦ by have := hheight_step h; omega).symm.trans
         (hvw.resolve_right fun h ↦ by have := hheight_step h; omega))
  have hF_deg : ∀ w : V, 1 ≤ (F.neighborSet w).ncard ∧ (F.neighborSet w).ncard ≤ 2 := by
    intro w
    have hout_le : {u | step w = some u}.ncard ≤ 1 := by
      cases hw : step w with
      | none =>
        rw [show {u : V | (none : Option V) = some u} = ∅ by ext; simp, Set.ncard_empty]; omega
      | some u₀ =>
        rw [show {u : V | some u₀ = some u} = {u₀} by ext; simp [eq_comm], Set.ncard_singleton]
    have hin_le : {u | step u = some w}.ncard ≤ 1 := by
      by_cases hex : ∃ a, step a = some w
      · obtain ⟨a₀, ha₀⟩ := hex
        have heq : {u | step u = some w} = {a₀} := Set.ext fun u ↦
          ⟨fun hu ↦ hstep_inj hu ha₀, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ ha₀⟩
        rw [heq, Set.ncard_singleton]
      · push Not at hex
        rw [show {u | step u = some w} = ∅ by ext u; simp [hex u], Set.ncard_empty]; omega
    have hle2 : (F.neighborSet w).ncard ≤ 2 :=
      (Set.ncard_union_le {u | step w = some u} {u | step u = some w}).trans (by omega)
    refine ⟨?_, hle2⟩
    cases hw : step w with
    | some u₀ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀, Or.inl hw⟩
    | none =>
      have hPw : P w := by simp only [step] at hw; split_ifs at hw with h; exact h
      by_cases hwD : w ∈ D
      · by_cases hwB : w ∈ B
        · obtain ⟨_, x, hx_notS, hgx⟩ := hwB
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, Or.inr (by simp [step, P, hx_notS, hgx])⟩
        · exact absurd hPw.2 (hD_minus_B_next w hwD hwB)
      · obtain ⟨u, _, hgu⟩ := hsurj_im w hPw.1
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, Or.inr (by simp [step, P, hgu, hwD])⟩
  exact (hasNontrivialPathCover_iff_exists_isAcyclic_degree H).mpr ⟨F, hFH, hF_acyc, hF_deg⟩

private lemma hasNontrivialPathCover_of_forall_adj_indegree_le_two :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (H : SimpleGraph W) (g : W → W),
        (∀ x, H.Adj x (g x)) →
        (∀ y, (Finset.univ.filter fun x ↦ g x = y).card ≤ 2) →
        H.HasNontrivialPathCover := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ hcard H g hg hindeg
    by_cases hempty : IsEmpty W
    · exact hasNontrivialPathCover_of_isEmpty H
    rw [not_isEmpty_iff] at hempty
    by_cases hcase1 : ∃ u : W, (∃ x, g x = u) ∧ ∀ x, g x = u → ∀ z, g z ≠ x
    · obtain ⟨u, ⟨x₀, hx₀⟩, hleaf⟩ := hcase1
      let inU : Finset W := Finset.univ.filter fun x ↦ g x = u
      let K : Set W := insert u (inU : Set W)
      have hu_not_inU : u ∉ inU := fun h ↦ H.ne_of_adj (hg u) (Finset.mem_filter.mp h).2.symm
      have hinU_pos : 1 ≤ inU.card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
      have hK_cov : (H.induce K).HasNontrivialPathCover := by
        classical
        let FK : SimpleGraph K :=
          { Adj := fun x y ↦ (x.1 = u ∧ y.1 ∈ inU) ∨ (y.1 = u ∧ x.1 ∈ inU)
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun x hx ↦ by
              rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact hu_not_inU (h₁ ▸ h₂)⟩ }
        have hFK_le : FK ≤ H.induce K := by
          rintro x y (⟨hx, hy⟩ | ⟨hy, hx⟩)
          · change H.Adj x.1 y.1; rw [hx, ← (Finset.mem_filter.mp hy).2]; exact (hg y.1).symm
          · change H.Adj x.1 y.1; rw [hy, ← (Finset.mem_filter.mp hx).2]; exact hg x.1
        have hFK_acyc : FK.IsAcyclic := by
          refine isAcyclic_of_forall_adj_le_eq (fun x : K ↦ if x.1 = u then (0 : ℕ) else 1) ?_
          intro v a b hva hvb ha hb
          have hau : a.1 = u := by
            rcases hva with ⟨hv_u, ha_in⟩ | ⟨ha_u, _⟩
            · exfalso
              have hne : a.1 ≠ u := fun h ↦ hu_not_inU (h ▸ ha_in)
              simp [hv_u, hne] at ha
            · exact ha_u
          have hbu : b.1 = u := by
            rcases hvb with ⟨hv_u, hb_in⟩ | ⟨hb_u, _⟩
            · exfalso
              have hne : b.1 ≠ u := fun h ↦ hu_not_inU (h ▸ hb_in)
              simp [hv_u, hne] at hb
            · exact hb_u
          exact Subtype.ext (hau.trans hbu.symm)
        have hFK_deg : ∀ x : K, 1 ≤ (FK.neighborSet x).ncard ∧ (FK.neighborSet x).ncard ≤ 2 := by
          intro x; by_cases hxu : x.1 = u
          · have himg : Subtype.val '' FK.neighborSet x = (inU : Set W) := by
              ext w; simp only [Set.mem_image, mem_neighborSet, FK, Finset.mem_coe]
              refine ⟨?_, fun hw ↦ ⟨⟨w, Or.inr hw⟩, Or.inl ⟨hxu, hw⟩, rfl⟩⟩
              rintro ⟨_, ⟨_, hy⟩ | ⟨_, hx⟩, rfl⟩
              · exact hy
              · exact (hu_not_inU (hxu ▸ hx)).elim
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]
            exact ⟨hinU_pos, hindeg u⟩
          · have hx_inU : x.1 ∈ inU := x.2.resolve_left hxu
            have heq : FK.neighborSet x = {⟨u, Or.inl rfl⟩} := Set.ext fun y ↦
              ⟨fun h ↦ Subtype.ext (h.resolve_left fun ⟨hx', _⟩ ↦ hxu hx').1,
               fun hy ↦ Or.inr ⟨congrArg Subtype.val (Set.mem_singleton_iff.mp hy), hx_inU⟩⟩
            rw [heq, Set.ncard_singleton]; omega
        exact (hasNontrivialPathCover_iff_exists_isAcyclic_degree (H.induce K)).mpr
          ⟨FK, hFK_le, hFK_acyc, hFK_deg⟩
      have hg_Kc : ∀ w : (Kᶜ : Set W), g w.1 ∈ (Kᶜ : Set W) := by
        rintro ⟨w, hw⟩ (hgu | hgin)
        · exact hw (Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgu⟩)))
        · exact hleaf (g w) (Finset.mem_filter.mp hgin).2 w rfl
      let g' : (Kᶜ : Set W) → (Kᶜ : Set W) := fun w ↦ ⟨g w.1, hg_Kc w⟩
      have hcard_lt : Fintype.card (Kᶜ : Set W) < n := by
        classical
        rw [← hcard, (Set.toFinset_card (Kᶜ : Set W)).symm]
        exact Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦
          (Set.mem_toFinset.mp (h (Finset.mem_univ u))) (Or.inl rfl)⟩
      have hKc_cov : (H.induce Kᶜ).HasNontrivialPathCover := by
        classical
        refine ih (Fintype.card (Kᶜ : Set W)) hcard_lt rfl (H.induce Kᶜ) g'
          (fun w ↦ hg w.1) fun y ↦ ?_
        have hinj : Finset.image Subtype.val
            (Finset.univ.filter fun w : (Kᶜ : Set W) ↦ g' w = y) ⊆
              Finset.univ.filter (fun x : W ↦ g x = y.1) := fun x hx ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hw).2⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card hinj).trans (hindeg y.1)
      exact HasNontrivialPathCover.of_induce_compl hK_cov hKc_cov
    · refine hasNontrivialPathCover_of_functional_base hg hindeg fun u hu ↦ ?_
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hu
      push Not at hcase1
      obtain ⟨x, hgx, z, hgz⟩ := hcase1 (g x₀) ⟨x₀, rfl⟩
      exact ⟨x, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hgz⟩, hgx⟩

/-- **Lovász's Nontrivial Path Cover Criterion** (`Set` formulation): a finite simple graph `G`
admits a nontrivial path cover if and only if deleting any vertex subset `S` leaves at most
`2 * S.ncard` isolated vertices. -/
theorem hasNontrivialPathCover_iff_forall_deletedIsolatedCard_le [Finite V] (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔ ∀ S : Set V, G.deletedIsolatedCard S ≤ 2 * S.ncard := by
  classical
  cases nonempty_fintype V
  refine ⟨fun hG S ↦ hG.deletedIsolatedCard_le S, fun hlov ↦ ?_⟩
  obtain ⟨g, hg, hindeg⟩ := exists_adj_map_indegree_le_two hlov
  exact hasNontrivialPathCover_of_forall_adj_indegree_le_two (Fintype.card V) rfl G g hg hindeg

/-- **Lovász's Nontrivial Path Cover Criterion** (`Finset` formulation): a finite simple graph `G`
admits a nontrivial path cover if and only if `G.deletedIsolatedCard (S : Set V) ≤ 2 * S.card` for
every `S : Finset V`. -/
theorem hasNontrivialPathCover_iff_forall_finset_deletedIsolatedCard_le [Finite V]
    (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔
      ∀ S : Finset V, G.deletedIsolatedCard (S : Set V) ≤ 2 * S.card := by
  rw [hasNontrivialPathCover_iff_forall_deletedIsolatedCard_le]
  refine ⟨fun h S ↦ by simpa [Set.ncard_coe_finset] using h (S : Set V), fun h S ↦ ?_⟩
  classical
  have hfin : S.Finite := Set.toFinite S
  simpa [Set.ncard_eq_toFinset_card S hfin] using h hfin.toFinset

end LovaszCriterion

/-! ### 4. Path Graphs, Complete Bipartite Graphs, and Concrete Witnesses -/

section BipartiteAndWitnesses

/-- `pathGraph 1` does not admit a nontrivial path cover. -/
theorem not_hasNontrivialPathCover_pathGraph_one : ¬ (pathGraph 1).HasNontrivialPathCover := by
  intro hcov
  have hle := hcov.deletedIsolatedCard_le ∅
  have heq : {v : Fin 1 | v ∉ (∅ : Set (Fin 1)) ∧ (pathGraph 1).neighborSet v ⊆ ∅} = Set.univ := by
    ext v; fin_cases v; simp
  rw [deletedIsolatedCard_eq_ncard, heq, Set.ncard_univ, Nat.card_fin, Set.ncard_empty] at hle
  omega

/-- Complete characterization of nontrivial path covers on `pathGraph n`: `pathGraph n` admits a
nontrivial path cover if and only if `n = 0` or `2 ≤ n`. -/
theorem hasNontrivialPathCover_pathGraph_iff (n : ℕ) :
    (pathGraph n).HasNontrivialPathCover ↔ n = 0 ∨ 2 ≤ n := by
  rcases n with _ | _ | m
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hasNontrivialPathCover_of_isEmpty _⟩
  · exact ⟨fun h ↦ (not_hasNontrivialPathCover_pathGraph_one h).elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ Or.inr (by omega), fun _ ↦ hasNontrivialPathCover_pathGraph_of_two_le (by omega)⟩

private def completeBipartiteSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (_ | _) (_ | _) <;> simp [and_comm, or_comm]

/-- Deleting the left part `Set.range Sum.inl` from `completeBipartiteGraph (Fin r) (Fin s)` leaves
all `s` vertices on the right isolated. -/
@[simp]
theorem deletedIsolatedCard_completeBipartiteGraph_range_inl (r s : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin s)).deletedIsolatedCard (Set.range Sum.inl) = s := by
  rw [deletedIsolatedCard_eq_ncard]
  have heq : {v : Fin r ⊕ Fin s |
      v ∉ Set.range Sum.inl ∧
        (completeBipartiteGraph (Fin r) (Fin s)).neighborSet v ⊆ Set.range Sum.inl} =
      Set.range Sum.inr := by
    ext (_ | j)
    · simp
    · simp only [Set.mem_ofPred_eq, Set.mem_range, reduceCtorEq, exists_false, not_false_eq_true,
        true_and, exists_apply_eq_apply, iff_true]
      rintro (a | _) hab
      · exact ⟨a, rfl⟩
      · simp at hab
  rw [heq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

/-- Deleting the right part `Set.range Sum.inr` from `completeBipartiteGraph (Fin r) (Fin s)` leaves
all `r` vertices on the left isolated. -/
@[simp]
theorem deletedIsolatedCard_completeBipartiteGraph_range_inr (r s : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin s)).deletedIsolatedCard (Set.range Sum.inr) = r := by
  have hpre : completeBipartiteSwapIso (Fin r) (Fin s) ⁻¹' Set.range Sum.inl = Set.range Sum.inr :=
    by ext (_ | _) <;> simp [completeBipartiteSwapIso]
  rw [← hpre, (completeBipartiteSwapIso (Fin r) (Fin s)).deletedIsolatedCard_preimage,
    deletedIsolatedCard_completeBipartiteGraph_range_inl]

/-- If `2 * r < s`, then `completeBipartiteGraph (Fin r) (Fin s)` does not admit a nontrivial path
cover. -/
theorem not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt {r s : ℕ}
    (h : 2 * r < s) : ¬ (completeBipartiteGraph (Fin r) (Fin s)).HasNontrivialPathCover := by
  intro hcov
  have hle := hcov.deletedIsolatedCard_le (Set.range Sum.inl)
  rw [deletedIsolatedCard_completeBipartiteGraph_range_inl,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
  omega

/-- Symmetric obstruction: if `2 * s < r`, then `completeBipartiteGraph (Fin r) (Fin s)` does not
admit a nontrivial path cover. -/
theorem not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt_left {r s : ℕ}
    (h : 2 * s < r) : ¬ (completeBipartiteGraph (Fin r) (Fin s)).HasNontrivialPathCover :=
  fun hcov ↦ not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt h
    ((completeBipartiteSwapIso (Fin r) (Fin s)).hasNontrivialPathCover_iff.mp hcov)

/-- Whenever `s ≤ 2 * r` and `r ≤ 2 * s`, `completeBipartiteGraph (Fin r) (Fin s)` admits a
nontrivial path cover. -/
theorem hasNontrivialPathCover_completeBipartiteGraph_of_le_two_mul {r s : ℕ}
    (hs : s ≤ 2 * r) (hr : r ≤ 2 * s) :
    (completeBipartiteGraph (Fin r) (Fin s)).HasNontrivialPathCover := by
  rw [hasNontrivialPathCover_iff_forall_deletedIsolatedCard_le]
  intro S
  let G := completeBipartiteGraph (Fin r) (Fin s)
  let A : Set (Fin r) := Sum.inl ⁻¹' S
  let B : Set (Fin s) := Sum.inr ⁻¹' S
  have hS_eq : S = (Sum.inl '' A) ∪ (Sum.inr '' B) := by ext (_ | _) <;> simp [A, B]
  have hdisj_S : Disjoint (Sum.inl '' A) (Sum.inr '' B) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hS_ncard : S.ncard = A.ncard + B.ncard := by
    conv_lhs => rw [hS_eq]
    rw [Set.ncard_union_eq hdisj_S, Set.ncard_image_of_injective A Sum.inl_injective,
      Set.ncard_image_of_injective B Sum.inr_injective]
  let I_L : Set (Fin r ⊕ Fin s) :=
    {x | ∃ i : Fin r, x = .inl i ∧ i ∉ A ∧ G.neighborSet (.inl i) ⊆ S}
  let I_R : Set (Fin r ⊕ Fin s) :=
    {x | ∃ j : Fin s, x = .inr j ∧ j ∉ B ∧ G.neighborSet (.inr j) ⊆ S}
  have hI_eq : {v : Fin r ⊕ Fin s | v ∉ S ∧ G.neighborSet v ⊆ S} = I_L ∪ I_R := by
    ext (_ | _) <;> simp [I_L, I_R, A, B]
  have hdisj_I : Disjoint I_L I_R := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl, _⟩ ⟨_, h, _⟩; cases h
  have hIL_le : I_L.ncard ≤ if B = Set.univ then r - A.ncard else 0 := by
    split_ifs with hB
    · have hsub : I_L ⊆ Sum.inl '' Aᶜ := by rintro _ ⟨i, rfl, hiA, -⟩; exact ⟨i, hiA, rfl⟩
      have hadd := Set.ncard_add_ncard_compl A; rw [Nat.card_fin] at hadd
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
        (Set.ncard_image_of_injective _ Sum.inl_injective)
      omega
    · obtain ⟨j₀, hj₀⟩ := Set.nonempty_compl.mpr hB
      have hIL_empty : I_L = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨i, rfl, -, hsub⟩
        have hadj : G.Adj (.inl i) (.inr j₀) := by simp [G]
        exact hj₀ (hsub hadj)
      rw [hIL_empty, Set.ncard_empty]
  have hIR_le : I_R.ncard ≤ if A = Set.univ then s - B.ncard else 0 := by
    split_ifs with hA
    · have hsub : I_R ⊆ Sum.inr '' Bᶜ := by rintro _ ⟨j, rfl, hjB, -⟩; exact ⟨j, hjB, rfl⟩
      have hadd := Set.ncard_add_ncard_compl B; rw [Nat.card_fin] at hadd
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
        (Set.ncard_image_of_injective _ Sum.inr_injective)
      omega
    · obtain ⟨i₀, hi₀⟩ := Set.nonempty_compl.mpr hA
      have hIR_empty : I_R = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨j, rfl, -, hsub⟩
        have hadj : G.Adj (.inr j) (.inl i₀) := by simp [G]
        exact hi₀ (hsub hadj)
      rw [hIR_empty, Set.ncard_empty]
  rw [deletedIsolatedCard_eq_ncard, hI_eq, Set.ncard_union_eq hdisj_I, hS_ncard]
  by_cases hA : A = Set.univ <;> by_cases hB : B = Set.univ
  · have hAc : A.ncard = r := by rw [hA, Set.ncard_univ, Nat.card_fin]
    have hBc : B.ncard = s := by rw [hB, Set.ncard_univ, Nat.card_fin]
    simp only [hA, hB, ↓reduceIte] at hIL_le hIR_le; omega
  · have hAc : A.ncard = r := by rw [hA, Set.ncard_univ, Nat.card_fin]
    simp only [hA, hB, ↓reduceIte] at hIL_le hIR_le; omega
  · have hBc : B.ncard = s := by rw [hB, Set.ncard_univ, Nat.card_fin]
    simp only [hA, hB, ↓reduceIte] at hIL_le hIR_le; omega
  · simp only [hA, hB, ↓reduceIte] at hIL_le hIR_le; omega

/-- Complete characterization of nontrivial path covers on finite complete bipartite graphs
`completeBipartiteGraph (Fin r) (Fin s)`. -/
theorem hasNontrivialPathCover_completeBipartiteGraph_iff (r s : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin s)).HasNontrivialPathCover ↔
      s ≤ 2 * r ∧ r ≤ 2 * s := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨hs, hr⟩ ↦ hasNontrivialPathCover_completeBipartiteGraph_of_le_two_mul hs hr⟩
  · by_contra hs
    exact not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt (by omega) h
  · by_contra hr
    exact not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt_left (by omega) h

/-- Non-bipartite positive witness: the triangle `K_3` on `Fin 3` admits a nontrivial path cover. -/
theorem hasNontrivialPathCover_top_fin3 : (⊤ : SimpleGraph (Fin 3)).HasNontrivialPathCover :=
  (hasNontrivialPathCover_pathGraph_of_two_le (by decide : 2 ≤ 3)).mono le_top

/-- Negative witness: the edgeless graph on `Fin 2` does not admit a nontrivial path cover. -/
theorem not_hasNontrivialPathCover_bot_fin2 :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasNontrivialPathCover := by
  intro hcov
  have hle := hcov.deletedIsolatedCard_le ∅
  have heq : {v : Fin 2 | v ∉ (∅ : Set (Fin 2)) ∧ (⊥ : SimpleGraph (Fin 2)).neighborSet v ⊆ ∅} =
      Set.univ := by ext v; simp
  rw [deletedIsolatedCard_eq_ncard, heq, Set.ncard_univ, Nat.card_fin, Set.ncard_empty] at hle
  omega

/-- Sharp boundary positive witness: `K_{2, 4}` admits a nontrivial path cover (`4 ≤ 2 * 2`). -/
theorem hasNontrivialPathCover_completeBipartiteGraph_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).HasNontrivialPathCover :=
  hasNontrivialPathCover_completeBipartiteGraph_of_le_two_mul (by decide) (by decide)

/-- Sharp boundary negative witness: `K_{2, 5}` does not admit a nontrivial path cover
(`2 * 2 < 5`). -/
theorem not_hasNontrivialPathCover_completeBipartiteGraph_two_five :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 5)).HasNontrivialPathCover :=
  not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt (by decide)

end BipartiteAndWitnesses

end SimpleGraph
