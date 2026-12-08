/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Asteroidal-Triple-Free Graphs, Dominating Pairs, and Special Domination Structures

This module develops neighbor-avoiding walks (`HasNeighborAvoidingWalk`), their exact bridge to
asteroidal triples (`isAsteroidalTriple_iff_hasNeighborAvoidingWalk`), asteroidal-triple-free graphs
(`IsATFree`), dominating pairs (`IsDominatingPair`), the Corneil–Olariu–Stewart dominating-pair and
dominating-path theorems for finite connected AT-free graphs, and sharp connected domination and
diameter theorems for finite threshold and chain graphs on canonical `SimpleGraph` carriers under
standard Lean axioms:

1. **Neighbor-avoiding walks and AT-free graphs (`def:sg_asteroidal_triple`,
   `prop:sg_atfree_basic`)**:
   - `PaperLib.SimpleGraph.HasNeighborAvoidingWalk`, equivalence with simple paths
     (`PaperLib.SimpleGraph.hasNeighborAvoidingWalk_iff_exists_isPath`), reachability in the
     complement of the closed neighborhood
     (`PaperLib.SimpleGraph.hasNeighborAvoidingWalk_iff_reachable_induce_compl`),
     characterization of `PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple` via three
     cyclic neighbor-avoiding walks
     (`PaperLib.SimpleGraph.isAsteroidalTriple_iff_hasNeighborAvoidingWalk`), and
     `PaperLib.SimpleGraph.IsATFree` with closure under `⊥`, `⊤`, induced embeddings, induced
     subgraphs, and graph isomorphisms.
2. **Complete bipartite families and cycle witnesses (`prop:sg_atfree_bipartite_and_cycles`)**:
   - AT-freeness of `completeBipartiteGraph A B` whenever `Fintype.card A ≤ 2` or
     `Fintype.card B ≤ 2` (in particular `completeBipartiteGraph (Fin 2) (Fin n)`), AT-freeness of
     `cycleGraph 3`, `cycleGraph 4`, and `cycleGraph 5`, the asteroidal triple `(0, 2, 4)` in
     `cycleGraph 6` (`PaperLib.SimpleGraph.not_isATFree_cycleGraph_six`), and separation of AT-free
     graphs from chordal graphs (`PaperLib.SimpleGraph.exists_isATFree_and_not_isChordal`).
3. **Dominating pairs and the Corneil–Olariu–Stewart theorem (`def:sg_dominating_pair`,
   `prop:sg_dominating_pair_basic`, `thm:sg_corneil_olariu_stewart`,
   `cor:sg_atfree_dominating_path`)**:
   - `PaperLib.SimpleGraph.IsDominatingPair`, equivalence with simple-path domination
     (`PaperLib.SimpleGraph.isDominatingPair_iff_forall_isPath`) and reachability plus universal
     absence of neighbor-avoiding walks
     (`PaperLib.SimpleGraph.isDominatingPair_iff_forall_not_hasNeighborAvoidingWalk`), walk-support
     connectivity (`PaperLib.SimpleGraph.Walk.connected_induce_setOf_mem_support`), existence of
     dominating pairs in finite connected AT-free graphs
     (`PaperLib.SimpleGraph.IsATFree.exists_isDominatingPair`), and existence of a dominating
     simple path of length at most `SimpleGraph.diam`
     (`PaperLib.SimpleGraph.IsATFree.exists_dominating_isPath_length_le_diam`,
     `PaperLib.SimpleGraph.IsATFree.dominationNumber_le_diam_add_one`).
4. **Threshold `≤` bridge and connected threshold domination
   (`thm:sg_threshold_le_and_domination`)**:
   - Equivalence of `SimpleGraph.IsThresholdGraph` on finite vertex types with non-strict real
     threshold representations `t ≤ w u + w v`
     (`PaperLib.SimpleGraph.isThresholdGraph_iff_exists_le`), singleton domination by a
     maximum-weight vertex in finite connected threshold graphs
     (`PaperLib.SimpleGraph.IsThresholdGraph.exists_dominating_singleton`), and
     `SimpleGraph.diam ≤ 2` (`PaperLib.SimpleGraph.diam_le_two_of_isDominatingSet_singleton`,
     `PaperLib.SimpleGraph.IsThresholdGraph.diam_le_two`).
5. **Monotone chain orderings and connected chain domination
   (`thm:sg_chain_monotone_and_domination`)**:
   - Equivalence of `SimpleGraph.IsChainGraph` on finite vertex types with bipartite graphs whose
     left part admits an enumeration with monotone open neighborhoods
     (`PaperLib.SimpleGraph.isChainGraph_iff_exists_isBipartiteWith_monotone`), existence of an
     adjacent dominating pair in finite nontrivial connected chain graphs
     (`PaperLib.SimpleGraph.IsChainGraph.exists_dominating_pair_adj`), and `SimpleGraph.diam ≤ 3`
     (`PaperLib.SimpleGraph.diam_le_three_of_adj_of_isDominatingSet_pair`,
     `PaperLib.SimpleGraph.IsChainGraph.diam_le_three`).

## Main declarations

- `PaperLib.SimpleGraph.HasNeighborAvoidingWalk`,
  `PaperLib.SimpleGraph.hasNeighborAvoidingWalk_iff_exists_isPath`,
  `PaperLib.SimpleGraph.isAsteroidalTriple_iff_hasNeighborAvoidingWalk`,
  `PaperLib.SimpleGraph.IsATFree`, `PaperLib.SimpleGraph.Embedding.isATFree`,
  `PaperLib.SimpleGraph.IsATFree.induce`, `PaperLib.SimpleGraph.Iso.isATFree_iff`
- `PaperLib.SimpleGraph.isATFree_completeBipartiteGraph_of_card_le_two`,
  `PaperLib.SimpleGraph.isATFree_completeBipartiteGraph_fin_two`,
  `PaperLib.SimpleGraph.isATFree_cycleGraph_four`,
  `PaperLib.SimpleGraph.isATFree_cycleGraph_five`,
  `PaperLib.SimpleGraph.isAsteroidalTriple_cycleGraph_six`,
  `PaperLib.SimpleGraph.not_isATFree_cycleGraph_six`,
  `PaperLib.SimpleGraph.exists_isATFree_and_not_isChordal`
- `PaperLib.SimpleGraph.IsDominatingPair`, `PaperLib.SimpleGraph.IsDominatingPair.reachable`,
  `PaperLib.SimpleGraph.IsDominatingPair.isDominatingSet`,
  `PaperLib.SimpleGraph.isDominatingPair_iff_forall_isPath`,
  `PaperLib.SimpleGraph.isDominatingPair_iff_forall_not_hasNeighborAvoidingWalk`,
  `PaperLib.SimpleGraph.Walk.connected_induce_setOf_mem_support`,
  `PaperLib.SimpleGraph.IsATFree.exists_isDominatingPair`,
  `PaperLib.SimpleGraph.IsATFree.exists_dominating_isPath_length_le_diam`,
  `PaperLib.SimpleGraph.IsATFree.dominationNumber_le_diam_add_one`
- `PaperLib.SimpleGraph.isThresholdGraph_iff_exists_le`,
  `PaperLib.SimpleGraph.diam_le_two_of_isDominatingSet_singleton`,
  `PaperLib.SimpleGraph.IsThresholdGraph.exists_dominating_singleton`,
  `PaperLib.SimpleGraph.IsThresholdGraph.diam_le_two`,
  `PaperLib.SimpleGraph.IsThresholdGraph.dominationNumber_le_one`,
  `PaperLib.SimpleGraph.IsThresholdGraph.dominationNumber_eq_one`
- `PaperLib.SimpleGraph.isChainGraph_iff_exists_isBipartiteWith_monotone`,
  `PaperLib.SimpleGraph.diam_le_three_of_adj_of_isDominatingSet_pair`,
  `PaperLib.SimpleGraph.IsChainGraph.exists_dominating_pair_adj`,
  `PaperLib.SimpleGraph.IsChainGraph.diam_le_three`,
  `PaperLib.SimpleGraph.IsChainGraph.dominationNumber_le_two`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.Combinatorics.IntervalGraph (IsAsteroidalTriple)

/-! ### 1. Neighbor-Avoiding Walks, Asteroidal Triples, and AT-Free Graphs -/

section AsteroidalTripleBasic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_closedNeighborSet_comm {u v : V} :
    u ∈ G.closedNeighborSet v ↔ v ∈ G.closedNeighborSet u := by
  simp only [mem_closedNeighborSet, eq_comm, adj_comm]

/-- `G` has a **`w`-neighbor-avoiding walk** from `u` to `v` if there exists a walk `p : G.Walk u v`
whose vertex support is disjoint from the closed neighborhood `SimpleGraph.closedNeighborSet`. -/
@[expose]
def HasNeighborAvoidingWalk (G : SimpleGraph V) (u v w : V) : Prop :=
  ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∉ G.closedNeighborSet w

lemma hasNeighborAvoidingWalk_def (G : SimpleGraph V) (u v w : V) :
    HasNeighborAvoidingWalk G u v w =
      (∃ p : G.Walk u v, ∀ z ∈ p.support, z ∉ G.closedNeighborSet w) := rfl

-- `@[simp]` omitted on `hasNeighborAvoidingWalk_iff` because the RHS introduces an existential.
/-- Logical characterization of `PaperLib.SimpleGraph.HasNeighborAvoidingWalk`. -/
@[grind =]
theorem hasNeighborAvoidingWalk_iff {u v w : V} :
    HasNeighborAvoidingWalk G u v w ↔
      ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∉ G.closedNeighborSet w := Iff.rfl

/-- The starting vertex of a `w`-neighbor-avoiding walk lies outside `G.closedNeighborSet w`. -/
theorem HasNeighborAvoidingWalk.left_notMem_closedNeighborSet {u v w : V}
    (h : HasNeighborAvoidingWalk G u v w) : u ∉ G.closedNeighborSet w :=
  let ⟨p, hp⟩ := h; hp u p.start_mem_support

/-- The ending vertex of a `w`-neighbor-avoiding walk lies outside `G.closedNeighborSet w`. -/
theorem HasNeighborAvoidingWalk.right_notMem_closedNeighborSet {u v w : V}
    (h : HasNeighborAvoidingWalk G u v w) : v ∉ G.closedNeighborSet w :=
  let ⟨p, hp⟩ := h; hp v p.end_mem_support

/-- Every vertex outside `G.closedNeighborSet w` has a trivial `w`-neighbor-avoiding walk to
itself. -/
theorem HasNeighborAvoidingWalk.refl {u w : V} (hu : u ∉ G.closedNeighborSet w) :
    HasNeighborAvoidingWalk G u u w :=
  ⟨.nil, fun _ hz ↦ (List.mem_singleton.mp hz) ▸ hu⟩

/-- Reversing a `w`-neighbor-avoiding walk from `u` to `v` yields one from `v` to `u`. -/
@[symm]
theorem HasNeighborAvoidingWalk.symm {u v w : V} (h : HasNeighborAvoidingWalk G u v w) :
    HasNeighborAvoidingWalk G v u w := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz ↦ hp z (by simpa using hz)⟩

/-- Symmetry equivalence for `PaperLib.SimpleGraph.HasNeighborAvoidingWalk` in its first two
arguments. -/
theorem hasNeighborAvoidingWalk_comm {u v w : V} :
    HasNeighborAvoidingWalk G u v w ↔ HasNeighborAvoidingWalk G v u w :=
  ⟨.symm, .symm⟩

/-- Concatenating `w`-neighbor-avoiding walks from `u` to `v` and from `v` to `y` yields one from
`u` to `y`. -/
theorem HasNeighborAvoidingWalk.trans {u v y w : V} (h₁ : HasNeighborAvoidingWalk G u v w)
    (h₂ : HasNeighborAvoidingWalk G v y w) : HasNeighborAvoidingWalk G u y w := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, fun z hz ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hz
  exact hz.elim (hp z) fun hzt ↦ hq z (List.mem_of_mem_tail hzt)

/-- `G` has a `w`-neighbor-avoiding walk from `u` to `v` if and only if it has a simple path from
`u` to `v` avoiding `G.closedNeighborSet w`. -/
theorem hasNeighborAvoidingWalk_iff_exists_isPath {u v w : V} :
    HasNeighborAvoidingWalk G u v w ↔
      ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∉ G.closedNeighborSet w := by
  classical
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.toPath, p.toPath.isPath, fun z hz ↦
    hp z (p.support_toPath_subset_support hz)⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩

/-- `G` has a `w`-neighbor-avoiding walk from `u` to `v` if and only if `u` and `v` lie outside
`G.closedNeighborSet w` and are reachable in `G.induce (G.closedNeighborSet w)ᶜ`. -/
theorem hasNeighborAvoidingWalk_iff_reachable_induce_compl {u v w : V} :
    HasNeighborAvoidingWalk G u v w ↔
      ∃ (hu : u ∉ G.closedNeighborSet w) (hv : v ∉ G.closedNeighborSet w),
        (G.induce (G.closedNeighborSet w)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun h ↦ ⟨h.left_notMem_closedNeighborSet, h.right_notMem_closedNeighborSet, ?_⟩, ?_⟩
  · obtain ⟨p, hp⟩ := h
    exact ⟨p.induce (G.closedNeighborSet w)ᶜ hp⟩
  · rintro ⟨_, _, ⟨q⟩⟩
    have push {a b : ↑(G.closedNeighborSet w)ᶜ}
        (r : (G.induce (G.closedNeighborSet w)ᶜ).Walk a b) :
        HasNeighborAvoidingWalk G a.1 b.1 w := by
      induction r with
      | @nil a => exact .refl a.2
      | @cons a c _ hadj _ ih =>
        exact HasNeighborAvoidingWalk.trans ⟨(induce_adj.mp hadj).toWalk, fun z hz ↦ by
          simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz
          exact hz.elim (· ▸ a.2) (· ▸ c.2)⟩ ih
    exact push q

/-- Induced graph embeddings push forward `w`-neighbor-avoiding walks. -/
theorem HasNeighborAvoidingWalk.map_embedding (f : G ↪g H) {u v w : V}
    (h : HasNeighborAvoidingWalk G u v w) :
    HasNeighborAvoidingWalk H (f u) (f v) (f w) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map f.toHom, fun z hz hzw ↦ ?_⟩
  simp only [Walk.support_map, List.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  refine hp a ha ?_
  rw [mem_closedNeighborSet] at hzw ⊢
  exact hzw.imp (fun hfw ↦ f.injective hfw) (fun hadj ↦ f.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasNeighborAvoidingWalk`. -/
theorem Iso.hasNeighborAvoidingWalk_iff (e : G ≃g H) {u v w : V} :
    HasNeighborAvoidingWalk H (e u) (e v) (e w) ↔ HasNeighborAvoidingWalk G u v w :=
  ⟨fun h ↦ by simpa using h.map_embedding e.symm.toEmbedding,
    fun h ↦ h.map_embedding e.toEmbedding⟩

private lemma hasNeighborAvoidingWalk_of_forall_not_adj {u v w : V} (huw : u ≠ w)
    {p : G.Walk u v} (hp : ∀ a ∈ p.support, ¬ G.Adj a w) :
    HasNeighborAvoidingWalk G u v w := by
  refine ⟨p, fun a ha haw ↦ ?_⟩
  rcases (G.mem_closedNeighborSet w a).mp haw with haw_eq | hadj
  · induction p with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at ha
      exact huw (ha.symm.trans haw_eq)
    | @cons u u' v hadj_uu' q ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact huw haw_eq
      · by_cases hu'w : u' = w
        · exact hp u List.mem_cons_self (hu'w ▸ hadj_uu')
        · exact ih hu'w (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)) ha'
  · exact hp a ha hadj.symm

/-- An ordered triple `(x, y, z)` is an asteroidal triple of `G` if and only if each pair of
vertices in the triple is joined by a walk avoiding the closed neighborhood of the third. -/
theorem isAsteroidalTriple_iff_hasNeighborAvoidingWalk {x y z : V} :
    IsAsteroidalTriple G x y z ↔
      HasNeighborAvoidingWalk G x y z ∧ HasNeighborAvoidingWalk G y z x ∧
        HasNeighborAvoidingWalk G z x y := by
  rw [PaperLib.Combinatorics.IntervalGraph.isAsteroidalTriple_iff]
  refine ⟨fun ⟨hxy, hxz, _, _, _, _, ⟨pxy, hpxy⟩, ⟨pxz, hpxz⟩, ⟨pyz, hpyz⟩⟩ ↦
    ⟨hasNeighborAvoidingWalk_of_forall_not_adj hxz hpxy,
      hasNeighborAvoidingWalk_of_forall_not_adj hxy.symm hpyz,
      (hasNeighborAvoidingWalk_of_forall_not_adj hxy hpxz).symm⟩, ?_⟩
  rintro ⟨hxy_z, hyz_x, hzx_y⟩
  have hyx_not := hyz_x.left_notMem_closedNeighborSet
  have hzx_not := hyz_x.right_notMem_closedNeighborSet
  have hyz_not := hxy_z.right_notMem_closedNeighborSet
  obtain ⟨pxy, hpxy⟩ := hxy_z
  obtain ⟨pxz, hpxz⟩ := hzx_y.symm
  obtain ⟨pyz, hpyz⟩ := hyz_x
  refine ⟨fun h ↦ hyx_not (h ▸ G.self_mem_closedNeighborSet x),
    fun h ↦ hzx_not (h ▸ G.self_mem_closedNeighborSet x),
    fun h ↦ hyz_not (h.symm ▸ G.self_mem_closedNeighborSet z),
    fun h ↦ hyx_not ((G.mem_closedNeighborSet x y).mpr (.inr h)),
    fun h ↦ hzx_not ((G.mem_closedNeighborSet x z).mpr (.inr h)),
    fun h ↦ hyz_not ((G.mem_closedNeighborSet z y).mpr (.inr h.symm)),
    ⟨pxy, fun a ha hadj ↦ hpxy a ha ((G.mem_closedNeighborSet z a).mpr (.inr hadj.symm))⟩,
    ⟨pxz, fun a ha hadj ↦ hpxz a ha ((G.mem_closedNeighborSet y a).mpr (.inr hadj.symm))⟩,
    ⟨pyz, fun a ha hadj ↦ hpyz a ha ((G.mem_closedNeighborSet x a).mpr (.inr hadj.symm))⟩⟩

/-- Every asteroidal triple `(x, y, z)` forms an independent set `{x, y, z}` in `G`. -/
theorem IsAsteroidalTriple.isIndepSet_triple {x y z : V} (h : IsAsteroidalTriple G x y z) :
    G.IsIndepSet {x, y, z} := by
  rcases h with ⟨_, _, _, hnxy, hnxz, hnyz, -⟩
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [absurd rfl hab, hnxy, hnxz, (hnxy ·.symm), absurd rfl hab, hnyz,
    (hnxz ·.symm), (hnyz ·.symm), absurd rfl hab]

/-- A simple graph `G` is **asteroidal-triple-free** (**AT-free**) if no triple `(x, y, z)` of
vertices is an asteroidal triple of `G`. -/
@[expose]
def IsATFree (G : SimpleGraph V) : Prop :=
  ∀ x y z : V, ¬ IsAsteroidalTriple G x y z

lemma isATFree_def (G : SimpleGraph V) :
    IsATFree G = ∀ x y z : V, ¬ IsAsteroidalTriple G x y z := rfl

-- `@[simp]` omitted on `isATFree_iff` so `isATFree_bot` and `isATFree_top` stay in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.IsATFree`. -/
@[grind =]
theorem isATFree_iff : IsATFree G ↔ ∀ x y z : V, ¬ IsAsteroidalTriple G x y z := Iff.rfl

/-- The edgeless graph `⊥` on any vertex type is AT-free. -/
@[simp]
theorem isATFree_bot : IsATFree (⊥ : SimpleGraph V) := by
  rintro x y _ ⟨hxy, -, -, -, -, -, ⟨p, -⟩, -⟩
  cases p with
  | nil => exact hxy rfl
  | cons hadj _ => exact hadj

/-- The complete graph `⊤` on any vertex type is AT-free. -/
@[simp]
theorem isATFree_top : IsATFree (⊤ : SimpleGraph V) := by
  rintro x y _ ⟨hxy, -, -, hnxy, -⟩
  exact hnxy ((top_adj x y).mpr hxy)

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves
`PaperLib.SimpleGraph.IsATFree`. -/
theorem Embedding.isATFree (f : G ↪g H) (hH : IsATFree H) : IsATFree G :=
  fun x y z h ↦
    hH (f x) (f y) (f z) (PaperLib.Combinatorics.IntervalGraph.Embedding.isAsteroidalTriple f h)

/-- AT-freeness is hereditary: every induced subgraph `G.induce S` of an AT-free graph is
AT-free. -/
theorem IsATFree.induce (hG : IsATFree G) (S : Set V) : IsATFree (G.induce S) :=
  Embedding.isATFree (Embedding.induce S) hG

/-- AT-freeness is invariant under graph isomorphism. -/
theorem Iso.isATFree_iff (e : G ≃g H) : IsATFree G ↔ IsATFree H :=
  ⟨Embedding.isATFree e.symm.toEmbedding, Embedding.isATFree e.toEmbedding⟩

end AsteroidalTripleBasic

/-! ### 2. Complete Bipartite Families and Cycle Witnesses -/

section FamiliesAndWitnesses

/-- Any complete bipartite graph `completeBipartiteGraph A B` whose left part has cardinality at
most `2` (and arbitrary right part `B`) is AT-free. -/
theorem isATFree_completeBipartiteGraph_of_card_le_two {A B : Type*} [Fintype A]
    (hA : Fintype.card A ≤ 2) : IsATFree (completeBipartiteGraph A B) := by
  intro x y z hat
  obtain ⟨⟨p, hp⟩, -⟩ := isAsteroidalTriple_iff_hasNeighborAvoidingWalk.mp hat
  rcases hat with ⟨hxy, hxz, hyz, hnxy, hnxz, hnyz, -⟩
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃
  · have ha12 : a₁ ≠ a₂ := fun h ↦ hxy (congrArg Sum.inl h)
    have ha23 : a₂ ≠ a₃ := fun h ↦ hyz (congrArg Sum.inl h)
    have ha13 : a₁ ≠ a₃ := fun h ↦ hxz (congrArg Sum.inl h)
    let f : Fin 3 → A := ![a₁, a₂, a₃]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, ha12, ha12.symm, ha23, ha23.symm, ha13, ha13.symm]
        at hij ⊢
    have hcard : 3 ≤ Fintype.card A := by
      simpa using Fintype.card_le_of_injective f hinj
    omega
  · exact hnxz (by simp)
  · exact hnxy (by simp)
  · exact hnxy (by simp)
  · exact hnxy (by simp)
  · exact hnyz (by simp)
  · exact hnxz (by simp)
  · cases p with
    | nil => exact hxy rfl
    | @cons _ u _ hadj q =>
      rcases u with a | b
      · exact hp (.inl a) (List.mem_cons_of_mem _ q.start_mem_support)
          ((mem_closedNeighborSet _ _ _).mpr (.inr (by simp)))
      · simp at hadj

/-- Any complete bipartite graph `completeBipartiteGraph A B` whose right part has cardinality at
most `2` (and arbitrary left part `A`) is AT-free. -/
theorem isATFree_completeBipartiteGraph_of_card_right_le_two {A B : Type*} [Fintype B]
    (hB : Fintype.card B ≤ 2) : IsATFree (completeBipartiteGraph A B) := by
  let e : completeBipartiteGraph A B ≃g completeBipartiteGraph B A :=
    { toEquiv := Equiv.sumComm A B
      map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp }
  exact (Iso.isATFree_iff e).mpr (isATFree_completeBipartiteGraph_of_card_le_two hB)

/-- Every complete bipartite graph $K_{2, n}$ (`completeBipartiteGraph (Fin 2) (Fin n)`) is
AT-free. -/
theorem isATFree_completeBipartiteGraph_fin_two (n : ℕ) :
    IsATFree (completeBipartiteGraph (Fin 2) (Fin n)) :=
  isATFree_completeBipartiteGraph_of_card_le_two (by simp)

/-- The `3`-cycle `cycleGraph 3` is AT-free. -/
theorem isATFree_cycleGraph_three : IsATFree (cycleGraph 3) := by
  rintro x y z ⟨hxy, hxz, hyz, hnxy, hnxz, hnyz, -⟩
  revert hxy hxz hyz hnxy hnxz hnyz x y z
  decide

/-- The `4`-cycle `cycleGraph 4` is AT-free. -/
theorem isATFree_cycleGraph_four : IsATFree (cycleGraph 4) := by
  rintro x y z ⟨hxy, hxz, hyz, hnxy, hnxz, hnyz, -⟩
  revert hxy hxz hyz hnxy hnxz hnyz x y z
  decide

/-- The `5`-cycle `cycleGraph 5` is AT-free. -/
theorem isATFree_cycleGraph_five : IsATFree (cycleGraph 5) := by
  rintro x y z ⟨hxy, hxz, hyz, hnxy, hnxz, hnyz, -⟩
  revert hxy hxz hyz hnxy hnxz hnyz x y z
  decide

/-- In `cycleGraph 6`, the vertices `(0, 2, 4)` form an asteroidal triple. -/
theorem isAsteroidalTriple_cycleGraph_six :
    IsAsteroidalTriple (cycleGraph 6) 0 2 4 := by
  have h01 : (cycleGraph 6).Adj 0 1 := by decide
  have h12 : (cycleGraph 6).Adj 1 2 := by decide
  have h23 : (cycleGraph 6).Adj 2 3 := by decide
  have h34 : (cycleGraph 6).Adj 3 4 := by decide
  have h45 : (cycleGraph 6).Adj 4 5 := by decide
  have h50 : (cycleGraph 6).Adj 5 0 := by decide
  rw [isAsteroidalTriple_iff_hasNeighborAvoidingWalk]
  refine ⟨⟨.cons h01 (.cons h12 .nil), ?_⟩,
    ⟨.cons h23 (.cons h34 .nil), ?_⟩,
    ⟨.cons h45 (.cons h50 .nil), ?_⟩⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      mem_closedNeighborSet] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> decide
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      mem_closedNeighborSet] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> decide
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      mem_closedNeighborSet] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> decide

/-- The `6`-cycle `cycleGraph 6` is not AT-free. -/
theorem not_isATFree_cycleGraph_six : ¬ IsATFree (cycleGraph 6) :=
  fun h ↦ h 0 2 4 isAsteroidalTriple_cycleGraph_six

/-- Concrete separation witness on `Fin 4`: `cycleGraph 4` is AT-free yet not chordal, showing that
`PaperLib.SimpleGraph.IsATFree` does not imply `SimpleGraph.IsChordal`. -/
theorem exists_isATFree_and_not_isChordal :
    ∃ G : SimpleGraph (Fin 4), IsATFree G ∧ ¬ G.IsChordal :=
  ⟨cycleGraph 4, isATFree_cycleGraph_four, not_isChordal_cycleGraph_four⟩

end FamiliesAndWitnesses

/-! ### 3. Dominating Pairs and the Corneil–Olariu–Stewart Theorem -/

section DominatingPairs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An ordered pair of (not necessarily distinct) vertices `(x, y)` is a **dominating pair** of `G`
if `x` and `y` are reachable in `G` and for every walk `p : G.Walk x y`, the vertex set
`{z : V | z ∈ p.support}` dominates `G`. -/
@[expose]
def IsDominatingPair (G : SimpleGraph V) (x y : V) : Prop :=
  G.Reachable x y ∧ ∀ p : G.Walk x y, G.IsDominatingSet {z : V | z ∈ p.support}

lemma isDominatingPair_def (G : SimpleGraph V) (x y : V) :
    IsDominatingPair G x y =
      (G.Reachable x y ∧ ∀ p : G.Walk x y, G.IsDominatingSet {z : V | z ∈ p.support}) := rfl

-- `@[simp]` omitted on `isDominatingPair_iff` because the RHS introduces a universal quantifier
-- and a conjunction.
/-- Logical characterization of `PaperLib.SimpleGraph.IsDominatingPair`. -/
@[grind =]
theorem isDominatingPair_iff {x y : V} :
    IsDominatingPair G x y ↔
      G.Reachable x y ∧ ∀ p : G.Walk x y, G.IsDominatingSet {z : V | z ∈ p.support} := Iff.rfl

/-- Endpoints of a dominating pair are reachable from each other in `G`. -/
theorem IsDominatingPair.reachable {x y : V} (h : IsDominatingPair G x y) : G.Reachable x y := h.1

/-- The vertex support of every walk between the endpoints of a dominating pair dominates `G`. -/
theorem IsDominatingPair.isDominatingSet {x y : V} (h : IsDominatingPair G x y) (p : G.Walk x y) :
    G.IsDominatingSet {z : V | z ∈ p.support} := h.2 p

/-- Symmetry of `PaperLib.SimpleGraph.IsDominatingPair` in its two endpoints. -/
@[symm]
theorem IsDominatingPair.symm {x y : V} (h : IsDominatingPair G x y) :
    IsDominatingPair G y x := by
  refine ⟨h.1.symm, fun p ↦ ?_⟩
  have hrev : {z : V | z ∈ p.reverse.support} = {z : V | z ∈ p.support} := by ext; simp
  exact hrev ▸ h.2 p.reverse

/-- Endpoint swap equivalence for `PaperLib.SimpleGraph.IsDominatingPair`. -/
theorem isDominatingPair_comm {x y : V} :
    IsDominatingPair G x y ↔ IsDominatingPair G y x :=
  ⟨.symm, .symm⟩

/-- `(x, y)` is a dominating pair of `G` if and only if `x` and `y` are reachable in `G` and the
vertex set of every simple path from `x` to `y` dominates `G`. -/
theorem isDominatingPair_iff_forall_isPath {x y : V} :
    IsDominatingPair G x y ↔
      G.Reachable x y ∧
        ∀ p : G.Walk x y, p.IsPath → G.IsDominatingSet {z : V | z ∈ p.support} := by
  classical
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun p _ ↦ h p⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun p ↦ ?_⟩⟩
  exact (h p.toPath p.toPath.isPath).mono fun _ hz ↦ p.support_toPath_subset_support hz

private lemma isDominatingSet_iff_forall_exists_mem_closedNeighborSet {S : Set V} :
    G.IsDominatingSet S ↔ ∀ w : V, ∃ z ∈ S, z ∈ G.closedNeighborSet w := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
  refine forall_congr' fun w ↦ ?_
  rw [mem_setClosedNeighborSet]
  refine ⟨fun h ↦ ?_, fun ⟨z, hzS, hzw⟩ ↦ ?_⟩
  · rcases h with hwS | ⟨z, hzS, hadj⟩
    · exact ⟨w, hwS, self_mem_closedNeighborSet G w⟩
    · exact ⟨z, hzS, (mem_closedNeighborSet G w z).mpr (.inr hadj.symm)⟩
  · rcases (mem_closedNeighborSet G w z).mp hzw with rfl | hadj
    · exact .inl hzS
    · exact .inr ⟨z, hzS, hadj.symm⟩

/-- `(x, y)` is a dominating pair of `G` if and only if `x` and `y` are reachable in `G` and no
vertex `w : V` admits a `w`-neighbor-avoiding walk from `x` to `y` in `G`. -/
theorem isDominatingPair_iff_forall_not_hasNeighborAvoidingWalk {x y : V} :
    IsDominatingPair G x y ↔
      G.Reachable x y ∧ ∀ w : V, ¬ HasNeighborAvoidingWalk G x y w := by
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun w ⟨p, hp⟩ ↦ ?_⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun p ↦ ?_⟩⟩
  · obtain ⟨z, hz, hzw⟩ := isDominatingSet_iff_forall_exists_mem_closedNeighborSet.mp (h p) w
    exact hp z hz hzw
  · refine isDominatingSet_iff_forall_exists_mem_closedNeighborSet.mpr fun w ↦ ?_
    by_contra! hnw
    exact h w ⟨p, hnw⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsDominatingPair`. -/
theorem Iso.isDominatingPair_iff (e : G ≃g H) {x y : V} :
    IsDominatingPair H (e x) (e y) ↔ IsDominatingPair G x y := by
  simp only [isDominatingPair_iff_forall_not_hasNeighborAvoidingWalk, e.reachable_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h w hw ↦ h (e w) ((Iso.hasNeighborAvoidingWalk_iff e).mpr hw),
      fun h w hw ↦ h (e.symm w) ?_⟩
  simpa using (Iso.hasNeighborAvoidingWalk_iff e.symm).mpr hw

/-- For every walk `p : G.Walk x y`, the subgraph `G.induce {z : V | z ∈ p.support}` induced by the
vertices visited along `p` is connected. -/
theorem Walk.connected_induce_setOf_mem_support {x y : V} (p : G.Walk x y) :
    (G.induce {z : V | z ∈ p.support}).Connected := by
  classical
  let S : Set V := {z : V | z ∈ p.support}
  let x₀ : S := ⟨x, p.start_mem_support⟩
  let y₀ : S := ⟨y, p.end_mem_support⟩
  let pS : (G.induce S).Walk x₀ y₀ := p.induce S fun _ hz ↦ hz
  have hreach_x₀ (u : S) : (G.induce S).Reachable x₀ u := by
    have hu : u ∈ pS.support := by
      simp only [pS, Walk.support_induce, List.mem_attachWith]
      exact u.2
    exact ⟨pS.takeUntil u hu⟩
  have : Nonempty S := ⟨x₀⟩
  exact ⟨fun u v ↦ (hreach_x₀ u).symm.trans (hreach_x₀ v)⟩

example : ¬ IsDominatingPair (⊥ : SimpleGraph (Fin 2)) 0 1 :=
  fun h ↦ by
    rcases h.reachable with ⟨p⟩
    cases p with
    | cons hadj _ => exact hadj

example : IsDominatingPair (⊤ : SimpleGraph (Fin 2)) 0 1 := by
  refine ⟨⟨Adj.toWalk (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)⟩, fun p ↦ ?_⟩
  rw [isDominatingSet_iff]
  intro w
  fin_cases w
  · exact Or.inl p.start_mem_support
  · exact Or.inl p.end_mem_support

end DominatingPairs

section CorneilOlariuStewart

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def nonNeighborComp [Fintype V] (G : SimpleGraph V) (v u : V) :
    Finset V := by
  classical exact Finset.univ.filter fun z ↦ HasNeighborAvoidingWalk G u z v

private lemma mem_nonNeighborComp [Fintype V] {v u z : V} :
    z ∈ nonNeighborComp G v u ↔ HasNeighborAvoidingWalk G u z v := by
  classical simp [nonNeighborComp]

private lemma self_mem_nonNeighborComp [Fintype V] {v u : V} (hu : u ∉ G.closedNeighborSet v) :
    u ∈ nonNeighborComp G v u :=
  mem_nonNeighborComp.mpr (.refl hu)

private lemma notMem_closedNeighborSet_of_mem_nonNeighborComp [Fintype V] {v u z : V}
    (hz : z ∈ nonNeighborComp G v u) : z ∉ G.closedNeighborSet v :=
  (mem_nonNeighborComp.mp hz).right_notMem_closedNeighborSet

private lemma self_notMem_nonNeighborComp [Fintype V] (v u : V) : v ∉ nonNeighborComp G v u :=
  fun hv ↦ notMem_closedNeighborSet_of_mem_nonNeighborComp hv (G.self_mem_closedNeighborSet v)

private lemma nonNeighborComp_eq_of_mem [Fintype V] {v u z : V}
    (hz : z ∈ nonNeighborComp G v u) : nonNeighborComp G v z = nonNeighborComp G v u := by
  have huz : HasNeighborAvoidingWalk G u z v := mem_nonNeighborComp.mp hz
  ext a
  simp only [mem_nonNeighborComp]
  exact ⟨huz.trans, huz.symm.trans⟩

private lemma nonNeighborComp_subset_of_notMem [Fintype V] {v u w : V}
    (hwv : w ∉ G.closedNeighborSet v) (hwComp : w ∉ nonNeighborComp G v u) :
    nonNeighborComp G v u ⊆ nonNeighborComp G w u := by
  classical
  intro b hb
  obtain ⟨q, hq⟩ := mem_nonNeighborComp.mp hb
  refine mem_nonNeighborComp.mpr ⟨q, fun t ht htw ↦ hwComp (mem_nonNeighborComp.mpr ?_)⟩
  have hpref : ∀ s ∈ (q.takeUntil t ht).support, s ∉ G.closedNeighborSet v :=
    fun s hs ↦ hq s (q.support_takeUntil_subset_support ht hs)
  rcases (G.mem_closedNeighborSet w t).mp htw with rfl | hadj
  · exact ⟨q.takeUntil t ht, hpref⟩
  · refine ⟨(q.takeUntil t ht).concat hadj.symm, fun s hs ↦ ?_⟩
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hpref s hs
    · exact hwv

/-- **Corneil–Olariu–Stewart Dominating-Pair Theorem (1997)**: every finite connected AT-free
simple graph possesses a dominating pair `(x, y)`. -/
theorem IsATFree.exists_isDominatingPair [Finite V] (hG : G.Connected) (hAT : IsATFree G) :
    ∃ x y : V, IsDominatingPair G x y := by
  cases nonempty_fintype V
  classical
  have hneV : Nonempty V := hG.nonempty
  by_cases huniv : ∃ v : V, G.closedNeighborSet v = Set.univ
  · obtain ⟨v, hv⟩ := huniv
    refine ⟨v, v, Reachable.refl v, fun p ↦ ?_⟩
    have hvdom : G.IsDominatingSet {v} := by
      rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, setClosedNeighborSet_singleton]
      exact hv
    exact hvdom.mono (Set.singleton_subset_iff.mpr p.start_mem_support)
  · push Not at huniv
    let P : Finset (V × V) := Finset.univ.filter fun vu ↦ vu.2 ∉ G.closedNeighborSet vu.1
    have hP_ne : P.Nonempty := by
      obtain ⟨v₀⟩ := hneV
      have hex_u : ∃ u₀, u₀ ∉ G.closedNeighborSet v₀ := by
        by_contra! hall
        exact huniv v₀ (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨u₀, hu₀⟩ := hex_u
      exact ⟨(v₀, u₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
    -- Step 1: pick `(x, u₀) ∈ P` maximizing `(nonNeighborComp G x u₀).card`.
    obtain ⟨⟨x, u₀⟩, hxP, hmax1⟩ :=
      Finset.exists_max_image P (fun vu ↦ (nonNeighborComp G vu.1 vu.2).card) hP_ne
    have hu₀ : u₀ ∉ G.closedNeighborSet x := (Finset.mem_filter.mp hxP).2
    let B : Finset V := nonNeighborComp G x u₀
    have hB_ne : B.Nonempty := ⟨u₀, self_mem_nonNeighborComp hu₀⟩
    -- Step 2: pick `y ∈ B` maximizing `(nonNeighborComp G y x).card`.
    obtain ⟨y, hyB, hmax2⟩ :=
      Finset.exists_max_image B (fun b ↦ (nonNeighborComp G b x).card) hB_ne
    let C : Finset V := nonNeighborComp G y x
    have hB_eq : B = nonNeighborComp G x y := (nonNeighborComp_eq_of_mem hyB).symm
    -- Step 3: verify `(x, y)` is a dominating pair.
    refine ⟨x, y, isDominatingPair_iff_forall_not_hasNeighborAvoidingWalk.mpr
      ⟨hG x y, fun w hxyw ↦ ?_⟩⟩
    have hxw : x ∉ G.closedNeighborSet w := hxyw.left_notMem_closedNeighborSet
    have hyw : y ∉ G.closedNeighborSet w := hxyw.right_notMem_closedNeighborSet
    have hwx : w ∉ G.closedNeighborSet x := mt mem_closedNeighborSet_comm.mp hxw
    have hwy : w ∉ G.closedNeighborSet y := mt mem_closedNeighborSet_comm.mp hyw
    let D : Finset V := nonNeighborComp G w x
    have hyD : y ∈ D := mem_nonNeighborComp.mpr hxyw
    have hxD : x ∈ D := self_mem_nonNeighborComp hxw
    have hD_eq : D = nonNeighborComp G w y := (nonNeighborComp_eq_of_mem hyD).symm
    by_cases hwB : w ∈ B
    · have hwC : w ∉ C := fun hwC ↦ hAT x y w (isAsteroidalTriple_iff_hasNeighborAvoidingWalk.mpr
        ⟨hxyw, mem_nonNeighborComp.mp (hB_eq ▸ hwB), (mem_nonNeighborComp.mp hwC).symm⟩)
      have hCD : C ⊆ D := nonNeighborComp_subset_of_notMem hwy hwC
      have hC_lt_D : C.card < D.card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset hCD |>.mpr ⟨y, hyD, self_notMem_nonNeighborComp y x⟩)
      have hD_le_C : D.card ≤ C.card := hmax2 w hwB
      omega
    · have hwxy : w ∉ nonNeighborComp G x y := hB_eq ▸ hwB
      have hBD : B ⊆ D := hB_eq.trans_subset (hD_eq ▸ nonNeighborComp_subset_of_notMem hwx hwxy)
      have hB_lt_D : B.card < D.card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset hBD |>.mpr
          ⟨x, hxD, hB_eq ▸ self_notMem_nonNeighborComp x y⟩)
      have hwyP : (w, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw⟩
      have hD_le_B : D.card ≤ B.card := hD_eq.symm ▸ hmax1 (w, y) hwyP
      omega

/-- **Corneil–Olariu–Stewart Dominating-Path Corollary**: every finite connected AT-free simple
graph admits vertices `x, y : V` and a simple path `p : G.Walk x y` whose vertex set dominates `G`,
induces a connected subgraph of `G`, and satisfies `p.length ≤ G.diam`. -/
theorem IsATFree.exists_dominating_isPath_length_le_diam [Finite V] (hG : G.Connected)
    (hAT : IsATFree G) :
    ∃ (x y : V) (p : G.Walk x y),
      p.IsPath ∧ G.IsDominatingSet {z : V | z ∈ p.support} ∧
        (G.induce {z : V | z ∈ p.support}).Connected ∧ p.length ≤ G.diam := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨x, y, hxy⟩ := hAT.exists_isDominatingPair hG
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x y
  let p : G.Walk x y := q.bypass
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  refine ⟨x, y, p, q.bypass_isPath, hxy.2 p, Walk.connected_induce_setOf_mem_support p, ?_⟩
  exact q.length_bypass_le_length.trans (hq.trans_le (G.dist_le_diam hediam))

/-- Every finite connected AT-free graph satisfies `G.dominationNumber ≤ G.diam + 1`. -/
theorem IsATFree.dominationNumber_le_diam_add_one [Fintype V] (hG : G.Connected)
    (hAT : IsATFree G) : G.dominationNumber ≤ G.diam + 1 := by
  classical
  obtain ⟨_, _, p, hp, hdom, _, hlen⟩ := hAT.exists_dominating_isPath_length_le_diam hG
  let S : Finset V := p.support.toFinset
  have hS : (S : Set V) = {z : V | z ∈ p.support} := by ext; simp [S]
  have hcard : S.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  exact (G.dominationNumber_le_of_isDominatingSet (hS ▸ hdom)).trans (hcard ▸ Nat.add_le_add_right
    hlen 1)

end CorneilOlariuStewart

/-! ### 4. Threshold `≤` Bridge and Connected Threshold Domination -/

section ThresholdDomination

variable {V : Type*} {G : SimpleGraph V}

/-- On a finite vertex type, `G` is a threshold graph (`t < w u + w v`) if and only if there exist
real vertex weights `w : V → ℝ` and a real threshold `t : ℝ` such that distinct vertices `u ≠ v`
satisfy `G.Adj u v ↔ t ≤ w u + w v`. -/
theorem isThresholdGraph_iff_exists_le [Finite V] :
    G.IsThresholdGraph ↔
      ∃ (w : V → ℝ) (t : ℝ), ∀ u v : V, u ≠ v → (G.Adj u v ↔ t ≤ w u + w v) := by
  cases nonempty_fintype V
  classical
  refine ⟨fun hG ↦ ?_, fun ⟨w, t, hwt⟩ ↦ ?_⟩
  · obtain ⟨w, t, hGeq⟩ := isThresholdGraph_iff.mp hG
    let P : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ t < w p.1 + w p.2
    let S : Finset ℝ := P.image fun p ↦ w p.1 + w p.2
    by_cases hS : S.Nonempty
    · refine ⟨w, S.min' hS, fun u v huv ↦ ?_⟩
      obtain ⟨⟨a, b⟩, habP, hab_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      have hab_lt : t < w a + w b := (Finset.mem_filter.mp habP).2.2
      rw [hGeq, weightedThresholdGraph_adj, and_iff_right huv]
      refine ⟨fun hlt ↦ Finset.min'_le S (w u + w v) (Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩, rfl⟩),
        fun hle ↦ by linarith⟩
    · refine ⟨w, t + 1, fun u v huv ↦ ?_⟩
      have hnotP : (u, v) ∉ P := fun hmem ↦ hS ⟨w u + w v, Finset.mem_image_of_mem _ hmem⟩
      have hle : w u + w v ≤ t := by
        simpa [P, huv] using hnotP
      rw [hGeq, weightedThresholdGraph_adj]
      exact ⟨fun ⟨_, hlt⟩ ↦ by linarith, fun hge ↦ by linarith⟩
  · let Q : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ w p.1 + w p.2 < t
    let T : Finset ℝ := Q.image fun p ↦ w p.1 + w p.2
    rw [isThresholdGraph_iff]
    by_cases hT : T.Nonempty
    · refine ⟨w, (T.max' hT + t) / 2, ?_⟩
      obtain ⟨⟨a, b⟩, habQ, hab_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
      have hab_lt : w a + w b < t := (Finset.mem_filter.mp habQ).2.2
      ext u v
      rw [weightedThresholdGraph_adj]
      by_cases huv : u = v
      · subst huv; simp
      · rw [hwt u v huv, and_iff_right huv]
        refine ⟨fun hge ↦ by linarith, fun hgt ↦ ?_⟩
        by_contra hlt_raw
        have hlt : w u + w v < t := lt_of_not_ge hlt_raw
        have hle_max : w u + w v ≤ T.max' hT := Finset.le_max' T (w u + w v)
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩, rfl⟩)
        linarith
    · refine ⟨w, t - 1, ?_⟩
      ext u v
      rw [weightedThresholdGraph_adj]
      by_cases huv : u = v
      · subst huv; simp
      · have hnotQ : (u, v) ∉ Q := fun hmem ↦ hT ⟨w u + w v, Finset.mem_image_of_mem _ hmem⟩
        have hge : t ≤ w u + w v := by
          simpa [Q, huv] using hnotQ
        rw [hwt u v huv, and_iff_right huv]
        exact ⟨fun _ ↦ by linarith, fun _ ↦ hge⟩

/-- If a singleton `{v}` dominates `G`, then `G.diam ≤ 2`. -/
theorem diam_le_two_of_isDominatingSet_singleton {v : V} (hv : G.IsDominatingSet {v}) :
    G.diam ≤ 2 := by
  have hedist_v (x : V) : G.edist x v ≤ 1 := by
    rcases isDominatingSet_iff.mp hv x with hxv | ⟨_, hmem, hadj⟩
    · rw [Set.mem_singleton_iff] at hxv
      simp [hxv]
    · rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact (edist_eq_one_iff_adj.mpr hadj).le
  have hediam : G.ediam ≤ 2 := ediam_le_of_edist_le fun x y ↦
    calc G.edist x y
      _ ≤ G.edist x v + G.edist v y := G.edist_triangle
      _ = G.edist x v + G.edist y v := by rw [edist_comm (u := v) (v := y)]
      _ ≤ 1 + 1 := add_le_add (hedist_v x) (hedist_v y)
      _ = 2 := rfl
  exact ENat.toNat_le_of_le_natCast (n := 2) hediam

/-- Every finite connected threshold graph possesses a singleton dominating set `{v}` (witnessed by
any maximum-weight vertex). -/
theorem IsThresholdGraph.exists_dominating_singleton [Finite V] (hG : G.Connected)
    (hT : G.IsThresholdGraph) : ∃ v : V, G.IsDominatingSet {v} := by
  cases nonempty_fintype V
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨w, t, hGeq⟩ := isThresholdGraph_iff.mp hT
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨v, isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
  have huv : u ≠ v := Set.notMem_singleton_iff.mp hu
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ =>
    have hlt : t < w u + w z := (weightedThresholdGraph_adj.mp (hGeq ▸ hadj)).2
    have hzv : w z ≤ w v := hvmax z (Finset.mem_univ z)
    refine ⟨v, Set.mem_singleton v, ?_⟩
    rw [hGeq, weightedThresholdGraph_adj]
    exact ⟨huv, lt_of_lt_of_le hlt (add_le_add_right hzv (w u))⟩

/-- Every finite connected threshold graph has diameter at most `2`. -/
theorem IsThresholdGraph.diam_le_two [Finite V] (hG : G.Connected) (hT : G.IsThresholdGraph) :
    G.diam ≤ 2 := by
  obtain ⟨v, hv⟩ := IsThresholdGraph.exists_dominating_singleton hG hT
  exact diam_le_two_of_isDominatingSet_singleton hv

/-- Every finite connected threshold graph has domination number at most `1`. -/
theorem IsThresholdGraph.dominationNumber_le_one [Fintype V] (hG : G.Connected)
    (hT : G.IsThresholdGraph) : G.dominationNumber ≤ 1 := by
  obtain ⟨v, hv⟩ := IsThresholdGraph.exists_dominating_singleton hG hT
  simpa using G.dominationNumber_le_of_isDominatingSet (S := {v}) (by simpa using hv)

/-- Every finite connected threshold graph has domination number equal to `1`. -/
theorem IsThresholdGraph.dominationNumber_eq_one [Fintype V] (hG : G.Connected)
    (hT : G.IsThresholdGraph) : G.dominationNumber = 1 :=
  le_antisymm (IsThresholdGraph.dominationNumber_le_one hG hT) <| by
    have : Nonempty V := hG.nonempty
    exact G.one_le_dominationNumber_of_nonempty

end ThresholdDomination

/-! ### 5. Monotone Chain Orderings and Connected Chain Domination -/

section ChainDomination

variable {V : Type*} {G : SimpleGraph V}

private lemma neighborSet_subset_of_comparable_of_card_le [Fintype V] [DecidableRel G.Adj]
    {x y : V} (hcmp : G.neighborSet x ⊆ G.neighborSet y ∨ G.neighborSet y ⊆ G.neighborSet x)
    (hcard : (G.neighborFinset x).card ≤ (G.neighborFinset y).card) :
    G.neighborSet x ⊆ G.neighborSet y := by
  rcases hcmp with hxy | hyx
  · exact hxy
  · have hsub : G.neighborFinset y ⊆ G.neighborFinset x := fun z hz ↦
      (G.mem_neighborFinset x z).mpr (hyx ((G.mem_neighborFinset y z).mp hz))
    have heq : G.neighborFinset y = G.neighborFinset x := Finset.eq_of_subset_of_card_le hsub hcard
    intro z hz
    exact (G.mem_neighborFinset y z).mp (heq ▸ (G.mem_neighborFinset x z).mpr hz)

/-- On a finite vertex type, `G` is a chain graph if and only if there exist sets `A, B : Set V`
forming a bipartition `G.IsBipartiteWith A B` with `A ∪ B = Set.univ` together with `k : ℕ` and an
equivalence `a : Fin k ≃ A` along which open neighborhoods `i ↦ G.neighborSet (a i).val` are
monotone. -/
theorem isChainGraph_iff_exists_isBipartiteWith_monotone [Finite V] :
    G.IsChainGraph ↔
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        ∃ (k : ℕ) (a : Fin k ≃ A), Monotone fun i ↦ G.neighborSet (a i).val := by
  cases nonempty_fintype V
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨A, B, hbip, huniv, k, a, hmono⟩ ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hC
    obtain ⟨hbip, huniv, hcmpA, -⟩ := isNestedBipartition_iff.mp hAB
    let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let f : Fin (Fintype.card A) → ℕ := fun i ↦ (G.neighborFinset (e i).val).card
    let a : Fin (Fintype.card A) ≃ A := (Tuple.sort f).trans e
    refine ⟨A, B, hbip, huniv, Fintype.card A, a, fun i j hij ↦ ?_⟩
    exact neighborSet_subset_of_comparable_of_card_le (hcmpA (a i).2 (a j).2)
      (Tuple.monotone_sort f hij)
  · refine isChainGraph_iff_exists_isNestedBipartition.mpr
      ⟨A, B, isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    rcases le_total (a.symm ⟨u₁, hu₁⟩) (a.symm ⟨u₂, hu₂⟩) with hle | hle
    · left
      simpa using hmono hle
    · right
      simpa using hmono hle

/-- If `{a, b}` dominates `G` and `G.Adj a b`, then `G.diam ≤ 3`. -/
theorem diam_le_three_of_adj_of_isDominatingSet_pair {a b : V} (hab : G.Adj a b)
    (hdom : G.IsDominatingSet {a, b}) : G.diam ≤ 3 := by
  have hedist_ab : G.edist a b = 1 := edist_eq_one_iff_adj.mpr hab
  have hedist_or (x : V) : G.edist x a ≤ 1 ∨ G.edist x b ≤ 1 := by
    rcases isDominatingSet_iff.mp hdom x with hx | ⟨z, hz, hadj⟩
    · rcases hx with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (by simp)
    · rcases hz with rfl | rfl
      · exact .inl (edist_eq_one_iff_adj.mpr hadj).le
      · exact .inr (edist_eq_one_iff_adj.mpr hadj).le
  have hediam : G.ediam ≤ 3 := ediam_le_of_edist_le fun x y ↦ by
    rcases hedist_or x with hxa | hxb <;> rcases hedist_or y with hya | hyb
    · calc G.edist x y
        _ ≤ G.edist x a + G.edist a y := G.edist_triangle
        _ = G.edist x a + G.edist y a := by rw [edist_comm (u := a) (v := y)]
        _ ≤ 1 + 1 := add_le_add hxa hya
        _ ≤ 3 := by decide
    · calc G.edist x y
        _ ≤ G.edist x a + (G.edist a b + G.edist b y) :=
          G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
        _ = G.edist x a + (1 + G.edist y b) := by rw [hedist_ab, edist_comm (u := b) (v := y)]
        _ ≤ 1 + (1 + 1) := add_le_add hxa (add_le_add le_rfl hyb)
        _ = 3 := rfl
    · calc G.edist x y
        _ ≤ G.edist x b + (G.edist b a + G.edist a y) :=
          G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
        _ = G.edist x b + (1 + G.edist y a) := by
          rw [edist_comm (u := b) (v := a), hedist_ab, edist_comm (u := a) (v := y)]
        _ ≤ 1 + (1 + 1) := add_le_add hxb (add_le_add le_rfl hya)
        _ = 3 := rfl
    · calc G.edist x y
        _ ≤ G.edist x b + G.edist b y := G.edist_triangle
        _ = G.edist x b + G.edist y b := by rw [edist_comm (u := b) (v := y)]
        _ ≤ 1 + 1 := add_le_add hxb hyb
        _ ≤ 3 := by decide
  exact ENat.toNat_le_of_le_natCast (n := 3) hediam

/-- Every finite nontrivial connected chain graph possesses an adjacent pair of vertices `a, b : V`
such that `{a, b}` dominates `G`. -/
theorem IsChainGraph.exists_dominating_pair_adj [Finite V] [Nontrivial V] (hG : G.Connected)
    (hC : G.IsChainGraph) : ∃ a b : V, G.Adj a b ∧ G.IsDominatingSet {a, b} := by
  cases nonempty_fintype V
  classical
  obtain ⟨U, W, hUW⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hC
  obtain ⟨hbip, huniv, hcmpU, hcmpW⟩ := isNestedBipartition_iff.mp hUW
  have hex_adj (v : V) : ∃ z : V, G.Adj v z := by
    obtain ⟨v', hvv'⟩ := exists_ne v
    obtain ⟨p⟩ := hG v v'
    cases p with
    | nil => exact absurd rfl hvv'
    | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
  obtain ⟨v₀, _, _⟩ := exists_pair_ne V
  obtain ⟨z₀, hvz₀⟩ := hex_adj v₀
  have hUne : U.toFinset.Nonempty := (hbip.mem_of_adj hvz₀).elim
    (fun h ↦ ⟨v₀, Set.mem_toFinset.mpr h.1⟩) (fun h ↦ ⟨z₀, Set.mem_toFinset.mpr h.2⟩)
  have hWne : W.toFinset.Nonempty := (hbip.mem_of_adj hvz₀).elim
    (fun h ↦ ⟨z₀, Set.mem_toFinset.mpr h.2⟩) (fun h ↦ ⟨v₀, Set.mem_toFinset.mpr h.1⟩)
  obtain ⟨a, haU_fin, hamax⟩ :=
    Finset.exists_max_image U.toFinset (fun u ↦ (G.neighborFinset u).card) hUne
  obtain ⟨b, hbW_fin, hbmax⟩ :=
    Finset.exists_max_image W.toFinset (fun w ↦ (G.neighborFinset w).card) hWne
  have haU : a ∈ U := Set.mem_toFinset.mp haU_fin
  have hbW : b ∈ W := Set.mem_toFinset.mp hbW_fin
  have hW_sub : W ⊆ G.neighborSet a := fun w hw ↦ by
    obtain ⟨u, hwu⟩ := hex_adj w
    have huU : u ∈ U := hbip.mem_of_mem_adj' hw hwu.symm
    exact neighborSet_subset_of_comparable_of_card_le (hcmpU huU haU)
      (hamax u (Set.mem_toFinset.mpr huU)) hwu.symm
  have hU_sub : U ⊆ G.neighborSet b := fun u hu ↦ by
    obtain ⟨w, huw⟩ := hex_adj u
    have hwW : w ∈ W := hbip.mem_of_mem_adj hu huw
    exact neighborSet_subset_of_comparable_of_card_le (hcmpW hwW hbW)
      (hbmax w (Set.mem_toFinset.mpr hwW)) huw.symm
  refine ⟨a, b, hW_sub hbW, isDominatingSet_iff.mpr fun x ↦ Or.inr ?_⟩
  rcases Set.eq_univ_iff_forall.mp huniv x with hxU | hxW
  · exact ⟨b, .inr rfl, (hU_sub hxU).symm⟩
  · exact ⟨a, .inl rfl, (hW_sub hxW).symm⟩

/-- Every finite connected chain graph has diameter at most `3`. -/
theorem IsChainGraph.diam_le_three [Finite V] (hG : G.Connected) (hC : G.IsChainGraph) :
    G.diam ≤ 3 := by
  cases subsingleton_or_nontrivial V
  · simp [diam_eq_zero.mpr (.inr ‹_›)]
  · obtain ⟨a, b, hab, hdom⟩ := IsChainGraph.exists_dominating_pair_adj hG hC
    exact diam_le_three_of_adj_of_isDominatingSet_pair hab hdom

/-- Every finite connected chain graph has domination number at most `2`. -/
theorem IsChainGraph.dominationNumber_le_two [Fintype V] (hG : G.Connected) (hC : G.IsChainGraph) :
    G.dominationNumber ≤ 2 := by
  classical
  cases subsingleton_or_nontrivial V
  · exact G.dominationNumber_le_card.trans (Fintype.card_le_one_iff_subsingleton.mpr ‹_› |>.trans
      (by decide))
  · obtain ⟨a, b, _, hdom⟩ := IsChainGraph.exists_dominating_pair_adj hG hC
    exact (G.dominationNumber_le_of_isDominatingSet (S := {a, b}) (by simpa using hdom)).trans
      (Finset.card_le_two)

end ChainDomination

end PaperLib.SimpleGraph
