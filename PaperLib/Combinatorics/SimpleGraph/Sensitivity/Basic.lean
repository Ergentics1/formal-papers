/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Graph Sensitivity, Dissociation Sets, Bipartition Characters, and Matching Cuts

This module develops foundational invariants and structural predicates for induced-subgraph
maximum-degree sensitivity on finite simple graphs (`SimpleGraph V`), built on top of the
canonical induced maximum degree `SimpleGraph.induceMaxDegree` from
`PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance`:

1. **Induced maximum degree API**: `SimpleGraph.induceMaxDegree_congr_decRel`,
   `SimpleGraph.induceMaxDegree_eq_maxDegree`, `SimpleGraph.induceMaxDegree_le_iff_card_filter`,
   `SimpleGraph.induceMaxDegree_mono`, `SimpleGraph.induceMaxDegree_le_maxDegree`,
   `SimpleGraph.induceMaxDegree_eq_zero_iff`, and `SimpleGraph.Iso.induceMaxDegree_eq`.
2. **Graph sensitivity and $t$-sensitivity**: `SimpleGraph.excessSensitivity` ($f_t(G)$) and
   `SimpleGraph.graphSensitivity` ($f(G) := f_1(G)$), together with attainment, lower- and
   upper-bound interfaces, monotonicity in $t$, and isomorphism invariance.
3. **Dissociation number and two-sided imbalance**: `SimpleGraph.dissociationNumber`
   ($\mathrm{diss}(G)$), the equivalence `SimpleGraph.graphSensitivity_eq_one_iff` characterizing
   $f(G) = 1 \iff \alpha(G) + 1 \le \mathrm{diss}(G)$, and `SimpleGraph.twoSidedImbalance`
   ($\iota_D(G)$).
4. **Bipartition characters, unbalanced bipartitions, and matching cuts**:
   `SimpleGraph.IsBipartiteChar`, `SimpleGraph.IsUnbalancedBipartite`, and
   `SimpleGraph.IsMatchingCut`, along with concrete witnesses on path graphs.

## Main declarations

- `SimpleGraph.induceMaxDegree_congr_decRel`, `SimpleGraph.induceMaxDegree_eq_maxDegree`,
  `SimpleGraph.induceMaxDegree_le_iff_card_filter`, `SimpleGraph.induceMaxDegree_mono`,
  `SimpleGraph.induceMaxDegree_le_maxDegree`, `SimpleGraph.induceMaxDegree_eq_zero_iff`,
  `SimpleGraph.Iso.induceMaxDegree_eq`
- `SimpleGraph.excessSensitivity`, `SimpleGraph.graphSensitivity`,
  `SimpleGraph.exists_finset_induceMaxDegree_eq_excessSensitivity`,
  `SimpleGraph.excessSensitivity_le_of_exists`, `SimpleGraph.excessSensitivity_le_of_card_ge`,
  `SimpleGraph.le_excessSensitivity_of_forall`, `SimpleGraph.one_le_excessSensitivity`,
  `SimpleGraph.one_le_graphSensitivity`, `SimpleGraph.Iso.excessSensitivity_eq`,
  `SimpleGraph.Iso.graphSensitivity_eq`, `SimpleGraph.excessSensitivity_le_maxDegree`,
  `SimpleGraph.excessSensitivity_mono_left`
- `SimpleGraph.dissociationNumber`, `SimpleGraph.card_le_dissociationNumber`,
  `SimpleGraph.exists_finset_induceMaxDegree_le_one_card_eq`,
  `SimpleGraph.indepNum_le_dissociationNumber`, `SimpleGraph.Iso.dissociationNumber_eq`,
  `SimpleGraph.excessSensitivity_le_one_iff`, `SimpleGraph.graphSensitivity_eq_one_iff`,
  `SimpleGraph.twoSidedImbalance`
- `SimpleGraph.IsBipartiteChar`, `SimpleGraph.isBipartite_iff_exists_isBipartiteChar`,
  `SimpleGraph.IsUnbalancedBipartite`, `SimpleGraph.isUnbalancedBipartite_iff_exists_coloring`,
  `SimpleGraph.IsMatchingCut`, `SimpleGraph.Iso.isMatchingCut_iff`
- Witnesses: `SimpleGraph.graphSensitivity_pathGraph_two`,
  `SimpleGraph.graphSensitivity_pathGraph_three`, `SimpleGraph.dissociationNumber_pathGraph_three`,
  `SimpleGraph.dissociationNumber_pathGraph_four`,
  `SimpleGraph.isUnbalancedBipartite_pathGraph_three`,
  `SimpleGraph.not_isUnbalancedBipartite_pathGraph_two`
-/

@[expose] public section

namespace SimpleGraph

section InduceMaxDegree

variable {V W : Type*}

/-- `SimpleGraph.induceMaxDegree` is independent of the choice of `[DecidableRel G.Adj]`. -/
lemma induceMaxDegree_congr_decRel (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj)
    (U : Finset V) :
    @induceMaxDegree V G d₁ U = @induceMaxDegree V G d₂ U := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- Relating `SimpleGraph.induceMaxDegree` to the maximum degree of `G.induce (U : Set V)`. -/
@[simp, grind =]
lemma induceMaxDegree_eq_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    [DecidableRel (G.induce (U : Set V)).Adj] :
    G.induceMaxDegree U = (G.induce (U : Set V)).maxDegree := by
  refine le_antisymm ?_ ?_
  · refine induceMaxDegree_le_iff.mpr fun v hv ↦ ?_
    rw [degreeIn_eq_degree_induce _ hv]
    convert (G.induce (U : Set V)).degree_le_maxDegree ⟨v, hv⟩
  · refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
    have hdeg : (G.induce (U : Set V)).degree u = G.degreeIn U u.1 := by
      rw [degreeIn_eq_degree_induce _ u.2]
      congr!
    rw [hdeg]
    exact degreeIn_le_induceMaxDegree u.2

private lemma degreeIn_eq_card_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (u : V) :
    G.degreeIn U u = (U.filter fun v ↦ G.Adj u v).card := by
  rw [G.degreeIn_def, G.neighborFinsetIn_def]

/-- `G.induceMaxDegree U ≤ D` if and only if every vertex in `U` has at most `D` neighbors inside
`U`. -/
lemma induceMaxDegree_le_iff_card_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {D : ℕ} :
    G.induceMaxDegree U ≤ D ↔ ∀ u ∈ U, (U.filter fun v ↦ G.Adj u v).card ≤ D := by
  rw [induceMaxDegree_le_iff]
  refine forall₂_congr fun u _ ↦ ?_
  rw [degreeIn_eq_card_filter]

/-- Induced maximum degree is monotone under subset inclusion: deleting vertices cannot increase
the maximum degree. -/
theorem induceMaxDegree_mono {G : SimpleGraph V} [DecidableRel G.Adj] {S U : Finset V}
    (hSU : S ⊆ U) : G.induceMaxDegree S ≤ G.induceMaxDegree U :=
  induceMaxDegree_le_iff.mpr fun v hv ↦
    (G.degreeIn_mono_set hSU v).trans (degreeIn_le_induceMaxDegree (hSU hv))

/-- Induced maximum degree is bounded above by the ambient graph's maximum degree. -/
theorem induceMaxDegree_le_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) : G.induceMaxDegree U ≤ G.maxDegree :=
  induceMaxDegree_le_iff.mpr fun v _ ↦
    (G.degreeIn_mono_set (Finset.subset_univ U) v).trans
      ((G.degreeIn_univ v).symm ▸ G.degree_le_maxDegree v)

/-- `G.induceMaxDegree U = 0` if and only if `U` is an independent set of `G`. -/
theorem induceMaxDegree_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} :
    G.induceMaxDegree U = 0 ↔ G.IsIndepSet (U : Set V) := by
  rw [← Nat.le_zero, induceMaxDegree_le_iff_card_filter]
  constructor
  · intro h u hu v hv _ hadj
    have hcard := h u hu
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact hcard (Finset.mem_coe.mp hv) hadj
  · intro hind u hu
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hadj
    exact hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hadj.ne hadj

/-- Graph isomorphisms preserve `SimpleGraph.induceMaxDegree`. -/
theorem Iso.induceMaxDegree_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (U : Finset V) :
    G.induceMaxDegree U = H.induceMaxDegree (U.map e.toEquiv.toEmbedding) := by
  refine le_antisymm ?_ ?_
  · refine induceMaxDegree_le_iff_card_filter.mpr fun u hu ↦ ?_
    have hcard :
        (U.filter fun v ↦ G.Adj u v).card =
          ((U.map e.toEquiv.toEmbedding).filter fun v ↦ H.Adj (e u) v).card := by
      refine Finset.card_bij (fun y _ ↦ e y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun x hx ↦ ?_)
      · obtain ⟨hyU, hyadj⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hyU, e.map_rel_iff.mpr hyadj⟩
      · obtain ⟨hxM, hxadj⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, hyU, rfl⟩ := Finset.mem_map.mp hxM
        exact ⟨y, Finset.mem_filter.mpr ⟨hyU, e.map_rel_iff.mp (by simpa using hxadj)⟩, rfl⟩
    rw [hcard]
    exact induceMaxDegree_le_iff_card_filter.mp le_rfl (e u) (Finset.mem_map_of_mem _ hu)
  · refine induceMaxDegree_le_iff_card_filter.mpr fun w hw ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    have hu' : e.toEquiv.toEmbedding u = e u := rfl
    have hcard :
        ((U.map e.toEquiv.toEmbedding).filter fun v ↦ H.Adj (e u) v).card =
          (U.filter fun v ↦ G.Adj u v).card := by
      refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun y hy ↦ ?_)
      · obtain ⟨hxM, hxadj⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, hyU, rfl⟩ := Finset.mem_map.mp hxM
        rw [show e.symm (e.toEquiv.toEmbedding y) = y from e.symm_apply_apply y]
        exact Finset.mem_filter.mpr ⟨hyU, e.map_rel_iff.mp (by simpa using hxadj)⟩
      · obtain ⟨hyU, hyadj⟩ := Finset.mem_filter.mp hy
        exact ⟨e y, Finset.mem_filter.mpr
          ⟨Finset.mem_map_of_mem _ hyU, e.map_rel_iff.mpr hyadj⟩, e.symm_apply_apply y⟩
    rw [hu', hcard]
    exact induceMaxDegree_le_iff_card_filter.mp le_rfl u hu

end InduceMaxDegree

section GraphSensitivity

variable {V W : Type*}

/-- The $t$-sensitivity $f_t(G)$ of a finite simple graph `G`: the minimum of the maximum degree
$\Delta(G[U])$ over all vertex subsets $U \subseteq V(G)$ of cardinality $\alpha(G) + t$.
When $\alpha(G) + t > |V(G)|$, the underlying set is empty and `Nat.sInf` evaluates to `0`. -/
noncomputable def excessSensitivity (G : SimpleGraph V) (t : ℕ) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  sInf {d : ℕ | ∃ U : Finset V, U.card = G.indepNum + t ∧ G.induceMaxDegree U = d}

/-- Definitional expansion of `SimpleGraph.excessSensitivity`. -/
lemma excessSensitivity_def (G : SimpleGraph V) (t : ℕ) :
    G.excessSensitivity t =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      sInf {d : ℕ | ∃ U : Finset V, U.card = G.indepNum + t ∧ G.induceMaxDegree U = d} :=
  rfl

/-- The graph sensitivity $f(G) := f_1(G)$ of a finite simple graph `G`. -/
noncomputable def graphSensitivity (G : SimpleGraph V) : ℕ :=
  G.excessSensitivity 1

/-- Definitional expansion of `SimpleGraph.graphSensitivity`. -/
lemma graphSensitivity_def (G : SimpleGraph V) :
    G.graphSensitivity = G.excessSensitivity 1 :=
  rfl

/-- Any vertex subset of size `G.indepNum + t` yields an upper bound on `G.excessSensitivity t`. -/
theorem excessSensitivity_le_of_exists {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    {U : Finset V} (hU : U.card = G.indepNum + t) :
    G.excessSensitivity t ≤ G.induceMaxDegree U := by
  rw [excessSensitivity_def]
  exact Nat.sInf_le ⟨U, hU, induceMaxDegree_congr_decRel G _ _ U⟩

/-- Any vertex subset of size at least `G.indepNum + t` yields an upper bound on
`G.excessSensitivity t`, obtained by deleting excess vertices. -/
theorem excessSensitivity_le_of_card_ge {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    {U : Finset V} (hU : G.indepNum + t ≤ U.card) :
    G.excessSensitivity t ≤ G.induceMaxDegree U := by
  obtain ⟨U', hsub, hcard⟩ := Finset.exists_subset_card_eq hU
  exact (excessSensitivity_le_of_exists hcard).trans (induceMaxDegree_mono hsub)

/-- Whenever `G.indepNum + t ≤ Fintype.card V`, the $t$-sensitivity `G.excessSensitivity t` is
attained by some vertex subset of cardinality `G.indepNum + t`. -/
theorem exists_finset_induceMaxDegree_eq_excessSensitivity [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : G.indepNum + t ≤ Fintype.card V) :
    ∃ U : Finset V, U.card = G.indepNum + t ∧ G.induceMaxDegree U = G.excessSensitivity t := by
  have hle : G.indepNum + t ≤ (Finset.univ : Finset V).card := by simpa using ht
  obtain ⟨U₀, -, hU₀⟩ := Finset.exists_subset_card_eq hle
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  have hne : {d : ℕ | ∃ U : Finset V,
      U.card = G.indepNum + t ∧ @induceMaxDegree V G dec0 U = d}.Nonempty :=
    ⟨@induceMaxDegree V G dec0 U₀, U₀, hU₀, rfl⟩
  obtain ⟨U, hU, hmax⟩ := Nat.sInf_mem hne
  refine ⟨U, hU, ?_⟩
  rw [induceMaxDegree_congr_decRel G _ dec0 U, hmax, excessSensitivity_def]

/-- Universal lower bound for `G.excessSensitivity t`: if every vertex subset of cardinality
`G.indepNum + t` has induced maximum degree at least `d`, and `G.indepNum + t ≤ Fintype.card V`,
then `d ≤ G.excessSensitivity t`. -/
theorem le_excessSensitivity_of_forall [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t d : ℕ} (ht : G.indepNum + t ≤ Fintype.card V)
    (h : ∀ U : Finset V, U.card = G.indepNum + t → d ≤ G.induceMaxDegree U) :
    d ≤ G.excessSensitivity t := by
  obtain ⟨U, hcard, hmax⟩ := exists_finset_induceMaxDegree_eq_excessSensitivity ht
  exact hmax ▸ h U hcard

/-- For `1 ≤ t` and `G.indepNum + t ≤ Fintype.card V`, every `(α(G) + t)`-vertex subset contains
at least one edge, so `1 ≤ G.excessSensitivity t`. -/
theorem one_le_excessSensitivity [Fintype V] {G : SimpleGraph V} {t : ℕ} (ht₁ : 1 ≤ t)
    (ht₂ : G.indepNum + t ≤ Fintype.card V) :
    1 ≤ G.excessSensitivity t := by
  classical
  refine le_excessSensitivity_of_forall ht₂ fun U hU ↦ ?_
  by_contra hlt
  have hzero : G.induceMaxDegree U = 0 := by omega
  have hind : G.IsIndepSet (U : Set V) := induceMaxDegree_eq_zero_iff.mp hzero
  have hcard := hind.card_le_indepNum
  omega

/-- Every finite simple graph with at least one edge satisfies `G.indepNum + 1 ≤ Fintype.card V`. -/
theorem indepNum_add_one_le_card_of_ne_bot [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.indepNum + 1 ≤ Fintype.card V := by
  have hnot : ¬ G.IsIndepSet ((Finset.univ : Finset V) : Set V) := by
    intro hind
    apply hG
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    exact hind (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) hadj.ne hadj
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hne : I ≠ Finset.univ := fun heq ↦ hnot (heq ▸ hI.isIndepSet)
  have hlt : I.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  rw [hI.card_eq] at hlt
  exact hlt

/-- Every finite simple graph containing at least one edge satisfies `1 ≤ G.graphSensitivity`. -/
theorem one_le_graphSensitivity [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ≤ G.graphSensitivity := by
  have _ := Fintype.ofFinite V
  exact one_le_excessSensitivity le_rfl (indepNum_add_one_le_card_of_ne_bot hG)

/-- On any finite simple graph, `G.excessSensitivity t ≤ G.maxDegree` whenever
`G.indepNum + t ≤ Fintype.card V`. -/
theorem excessSensitivity_le_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : G.indepNum + t ≤ Fintype.card V) : G.excessSensitivity t ≤ G.maxDegree := by
  obtain ⟨U, hU, _⟩ := exists_finset_induceMaxDegree_eq_excessSensitivity ht
  exact (excessSensitivity_le_of_exists hU).trans (induceMaxDegree_le_maxDegree U)

/-- Monotonicity of `excessSensitivity` in the excess `t`. -/
theorem excessSensitivity_mono_left [Fintype V] {G : SimpleGraph V} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (ht₂ : G.indepNum + t₂ ≤ Fintype.card V) :
    G.excessSensitivity t₁ ≤ G.excessSensitivity t₂ := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_finset_induceMaxDegree_eq_excessSensitivity ht₂
  rw [← hmax]
  exact excessSensitivity_le_of_card_ge (by omega)

private lemma Iso.exists_isNIndepSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} : (∃ s, G.IsNIndepSet n s) → ∃ t, H.IsNIndepSet n t := by
  rintro ⟨s, hs, hc⟩
  refine ⟨s.map e.toEquiv.toEmbedding, fun x hx y hy hxy ↦ ?_, (Finset.card_map _).trans hc⟩
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
  rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
  exact fun hadj ↦ hs hu hv (fun huv ↦ hxy (congrArg e huv)) (e.map_adj_iff.mp hadj)

private lemma Iso.indepNum_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  unfold indepNum; congr 1; ext n
  exact ⟨fun h ↦ e.exists_isNIndepSet h, fun h ↦ e.symm.exists_isNIndepSet h⟩

/-- Graph isomorphisms preserve `SimpleGraph.excessSensitivity`. -/
theorem Iso.excessSensitivity_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) :
    G.excessSensitivity t = H.excessSensitivity t := by
  classical
  have hG : @induceMaxDegree V G (Classical.decRel G.Adj) =
      @induceMaxDegree V G (inferInstance : DecidableRel G.Adj) := by
    ext U; exact induceMaxDegree_congr_decRel G _ _ U
  have hH : @induceMaxDegree W H (Classical.decRel H.Adj) =
      @induceMaxDegree W H (inferInstance : DecidableRel H.Adj) := by
    ext U; exact induceMaxDegree_congr_decRel H _ _ U
  have heq :
      {d : ℕ | ∃ U : Finset V, U.card = G.indepNum + t ∧ G.induceMaxDegree U = d} =
        {d : ℕ | ∃ U' : Finset W, U'.card = H.indepNum + t ∧ H.induceMaxDegree U' = d} := by
    ext d
    constructor
    · rintro ⟨U, hU, rfl⟩
      refine ⟨U.map e.toEquiv.toEmbedding, by simp [hU, e.indepNum_eq_of_iso],
        (e.induceMaxDegree_eq U).symm⟩
    · rintro ⟨U', hU', rfl⟩
      refine ⟨U'.map e.symm.toEquiv.toEmbedding, by simp [hU', e.indepNum_eq_of_iso],
        (e.symm.induceMaxDegree_eq U').symm⟩
  rw [excessSensitivity_def, excessSensitivity_def]
  change sInf {d : ℕ | ∃ U : Finset V,
      U.card = G.indepNum + t ∧ @induceMaxDegree V G (Classical.decRel G.Adj) U = d} =
    sInf {d : ℕ | ∃ U' : Finset W,
      U'.card = H.indepNum + t ∧ @induceMaxDegree W H (Classical.decRel H.Adj) U' = d}
  simpa [hG, hH] using congrArg sInf heq

/-- Graph isomorphisms preserve `SimpleGraph.graphSensitivity`. -/
theorem Iso.graphSensitivity_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.graphSensitivity = H.graphSensitivity :=
  e.excessSensitivity_eq 1

end GraphSensitivity

section DissociationAndImbalance

variable {V W : Type*}

/-- The dissociation number $\mathrm{diss}(G)$ of a finite simple graph `G`: the maximum order of
an induced subgraph of maximum degree at most $1$. -/
noncomputable def dissociationNumber (G : SimpleGraph V) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  sSup {n : ℕ | ∃ U : Finset V, U.card = n ∧ G.induceMaxDegree U ≤ 1}

/-- Definitional expansion of `SimpleGraph.dissociationNumber`. -/
lemma dissociationNumber_def (G : SimpleGraph V) :
    G.dissociationNumber =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      sSup {n : ℕ | ∃ U : Finset V, U.card = n ∧ G.induceMaxDegree U ≤ 1} :=
  rfl

private lemma bddAbove_dissociationNumber_set [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddAbove {n : ℕ | ∃ U : Finset V, U.card = n ∧ G.induceMaxDegree U ≤ 1} := by
  have _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨U, hU, _⟩ ↦ hU ▸ U.card_le_univ⟩

private lemma nonempty_dissociationNumber_set (G : SimpleGraph V) (dec : DecidableRel G.Adj) :
    {n : ℕ | ∃ U : Finset V, U.card = n ∧ @induceMaxDegree V G dec U ≤ 1}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp⟩

/-- Any vertex subset inducing maximum degree at most `1` has cardinality at most
`G.dissociationNumber`. -/
theorem card_le_dissociationNumber [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} (hU : G.induceMaxDegree U ≤ 1) :
    U.card ≤ G.dissociationNumber := by
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [dissociationNumber_def]
  refine le_csSup (@bddAbove_dissociationNumber_set V _ G dec0) ⟨U, rfl, ?_⟩
  rwa [induceMaxDegree_congr_decRel G dec0 _ U]

/-- There exists a vertex subset attaining `G.dissociationNumber` with induced maximum degree at
most `1`. -/
theorem exists_finset_induceMaxDegree_le_one_card_eq [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ U : Finset V, U.card = G.dissociationNumber ∧ G.induceMaxDegree U ≤ 1 := by
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨U, hU, hmax⟩ := Nat.sSup_mem
    (nonempty_dissociationNumber_set G dec0) (@bddAbove_dissociationNumber_set V _ G dec0)
  refine ⟨U, hU.trans (dissociationNumber_def G).symm, ?_⟩
  rwa [induceMaxDegree_congr_decRel G _ dec0 U]

/-- The dissociation number is bounded above by `Fintype.card V`. -/
theorem dissociationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.dissociationNumber ≤ Fintype.card V := by
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [dissociationNumber_def]
  exact csSup_le (nonempty_dissociationNumber_set G dec0)
    fun _ ⟨U, hU, _⟩ ↦ hU ▸ U.card_le_univ

/-- Every independent set is a dissociation set, so `G.indepNum ≤ G.dissociationNumber`. -/
theorem indepNum_le_dissociationNumber [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ G.dissociationNumber := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hzero : G.induceMaxDegree I = 0 := induceMaxDegree_eq_zero_iff.mpr hI.isIndepSet
  exact hI.card_eq ▸ card_le_dissociationNumber (hzero ▸ Nat.zero_le 1)

/-- Graph isomorphisms preserve `SimpleGraph.dissociationNumber`. -/
theorem Iso.dissociationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.dissociationNumber = H.dissociationNumber := by
  classical
  have hG : @induceMaxDegree V G (Classical.decRel G.Adj) =
      @induceMaxDegree V G (inferInstance : DecidableRel G.Adj) := by
    ext U; exact induceMaxDegree_congr_decRel G _ _ U
  have hH : @induceMaxDegree W H (Classical.decRel H.Adj) =
      @induceMaxDegree W H (inferInstance : DecidableRel H.Adj) := by
    ext U; exact induceMaxDegree_congr_decRel H _ _ U
  have heq :
      {n : ℕ | ∃ U : Finset V, U.card = n ∧ G.induceMaxDegree U ≤ 1} =
        {n : ℕ | ∃ U' : Finset W, U'.card = n ∧ H.induceMaxDegree U' ≤ 1} := by
    ext n
    constructor
    · rintro ⟨U, hU, hmax⟩
      exact ⟨U.map e.toEquiv.toEmbedding, by simpa using hU,
        (e.induceMaxDegree_eq U).symm ▸ hmax⟩
    · rintro ⟨U', hU', hmax⟩
      exact ⟨U'.map e.symm.toEquiv.toEmbedding, by simpa using hU',
        (e.symm.induceMaxDegree_eq U').symm ▸ hmax⟩
  rw [dissociationNumber_def, dissociationNumber_def]
  change sSup {n : ℕ | ∃ U : Finset V,
      U.card = n ∧ @induceMaxDegree V G (Classical.decRel G.Adj) U ≤ 1} =
    sSup {n : ℕ | ∃ U' : Finset W,
      U'.card = n ∧ @induceMaxDegree W H (Classical.decRel H.Adj) U' ≤ 1}
  simpa [hG, hH] using congrArg sSup heq

/-- `G.excessSensitivity t ≤ 1` holds if and only if `G.indepNum + t ≤ G.dissociationNumber`
(whenever `G.indepNum + t ≤ Fintype.card V`). -/
theorem excessSensitivity_le_one_iff [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (ht : G.indepNum + t ≤ Fintype.card V) :
    G.excessSensitivity t ≤ 1 ↔ G.indepNum + t ≤ G.dissociationNumber := by
  classical
  constructor
  · intro hle
    obtain ⟨U, hU, hmax⟩ := exists_finset_induceMaxDegree_eq_excessSensitivity ht
    exact hU ▸ card_le_dissociationNumber (hmax ▸ hle)
  · intro hle
    obtain ⟨U, hU, hmax⟩ := exists_finset_induceMaxDegree_le_one_card_eq G
    exact (excessSensitivity_le_of_card_ge (hU ▸ hle)).trans hmax

/-- For a finite simple graph with at least one edge, $f(G) = 1$ if and only if
$\mathrm{diss}(G) \ge \alpha(G) + 1$. -/
theorem graphSensitivity_eq_one_iff [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.graphSensitivity = 1 ↔ G.indepNum + 1 ≤ G.dissociationNumber := by
  have _ := Fintype.ofFinite V
  have hle : G.graphSensitivity = 1 ↔ G.graphSensitivity ≤ 1 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (one_le_graphSensitivity hG)⟩
  rw [hle, graphSensitivity_def]
  exact excessSensitivity_le_one_iff (indepNum_add_one_le_card_of_ne_bot hG)

/-- The two-sided imbalance parameter $\iota_D(G)$: the maximum of $|A| - |B|$ over all
bipartitions $V(G) = A \sqcup B$ such that $\Delta(G[A]) \le D$ and $\Delta(G[B]) \le D$. -/
noncomputable def twoSidedImbalance (G : SimpleGraph V) (D : ℕ) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  sSup {k : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    G.induceMaxDegree A ≤ D ∧ G.induceMaxDegree B ≤ D ∧ (B.card : ℤ) + (k : ℤ) = (A.card : ℤ)}

/-- Definitional expansion of `SimpleGraph.twoSidedImbalance`. -/
lemma twoSidedImbalance_def (G : SimpleGraph V) (D : ℕ) :
    G.twoSidedImbalance D =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      sSup {k : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
        G.induceMaxDegree A ≤ D ∧ G.induceMaxDegree B ≤ D ∧
        (B.card : ℤ) + (k : ℤ) = (A.card : ℤ)} :=
  rfl

private lemma bddAbove_twoSidedImbalance_set [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) :
    BddAbove {k : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
      G.induceMaxDegree A ≤ D ∧ G.induceMaxDegree B ≤ D ∧
      (B.card : ℤ) + (k : ℤ) = (A.card : ℤ)} := by
  classical
  have _ := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun k ⟨A, B, hdisj, hcover, _, _, hdiff⟩ ↦ ?_⟩
  have huniv : A ∪ B = Finset.univ := by
    ext v
    simpa [Finset.mem_union] using hcover v
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  omega

/-- Any valid bipartition $V = A \sqcup B$ with $\Delta(G[A]), \Delta(G[B]) \le D$ yields a lower
bound on `G.twoSidedImbalance D`. -/
theorem le_twoSidedImbalance_of_partition [Finite V] {G : SimpleGraph V} [dec : DecidableRel G.Adj]
    {D : ℕ} {A B : Finset V} (hdisj : Disjoint A B) (hcover : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hA : G.induceMaxDegree A ≤ D) (hB : G.induceMaxDegree B ≤ D) :
    A.card - B.card ≤ G.twoSidedImbalance D := by
  rcases le_total A.card B.card with hAB | hBA
  · have hzero : A.card - B.card = 0 := Nat.sub_eq_zero_of_le hAB
    rw [hzero]
    exact Nat.zero_le _
  · let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
    rw [twoSidedImbalance_def]
    refine le_csSup (@bddAbove_twoSidedImbalance_set V _ G dec0 D) ⟨A, B, hdisj, hcover, ?_, ?_, ?_⟩
    · rwa [induceMaxDegree_congr_decRel G dec0 dec A]
    · rwa [induceMaxDegree_congr_decRel G dec0 dec B]
    · omega

/-- Upper bound on `G.twoSidedImbalance D`: if no partition $V = A \sqcup B$ with
$\Delta(G[A]), \Delta(G[B]) \le D$ satisfies $|A| - |B| > k$, then `G.twoSidedImbalance D ≤ k`. -/
theorem twoSidedImbalance_le_of_forall {G : SimpleGraph V} [dec : DecidableRel G.Adj] {D k : ℕ}
    (h : ∀ A B : Finset V, Disjoint A B → (∀ v : V, v ∈ A ∨ v ∈ B) →
      G.induceMaxDegree A ≤ D → G.induceMaxDegree B ≤ D → (A.card : ℤ) - (B.card : ℤ) ≤ k) :
    G.twoSidedImbalance D ≤ k := by
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [twoSidedImbalance_def]
  let S := {m : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    @induceMaxDegree V G dec0 A ≤ D ∧ @induceMaxDegree V G dec0 B ≤ D ∧
    (B.card : ℤ) + (m : ℤ) = (A.card : ℤ)}
  change sSup S ≤ k
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨A, B, hdisj, hcover, hA, hB, hdiff⟩
    rw [induceMaxDegree_congr_decRel G dec0 dec A] at hA
    rw [induceMaxDegree_congr_decRel G dec0 dec B] at hB
    have hm := h A B hdisj hcover hA hB
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

/-- Whenever $G$ is bipartite, `G.twoSidedImbalance D` is attained by an admissible partition
$V = A \sqcup B$. -/
theorem exists_partition_twoSidedImbalance_eq [Finite V] {G : SimpleGraph V}
    [dec : DecidableRel G.Adj] (hG : G.IsBipartite) (D : ℕ) :
    ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
      G.induceMaxDegree A ≤ D ∧ G.induceMaxDegree B ≤ D ∧
      (B.card : ℤ) + (G.twoSidedImbalance D : ℤ) = (A.card : ℤ) := by
  have _ := Fintype.ofFinite V
  obtain ⟨c⟩ := hG
  let X : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let Y : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 : c v = 0 := (Finset.mem_filter.mp hvX).2
    have h1 : c v = 1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1
    exact zero_ne_one h1
  have hcover : ∀ v : V, v ∈ X ∨ v ∈ Y := by
    intro v
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (c v).isLt with h0 | h1
    · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
    · exact Or.inr (Fin.ext h1)
  have hXind : G.IsIndepSet (X : Set V) := by
    intro u hu v hv _ hadj
    have hcu : c u = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : c v = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hYind : G.IsIndepSet (Y : Set V) := by
    intro u hu v hv _ hadj
    have hcu : c u = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : c v = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hXdeg : G.induceMaxDegree X ≤ D :=
    (induceMaxDegree_eq_zero_iff.mpr hXind).le.trans (Nat.zero_le D)
  have hYdeg : G.induceMaxDegree Y ≤ D :=
    (induceMaxDegree_eq_zero_iff.mpr hYind).le.trans (Nat.zero_le D)
  let dec0 : DecidableRel G.Adj := Classical.decRel G.Adj
  have hne : {k : ℕ | ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
      @induceMaxDegree V G dec0 A ≤ D ∧ @induceMaxDegree V G dec0 B ≤ D ∧
      (B.card : ℤ) + (k : ℤ) = (A.card : ℤ)}.Nonempty := by
    have hXdeg0 : @induceMaxDegree V G dec0 X ≤ D := by
      rwa [induceMaxDegree_congr_decRel G dec0 dec X]
    have hYdeg0 : @induceMaxDegree V G dec0 Y ≤ D := by
      rwa [induceMaxDegree_congr_decRel G dec0 dec Y]
    rcases le_total X.card Y.card with hXY | hYX
    · exact ⟨Y.card - X.card, Y, X, hdisj.symm, fun v ↦ (hcover v).symm, hYdeg0, hXdeg0, by omega⟩
    · exact ⟨X.card - Y.card, X, Y, hdisj, hcover, hXdeg0, hYdeg0, by omega⟩
  obtain ⟨A, B, hAB_disj, hAB_cov, hA0, hB0, hdiff⟩ :=
    Nat.sSup_mem hne (@bddAbove_twoSidedImbalance_set V _ G dec0 D)
  rw [induceMaxDegree_congr_decRel G dec0 dec A] at hA0
  rw [induceMaxDegree_congr_decRel G dec0 dec B] at hB0
  have hdiff' : (B.card : ℤ) + (G.twoSidedImbalance D : ℤ) = (A.card : ℤ) := by
    simpa [twoSidedImbalance_def] using hdiff
  exact ⟨A, B, hAB_disj, hAB_cov, hA0, hB0, hdiff'⟩

end DissociationAndImbalance

section BipartitionAndMatchingCut

variable {V W : Type*}

/-- A *bipartition character* of a simple graph `G` is a map $\rho : V(G) \to \{-1, 1\}$ that
changes sign across every edge of `G`. -/
def IsBipartiteChar (G : SimpleGraph V) (ρ : V → ℤ) : Prop :=
  (∀ v, ρ v = 1 ∨ ρ v = -1) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ρ u = -ρ v

/-- Definitional expansion of `SimpleGraph.IsBipartiteChar`. -/
lemma isBipartiteChar_def (G : SimpleGraph V) (ρ : V → ℤ) :
    G.IsBipartiteChar ρ =
      ((∀ v, ρ v = 1 ∨ ρ v = -1) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ρ u = -ρ v) :=
  rfl

@[simp, grind =]
lemma isBipartiteChar_iff {G : SimpleGraph V} {ρ : V → ℤ} :
    G.IsBipartiteChar ρ ↔
      (∀ v, ρ v = 1 ∨ ρ v = -1) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ρ u = -ρ v :=
  Iff.rfl

/-- Negating a bipartition character yields another bipartition character. -/
theorem IsBipartiteChar.neg {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ) :
    G.IsBipartiteChar (fun v ↦ -ρ v) := by
  refine ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · rcases hρ.1 v with hv | hv <;> simp [hv]
  · simp [hρ.2 hadj]

/-- Every bipartition character takes absolute value `1` at each vertex. -/
lemma IsBipartiteChar.abs_eq_one {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ)
    (v : V) : |ρ v| = 1 := by
  rcases hρ.1 v with hv | hv <;> simp [hv]

/-- Every bipartition character takes nonzero value at each vertex. -/
lemma IsBipartiteChar.ne_zero {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ)
    (v : V) : ρ v ≠ 0 := by
  rcases hρ.1 v with hv | hv <;> simp [hv]

/-- Every bipartition character witnesses that `G` is bipartite (`Colorable 2`). -/
theorem IsBipartiteChar.isBipartite {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ) :
    G.IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if ρ v = 1 then 0 else 1) fun {u v} hadj heq ↦ ?_⟩
  have hsign := hρ.2 hadj
  rcases hρ.1 u with hu | hu <;> rcases hρ.1 v with hv | hv <;> simp_all

/-- Construct a `Bool`-valued proper coloring from a bipartition character. -/
def IsBipartiteChar.toColoring {G : SimpleGraph V} {ρ : V → ℤ} (hρ : G.IsBipartiteChar ρ) :
    G.Coloring Bool :=
  Coloring.mk (fun v ↦ decide (ρ v = 1)) fun {u v} hadj heq ↦ by
    have hsign := hρ.2 hadj
    rcases hρ.1 u with hu | hu <;> rcases hρ.1 v with hv | hv <;> simp_all

@[simp, grind =]
lemma IsBipartiteChar.toColoring_apply {G : SimpleGraph V} {ρ : V → ℤ}
    (hρ : G.IsBipartiteChar ρ) (v : V) :
    hρ.toColoring v = decide (ρ v = 1) :=
  rfl

/-- Construct a bipartition character from a `Bool`-valued proper coloring. -/
def Coloring.toBipartiteChar {G : SimpleGraph V} (c : G.Coloring Bool) : V → ℤ :=
  fun v ↦ if c v then -1 else 1

@[simp, grind =]
lemma Coloring.toBipartiteChar_apply {G : SimpleGraph V} (c : G.Coloring Bool) (v : V) :
    c.toBipartiteChar v = if c v then -1 else 1 :=
  rfl

/-- `Coloring.toBipartiteChar` is a valid bipartition character. -/
theorem Coloring.isBipartiteChar_toBipartiteChar {G : SimpleGraph V} (c : G.Coloring Bool) :
    G.IsBipartiteChar c.toBipartiteChar := by
  refine ⟨fun v ↦ by cases c v <;> simp, fun u v hadj ↦ ?_⟩
  have hne : c u ≠ c v := c.valid hadj
  cases hcu : c u <;> cases hcv : c v <;> simp_all

/-- A graph is bipartite if and only if it admits a bipartition character
$\rho : V(G) \to \{-1, 1\}$. -/
theorem isBipartite_iff_exists_isBipartiteChar {G : SimpleGraph V} :
    G.IsBipartite ↔ ∃ ρ : V → ℤ, G.IsBipartiteChar ρ := by
  constructor
  · rintro ⟨c⟩
    let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
    exact ⟨c'.toBipartiteChar, c'.isBipartiteChar_toBipartiteChar⟩
  · rintro ⟨ρ, hρ⟩
    exact hρ.isBipartite

/-- A finite simple graph is *unbalanced bipartite* if it admits a bipartition character with
strictly positive sum (equivalently, a bipartition whose two color classes have unequal sizes). -/
def IsUnbalancedBipartite [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ ρ : V → ℤ, G.IsBipartiteChar ρ ∧ 0 < ∑ v : V, ρ v

/-- Definitional expansion of `SimpleGraph.IsUnbalancedBipartite`. -/
lemma isUnbalancedBipartite_def [Fintype V] (G : SimpleGraph V) :
    G.IsUnbalancedBipartite = ∃ ρ : V → ℤ, G.IsBipartiteChar ρ ∧ 0 < ∑ v : V, ρ v :=
  rfl

/-- An unbalanced bipartite graph is bipartite. -/
theorem IsUnbalancedBipartite.isBipartite [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnbalancedBipartite) : G.IsBipartite :=
  let ⟨_, hρ, _⟩ := hG
  hρ.isBipartite

/-- An unbalanced bipartite graph has a nonempty vertex set. -/
theorem IsUnbalancedBipartite.nonempty [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnbalancedBipartite) : Nonempty V := by
  obtain ⟨_, _, hpos⟩ := hG
  by_contra hem
  rw [not_nonempty_iff] at hem
  simp at hpos

/-- A finite graph is unbalanced bipartite if and only if it admits a `Bool` coloring whose two
color classes have different cardinalities. -/
theorem isUnbalancedBipartite_iff_exists_coloring [Fintype V] (G : SimpleGraph V) :
    G.IsUnbalancedBipartite ↔ ∃ c : G.Coloring Bool,
      (Finset.univ.filter fun v ↦ c v = false).card ≠
        (Finset.univ.filter fun v ↦ c v = true).card := by
  classical
  constructor
  · rintro ⟨ρ, hρ, hpos⟩
    refine ⟨hρ.toColoring, ?_⟩
    have hsum :
        (∑ v : V, ρ v) =
          ((Finset.univ.filter fun v ↦ hρ.toColoring v = true).card : ℤ) -
            ((Finset.univ.filter fun v ↦ hρ.toColoring v = false).card : ℤ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun v ↦ hρ.toColoring v = true) (f := ρ)
      have hT : ∑ v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = true), ρ v =
          ((Finset.univ.filter fun v ↦ hρ.toColoring v = true).card : ℤ) := by
        calc
          ∑ v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = true), ρ v
            = ∑ _v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = true), (1 : ℤ) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have ht : hρ.toColoring v = true := (Finset.mem_filter.mp hv).2
                simpa using ht
          _ = ((Finset.univ.filter fun v ↦ hρ.toColoring v = true).card : ℤ) := by simp
      have hF_flt :
          Finset.univ.filter (fun v ↦ ¬ hρ.toColoring v = true) =
            Finset.univ.filter (fun v ↦ hρ.toColoring v = false) := by
        ext v
        simp
      have hF : ∑ v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = false), ρ v =
          -((Finset.univ.filter fun v ↦ hρ.toColoring v = false).card : ℤ) := by
        calc
          ∑ v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = false), ρ v
            = ∑ _v ∈ Finset.univ.filter (fun v ↦ hρ.toColoring v = false), (-1 : ℤ) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hf : hρ.toColoring v = false := (Finset.mem_filter.mp hv).2
                rcases hρ.1 v with h | h
                · simp [h] at hf
                · exact h
          _ = -((Finset.univ.filter fun v ↦ hρ.toColoring v = false).card : ℤ) := by simp
      rw [hF_flt, hT, hF] at hsplit
      omega
    omega
  · rintro ⟨c, hne⟩
    have hsum :
        ∑ v : V, c.toBipartiteChar v =
          ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) -
            ((Finset.univ.filter fun v ↦ c v = true).card : ℤ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun v ↦ c v = false) (f := c.toBipartiteChar)
      have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ c v = false), c.toBipartiteChar v =
          ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) := by
        calc
          ∑ v ∈ Finset.univ.filter (fun v ↦ c v = false), c.toBipartiteChar v
            = ∑ _v ∈ Finset.univ.filter (fun v ↦ c v = false), (1 : ℤ) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                simp [(Finset.mem_filter.mp hv).2]
          _ = ((Finset.univ.filter fun v ↦ c v = false).card : ℤ) := by simp
      have h1_flt : Finset.univ.filter (fun v ↦ ¬ c v = false) =
          Finset.univ.filter (fun v ↦ c v = true) := by
        ext v
        simp [Bool.not_eq_false]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v ↦ c v = true), c.toBipartiteChar v =
          -((Finset.univ.filter fun v ↦ c v = true).card : ℤ) := by
        calc
          ∑ v ∈ Finset.univ.filter (fun v ↦ c v = true), c.toBipartiteChar v
            = ∑ _v ∈ Finset.univ.filter (fun v ↦ c v = true), (-1 : ℤ) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                simp [(Finset.mem_filter.mp hv).2]
          _ = -((Finset.univ.filter fun v ↦ c v = true).card : ℤ) := by simp
      rw [h1_flt, h0, h1] at hsplit
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨fun v ↦ -c.toBipartiteChar v, c.isBipartiteChar_toBipartiteChar.neg, ?_⟩
      rw [Finset.sum_neg_distrib, hsum]
      omega
    · refine ⟨c.toBipartiteChar, c.isBipartiteChar_toBipartiteChar, ?_⟩
      rw [hsum]
      omega

/-- A partition map $\tau : V(G) \to \mathrm{Bool}$ induces a *matching cut* of `G` if the edges
between its two fibers form a matching, i.e., every vertex has at most one neighbor in the
opposite fiber. -/
def IsMatchingCut (G : SimpleGraph V) (τ : V → Bool) : Prop :=
  ∀ ⦃x y₁ y₂ : V⦄, G.Adj x y₁ → G.Adj x y₂ → τ x ≠ τ y₁ → τ x ≠ τ y₂ → y₁ = y₂

/-- Definitional expansion of `SimpleGraph.IsMatchingCut`. -/
lemma isMatchingCut_def (G : SimpleGraph V) (τ : V → Bool) :
    G.IsMatchingCut τ =
      (∀ ⦃x y₁ y₂ : V⦄, G.Adj x y₁ → G.Adj x y₂ → τ x ≠ τ y₁ → τ x ≠ τ y₂ → y₁ = y₂) :=
  rfl

@[simp, grind =]
lemma isMatchingCut_iff {G : SimpleGraph V} {τ : V → Bool} :
    G.IsMatchingCut τ ↔
      ∀ ⦃x y₁ y₂ : V⦄, G.Adj x y₁ → G.Adj x y₂ → τ x ≠ τ y₁ → τ x ≠ τ y₂ → y₁ = y₂ :=
  Iff.rfl

/-- Graph isomorphisms preserve matching cuts. -/
theorem Iso.isMatchingCut_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {τ : W → Bool} : H.IsMatchingCut τ ↔ G.IsMatchingCut (τ ∘ e) := by
  constructor
  · intro hτ x y₁ y₂ h₁ h₂ ht₁ ht₂
    exact e.injective (hτ (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂) ht₁ ht₂)
  · intro hτ x y₁ y₂ h₁ h₂ ht₁ ht₂
    have he := hτ (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)
      (by simpa using ht₁) (by simpa using ht₂)
    exact e.symm.injective he

end BipartitionAndMatchingCut

section Witnesses

private lemma indepNum_pathGraph_two : (pathGraph 2).indepNum = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (pathGraph 2).exists_isNIndepSet_indepNum
    have hsub : S.card ≤ 1 := by
      by_contra hgt
      have hcard2 : S.card ≤ 2 := by
        simpa using (S.card_le_univ : S.card ≤ (Finset.univ : Finset (Fin 2)).card)
      have hS2 : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
      have h0 : (0 : Fin 2) ∈ S := hS2 ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 2) ∈ S := hS2 ▸ Finset.mem_univ 1
      exact hS.isIndepSet h0 h1 (by decide) (by simp [pathGraph_adj])
    exact hS.card_eq ▸ hsub
  · have h0 : (pathGraph 2).IsIndepSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    simpa using h0.card_le_indepNum

/-- Benchmark witness: `pathGraph 2` ($K_2$) has graph sensitivity $1$. -/
theorem graphSensitivity_pathGraph_two : (pathGraph 2).graphSensitivity = 1 := by
  refine le_antisymm ?_ ?_
  · rw [graphSensitivity_def]
    have h := excessSensitivity_le_of_exists (G := pathGraph 2) (t := 1)
      (U := Finset.univ) (by simp [indepNum_pathGraph_two])
    refine h.trans ?_
    refine induceMaxDegree_le_iff_card_filter.mpr fun u _ ↦ ?_
    fin_cases u <;> decide
  · exact one_le_graphSensitivity (by
      intro hbot
      have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
      rw [hbot] at h01
      exact h01)

private lemma indepNum_pathGraph_three : (pathGraph 3).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (pathGraph 3).exists_isNIndepSet_indepNum
    have hnot : ¬ (S.card = 3) := by
      intro h3
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h3)
      have h0 : (0 : Fin 3) ∈ S := hSu ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 3) ∈ S := hSu ▸ Finset.mem_univ 1
      exact hS.isIndepSet h0 h1 (by decide) (by simp [pathGraph_adj])
    have hle : S.card ≤ 3 := by simpa using S.card_le_univ
    rw [← hS.card_eq]
    omega
  · have hind : (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      intro a ha b hb hab
      fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
    simpa using hind.card_le_indepNum

/-- Benchmark witness: `pathGraph 3` ($P_3$) has dissociation number $2$. -/
theorem dissociationNumber_pathGraph_three : (pathGraph 3).dissociationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let dec0 : DecidableRel (pathGraph 3).Adj := Classical.decRel (pathGraph 3).Adj
    rw [dissociationNumber_def]
    refine csSup_le (nonempty_dissociationNumber_set (pathGraph 3) dec0) ?_
    rintro n ⟨U, rfl, hU⟩
    by_contra hgt
    have hcard : U.card ≤ 3 := by simpa using U.card_le_univ
    have hU3 : U.card = 3 := by omega
    have hUu : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hU3)
    have h1 := @induceMaxDegree_le_iff_card_filter _ (pathGraph 3) dec0 U 1 |>.mp hU
      (1 : Fin 3) (hUu ▸ Finset.mem_univ 1)
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆
        @Finset.filter (Fin 3) (fun v ↦ (pathGraph 3).Adj 1 v) (fun v ↦ dec0 1 v) U := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hUu ▸ Finset.mem_univ x, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [pathGraph_adj]
      · rw [Finset.mem_singleton.mp hx']; simp [pathGraph_adj]
    have hle2 : 2 ≤ (@Finset.filter (Fin 3) (fun v ↦ (pathGraph 3).Adj 1 v)
        (fun v ↦ dec0 1 v) U).card := by
      simpa [Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)] using Finset.card_le_card hsub
    omega
  · exact indepNum_pathGraph_three ▸ indepNum_le_dissociationNumber (pathGraph 3)

/-- Benchmark witness: `pathGraph 3` ($P_3$) has graph sensitivity $2$. -/
theorem graphSensitivity_pathGraph_three : (pathGraph 3).graphSensitivity = 2 := by
  refine le_antisymm ?_ ?_
  · rw [graphSensitivity_def]
    have h := excessSensitivity_le_of_exists (G := pathGraph 3) (t := 1)
      (U := Finset.univ) (by simp [indepNum_pathGraph_three])
    refine h.trans ?_
    refine induceMaxDegree_le_iff_card_filter.mpr fun u _ ↦ ?_
    fin_cases u <;> decide
  · have hne : (pathGraph 3) ≠ ⊥ := by
      intro hbot
      have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
      rw [hbot] at hadj
      exact hadj
    have hge1 := one_le_graphSensitivity hne
    have hne1 : (pathGraph 3).graphSensitivity ≠ 1 := by
      intro heq
      rw [graphSensitivity_eq_one_iff hne, indepNum_pathGraph_three,
        dissociationNumber_pathGraph_three] at heq
      omega
    omega

/-- Benchmark witness: `pathGraph 4` ($P_4$) has dissociation number $3$. -/
theorem dissociationNumber_pathGraph_four : (pathGraph 4).dissociationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let dec0 : DecidableRel (pathGraph 4).Adj := Classical.decRel (pathGraph 4).Adj
    rw [dissociationNumber_def]
    refine csSup_le (nonempty_dissociationNumber_set (pathGraph 4) dec0) ?_
    rintro n ⟨U, rfl, hU⟩
    by_contra hgt
    have hcard : U.card ≤ 4 := by simpa using U.card_le_univ
    have hU4 : U.card = 4 := by omega
    have hUu : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hU4)
    have h1 := @induceMaxDegree_le_iff_card_filter _ (pathGraph 4) dec0 U 1 |>.mp hU
      (1 : Fin 4) (hUu ▸ Finset.mem_univ 1)
    have hsub : ({0, 2} : Finset (Fin 4)) ⊆
        @Finset.filter (Fin 4) (fun v ↦ (pathGraph 4).Adj 1 v) (fun v ↦ dec0 1 v) U := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hUu ▸ Finset.mem_univ x, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [pathGraph_adj]
      · rw [Finset.mem_singleton.mp hx']; simp [pathGraph_adj]
    have hle2 : 2 ≤ (@Finset.filter (Fin 4) (fun v ↦ (pathGraph 4).Adj 1 v)
        (fun v ↦ dec0 1 v) U).card := by
      simpa [Finset.card_pair (by decide : (0 : Fin 4) ≠ 2)] using Finset.card_le_card hsub
    omega
  · have hmax : (pathGraph 4).induceMaxDegree ({0, 1, 3} : Finset (Fin 4)) ≤ 1 := by
      refine induceMaxDegree_le_iff_card_filter.mpr fun u hu ↦ ?_
      fin_cases u <;> simp at hu <;> decide
    simpa using card_le_dissociationNumber hmax

/-- Positive witness: `pathGraph 3` ($P_3$) is unbalanced bipartite. -/
theorem isUnbalancedBipartite_pathGraph_three : (pathGraph 3).IsUnbalancedBipartite := by
  refine (isUnbalancedBipartite_iff_exists_coloring (pathGraph 3)).mpr ⟨pathGraph.bicoloring 3, ?_⟩
  decide

/-- Negative witness: `pathGraph 2` ($K_2$) is not unbalanced bipartite. -/
theorem not_isUnbalancedBipartite_pathGraph_two : ¬ (pathGraph 2).IsUnbalancedBipartite := by
  rintro ⟨ρ, hρ, hpos⟩
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hsum : ∑ v : Fin 2, ρ v = ρ 0 + ρ 1 := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [hρ.2 hadj] at hsum
  omega

end Witnesses

end SimpleGraph
