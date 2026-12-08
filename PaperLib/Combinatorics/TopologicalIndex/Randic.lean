/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.WeightedSpectrum.Weights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Component Regularity, Biregular Graphs, and Generalised Randić Indices

Unified (under standard Lean axioms) theory of component regularity, $(r, s)$-biregularity,
complete bipartite degree profiles, and the generalised and classical Randić indices on simple
graphs:

1. **Component regularity**: `SimpleGraph.IsComponentRegular` (locally finite graphs with constant
   degree on each connected component), equivalence with edgewise degree equality
   (`isComponentRegular_iff_adj_degree_eq`) and regularity of each induced component graph
   (`ConnectedComponent.degree_toSimpleGraph`,
   `isComponentRegular_iff_forall_toSimpleGraph_isRegular`), implication from global regularity
   (`IsRegular.isComponentRegular`), isomorphism invariance (`Iso.isComponentRegular_iff`), and
   disjoint-sum characterization (`isComponentRegular_sum_iff`).
2. **`(r, s)`-Biregularity and complete bipartite API**: `SimpleGraph.IsBiregularOfDegrees`,
   symmetry (`isBiregularOfDegrees_comm`), diagonal equivalence with regularity
   (`isBiregularOfDegrees_self_iff`), bipartiteness when `r ≠ s`
   (`IsBiregularOfDegrees.isBipartite`), isomorphism invariance (`Iso.isBiregularOfDegrees_iff`),
   and complete bipartite graph `completeBipartiteGraph (Fin r) (Fin s)` degree, edge-count,
   biregularity, `minDegree`, and `maxDegree` formulas.
3. **Generalised and classical Randić indices**: `SimpleGraph.generalRandicIndex` ($R_\alpha$)
   and `SimpleGraph.randicIndex` ($R = R_{-1/2}$), bridges to `degreeTopologicalIndex` and
   `SimpleGraph.randicWeight`, `⊥` vanishing, nonnegativity, `α = 0` (`|E|`) and `α = 1` (`M₂`)
   specializations, regular and component-regular formulas (including $R(G) = |V| / 2$ whenever
   every vertex has degree $\ge 1$), `(r, s)`-biregular formulas via the dart-sum identity with
   $1 / d_u + 1 / d_v$, complete and complete bipartite evaluations, isomorphism invariance, and
   disjoint-sum additivity.
4. **Concrete `[Nontrivial]` witnesses**: positive and negative separation witnesses on $K_3$
   (`⊤ : SimpleGraph (Fin 3)`), $K_{1, 2}$ (`completeBipartiteGraph (Fin 1) (Fin 2)`), and
   $K_2 \sqcup K_3$ (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`).

## Main declarations

- `SimpleGraph.IsComponentRegular`, `SimpleGraph.isComponentRegular_def`,
  `SimpleGraph.isComponentRegular_iff`, `SimpleGraph.isComponentRegular_iff_reachable_degree_eq`,
  `SimpleGraph.isComponentRegular_iff_adj_degree_eq`,
  `SimpleGraph.ConnectedComponent.degree_toSimpleGraph`,
  `SimpleGraph.isComponentRegular_iff_forall_toSimpleGraph_isRegular`,
  `SimpleGraph.IsRegularOfDegree.isComponentRegular`, `SimpleGraph.IsRegular.isComponentRegular`,
  `SimpleGraph.Iso.isComponentRegular_iff`, `SimpleGraph.isComponentRegular_sum_iff`.
- `SimpleGraph.IsBiregularOfDegrees`, `SimpleGraph.isBiregularOfDegrees_def`,
  `SimpleGraph.isBiregularOfDegrees_iff`, `SimpleGraph.isBiregularOfDegrees_comm`,
  `SimpleGraph.isBiregularOfDegrees_self_iff`,
  `SimpleGraph.IsRegularOfDegree.isBiregularOfDegrees`,
  `SimpleGraph.IsBiregularOfDegrees.isBipartite`, `SimpleGraph.Iso.isBiregularOfDegrees_iff`,
  `SimpleGraph.degree_completeBipartiteGraph_fin_inl`,
  `SimpleGraph.degree_completeBipartiteGraph_fin_inr`,
  `SimpleGraph.card_edgeFinset_completeBipartiteGraph_fin`,
  `SimpleGraph.isBiregularOfDegrees_completeBipartiteGraph`,
  `SimpleGraph.minDegree_completeBipartiteGraph`,
  `SimpleGraph.maxDegree_completeBipartiteGraph`.
- `SimpleGraph.generalRandicIndex`, `SimpleGraph.randicIndex`,
  `SimpleGraph.generalRandicIndex_def`, `SimpleGraph.randicIndex_def`,
  `SimpleGraph.generalRandicIndex_eq_sum_edgeFinset`,
  `SimpleGraph.generalRandicIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.randicIndex_eq_edgeDegreeSum_randicWeight`,
  `SimpleGraph.randicIndex_eq_degreeTopologicalIndex_randicWeight`,
  `SimpleGraph.generalRandicIndex_bot`, `SimpleGraph.randicIndex_bot`,
  `SimpleGraph.generalRandicIndex_nonneg`, `SimpleGraph.randicIndex_nonneg`,
  `SimpleGraph.generalRandicIndex_zero`, `SimpleGraph.generalRandicIndex_one`,
  `SimpleGraph.IsRegularOfDegree.generalRandicIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.generalRandicIndex_eq_card`,
  `SimpleGraph.IsRegularOfDegree.randicIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.randicIndex_eq_card`,
  `SimpleGraph.IsComponentRegular.randicIndex_eq_card`,
  `SimpleGraph.IsBiregularOfDegrees.generalRandicIndex_eq`,
  `SimpleGraph.IsBiregularOfDegrees.randicIndex_eq`,
  `SimpleGraph.generalRandicIndex_top`, `SimpleGraph.randicIndex_top`,
  `SimpleGraph.randicIndex_top_of_nontrivial`,
  `SimpleGraph.generalRandicIndex_completeBipartiteGraph`,
  `SimpleGraph.generalRandicIndex_completeBipartiteGraph_of_pos`,
  `SimpleGraph.randicIndex_completeBipartiteGraph`,
  `SimpleGraph.Iso.generalRandicIndex_eq`, `SimpleGraph.Iso.randicIndex_eq`,
  `SimpleGraph.generalRandicIndex_sum`, `SimpleGraph.randicIndex_sum`.
- `SimpleGraph.isBiregularOfDegrees_top_fin_three`,
  `SimpleGraph.not_isBiregularOfDegrees_top_fin_three_one_two`,
  `SimpleGraph.randicIndex_top_fin_three`,
  `SimpleGraph.isBiregularOfDegrees_completeBipartiteGraph_one_two`,
  `SimpleGraph.not_isRegular_completeBipartiteGraph_one_two`,
  `SimpleGraph.randicIndex_completeBipartiteGraph_one_two`,
  `SimpleGraph.isComponentRegular_top_fin_two_sum_top_fin_three`,
  `SimpleGraph.not_isRegular_top_fin_two_sum_top_fin_three`,
  `SimpleGraph.randicIndex_top_fin_two_sum_top_fin_three`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Component Regularity (`IsComponentRegular`) -/

section ComponentRegularity

variable {V W : Type*}

private lemma sum_degree_inl {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    [Fintype ((G ⊕g H).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => ⟨u, (sum_adj_inl (H := H)).mp hx⟩
        | .inr w => False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, (sum_adj_inl (H := H)).mpr hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr w => exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma sum_degree_inr {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w (Adj.symm hx))
        | .inr z => ⟨z, (sum_adj_inr (G := G)).mp hx⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, (sum_adj_inr (G := G)).mpr hz⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl v => exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w (Adj.symm hx))
        | inr _ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- A locally finite simple graph is **component-regular** if every connected component has a
constant vertex degree. -/
def IsComponentRegular (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ c : G.ConnectedComponent, ∃ d : ℕ, ∀ v ∈ c, G.degree v = d

/-- Definitional unfolding of `SimpleGraph.IsComponentRegular`. -/
theorem isComponentRegular_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsComponentRegular ↔ ∀ c : G.ConnectedComponent, ∃ d : ℕ, ∀ v ∈ c, G.degree v = d :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsComponentRegular`. -/
@[simp, grind =]
theorem isComponentRegular_iff (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsComponentRegular ↔ ∀ c : G.ConnectedComponent, ∃ d : ℕ, ∀ v ∈ c, G.degree v = d :=
  Iff.rfl

/-- A locally finite simple graph is component-regular if and only if reachable vertices have
equal degrees. -/
theorem isComponentRegular_iff_reachable_degree_eq (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsComponentRegular ↔ ∀ ⦃u v : V⦄, G.Reachable u v → G.degree u = G.degree v := by
  constructor
  · intro h u v huv
    obtain ⟨d, hd⟩ := h (G.connectedComponentMk u)
    have hu : u ∈ G.connectedComponentMk u := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ G.connectedComponentMk u :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound huv.symm)
    exact (hd u hu).trans (hd v hv).symm
  · intro h c
    obtain ⟨u, rfl⟩ := c.exists_rep
    refine ⟨G.degree u, fun v hv ↦ ?_⟩
    have hr : G.Reachable v u :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv)
    exact h hr

/-- A locally finite simple graph is component-regular if and only if adjacent vertices always have
equal degrees. -/
theorem isComponentRegular_iff_adj_degree_eq (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsComponentRegular ↔ ∀ ⦃u v : V⦄, G.Adj u v → G.degree u = G.degree v := by
  rw [isComponentRegular_iff_reachable_degree_eq]
  constructor
  · intro h u v huv
    exact h huv.reachable
  · intro h u v huv
    obtain ⟨p⟩ := huv
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (h hadj).trans ih

/-- Every vertex `u` of a connected component `c` has the same degree in `c.toSimpleGraph` as in
the ambient finite graph `G`. -/
theorem ConnectedComponent.degree_toSimpleGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj] (u : c) :
    c.toSimpleGraph.degree u = G.degree u.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, (c.toSimpleGraph_adj u.2 w.2).mp hw⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨⟨w, c.mem_supp_of_adj_mem_supp u.2 hw⟩, (c.toSimpleGraph_adj u.2 _).mpr hw⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- A finite simple graph is component-regular if and only if every connected component graph
`c.toSimpleGraph` is regular. -/
theorem isComponentRegular_iff_forall_toSimpleGraph_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsComponentRegular ↔
      ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
        c.toSimpleGraph.IsRegular := by
  classical
  constructor
  · intro h c _ _
    obtain ⟨d, hd⟩ := h c
    refine ⟨d, fun u ↦ ?_⟩
    rw [c.degree_toSimpleGraph u]
    exact hd u.1 u.2
  · intro h c
    have hcFin : Fintype c := Fintype.ofFinite c
    obtain ⟨d, hd⟩ := h c
    refine ⟨d, fun v hv ↦ ?_⟩
    rw [← c.degree_toSimpleGraph ⟨v, hv⟩]
    exact hd ⟨v, hv⟩

/-- Every `d`-regular locally finite simple graph is component-regular. -/
theorem IsRegularOfDegree.isComponentRegular {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.IsComponentRegular :=
  fun _ ↦ ⟨d, fun v _ ↦ h v⟩

/-- Every regular locally finite simple graph is component-regular. -/
theorem IsRegular.isComponentRegular {G : SimpleGraph V} [G.LocallyFinite] (h : G.IsRegular) :
    G.IsComponentRegular := by
  obtain ⟨d, hd⟩ := h
  exact hd.isComponentRegular

/-- Graph isomorphisms preserve `SimpleGraph.IsComponentRegular`. -/
theorem Iso.isComponentRegular_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    G.IsComponentRegular ↔ H.IsComponentRegular := by
  rw [isComponentRegular_iff_adj_degree_eq, isComponentRegular_iff_adj_degree_eq]
  constructor
  · intro h x y hxy
    have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
    simpa [e.degree_eq] using h hxy'
  · intro h u v huv
    rw [← e.degree_eq u, ← e.degree_eq v]
    exact h (e.map_rel_iff.mpr huv)

/-- The disjoint union `G ⊕g H` is component-regular if and only if both `G` and `H` are
component-regular. -/
theorem isComponentRegular_sum_iff [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [G.LocallyFinite] [H.LocallyFinite] :
    (G ⊕g H).IsComponentRegular ↔ G.IsComponentRegular ∧ H.IsComponentRegular := by
  rw [isComponentRegular_iff_adj_degree_eq, isComponentRegular_iff_adj_degree_eq,
    isComponentRegular_iff_adj_degree_eq]
  constructor
  · intro h
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun w₁ w₂ hw ↦ ?_⟩
    · have hadj : (G ⊕g H).Adj (.inl u₁) (.inl u₂) := sum_adj_inl.mpr hu
      simpa [sum_degree_inl] using h hadj
    · have hadj : (G ⊕g H).Adj (.inr w₁) (.inr w₂) := sum_adj_inr.mpr hw
      simpa [sum_degree_inr] using h hadj
  · rintro ⟨hG, hH⟩ (u₁ | w₁) (u₂ | w₂) hadj
    · rw [sum_degree_inl, sum_degree_inl]
      exact hG (sum_adj_inl.mp hadj)
    · exact False.elim (not_adj_sum_inl_inr u₁ w₂ hadj)
    · exact False.elim (not_adj_sum_inl_inr u₂ w₁ hadj.symm)
    · rw [sum_degree_inr, sum_degree_inr]
      exact hH (sum_adj_inr.mp hadj)

end ComponentRegularity

/-! ### 2. `(r, s)`-Biregularity and Complete Bipartite Graphs -/

section Biregularity

variable {V W : Type*}

/-- A locally finite simple graph is **`(r, s)`-biregular** if every vertex has degree `r` or `s`
and every edge connects a vertex of degree `r` to a vertex of degree `s`. -/
def IsBiregularOfDegrees (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) : Prop :=
  (∀ u : V, G.degree u = r ∨ G.degree u = s) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (G.degree u = r ∧ G.degree v = s) ∨ (G.degree u = s ∧ G.degree v = r)

/-- Definitional unfolding of `SimpleGraph.IsBiregularOfDegrees`. -/
theorem isBiregularOfDegrees_def (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) :
    G.IsBiregularOfDegrees r s ↔
      (∀ u : V, G.degree u = r ∨ G.degree u = s) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = r ∧ G.degree v = s) ∨ (G.degree u = s ∧ G.degree v = r) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsBiregularOfDegrees`. -/
@[simp, grind =]
theorem isBiregularOfDegrees_iff (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) :
    G.IsBiregularOfDegrees r s ↔
      (∀ u : V, G.degree u = r ∨ G.degree u = s) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          (G.degree u = r ∧ G.degree v = s) ∨ (G.degree u = s ∧ G.degree v = r) :=
  Iff.rfl

/-- Symmetry in the degree parameters `(r, s)` of `SimpleGraph.IsBiregularOfDegrees`. -/
theorem isBiregularOfDegrees_comm (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) :
    G.IsBiregularOfDegrees r s ↔ G.IsBiregularOfDegrees s r := by
  simp only [isBiregularOfDegrees_iff, or_comm]

/-- A locally finite simple graph is `(r, r)`-biregular if and only if it is `r`-regular. -/
theorem isBiregularOfDegrees_self_iff (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ) :
    G.IsBiregularOfDegrees r r ↔ G.IsRegularOfDegree r := by
  refine ⟨fun h u ↦ ?_, fun h ↦ ⟨fun u ↦ Or.inl (h u), fun _ _ _ ↦ Or.inl ⟨h _, h _⟩⟩⟩
  rcases h.1 u with hu | hu <;> exact hu

/-- Every `d`-regular locally finite simple graph is `(d, d)`-biregular. -/
theorem IsRegularOfDegree.isBiregularOfDegrees {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.IsBiregularOfDegrees d d :=
  (isBiregularOfDegrees_self_iff G d).mpr h

/-- Any `(r, s)`-biregular locally finite simple graph with `r ≠ s` is bipartite. -/
theorem IsBiregularOfDegrees.isBipartite {G : SimpleGraph V} [G.LocallyFinite] {r s : ℕ}
    (h : G.IsBiregularOfDegrees r s) (hrs : r ≠ s) : G.IsBipartite := by
  refine ⟨Coloring.mk (fun u ↦ if G.degree u = r then (0 : Fin 2) else 1) fun {u v} huv ↦ ?_⟩
  rcases h.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, hrs.symm]

/-- Graph isomorphisms preserve `SimpleGraph.IsBiregularOfDegrees`. -/
theorem Iso.isBiregularOfDegrees_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (r s : ℕ) :
    G.IsBiregularOfDegrees r s ↔ H.IsBiregularOfDegrees r s := by
  constructor
  · intro h
    refine ⟨fun w ↦ ?_, fun x y hxy ↦ ?_⟩
    · simpa [e.apply_symm_apply, e.degree_eq] using h.1 (e.symm w)
    · have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
      simpa [e.apply_symm_apply, e.degree_eq] using h.2 hxy'
  · intro h
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [← e.degree_eq v]
      exact h.1 (e v)
    · rw [← e.degree_eq u, ← e.degree_eq v]
      exact h.2 (e.map_rel_iff.mpr huv)

/-- Every left-part vertex `Sum.inl u` of `completeBipartiteGraph (Fin r) (Fin s)` has degree
`s`. -/
@[simp]
theorem degree_completeBipartiteGraph_fin_inl (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] (u : Fin r) :
    (completeBipartiteGraph (Fin r) (Fin s)).degree (.inl u) = s := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by simp at hx)
        | .inr v => v
      invFun := fun v ↦ ⟨.inr v, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => simp at hx
        | inr _ => rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin s)

/-- Every right-part vertex `Sum.inr v` of `completeBipartiteGraph (Fin r) (Fin s)` has degree
`r`. -/
@[simp]
theorem degree_completeBipartiteGraph_fin_inr (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] (v : Fin s) :
    (completeBipartiteGraph (Fin r) (Fin s)).degree (.inr v) = r := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => u
        | .inr _ => False.elim (by simp at hx)
      invFun := fun u ↦ ⟨.inl u, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr _ => simp at hx
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin r)

/-- The complete bipartite graph `completeBipartiteGraph (Fin r) (Fin s)` has `r * s` edges. -/
theorem card_edgeFinset_completeBipartiteGraph_fin (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    #(completeBipartiteGraph (Fin r) (Fin s)).edgeFinset = r * s := by
  have hsum := (completeBipartiteGraph (Fin r) (Fin s)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_completeBipartiteGraph_fin_inl, degree_completeBipartiteGraph_fin_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [mul_comm s r, ← two_mul] at hsum
  omega

/-- The complete bipartite graph `completeBipartiteGraph (Fin r) (Fin s)` is `(r, s)`-biregular.
-/
theorem isBiregularOfDegrees_completeBipartiteGraph (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).IsBiregularOfDegrees r s := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · cases x with
    | inl u => exact Or.inr (degree_completeBipartiteGraph_fin_inl r s u)
    | inr v => exact Or.inl (degree_completeBipartiteGraph_fin_inr r s v)
  · cases x <;> cases y <;> simp_all

/-- For `0 < r` and `0 < s`, the minimum degree of `completeBipartiteGraph (Fin r) (Fin s)` is
`min r s`. -/
theorem minDegree_completeBipartiteGraph {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).minDegree = min r s := by
  have hne : Nonempty (Fin r ⊕ Fin s) := ⟨.inl ⟨0, hr⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · simpa [degree_completeBipartiteGraph_fin_inr] using
        (completeBipartiteGraph (Fin r) (Fin s)).minDegree_le_degree (.inr ⟨0, hs⟩)
    · simpa [degree_completeBipartiteGraph_fin_inl] using
        (completeBipartiteGraph (Fin r) (Fin s)).minDegree_le_degree (.inl ⟨0, hr⟩)
  · refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
    cases x with
    | inl u => simp [degree_completeBipartiteGraph_fin_inl]
    | inr v => simp [degree_completeBipartiteGraph_fin_inr]

/-- For `0 < r` and `0 < s`, the maximum degree of `completeBipartiteGraph (Fin r) (Fin s)` is
`max r s`. -/
theorem maxDegree_completeBipartiteGraph {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).maxDegree = max r s := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
    cases x with
    | inl u => simp [degree_completeBipartiteGraph_fin_inl]
    | inr v => simp [degree_completeBipartiteGraph_fin_inr]
  · refine max_le ?_ ?_
    · simpa [degree_completeBipartiteGraph_fin_inr] using
        (completeBipartiteGraph (Fin r) (Fin s)).degree_le_maxDegree (.inr ⟨0, hs⟩)
    · simpa [degree_completeBipartiteGraph_fin_inl] using
        (completeBipartiteGraph (Fin r) (Fin s)).degree_le_maxDegree (.inl ⟨0, hr⟩)

end Biregularity

/-! ### 3. Generalised and Classical Randić Indices -/

section RandicDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **generalised Randić index** of order `α : ℝ`,
$R_\alpha(G) = \sum_{uv \in E(G)} (d_u d_v)^\alpha$. -/
noncomputable def generalRandicIndex (α : ℝ) : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm])

/-- Definitional unfolding of `SimpleGraph.generalRandicIndex`. -/
theorem generalRandicIndex_def (α : ℝ) :
    G.generalRandicIndex α =
      G.edgeDegreeSum (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm]) :=
  rfl

/-- The **classical Randić index** (connectivity index),
$R(G) = R_{-1/2}(G) = \sum_{uv \in E(G)} (d_u d_v)^{-1/2}$. -/
noncomputable def randicIndex : ℝ := G.generalRandicIndex (-1 / 2)

/-- Definitional unfolding of `SimpleGraph.randicIndex`. -/
theorem randicIndex_def : G.randicIndex = G.generalRandicIndex (-1 / 2) := rfl

/-- Explicit sum-over-edges representation of `SimpleGraph.generalRandicIndex`. -/
theorem generalRandicIndex_eq_sum_edgeFinset (α : ℝ) :
    G.generalRandicIndex α =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u * G.degree v : ℕ) : ℝ) ^ α,
          fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := by
  rw [generalRandicIndex_def, edgeDegreeSum_def, edgeWeightSum_def]

/-- Bridge between `SimpleGraph.generalRandicIndex` and `SimpleGraph.degreeTopologicalIndex`. -/
theorem generalRandicIndex_eq_degreeTopologicalIndex (α : ℝ) :
    G.generalRandicIndex α = G.degreeTopologicalIndex fun x y ↦ (x * y) ^ α := by
  rw [generalRandicIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x * y) ^ α) (fun _ _ ↦ by rw [mul_comm])]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by simp only [Nat.cast_mul]

/-- Bridge between `SimpleGraph.randicIndex` and `SimpleGraph.edgeDegreeSum` with
`SimpleGraph.randicWeight`. -/
theorem randicIndex_eq_edgeDegreeSum_randicWeight :
    G.randicIndex = G.edgeDegreeSum (fun x y ↦ randicWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ randicWeight_comm _ _) := by
  rw [randicIndex_def, generalRandicIndex_def]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [randicWeight_def, Nat.cast_mul, Real.sqrt_eq_rpow]
  have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
  rw [hneg, Real.rpow_neg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact (one_div _).symm

/-- Bridge between `SimpleGraph.randicIndex` and `SimpleGraph.degreeTopologicalIndex` with
`SimpleGraph.randicWeight`. -/
theorem randicIndex_eq_degreeTopologicalIndex_randicWeight :
    G.randicIndex = G.degreeTopologicalIndex randicWeight := by
  rw [randicIndex_eq_edgeDegreeSum_randicWeight,
    G.degreeTopologicalIndex_eq_edgeDegreeSum randicWeight randicWeight_comm]

/-- The generalised Randić index vanishes on edgeless graphs `⊥`. -/
@[simp, grind =]
theorem generalRandicIndex_bot (α : ℝ) : (⊥ : SimpleGraph V).generalRandicIndex α = 0 :=
  edgeDegreeSum_bot _ _

/-- The classical Randić index vanishes on edgeless graphs `⊥`. -/
@[simp, grind =]
theorem randicIndex_bot : (⊥ : SimpleGraph V).randicIndex = 0 :=
  generalRandicIndex_bot _

/-- Unconditional nonnegativity of `SimpleGraph.generalRandicIndex`. -/
theorem generalRandicIndex_nonneg (α : ℝ) : 0 ≤ G.generalRandicIndex α :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Unconditional nonnegativity of `SimpleGraph.randicIndex`. -/
theorem randicIndex_nonneg : 0 ≤ G.randicIndex :=
  G.generalRandicIndex_nonneg _

/-- At order `0`, the generalised Randić index counts the edges of `G`. -/
theorem generalRandicIndex_zero : G.generalRandicIndex 0 = (#G.edgeFinset : ℝ) := by
  rw [generalRandicIndex_def]
  have h1 : G.edgeDegreeSum (fun x y ↦ ((x * y : ℕ) : ℝ) ^ (0 : ℝ))
      (fun _ _ ↦ by rw [mul_comm]) = G.edgeDegreeSum (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) :=
    G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ Real.rpow_zero _
  rw [h1, edgeDegreeSum_const, mul_one]

/-- At order `1`, the generalised Randić index equals the second Zagreb index `M₂(G)`. -/
theorem generalRandicIndex_one : G.generalRandicIndex 1 = G.secondZagrebIndex := by
  rw [generalRandicIndex_def, secondZagrebIndex_def]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by rw [Real.rpow_one, Nat.cast_mul]

end RandicDefs

section RandicSpecial

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma one_le_degree_of_biregular {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hb : G.IsBiregularOfDegrees r s) (u : V) : 1 ≤ G.degree u := by
  rcases hb.1 u with hu | hu <;> omega

/-- Generalised Randić index of a `d`-regular finite simple graph. -/
theorem IsRegularOfDegree.generalRandicIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) (α : ℝ) :
    G.generalRandicIndex α = (#G.edgeFinset : ℝ) * ((d : ℝ) ^ 2) ^ α := by
  rw [generalRandicIndex_def, h.edgeDegreeSum_eq]
  simp only [Nat.cast_mul, sq]

/-- Vertex-cardinality formula for the generalised Randić index of a `d`-regular graph with
`1 ≤ d`. -/
theorem IsRegularOfDegree.generalRandicIndex_eq_card {d : ℕ} (h : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (α : ℝ) :
    G.generalRandicIndex α = (d : ℝ) ^ (1 + 2 * α) / 2 * (Fintype.card V : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hhs : 2 * #G.edgeFinset = Fintype.card V * d := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (g := fun _ ↦ d) fun v _ ↦ h v, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
    exact this.symm
  have hedge : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 := by
    have hhsR : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
      exact_mod_cast hhs
    linarith
  have hpow : (d : ℝ) * ((d : ℝ) ^ 2) ^ α = (d : ℝ) ^ (1 + 2 * α) := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hdpos.le,
      Real.rpow_add hdpos, Real.rpow_one]
    simp only [Nat.cast_ofNat]
  rw [h.generalRandicIndex_eq α, hedge]
  calc ((Fintype.card V : ℝ) * (d : ℝ) / 2) * ((d : ℝ) ^ 2) ^ α
      = ((d : ℝ) * ((d : ℝ) ^ 2) ^ α) / 2 * (Fintype.card V : ℝ) := by ring
    _ = (d : ℝ) ^ (1 + 2 * α) / 2 * (Fintype.card V : ℝ) := by rw [hpow]

/-- Classical Randić index of a `d`-regular finite simple graph. -/
theorem IsRegularOfDegree.randicIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.randicIndex = (#G.edgeFinset : ℝ) / (d : ℝ) := by
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, h.edgeDegreeSum_eq,
    randicWeight_self (Nat.cast_nonneg d), mul_one_div]

/-- Vertex-cardinality formula $R(G) = |V| / 2$ for a `d`-regular finite simple graph with
`1 ≤ d`. -/
theorem IsRegularOfDegree.randicIndex_eq_card {d : ℕ} (h : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.randicIndex = (Fintype.card V : ℝ) / 2 := by
  rw [randicIndex_def, h.generalRandicIndex_eq_card hd (-1 / 2)]
  have hexp : (1 + 2 * (-1 / 2 : ℝ)) = 0 := by ring
  rw [hexp, Real.rpow_zero]
  ring

/-- Vertex-cardinality formula $R(G) = |V| / 2$ for any component-regular finite simple graph
without isolated vertices (`∀ u, 1 ≤ G.degree u`). -/
theorem IsComponentRegular.randicIndex_eq_card (h : G.IsComponentRegular)
    (hdeg : ∀ u : V, 1 ≤ G.degree u) :
    G.randicIndex = (Fintype.card V : ℝ) / 2 := by
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, edgeDegreeSum_def]
  have hsum :
      G.symEdgeWeightSum (fun u v ↦ randicWeight (G.degree u : ℝ) (G.degree v : ℝ))
          (fun _ _ ↦ randicWeight_comm _ _) =
        G.symEdgeWeightSum (fun u v ↦ 1 / (2 * (G.degree u : ℝ)) + 1 / (2 * (G.degree v : ℝ)))
          (fun _ _ ↦ add_comm _ _) := by
    refine G.edgeWeightSum_congr _ _ fun u v huv ↦ ?_
    have heq : G.degree u = G.degree v := (isComponentRegular_iff_adj_degree_eq G).mp h huv
    have hdv : (G.degree v : ℝ) ≠ 0 := by
      exact_mod_cast (show G.degree v ≠ 0 by have := hdeg v; omega)
    rw [heq, randicWeight_self (Nat.cast_nonneg _)]
    field_simp [hdv]
    ring
  rw [hsum, G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ 1 / (2 * (G.degree u : ℝ)))]
  have hterm : ∀ u : V, (G.degree u : ℝ) * (1 / (2 * (G.degree u : ℝ))) = 1 / 2 := fun u ↦ by
    have hdu : (G.degree u : ℝ) ≠ 0 := by
      exact_mod_cast (show G.degree u ≠ 0 by have := hdeg u; omega)
    field_simp [hdu]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact formula for the generalised Randić index of an `(r, s)`-biregular finite simple graph
with `1 ≤ r` and `1 ≤ s`, proved via the dart-sum identity with vertex weights `1 / d_u`. -/
theorem IsBiregularOfDegrees.generalRandicIndex_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hb : G.IsBiregularOfDegrees r s) (α : ℝ) :
    G.generalRandicIndex α =
      ((r * s : ℕ) : ℝ) ^ (1 + α) / ((r + s : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  have hrs_pos : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hr hs
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsum_pos : (r : ℝ) + (s : ℝ) ≠ 0 := by positivity
  have hdart :
      G.symEdgeWeightSum (fun u v ↦ 1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ))
          (fun _ _ ↦ add_comm _ _) = (Fintype.card V : ℝ) := by
    rw [G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ (1 : ℝ) / (G.degree u : ℝ))]
    have hterm : ∀ u : V, (G.degree u : ℝ) * (1 / (G.degree u : ℝ)) = 1 := fun u ↦ by
      have hdu : (G.degree u : ℝ) ≠ 0 := by
        exact_mod_cast (show G.degree u ≠ 0 by have := one_le_degree_of_biregular hr hs hb u; omega)
      field_simp [hdu]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [generalRandicIndex_def, edgeDegreeSum_def]
  have hedge :
      G.symEdgeWeightSum (fun u v ↦ ((G.degree u * G.degree v : ℕ) : ℝ) ^ α)
          (fun _ _ ↦ by rw [mul_comm]) =
        G.symEdgeWeightSum
          (fun u v ↦ (((r * s : ℕ) : ℝ) ^ (1 + α) / ((r + s : ℕ) : ℝ)) *
            (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)))
          (fun u v ↦ by rw [add_comm (1 / (G.degree u : ℝ))]) := by
    refine G.edgeWeightSum_congr _ _ fun u v huv ↦ ?_
    have hrpow : ((r * s : ℕ) : ℝ) ^ (1 + α) = ((r * s : ℕ) : ℝ) * ((r * s : ℕ) : ℝ) ^ α := by
      rw [Real.rpow_add hrs_pos, Real.rpow_one]
    rcases hb.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv, hrpow]
      push_cast
      field_simp [hr_pos.ne', hs_pos.ne', hsum_pos]
      ring
    · rw [hu, hv, mul_comm s r, hrpow]
      push_cast
      field_simp [hr_pos.ne', hs_pos.ne', hsum_pos]
  rw [hedge, G.edgeWeightSum_mul_left _ (fun _ _ ↦ add_comm _ _), hdart]

/-- Exact formula $R(G) = \frac{\sqrt{rs}}{r + s} |V|$ for an `(r, s)`-biregular finite simple
graph with `1 ≤ r` and `1 ≤ s`. -/
theorem IsBiregularOfDegrees.randicIndex_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hb : G.IsBiregularOfDegrees r s) :
    G.randicIndex =
      Real.sqrt ((r * s : ℕ) : ℝ) / ((r + s : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  rw [randicIndex_def, hb.generalRandicIndex_eq hr hs (-1 / 2)]
  have hexp : (1 + (-1 / 2 : ℝ)) = 1 / 2 := by ring
  rw [hexp, ← Real.sqrt_eq_rpow]

/-- Generalised Randić index of the complete graph `⊤ : SimpleGraph V`. -/
theorem generalRandicIndex_top [DecidableEq V] (α : ℝ) :
    (⊤ : SimpleGraph V).generalRandicIndex α =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) ^ α := by
  rw [IsRegularOfDegree.top.generalRandicIndex_eq α, card_edgeFinset_top_eq_card_choose_two]

/-- Classical Randić index of the complete graph `⊤ : SimpleGraph V`. -/
theorem randicIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).randicIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [IsRegularOfDegree.top.randicIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- On a nontrivial finite vertex type (`|V| ≥ 2`), the classical Randić index of `⊤` equals
`|V| / 2`. -/
theorem randicIndex_top_of_nontrivial [DecidableEq V] [Nontrivial V] :
    (⊤ : SimpleGraph V).randicIndex = (Fintype.card V : ℝ) / 2 := by
  have h1 : 1 ≤ Fintype.card V - 1 := by have := Fintype.one_lt_card (α := V); omega
  exact IsRegularOfDegree.top.randicIndex_eq_card h1

/-- Unconditional formula for the generalised Randić index of
`completeBipartiteGraph (Fin r) (Fin s)`. -/
theorem generalRandicIndex_completeBipartiteGraph (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] (α : ℝ) :
    (completeBipartiteGraph (Fin r) (Fin s)).generalRandicIndex α =
      ((r * s : ℕ) : ℝ) * ((r * s : ℕ) : ℝ) ^ α := by
  rw [generalRandicIndex_def]
  have hconst :
      (completeBipartiteGraph (Fin r) (Fin s)).edgeDegreeSum
          (fun x y ↦ ((x * y : ℕ) : ℝ) ^ α) (fun _ _ ↦ by rw [mul_comm]) =
        (completeBipartiteGraph (Fin r) (Fin s)).edgeDegreeSum
          (fun _ _ ↦ ((r * s : ℕ) : ℝ) ^ α) (fun _ _ ↦ rfl) := by
    refine (completeBipartiteGraph (Fin r) (Fin s)).edgeDegreeSum_congr _ _ fun x y hxy ↦ ?_
    rcases (isBiregularOfDegrees_completeBipartiteGraph r s).2 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
    · rw [hx, hy, mul_comm s r]
  rw [hconst, edgeDegreeSum_const, card_edgeFinset_completeBipartiteGraph_fin]

/-- Simplified power formula for the generalised Randić index of
`completeBipartiteGraph (Fin r) (Fin s)` when `0 < r` and `0 < s`. -/
theorem generalRandicIndex_completeBipartiteGraph_of_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] (α : ℝ) :
    (completeBipartiteGraph (Fin r) (Fin s)).generalRandicIndex α =
      ((r * s : ℕ) : ℝ) ^ (1 + α) := by
  have hrs_pos : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hs
  rw [generalRandicIndex_completeBipartiteGraph, Real.rpow_add hrs_pos, Real.rpow_one]

/-- Classical Randić index of `completeBipartiteGraph (Fin r) (Fin s)`: identically `√(r * s)`. -/
theorem randicIndex_completeBipartiteGraph (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).randicIndex = Real.sqrt ((r * s : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [randicIndex_def, generalRandicIndex_completeBipartiteGraph]
    simp
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [randicIndex_def, generalRandicIndex_completeBipartiteGraph]
      simp
    · rw [randicIndex_def, generalRandicIndex_completeBipartiteGraph_of_pos hr hs (-1 / 2)]
      have hexp : (1 + (-1 / 2 : ℝ)) = 1 / 2 := by ring
      rw [hexp, ← Real.sqrt_eq_rpow]

/-- Graph isomorphisms preserve `SimpleGraph.generalRandicIndex`. -/
theorem Iso.generalRandicIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) : G.generalRandicIndex α = H.generalRandicIndex α :=
  e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.randicIndex`. -/
theorem Iso.randicIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.randicIndex = H.randicIndex :=
  e.generalRandicIndex_eq (-1 / 2)

end RandicSpecial

section RandicSum

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Additivity of `SimpleGraph.generalRandicIndex` under disjoint sums `G ⊕g H`. -/
theorem generalRandicIndex_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (α : ℝ) :
    (G ⊕g H).generalRandicIndex α = G.generalRandicIndex α + H.generalRandicIndex α := by
  classical
  let eL : Sym2 V ↪ Sym2 (V ⊕ W) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let eR : Sym2 W ↪ Sym2 (V ⊕ W) :=
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hdisj : Disjoint (G.edgeFinset.map eL) (H.edgeFinset.map eR) := by
    rw [Finset.disjoint_left]
    intro e heL heR
    rcases Finset.mem_map.mp heL with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp heR with ⟨b, _, hab⟩
    induction a using Sym2.ind with | _ u₁ u₂ =>
    induction b using Sym2.ind with | _ w₁ w₂ =>
    simp [eL, eR] at hab
  have hunion :
      (G ⊕g H).edgeFinset = (G.edgeFinset.map eL).disjUnion (H.edgeFinset.map eR) hdisj := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_disjUnion, Finset.mem_map, eL, eR]
    cases x <;> cases y
    · simp only [sum_adj_inl, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        exact Or.inl ⟨s(_, _), h, rfl⟩
      · rintro (⟨a, ha, hae⟩ | ⟨b, _, hbe⟩)
        · induction a using Sym2.ind with | _ u₁ u₂ =>
          rw [Sym2.map_mk, Sym2.eq_iff] at hae
          rcases hae with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact ha
          · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact ha.symm
        · induction b using Sym2.ind with | _ w₁ w₂ =>
          simp at hbe
    · simp only [not_adj_sum_inl_inr, false_iff, not_or, not_exists, not_and]
      constructor
      · intro a _ hae
        induction a using Sym2.ind with | _ u₁ u₂ => simp at hae
      · intro b _ hbe
        induction b using Sym2.ind with | _ w₁ w₂ => simp at hbe
    · simp only [sum_adj, false_iff, not_or, not_exists, not_and]
      constructor
      · intro a _ hae
        induction a using Sym2.ind with | _ u₁ u₂ => simp at hae
      · intro b _ hbe
        induction b using Sym2.ind with | _ w₁ w₂ => simp at hbe
    · simp only [sum_adj_inr, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        exact Or.inr ⟨s(_, _), h, rfl⟩
      · rintro (⟨a, _, hae⟩ | ⟨b, hb, hbe⟩)
        · induction a using Sym2.ind with | _ u₁ u₂ => simp at hae
        · induction b using Sym2.ind with | _ w₁ w₂ =>
          rw [Sym2.map_mk, Sym2.eq_iff] at hbe
          rcases hbe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := Sum.inr.inj h1; obtain rfl := Sum.inr.inj h2; exact hb
          · obtain rfl := Sum.inr.inj h1; obtain rfl := Sum.inr.inj h2; exact hb.symm
  rw [generalRandicIndex_eq_sum_edgeFinset, generalRandicIndex_eq_sum_edgeFinset,
    generalRandicIndex_eq_sum_edgeFinset, hunion, Finset.sum_disjUnion, Finset.sum_map,
    Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u₁ u₂ =>
    simp [eL, sum_degree_inl]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ w₁ w₂ =>
    simp [eR, sum_degree_inr]

/-- Additivity of `SimpleGraph.randicIndex` under disjoint sums `G ⊕g H`. -/
theorem randicIndex_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).randicIndex = G.randicIndex + H.randicIndex :=
  generalRandicIndex_sum G H (-1 / 2)

end RandicSum

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is `(2, 2)`-biregular. -/
theorem isBiregularOfDegrees_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsBiregularOfDegrees 2 2 :=
  (IsRegularOfDegree.top (V := Fin 3)).isBiregularOfDegrees

/-- Negative witness: $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is not `(1, 2)`-biregular because
adjacent vertices both have degree `2`. -/
theorem not_isBiregularOfDegrees_top_fin_three_one_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBiregularOfDegrees 1 2 := by
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hd0 : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by simp
  have hd1 : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by simp
  rcases h.2 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Exact evaluation: $R(K_3) = 3 / 2$. -/
theorem randicIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).randicIndex = 3 / 2 := by
  rw [randicIndex_top_of_nontrivial]
  simp only [Fintype.card_fin]
  norm_num

/-- Positive witness: $K_{1, 2}$ (`completeBipartiteGraph (Fin 1) (Fin 2)`) is
`(1, 2)`-biregular. -/
theorem isBiregularOfDegrees_completeBipartiteGraph_one_two
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).IsBiregularOfDegrees 1 2 :=
  isBiregularOfDegrees_completeBipartiteGraph 1 2

/-- Negative witness: $K_{1, 2}$ (`completeBipartiteGraph (Fin 1) (Fin 2)`) is not regular. -/
theorem not_isRegular_completeBipartiteGraph_one_two
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 2)).IsRegular := by
  rintro ⟨d, hd⟩
  have h1 := hd (.inl 0)
  have h2 := hd (.inr 0)
  simp only [degree_completeBipartiteGraph_fin_inl, degree_completeBipartiteGraph_fin_inr] at h1 h2
  omega

/-- Exact evaluation: $R(K_{1, 2}) = \sqrt{2}$. -/
theorem randicIndex_completeBipartiteGraph_one_two
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).randicIndex = Real.sqrt 2 := by
  rw [randicIndex_completeBipartiteGraph]
  norm_num

/-- Positive witness: $K_2 \sqcup K_3$ (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`)
is component-regular. -/
theorem isComponentRegular_top_fin_two_sum_top_fin_three :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsComponentRegular :=
  (isComponentRegular_sum_iff _ _).mpr
    ⟨isRegular_top.isComponentRegular, isRegular_top.isComponentRegular⟩

/-- Negative witness: $K_2 \sqcup K_3$ (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`)
is not regular. -/
theorem not_isRegular_top_fin_two_sum_top_fin_three :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsRegular := by
  rintro ⟨d, hd⟩
  have h1 := hd (.inl 0)
  have h2 := hd (.inr 0)
  rw [sum_degree_inl] at h1
  rw [sum_degree_inr] at h2
  rw [complete_graph_degree] at h1 h2
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- Exact evaluation: $R(K_2 \sqcup K_3) = 5 / 2$ (agreeing with $|V| / 2$ without global
regularity). -/
theorem randicIndex_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex = 5 / 2 := by
  rw [randicIndex_sum, randicIndex_top_of_nontrivial, randicIndex_top_of_nontrivial]
  simp only [Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
