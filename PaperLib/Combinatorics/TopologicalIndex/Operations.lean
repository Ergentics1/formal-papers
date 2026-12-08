/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.Corona
public import PaperLib.Combinatorics.TopologicalIndex.SomborVariants

import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Degree-Based Topological Indices Under Join and Corona Graph Operations

Theory (under standard Lean axioms) of vertex degrees, edge counts, and degree-based additive
topological indices under the complete graph join `SimpleGraph.join` and the Frucht–Harary corona
product `SimpleGraph.corona` on finite simple graphs `G : SimpleGraph V` and `H : SimpleGraph W`:

1. **Corona degrees, edge counts, and join of complete graphs**:
   `SimpleGraph.degree_corona_inl` ($d_{G \odot H}(u) = d_G(u) + |W|$),
   `SimpleGraph.card_edgeFinset_corona` ($|E(G \odot H)| = |E(G)| + |V|(|W| + |E(H)|)$),
   `SimpleGraph.top_join_top`, and `SimpleGraph.topJoinTopIso` ($K_r + K_s \cong K_{r+s}$).
2. **Edge-weighted and degree-based additive sums under join and corona**:
   `SimpleGraph.edgeWeightSum_join`, `SimpleGraph.edgeDegreeSum_join`,
   `SimpleGraph.IsRegularOfDegree.edgeDegreeSum_join`,
   `SimpleGraph.edgeWeightSum_corona`, `SimpleGraph.edgeDegreeSum_corona`, and
   `SimpleGraph.IsRegularOfDegree.edgeDegreeSum_corona`.
3. **Elliptic Sombor and Euler Sombor index formulas and path degree sums**:
   specializations of `ellipticSomborIndex` and `eulerSomborIndex` to arbitrary and regular joins
   and coronas, plus reusable `pathGraph` vertex-sum and edge-sum decompositions.
4. **Concrete benchmarks**: explicit evaluations of `ellipticSomborIndex` and `eulerSomborIndex` on
   the small join `(pathGraph 2).join (pathGraph 3)` ($P_2 + P_3$) and the small corona
   `(⊤ : SimpleGraph (Fin 3)).corona (pathGraph 2)` ($K_3 \odot P_2$).

## Main declarations

- **Degrees, edge counts, and complete-graph join**: `SimpleGraph.degree_corona_inl`,
  `SimpleGraph.card_edgeFinset_corona`, `SimpleGraph.top_join_top`, `SimpleGraph.topJoinTopIso`.
- **Join edge-sum decompositions**: `SimpleGraph.edgeWeightSum_join`,
  `SimpleGraph.edgeDegreeSum_join`, `SimpleGraph.IsRegularOfDegree.edgeDegreeSum_join`,
  `SimpleGraph.ellipticSomborIndex_join`, `SimpleGraph.eulerSomborIndex_join`,
  `SimpleGraph.IsRegularOfDegree.ellipticSomborIndex_join`,
  `SimpleGraph.IsRegularOfDegree.eulerSomborIndex_join`.
- **Corona edge-sum decompositions**: `SimpleGraph.edgeWeightSum_corona`,
  `SimpleGraph.edgeDegreeSum_corona`, `SimpleGraph.IsRegularOfDegree.edgeDegreeSum_corona`,
  `SimpleGraph.ellipticSomborIndex_corona`, `SimpleGraph.eulerSomborIndex_corona`,
  `SimpleGraph.IsRegularOfDegree.ellipticSomborIndex_corona`,
  `SimpleGraph.IsRegularOfDegree.eulerSomborIndex_corona`.
- **Path degree sums and concrete benchmarks**: `SimpleGraph.sum_pathGraph_degree`,
  `SimpleGraph.edgeDegreeSum_pathGraph_two`, `SimpleGraph.edgeDegreeSum_pathGraph_of_three_le`,
  `SimpleGraph.ellipticSomborIndex_pathGraph_two_join_pathGraph_three`,
  `SimpleGraph.eulerSomborIndex_pathGraph_two_join_pathGraph_three`,
  `SimpleGraph.ellipticSomborIndex_top_fin_three_corona_pathGraph_two`,
  `SimpleGraph.eulerSomborIndex_top_fin_three_corona_pathGraph_two`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Corona Degrees, Edge Counts, and Complete-Graph Joins -/

section Structure

variable {V W : Type*}

/-- Base vertex degree in `G.corona H`: `(G.corona H).degree (.inl u) = G.degree u + |W|`. -/
theorem degree_corona_inl [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (u : V) :
    (G.corona H).degree (.inl u) = G.degree u + Fintype.card W := by
  classical
  let emb : W ↪ V ⊕ (V × W) := ⟨fun w ↦ .inr (u, w), fun _ _ h ↦ by simpa using h⟩
  have hnb : (G.corona H).neighborFinset (.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Finset.univ.map emb := by
    ext (v | ⟨v, w⟩)
    · simp [emb]
    · simp only [mem_neighborFinset, corona_adj_inl_inr, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl
        exact Or.inr ⟨w, rfl⟩
      · rintro (⟨a, _, h⟩ | ⟨z, h⟩)
        · exact absurd h (by simp)
        · exact congrArg Prod.fst (Sum.inr.inj h)
  have hdisj : Disjoint ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      (Finset.univ.map emb) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨a, _, ha⟩
    rcases hx₂ with ⟨w, hw⟩
    dsimp [emb] at hw
    exact absurd (ha.trans hw.symm) (by simp)
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree, Finset.card_univ]

/-- The edge count of `G.corona H` is `|E(G)| + |V| * (|W| + |E(H)|)`. -/
theorem card_edgeFinset_corona [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.corona H).edgeFinset.card =
      G.edgeFinset.card + Fintype.card V * (Fintype.card W + H.edgeFinset.card) := by
  have h2 : 2 * (G.corona H).edgeFinset.card =
      2 * (G.edgeFinset.card + Fintype.card V * (Fintype.card W + H.edgeFinset.card)) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [degree_corona_inl, PaperLib.SimpleGraph.degree_corona_inr, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, sum_degrees_eq_twice_card_edges,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  omega

/-- The complete join `(⊤ : SimpleGraph V).join (⊤ : SimpleGraph W)` is `(⊤ : SimpleGraph (V ⊕ W))`.
-/
@[simp] theorem top_join_top :
    (⊤ : SimpleGraph V).join (⊤ : SimpleGraph W) = (⊤ : SimpleGraph (V ⊕ W)) := by
  ext (u | w) (v | z) <;> simp

/-- Canonical isomorphism identifying `(⊤ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin s))`
with `⊤ : SimpleGraph (Fin (r + s))`. -/
def topJoinTopIso (r s : ℕ) :
    (⊤ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin s)) ≃g
      (⊤ : SimpleGraph (Fin (r + s))) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {x y} := by
    rw [top_join_top]
    simp [finSumFinEquiv.apply_eq_iff_eq]

@[simp] theorem topJoinTopIso_apply_inl (r s : ℕ) (i : Fin r) :
    topJoinTopIso r s (.inl i) = Fin.castAdd s i := rfl

@[simp] theorem topJoinTopIso_apply_inr (r s : ℕ) (j : Fin s) :
    topJoinTopIso r s (.inr j) = Fin.natAdd r j := rfl

@[simp] theorem topJoinTopIso_symm_apply (r s : ℕ) (k : Fin (r + s)) :
    (topJoinTopIso r s).symm k = finSumFinEquiv.symm k := rfl

end Structure

/-! ### 2. Edge-Weighted and Degree-Based Sums Under Join and Corona -/

section EdgeSumHelpers

private def sym2InlEmb {V W : Type*} : Sym2 V ↪ Sym2 (V ⊕ W) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private def sym2InrEmb {V W : Type*} : Sym2 W ↪ Sym2 (V ⊕ W) :=
  ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

private def joinCrossEmb {V W : Type*} : V × W ↪ Sym2 (V ⊕ W) where
  toFun p := s(.inl p.1, .inr p.2)
  inj' p q h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)

private lemma mem_map_sym2Inl_iff {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : Sym2 (V ⊕ W)) :
    e ∈ G.edgeFinset.map (sym2InlEmb (V := V) (W := W)) ↔
      ∃ u v : V, G.Adj u v ∧ e = s(.inl u, .inl v) := by
  simp only [Finset.mem_map, sym2InlEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    induction a using Sym2.ind with | _ u v =>
      exact ⟨u, v, G.mem_edgeFinset.mp ha, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), G.mem_edgeFinset.mpr huv, rfl⟩

private lemma mem_map_sym2Inr_iff {V W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : Sym2 (V ⊕ W)) :
    e ∈ H.edgeFinset.map (sym2InrEmb (V := V) (W := W)) ↔
      ∃ w z : W, H.Adj w z ∧ e = s(.inr w, .inr z) := by
  simp only [Finset.mem_map, sym2InrEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    induction a using Sym2.ind with | _ w z =>
      exact ⟨w, z, H.mem_edgeFinset.mp ha, rfl⟩
  · rintro ⟨w, z, hwz, rfl⟩
    exact ⟨s(w, z), H.mem_edgeFinset.mpr hwz, rfl⟩

private lemma mem_map_joinCross_iff {V W : Type*} [Fintype V] [Fintype W] (e : Sym2 (V ⊕ W)) :
    e ∈ (Finset.univ : Finset (V × W)).map (joinCrossEmb (V := V) (W := W)) ↔
      ∃ u : V, ∃ w : W, e = s(.inl u, .inr w) := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, joinCrossEmb]
  exact ⟨fun ⟨⟨u, w⟩, h⟩ ↦ ⟨u, w, h.symm⟩, fun ⟨u, w, h⟩ ↦ ⟨(u, w), h.symm⟩⟩

private def coronaBaseEmb {V W : Type*} : Sym2 V ↪ Sym2 (V ⊕ (V × W)) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private def coronaCrossEmb {V W : Type*} : V × W ↪ Sym2 (V ⊕ (V × W)) where
  toFun p := s(.inl p.1, .inr p)
  inj' p q h := by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact absurd h1 (by simp)

private def coronaFiberEmb {V W : Type*} (u : V) : Sym2 W ↪ Sym2 (V ⊕ (V × W)) :=
  ⟨Sym2.map (fun w ↦ .inr (u, w)),
    Sym2.map.injective (Sum.inr_injective.comp (Prod.mk_right_injective u))⟩

private lemma mem_map_coronaBase_iff {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : Sym2 (V ⊕ (V × W))) :
    e ∈ G.edgeFinset.map (coronaBaseEmb (V := V) (W := W)) ↔
      ∃ u v : V, G.Adj u v ∧ e = s(.inl u, .inl v) := by
  simp only [Finset.mem_map, coronaBaseEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    induction a using Sym2.ind with | _ u v =>
      exact ⟨u, v, G.mem_edgeFinset.mp ha, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), G.mem_edgeFinset.mpr huv, rfl⟩

private lemma mem_map_coronaCross_iff {V W : Type*} [Fintype V] [Fintype W]
    (e : Sym2 (V ⊕ (V × W))) :
    e ∈ (Finset.univ : Finset (V × W)).map (coronaCrossEmb (V := V) (W := W)) ↔
      ∃ p : V × W, e = s(.inl p.1, .inr p) := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, coronaCrossEmb]
  exact ⟨fun ⟨p, h⟩ ↦ ⟨p, h.symm⟩, fun ⟨p, h⟩ ↦ ⟨p, h.symm⟩⟩

private lemma mem_map_coronaFiber_iff {V W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (u : V) (e : Sym2 (V ⊕ (V × W))) :
    e ∈ H.edgeFinset.map (coronaFiberEmb u) ↔
      ∃ w z : W, H.Adj w z ∧ e = s(.inr (u, w), .inr (u, z)) := by
  simp only [Finset.mem_map, coronaFiberEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    induction a using Sym2.ind with | _ w z =>
      exact ⟨w, z, H.mem_edgeFinset.mp ha, rfl⟩
  · rintro ⟨w, z, hwz, rfl⟩
    exact ⟨s(w, z), H.mem_edgeFinset.mpr hwz, rfl⟩

private lemma sym2_inl_inl_ne_inl_inr {V W : Type*} {a b c : V} {d : W} :
    s((Sum.inl a : V ⊕ W), Sum.inl b) ≠ s(Sum.inl c, Sum.inr d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 (by simp)
  · exact absurd h1 (by simp)

private lemma sym2_inl_inl_ne_inr_inr {V W : Type*} {a b : V} {c d : W} :
    s((Sum.inl a : V ⊕ W), Sum.inl b) ≠ s(Sum.inr c, Sum.inr d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)

private lemma sym2_inr_inr_ne_inl_inr {V W : Type*} {a b : W} {c : V} {d : W} :
    s((Sum.inr a : V ⊕ W), Sum.inr b) ≠ s(Sum.inl c, Sum.inr d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact absurd h1 (by simp)

end EdgeSumHelpers

section EdgeSums

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- General edge-weighted sum decomposition for a complete join `G.join H`. -/
theorem edgeWeightSum_join (w : (V ⊕ W) → (V ⊕ W) → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.join H).symEdgeWeightSum w hw =
      G.symEdgeWeightSum (fun u₁ u₂ ↦ w (.inl u₁) (.inl u₂)) (fun _ _ ↦ hw _ _) +
        H.symEdgeWeightSum (fun v₁ v₂ ↦ w (.inr v₁) (.inr v₂)) (fun _ _ ↦ hw _ _) +
        ∑ u : V, ∑ v : W, w (.inl u) (.inr v) := by
  classical
  let E₁ : Finset (Sym2 (V ⊕ W)) := G.edgeFinset.map sym2InlEmb
  let E₂ : Finset (Sym2 (V ⊕ W)) := H.edgeFinset.map sym2InrEmb
  let E₃ : Finset (Sym2 (V ⊕ W)) := (Finset.univ : Finset (V × W)).map joinCrossEmb
  have hE : (G.join H).edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
      rcases x with u | v <;> rcases y with u' | v'
      · simp only [mem_edgeFinset, Finset.mem_union, E₁, E₂, E₃,
          mem_map_sym2Inl_iff, mem_map_sym2Inr_iff, mem_map_joinCross_iff]
        constructor
        · intro huv
          exact Or.inl (Or.inl ⟨u, u', huv, rfl⟩)
        · rintro ((⟨a, b, hab, h⟩ | ⟨a, b, _, h⟩) | ⟨a, b, h⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact hab
            · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact hab.symm
          · exact absurd h sym2_inl_inl_ne_inr_inr
          · exact absurd h sym2_inl_inl_ne_inl_inr
      · simp only [mem_edgeFinset, Finset.mem_union, E₁, E₂, E₃,
          mem_map_sym2Inl_iff, mem_map_sym2Inr_iff, mem_map_joinCross_iff]
        exact ⟨fun _ ↦ Or.inr ⟨u, v', rfl⟩, fun _ ↦ join_adj_inl_inr (G := G) (H := H) u v'⟩
      · simp only [mem_edgeFinset, Finset.mem_union, E₁, E₂, E₃,
          mem_map_sym2Inl_iff, mem_map_sym2Inr_iff, mem_map_joinCross_iff]
        exact ⟨fun _ ↦ Or.inr ⟨u', v, Sym2.eq_swap⟩,
          fun _ ↦ join_adj_inr_inl (G := G) (H := H) v u'⟩
      · simp only [mem_edgeFinset, Finset.mem_union, E₁, E₂, E₃,
          mem_map_sym2Inl_iff, mem_map_sym2Inr_iff, mem_map_joinCross_iff]
        constructor
        · intro hwz
          exact Or.inl (Or.inr ⟨v, v', hwz, rfl⟩)
        · rintro ((⟨a, b, _, h⟩ | ⟨a, b, hab, h⟩) | ⟨a, b, h⟩)
          · exact absurd h.symm sym2_inl_inl_ne_inr_inr
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Sum.inr.inj h1; obtain rfl := Sum.inr.inj h2; exact hab
            · obtain rfl := Sum.inr.inj h1; obtain rfl := Sum.inr.inj h2; exact hab.symm
          · exact absurd h sym2_inr_inr_ne_inl_inr
  have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, v, _, rfl⟩ := (mem_map_sym2Inl_iff e).mp h1
    obtain ⟨a, b, _, h⟩ := (mem_map_sym2Inr_iff _).mp h2
    exact sym2_inl_inl_ne_inr_inr h
  have hd123 : Disjoint (E₁ ∪ E₂) E₃ := Finset.disjoint_left.mpr fun e h12 h3 ↦ by
    obtain ⟨u, v, rfl⟩ := (mem_map_joinCross_iff e).mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨a, b, _, h⟩ := (mem_map_sym2Inl_iff _).mp h1
      exact sym2_inl_inl_ne_inl_inr h.symm
    · obtain ⟨a, b, _, h⟩ := (mem_map_sym2Inr_iff _).mp h2
      exact sym2_inr_inr_ne_inl_inr h.symm
  rw [edgeWeightSum_def, hE, Finset.sum_union hd123, Finset.sum_union hd12]
  have hS₁ : ∑ e ∈ E₁, Sym2.lift ⟨w, hw⟩ e =
      G.symEdgeWeightSum (fun u₁ u₂ ↦ w (.inl u₁) (.inl u₂)) (fun _ _ ↦ hw _ _) := by
    rw [edgeWeightSum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u₁ u₂ => rfl
  have hS₂ : ∑ e ∈ E₂, Sym2.lift ⟨w, hw⟩ e =
      H.symEdgeWeightSum (fun v₁ v₂ ↦ w (.inr v₁) (.inr v₂)) (fun _ _ ↦ hw _ _) := by
    rw [edgeWeightSum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ v₁ v₂ => rfl
  have hS₃ : ∑ e ∈ E₃, Sym2.lift ⟨w, hw⟩ e = ∑ u : V, ∑ v : W, w (.inl u) (.inr v) := by
    rw [Finset.sum_map, Fintype.sum_prod_type]
    rfl
  rw [hS₁, hS₂, hS₃]

/-- Degree-based additive topological index decomposition for a complete join `G.join H`. -/
theorem edgeDegreeSum_join (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.join H).edgeDegreeSum w hw =
      G.edgeDegreeSum (fun x y ↦ w (x + Fintype.card W) (y + Fintype.card W))
          (fun _ _ ↦ hw _ _) +
        H.edgeDegreeSum (fun x y ↦ w (x + Fintype.card V) (y + Fintype.card V))
          (fun _ _ ↦ hw _ _) +
        ∑ u : V, ∑ v : W, w (G.degree u + Fintype.card W) (H.degree v + Fintype.card V) := by
  classical
  rw [edgeDegreeSum_def, edgeWeightSum_join, edgeDegreeSum_def, edgeDegreeSum_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine G.edgeWeightSum_congr _ _ fun u₁ u₂ _ ↦ ?_
    rw [degree_join_inl, degree_join_inl]
  · refine H.edgeWeightSum_congr _ _ fun v₁ v₂ _ ↦ ?_
    rw [degree_join_inr, degree_join_inr]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_join_inl, degree_join_inr]

/-- Exact formula for `(G.join H).edgeDegreeSum w hw` when `G` is `d₁`-regular and `H` is
`d₂`-regular. -/
theorem IsRegularOfDegree.edgeDegreeSum_join {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.join H).edgeDegreeSum w hw =
      (#G.edgeFinset : ℝ) * w (d₁ + Fintype.card W) (d₁ + Fintype.card W) +
        (#H.edgeFinset : ℝ) * w (d₂ + Fintype.card V) (d₂ + Fintype.card V) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          w (d₁ + Fintype.card W) (d₂ + Fintype.card V) := by
  rw [SimpleGraph.edgeDegreeSum_join, hG.edgeDegreeSum_eq, hH.edgeDegreeSum_eq]
  have hcross : ∑ u : V, ∑ v : W, w (G.degree u + Fintype.card W) (H.degree v + Fintype.card V) =
      (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
        w (d₁ + Fintype.card W) (d₂ + Fintype.card V) := by
    simp [hG _, hH _, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hcross]

/-- General edge-weighted sum decomposition for a corona product `G.corona H`. -/
theorem edgeWeightSum_corona [DecidableEq V]
    (w : (V ⊕ (V × W)) → (V ⊕ (V × W)) → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.corona H).symEdgeWeightSum w hw =
      G.symEdgeWeightSum (fun u₁ u₂ ↦ w (.inl u₁) (.inl u₂)) (fun _ _ ↦ hw _ _) +
        (∑ u : V, ∑ v : W, w (.inl u) (.inr (u, v))) +
        ∑ u : V, H.symEdgeWeightSum (fun v₁ v₂ ↦ w (.inr (u, v₁)) (.inr (u, v₂)))
          (fun _ _ ↦ hw _ _) := by
  classical
  let E₁ : Finset (Sym2 (V ⊕ (V × W))) := G.edgeFinset.map coronaBaseEmb
  let E₂ : Finset (Sym2 (V ⊕ (V × W))) := (Finset.univ : Finset (V × W)).map coronaCrossEmb
  let F : V → Finset (Sym2 (V ⊕ (V × W))) := fun u ↦ H.edgeFinset.map (coronaFiberEmb u)
  let E₃ : Finset (Sym2 (V ⊕ (V × W))) := (Finset.univ : Finset V).biUnion F
  have hE : (G.corona H).edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
      rcases x with u | ⟨u, a⟩ <;> rcases y with v | ⟨v, b⟩
      · simp only [mem_edgeFinset, Finset.mem_union, mem_map_coronaBase_iff,
          mem_map_coronaCross_iff, E₁, E₂, E₃, F, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro huv
          exact Or.inl (Or.inl ⟨u, v, huv, rfl⟩)
        · rintro ((⟨a, b, hab, h⟩ | ⟨p, h⟩) | ⟨c, hc⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact hab
            · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; exact hab.symm
          · exact absurd h sym2_inl_inl_ne_inl_inr
          · obtain ⟨_, _, _, h⟩ := (mem_map_coronaFiber_iff c _).mp hc
            exact absurd h sym2_inl_inl_ne_inr_inr
      · simp only [mem_edgeFinset, Finset.mem_union, mem_map_coronaBase_iff,
          mem_map_coronaCross_iff, E₁, E₂, E₃, F, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro huv
          obtain rfl : u = v := (corona_adj_inl_inr (G := G) (H := H)).mp huv
          exact Or.inl (Or.inr ⟨(u, b), rfl⟩)
        · rintro ((⟨c, d, _, h⟩ | ⟨p, h⟩) | ⟨c, hc⟩)
          · exact absurd h.symm sym2_inl_inl_ne_inl_inr
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
            · obtain rfl := Sum.inl.inj h1
              exact (corona_adj_inl_inr (G := G) (H := H)).mpr
                (congrArg Prod.fst (Sum.inr.inj h2.symm))
            · exact absurd h1 (by simp)
          · obtain ⟨_, _, _, h⟩ := (mem_map_coronaFiber_iff c _).mp hc
            exact absurd h.symm sym2_inr_inr_ne_inl_inr
      · simp only [mem_edgeFinset, Finset.mem_union, mem_map_coronaBase_iff,
          mem_map_coronaCross_iff, E₁, E₂, E₃, F, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro huv
          obtain rfl : u = v := (corona_adj_inr_inl (G := G) (H := H)).mp huv
          exact Or.inl (Or.inr ⟨(u, a), Sym2.eq_swap⟩)
        · rintro ((⟨c, d, _, h⟩ | ⟨p, h⟩) | ⟨c, hc⟩)
          · exact absurd (Sym2.eq_swap.trans h).symm sym2_inl_inl_ne_inl_inr
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact absurd h1 (by simp)
            · obtain rfl := Sum.inl.inj h2
              exact (corona_adj_inr_inl (G := G) (H := H)).mpr
                (congrArg Prod.fst (Sum.inr.inj h1))
          · obtain ⟨_, _, _, h⟩ := (mem_map_coronaFiber_iff c _).mp hc
            exact absurd (Sym2.eq_swap.trans h).symm sym2_inr_inr_ne_inl_inr
      · simp only [mem_edgeFinset, Finset.mem_union, mem_map_coronaBase_iff,
          mem_map_coronaCross_iff, E₁, E₂, E₃, F, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro huv
          obtain ⟨huv', hab⟩ := (corona_adj_inr_inr (G := G) (H := H)).mp huv
          dsimp at huv'
          subst huv'
          exact Or.inr ⟨u, (mem_map_coronaFiber_iff u _).mpr ⟨a, b, hab, rfl⟩⟩
        · rintro ((⟨c, d, _, h⟩ | ⟨p, h⟩) | ⟨c, hc⟩)
          · exact absurd h.symm sym2_inl_inl_ne_inr_inr
          · exact absurd h sym2_inr_inr_ne_inl_inr
          · obtain ⟨w, z, hwz, h⟩ := (mem_map_coronaFiber_iff c _).mp hc
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp1 := Sum.inr.inj h1; have hp2 := Sum.inr.inj h2
              have hu : u = c := congrArg Prod.fst hp1
              have hv : v = c := congrArg Prod.fst hp2
              have ha : a = w := congrArg Prod.snd hp1
              have hb : b = z := congrArg Prod.snd hp2
              subst hu hv ha hb
              exact (corona_adj_inr_inr (G := G) (H := H)).mpr ⟨rfl, hwz⟩
            · have hp1 := Sum.inr.inj h1; have hp2 := Sum.inr.inj h2
              have hv : v = c := congrArg Prod.fst hp2
              have hu : u = c := congrArg Prod.fst hp1
              have hb : b = w := congrArg Prod.snd hp2
              have ha : a = z := congrArg Prod.snd hp1
              subst hv hu hb ha
              exact (corona_adj_inr_inr (G := G) (H := H)).mpr ⟨rfl, hwz.symm⟩
  have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, v, _, rfl⟩ := (mem_map_coronaBase_iff e).mp h1
    obtain ⟨p, h⟩ := (mem_map_coronaCross_iff _).mp h2
    exact sym2_inl_inl_ne_inl_inr h
  have hd123 : Disjoint (E₁ ∪ E₂) E₃ := Finset.disjoint_left.mpr fun e h12 h3 ↦ by
    simp only [E₃, Finset.mem_biUnion, Finset.mem_univ, true_and] at h3
    obtain ⟨u, hu⟩ := h3
    obtain ⟨w, z, _, rfl⟩ := (mem_map_coronaFiber_iff u e).mp hu
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨a, b, _, h⟩ := (mem_map_coronaBase_iff _).mp h1
      exact sym2_inl_inl_ne_inr_inr h.symm
    · obtain ⟨p, h⟩ := (mem_map_coronaCross_iff _).mp h2
      exact sym2_inr_inr_ne_inl_inr h
  have hFdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint F := fun u₁ _ u₂ _ hu ↦
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨w₁, z₁, _, rfl⟩ := (mem_map_coronaFiber_iff u₁ e).mp h1
      obtain ⟨w₂, z₂, _, h⟩ := (mem_map_coronaFiber_iff u₂ _).mp h2
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hu (congrArg Prod.fst (Sum.inr.inj h'))
      · exact hu (congrArg Prod.fst (Sum.inr.inj h'))
  rw [edgeWeightSum_def, hE, Finset.sum_union hd123, Finset.sum_union hd12]
  have hS₁ : ∑ e ∈ E₁, Sym2.lift ⟨w, hw⟩ e =
      G.symEdgeWeightSum (fun u₁ u₂ ↦ w (.inl u₁) (.inl u₂)) (fun _ _ ↦ hw _ _) := by
    rw [edgeWeightSum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u₁ u₂ => rfl
  have hS₂ : ∑ e ∈ E₂, Sym2.lift ⟨w, hw⟩ e = ∑ u : V, ∑ v : W, w (.inl u) (.inr (u, v)) := by
    rw [Finset.sum_map, Fintype.sum_prod_type]
    rfl
  have hS₃ : ∑ e ∈ E₃, Sym2.lift ⟨w, hw⟩ e =
      ∑ u : V, H.symEdgeWeightSum (fun v₁ v₂ ↦ w (.inr (u, v₁)) (.inr (u, v₂)))
        (fun _ _ ↦ hw _ _) := by
    rw [Finset.sum_biUnion hFdisj]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [edgeWeightSum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ v₁ v₂ => rfl
  rw [hS₁, hS₂, hS₃]

/-- Degree-based additive topological index decomposition for a corona product `G.corona H`. -/
theorem edgeDegreeSum_corona [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.corona H).edgeDegreeSum w hw =
      G.edgeDegreeSum (fun x y ↦ w (x + Fintype.card W) (y + Fintype.card W))
          (fun _ _ ↦ hw _ _) +
        (∑ u : V, ∑ v : W, w (G.degree u + Fintype.card W) (1 + H.degree v)) +
        (Fintype.card V : ℝ) *
          H.edgeDegreeSum (fun x y ↦ w (1 + x) (1 + y)) (fun _ _ ↦ hw _ _) := by
  classical
  rw [edgeDegreeSum_def, edgeWeightSum_corona, edgeDegreeSum_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine G.edgeWeightSum_congr _ _ fun u₁ u₂ _ ↦ ?_
    rw [degree_corona_inl, degree_corona_inl]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_corona_inl, PaperLib.SimpleGraph.degree_corona_inr]
  · have hsum : ∑ u : V, H.symEdgeWeightSum
        (fun v₁ v₂ ↦ w ((G.corona H).degree (.inr (u, v₁))) ((G.corona H).degree (.inr (u, v₂))))
        (fun _ _ ↦ hw _ _) =
        ∑ _ : V, H.edgeDegreeSum (fun x y ↦ w (1 + x) (1 + y)) (fun _ _ ↦ hw _ _) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [edgeDegreeSum_def]
      refine H.edgeWeightSum_congr _ _ fun v₁ v₂ _ ↦ ?_
      rw [PaperLib.SimpleGraph.degree_corona_inr, PaperLib.SimpleGraph.degree_corona_inr]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact formula for `(G.corona H).edgeDegreeSum w hw` when `G` is `d₁`-regular and `H` is
`d₂`-regular. -/
theorem IsRegularOfDegree.edgeDegreeSum_corona [DecidableEq V] {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G.corona H).edgeDegreeSum w hw =
      (#G.edgeFinset : ℝ) * w (d₁ + Fintype.card W) (d₁ + Fintype.card W) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) * w (d₁ + Fintype.card W) (1 + d₂) +
        (Fintype.card V : ℝ) * (#H.edgeFinset : ℝ) * w (1 + d₂) (1 + d₂) := by
  rw [SimpleGraph.edgeDegreeSum_corona, hG.edgeDegreeSum_eq, hH.edgeDegreeSum_eq]
  have hcross : ∑ u : V, ∑ v : W, w (G.degree u + Fintype.card W) (1 + H.degree v) =
      (Fintype.card V : ℝ) * (Fintype.card W : ℝ) * w (d₁ + Fintype.card W) (1 + d₂) := by
    simp [hG _, hH _, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hcross]
  ring

end EdgeSums

/-! ### 3. Elliptic Sombor and Euler Sombor Specializations and Path Sums -/

section SomborOperations

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Elliptic Sombor index decomposition for a complete join `G.join H`. -/
theorem ellipticSomborIndex_join :
    (G.join H).ellipticSomborIndex =
      G.edgeDegreeSum
          (fun x y ↦ ellipticSomborWeight ((x + Fintype.card W : ℕ) : ℝ)
            ((y + Fintype.card W : ℕ) : ℝ))
          (fun _ _ ↦ ellipticSomborWeight_comm _ _) +
        H.edgeDegreeSum
          (fun x y ↦ ellipticSomborWeight ((x + Fintype.card V : ℕ) : ℝ)
            ((y + Fintype.card V : ℕ) : ℝ))
          (fun _ _ ↦ ellipticSomborWeight_comm _ _) +
        ∑ u : V, ∑ v : W,
          ellipticSomborWeight ((G.degree u + Fintype.card W : ℕ) : ℝ)
            ((H.degree v + Fintype.card V : ℕ) : ℝ) := by
  rw [ellipticSomborIndex_def, edgeDegreeSum_join]

/-- Euler Sombor index decomposition for a complete join `G.join H`. -/
theorem eulerSomborIndex_join :
    (G.join H).eulerSomborIndex =
      G.edgeDegreeSum
          (fun x y ↦ eulerSomborWeight ((x + Fintype.card W : ℕ) : ℝ)
            ((y + Fintype.card W : ℕ) : ℝ))
          (fun _ _ ↦ eulerSomborWeight_comm _ _) +
        H.edgeDegreeSum
          (fun x y ↦ eulerSomborWeight ((x + Fintype.card V : ℕ) : ℝ)
            ((y + Fintype.card V : ℕ) : ℝ))
          (fun _ _ ↦ eulerSomborWeight_comm _ _) +
        ∑ u : V, ∑ v : W,
          eulerSomborWeight ((G.degree u + Fintype.card W : ℕ) : ℝ)
            ((H.degree v + Fintype.card V : ℕ) : ℝ) := by
  rw [eulerSomborIndex_def, edgeDegreeSum_join]

/-- Exact elliptic Sombor index of `G.join H` when `G` is `d₁`-regular and `H` is `d₂`-regular. -/
theorem IsRegularOfDegree.ellipticSomborIndex_join {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.join H).ellipticSomborIndex =
      (#G.edgeFinset : ℝ) *
          (2 * Real.sqrt 2 * ((d₁ + Fintype.card W : ℕ) : ℝ) ^ 2) +
        (#H.edgeFinset : ℝ) *
          (2 * Real.sqrt 2 * ((d₂ + Fintype.card V : ℕ) : ℝ) ^ 2) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          ellipticSomborWeight ((d₁ + Fintype.card W : ℕ) : ℝ)
            ((d₂ + Fintype.card V : ℕ) : ℝ) := by
  rw [ellipticSomborIndex_def, hG.edgeDegreeSum_join hH,
    ellipticSomborWeight_self (Nat.cast_nonneg _), ellipticSomborWeight_self (Nat.cast_nonneg _)]

/-- Exact Euler Sombor index of `G.join H` when `G` is `d₁`-regular and `H` is `d₂`-regular. -/
theorem IsRegularOfDegree.eulerSomborIndex_join {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.join H).eulerSomborIndex =
      (#G.edgeFinset : ℝ) * (Real.sqrt 3 * ((d₁ + Fintype.card W : ℕ) : ℝ)) +
        (#H.edgeFinset : ℝ) * (Real.sqrt 3 * ((d₂ + Fintype.card V : ℕ) : ℝ)) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          eulerSomborWeight ((d₁ + Fintype.card W : ℕ) : ℝ)
            ((d₂ + Fintype.card V : ℕ) : ℝ) := by
  rw [eulerSomborIndex_def, hG.edgeDegreeSum_join hH,
    eulerSomborWeight_self (Nat.cast_nonneg _), eulerSomborWeight_self (Nat.cast_nonneg _)]

/-- Elliptic Sombor index decomposition for a corona product `G.corona H`. -/
theorem ellipticSomborIndex_corona [DecidableEq V] :
    (G.corona H).ellipticSomborIndex =
      G.edgeDegreeSum
          (fun x y ↦ ellipticSomborWeight ((x + Fintype.card W : ℕ) : ℝ)
            ((y + Fintype.card W : ℕ) : ℝ))
          (fun _ _ ↦ ellipticSomborWeight_comm _ _) +
        (∑ u : V, ∑ v : W,
          ellipticSomborWeight ((G.degree u + Fintype.card W : ℕ) : ℝ)
            ((1 + H.degree v : ℕ) : ℝ)) +
        (Fintype.card V : ℝ) *
          H.edgeDegreeSum
            (fun x y ↦ ellipticSomborWeight ((1 + x : ℕ) : ℝ) ((1 + y : ℕ) : ℝ))
            (fun _ _ ↦ ellipticSomborWeight_comm _ _) := by
  rw [ellipticSomborIndex_def, edgeDegreeSum_corona]

/-- Euler Sombor index decomposition for a corona product `G.corona H`. -/
theorem eulerSomborIndex_corona [DecidableEq V] :
    (G.corona H).eulerSomborIndex =
      G.edgeDegreeSum
          (fun x y ↦ eulerSomborWeight ((x + Fintype.card W : ℕ) : ℝ)
            ((y + Fintype.card W : ℕ) : ℝ))
          (fun _ _ ↦ eulerSomborWeight_comm _ _) +
        (∑ u : V, ∑ v : W,
          eulerSomborWeight ((G.degree u + Fintype.card W : ℕ) : ℝ)
            ((1 + H.degree v : ℕ) : ℝ)) +
        (Fintype.card V : ℝ) *
          H.edgeDegreeSum
            (fun x y ↦ eulerSomborWeight ((1 + x : ℕ) : ℝ) ((1 + y : ℕ) : ℝ))
            (fun _ _ ↦ eulerSomborWeight_comm _ _) := by
  rw [eulerSomborIndex_def, edgeDegreeSum_corona]

/-- Exact elliptic Sombor index of `G.corona H` when `G` is `d₁`-regular and `H` is `d₂`-regular.
-/
theorem IsRegularOfDegree.ellipticSomborIndex_corona [DecidableEq V] {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.corona H).ellipticSomborIndex =
      (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * ((d₁ + Fintype.card W : ℕ) : ℝ) ^ 2) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          ellipticSomborWeight ((d₁ + Fintype.card W : ℕ) : ℝ) ((1 + d₂ : ℕ) : ℝ) +
        (Fintype.card V : ℝ) * (#H.edgeFinset : ℝ) *
          (2 * Real.sqrt 2 * ((1 + d₂ : ℕ) : ℝ) ^ 2) := by
  rw [ellipticSomborIndex_def, hG.edgeDegreeSum_corona hH,
    ellipticSomborWeight_self (Nat.cast_nonneg _), ellipticSomborWeight_self (Nat.cast_nonneg _)]

/-- Exact Euler Sombor index of `G.corona H` when `G` is `d₁`-regular and `H` is `d₂`-regular. -/
theorem IsRegularOfDegree.eulerSomborIndex_corona [DecidableEq V] {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.corona H).eulerSomborIndex =
      (#G.edgeFinset : ℝ) * (Real.sqrt 3 * ((d₁ + Fintype.card W : ℕ) : ℝ)) +
        (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
          eulerSomborWeight ((d₁ + Fintype.card W : ℕ) : ℝ) ((1 + d₂ : ℕ) : ℝ) +
        (Fintype.card V : ℝ) * (#H.edgeFinset : ℝ) *
          (Real.sqrt 3 * ((1 + d₂ : ℕ) : ℝ)) := by
  rw [eulerSomborIndex_def, hG.edgeDegreeSum_corona hH,
    eulerSomborWeight_self (Nat.cast_nonneg _), eulerSomborWeight_self (Nat.cast_nonneg _)]

end SomborOperations

section PathSums

private lemma sum_fin_add_two_op {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    ∑ i : Fin (k + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin k, f ⟨j.1 + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

/-- Vertex-sum formula over degrees of `pathGraph l` for `2 ≤ l`:
$\sum_{i=0}^{l-1} f(d_{P_l}(i)) = 2 f(1) + (l - 2) f(2)$. -/
theorem sum_pathGraph_degree {l : ℕ} (hl : 2 ≤ l) (f : ℕ → ℝ) :
    ∑ i : Fin l, f ((pathGraph l).degree i) = 2 * f 1 + ((l : ℝ) - 2) * f 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  have hk2 : 2 ≤ k + 2 := by omega
  rw [sum_fin_add_two_op, degree_pathGraph_zero hk2,
    show (⟨k + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private def pathGraphTwoIsoTopOp : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by simp [pathGraph_two_eq_top]

/-- General degree-based additive edge sum on `pathGraph 2`:
`edgeDegreeSum (pathGraph 2) w hw = w 1 1`. -/
theorem edgeDegreeSum_pathGraph_two (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (pathGraph 2).edgeDegreeSum w hw = w 1 1 := by
  rw [pathGraphTwoIsoTopOp.edgeDegreeSum_eq w hw,
    IsRegularOfDegree.top.edgeDegreeSum_eq, card_edgeFinset_top_eq_card_choose_two]
  norm_num

/-- General degree-based additive edge sum on `pathGraph l` for `3 ≤ l`:
`edgeDegreeSum (pathGraph l) w hw = 2 * w 1 2 + (l - 3) * w 2 2`. -/
theorem edgeDegreeSum_pathGraph_of_three_le {l : ℕ} (hl : 3 ≤ l) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (pathGraph l).edgeDegreeSum w hw = 2 * w 1 2 + ((l : ℝ) - 3) * w 2 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  have hk2 : 2 ≤ k + 3 := by omega
  rw [edgeDegreeSum_def, edgeWeightSum_def, edgeFinset_pathGraph, Finset.sum_map]
  have hsimp : ∑ i : Fin (k + 3 - 1),
      Sym2.lift ⟨fun u v ↦ w ((pathGraph (k + 3)).degree u) ((pathGraph (k + 3)).degree v),
        fun _ _ ↦ hw _ _⟩ (pathGraphEdgeEmb (k + 3) i) =
      ∑ i : Fin (k + 2),
        w ((pathGraph (k + 3)).degree ⟨i.1, by omega⟩)
          ((pathGraph (k + 3)).degree ⟨i.1 + 1, by omega⟩) := rfl
  rw [hsimp, sum_fin_add_two_op, degree_pathGraph_zero hk2,
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨1, by omega⟩)
      (show 0 < 1 by omega) (show 1 + 1 < k + 3 by omega),
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨k + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega),
    show (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 3 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (i := ⟨j.1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        degree_pathGraph_of_interior (i := ⟨j.1 + 1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw 2 1]
  push_cast
  ring

end PathSums

/-! ### 4. Concrete Benchmarks ($P_2 + P_3$ and $K_3 \odot P_2$) -/

section Witnesses

/-- Concrete benchmark: $ESO(P_2 + P_3) = 210 + 96\sqrt{2}$. -/
theorem ellipticSomborIndex_pathGraph_two_join_pathGraph_three :
    ((pathGraph 2).join (pathGraph 3)).ellipticSomborIndex = 210 + 96 * Real.sqrt 2 := by
  rw [ellipticSomborIndex_join, edgeDegreeSum_pathGraph_two,
    edgeDegreeSum_pathGraph_of_three_le (by decide)]
  simp only [Fintype.card_fin]
  have hcross : ∑ u : Fin 2, ∑ v : Fin 3,
      ellipticSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ)
        (((pathGraph 3).degree v + 2 : ℕ) : ℝ) =
      2 * (2 * ellipticSomborWeight 4 3 + (3 - 2 : ℝ) * ellipticSomborWeight 4 4) := by
    have hinner : ∀ u : Fin 2, ∑ v : Fin 3,
        ellipticSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ)
          (((pathGraph 3).degree v + 2 : ℕ) : ℝ) =
        2 * ellipticSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) 3 +
          ((3 : ℝ) - 2) * ellipticSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) 4 := by
      intro u
      simpa using sum_pathGraph_degree (l := 3) (by decide)
        fun d ↦ ellipticSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) ((d + 2 : ℕ) : ℝ)
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_pathGraph_degree (l := 2) (by decide) fun d ↦
        ellipticSomborWeight ((d + 3 : ℕ) : ℝ) 3,
      sum_pathGraph_degree (l := 2) (by decide) fun d ↦
        ellipticSomborWeight ((d + 3 : ℕ) : ℝ) 4]
    norm_num
    ring
  rw [hcross, ellipticSomborWeight_def, ellipticSomborWeight_def, ellipticSomborWeight_def]
  norm_num
  rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]
  ring

/-- Concrete benchmark: $EU(P_2 + P_3) = 12\sqrt{3} + 6\sqrt{37}$. -/
theorem eulerSomborIndex_pathGraph_two_join_pathGraph_three :
    ((pathGraph 2).join (pathGraph 3)).eulerSomborIndex =
      12 * Real.sqrt 3 + 6 * Real.sqrt 37 := by
  rw [eulerSomborIndex_join, edgeDegreeSum_pathGraph_two,
    edgeDegreeSum_pathGraph_of_three_le (by decide)]
  simp only [Fintype.card_fin]
  have hcross : ∑ u : Fin 2, ∑ v : Fin 3,
      eulerSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ)
        (((pathGraph 3).degree v + 2 : ℕ) : ℝ) =
      2 * (2 * eulerSomborWeight 4 3 + (3 - 2 : ℝ) * eulerSomborWeight 4 4) := by
    have hinner : ∀ u : Fin 2, ∑ v : Fin 3,
        eulerSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ)
          (((pathGraph 3).degree v + 2 : ℕ) : ℝ) =
        2 * eulerSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) 3 +
          ((3 : ℝ) - 2) * eulerSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) 4 := by
      intro u
      simpa using sum_pathGraph_degree (l := 3) (by decide)
        fun d ↦ eulerSomborWeight (((pathGraph 2).degree u + 3 : ℕ) : ℝ) ((d + 2 : ℕ) : ℝ)
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_pathGraph_degree (l := 2) (by decide) fun d ↦
        eulerSomborWeight ((d + 3 : ℕ) : ℝ) 3,
      sum_pathGraph_degree (l := 2) (by decide) fun d ↦
        eulerSomborWeight ((d + 3 : ℕ) : ℝ) 4]
    norm_num
    ring
  rw [hcross, eulerSomborWeight_def, eulerSomborWeight_def, eulerSomborWeight_def]
  norm_num
  rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

/-- Concrete benchmark: $ESO(K_3 \odot P_2) = 120\sqrt{2} + 72\sqrt{5}$. -/
theorem ellipticSomborIndex_top_fin_three_corona_pathGraph_two :
    ((⊤ : SimpleGraph (Fin 3)).corona (pathGraph 2)).ellipticSomborIndex =
      120 * Real.sqrt 2 + 72 * Real.sqrt 5 := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  have hP2 : (pathGraph 2).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  rw [hK3.ellipticSomborIndex_corona hP2, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_pathGraph]
  simp only [Fintype.card_fin, ellipticSomborWeight_def]
  norm_num
  rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

/-- Concrete benchmark: $EU(K_3 \odot P_2) = 18\sqrt{3} + 12\sqrt{7}$. -/
theorem eulerSomborIndex_top_fin_three_corona_pathGraph_two :
    ((⊤ : SimpleGraph (Fin 3)).corona (pathGraph 2)).eulerSomborIndex =
      18 * Real.sqrt 3 + 12 * Real.sqrt 7 := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  have hP2 : (pathGraph 2).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  rw [hK3.eulerSomborIndex_corona hP2, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_pathGraph]
  simp only [Fintype.card_fin, eulerSomborWeight_def]
  norm_num
  rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

end Witnesses

end SimpleGraph
