module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.Path.Arc

/-!
# Outerplanar Graphs, Neighborhood Acyclicity, and Euler Edge Bounds

This module defines outerplanarity on canonical `SimpleGraph` carriers via the Chartrand--Harary
apex-join characterization (`G` is outerplanar iff `(⊤ : SimpleGraph Unit).join G` admits a
topological planar drawing in `ℂ`), establishes planarity, hereditary permanence, and Euler's
`2|V| - 3` edge bound, proves that open neighborhoods in planar graphs are outerplanar while open
neighborhoods in outerplanar graphs are acyclic forests (`|E(G[N(v)])| + 1 ≤ deg_G(v)`), derives
$K_4$-freeness (`cliqueNum ≤ 3`) and $K_{2,3}$-freeness, and constructs explicit outerplanar models
for all cycles $C_n$ and paths $P_n$ together with concrete sharpness witnesses.

## Main declarations

- `PaperLib.PlanarExtremal.IsOuterplanar`, `PaperLib.PlanarExtremal.isOuterplanar_def`,
  `PaperLib.PlanarExtremal.isOuterplanar_iff`:
  outerplanarity via topological planarity of the apex join `(⊤ : SimpleGraph Unit).join G`.
- `PaperLib.PlanarExtremal.IsOuterplanar.isTopologicallyPlanar`,
  `PaperLib.PlanarExtremal.IsOuterplanar.mono`, `PaperLib.PlanarExtremal.Copy.isOuterplanar`,
  `PaperLib.PlanarExtremal.IsContained.isOuterplanar`,
  `PaperLib.PlanarExtremal.IsOuterplanar.induce`, `PaperLib.PlanarExtremal.Iso.isOuterplanar_iff`,
  `PaperLib.PlanarExtremal.isOuterplanar_bot`,
  `PaperLib.PlanarExtremal.isOuterplanar_of_card_le_three`:
  topological planarity, hereditary permanence, isomorphism invariance, countable edgeless graphs,
  and graphs on at most `3` vertices.
- `PaperLib.PlanarExtremal.IsOuterplanar.ncard_edgeSet_add_three_le`,
  `PaperLib.PlanarExtremal.IsOuterplanar.card_edgeFinset_add_three_le`:
  Euler's outerplanar edge bound `|E(G)| + 3 ≤ 2|V|` for finite outerplanar graphs with `2 ≤ |V|`.
- `PaperLib.PlanarExtremal.IsTopologicallyPlanar.isOuterplanar_induce_neighborSet`,
  `PaperLib.PlanarExtremal.IsTopologicallyPlanar.card_edgeFinset_induce_neighborSet_add_three_le`:
  every open neighborhood induced subgraph `G.induce (G.neighborSet v)` in a topologically planar
  graph is outerplanar, hence has at most `2 * G.degree v - 3` edges when `2 ≤ G.degree v`.
- `PaperLib.PlanarExtremal.IsOuterplanar.isAcyclic_induce_neighborSet`,
  `PaperLib.PlanarExtremal.IsOuterplanar.ncard_edgeSet_induce_neighborSet_le`,
  `PaperLib.PlanarExtremal.IsOuterplanar.card_edgeFinset_induce_neighborSet_le`:
  every open neighborhood induced subgraph `G.induce (G.neighborSet v)` in an outerplanar graph is
  acyclic, yielding `(G.induce (G.neighborSet v)).edgeFinset.card + 1 ≤ G.degree v` when
  `1 ≤ G.degree v`.
- `PaperLib.PlanarExtremal.IsOuterplanar.cliqueFree_four`,
  `PaperLib.PlanarExtremal.IsOuterplanar.cliqueNum_le_three`,
  `PaperLib.PlanarExtremal.IsOuterplanar.free_completeBipartiteGraph_fin2_fin3`:
  forbidden configurations $K_4$ and $K_{2,3}$ and the clique number bound `G.cliqueNum ≤ 3`.
- `PaperLib.PlanarExtremal.isOuterplanar_cycleGraph`,
  `PaperLib.PlanarExtremal.isOuterplanar_pathGraph`,
  `PaperLib.PlanarExtremal.isOuterplanar_completeGraph_fin_iff`,
  `PaperLib.PlanarExtremal.isOuterplanar_cycleGraph_four`,
  `PaperLib.PlanarExtremal.isOuterplanar_pathGraph_three`,
  `PaperLib.PlanarExtremal.isOuterplanar_completeGraph_fin_one`,
  `PaperLib.PlanarExtremal.isOuterplanar_completeGraph_fin_three`,
  `PaperLib.PlanarExtremal.not_isOuterplanar_completeGraph_fin4`,
  `PaperLib.PlanarExtremal.not_isOuterplanar_completeBipartiteGraph_fin2_fin3`,
  `PaperLib.PlanarExtremal.not_ncard_edgeSet_add_three_le_completeGraph_fin_one`:
  outerplanarity of all cycles $C_n$ and paths $P_n$, complete classification of $K_n$, and
  concrete positive and sharpness witnesses.
-/

@[expose] public section

namespace PaperLib.PlanarExtremal

open _root_.SimpleGraph Complex Function Set

/-! ### 1. Definition, topological planarity, permanence, and Euler edge bound -/

section OuterplanarDefs

variable {V W : Type*}

/-- A simple graph `G` on `V` is **outerplanar** (`PaperLib.PlanarExtremal.IsOuterplanar`) when
joining a universal apex vertex to `G` yields a topologically planar graph
`(⊤ : SimpleGraph Unit).join G` in `ℂ`. -/
def IsOuterplanar (G : SimpleGraph V) : Prop :=
  ((⊤ : SimpleGraph Unit).join G).IsTopologicallyPlanar

/-- Definitional expansion of `PaperLib.PlanarExtremal.IsOuterplanar`. -/
theorem isOuterplanar_def (G : SimpleGraph V) :
    IsOuterplanar G = ((⊤ : SimpleGraph Unit).join G).IsTopologicallyPlanar := rfl

/-- Point-free characterization of `PaperLib.PlanarExtremal.IsOuterplanar`. -/
@[simp, grind =]
theorem isOuterplanar_iff {G : SimpleGraph V} :
    IsOuterplanar G ↔ ((⊤ : SimpleGraph Unit).join G).IsTopologicallyPlanar := Iff.rfl

/-- Every outerplanar simple graph is topologically planar. -/
theorem IsOuterplanar.isTopologicallyPlanar {G : SimpleGraph V} (hG : IsOuterplanar G) :
    G.IsTopologicallyPlanar :=
  (Embedding.joinInr (G := (⊤ : SimpleGraph Unit)) (H := G)).toCopy.isTopologicallyPlanar
    (isOuterplanar_iff.mp hG)

/-- Outerplanarity pulls back along subgraph copies `Copy H G`. -/
theorem Copy.isOuterplanar {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : IsOuterplanar G) : IsOuterplanar H := by
  rw [isOuterplanar_iff] at hG ⊢
  let fJoin : Copy ((⊤ : SimpleGraph Unit).join H) ((⊤ : SimpleGraph Unit).join G) :=
    { toHom :=
        { toFun := Sum.map _root_.id f
          map_rel' := by
            rintro (u | u) (v | v) h
            · exact h
            · exact join_adj_inl_inr u (f v)
            · exact join_adj_inr_inl (f u) v
            · exact f.toHom.map_adj h }
      injective' := Function.injective_id.sumMap f.injective }
  exact fJoin.isTopologicallyPlanar hG

/-- Outerplanarity is hereditary with respect to spanning subgraphs `H ≤ G`. -/
theorem IsOuterplanar.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsOuterplanar G) :
    IsOuterplanar H :=
  Copy.isOuterplanar (Copy.ofLE H G hle) hG

/-- Subgraph containment `H ⊑ G` transfers outerplanarity from `G` to `H`. -/
theorem IsContained.isOuterplanar {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊑ G)
    (hG : IsOuterplanar G) : IsOuterplanar H :=
  let ⟨f⟩ := h; Copy.isOuterplanar f hG

/-- Every induced subgraph `G.induce s` of an outerplanar graph `G` is outerplanar. -/
theorem IsOuterplanar.induce {G : SimpleGraph V} (hG : IsOuterplanar G) (s : Set V) :
    IsOuterplanar (G.induce s) :=
  Copy.isOuterplanar (Copy.induce G s) hG

/-- Graph isomorphisms preserve and reflect `PaperLib.PlanarExtremal.IsOuterplanar`. -/
theorem Iso.isOuterplanar_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    IsOuterplanar H ↔ IsOuterplanar G := by
  rw [PlanarExtremal.isOuterplanar_iff, PlanarExtremal.isOuterplanar_iff]
  exact (Iso.joinCongr (Iso.refl : (⊤ : SimpleGraph Unit) ≃g ⊤) e).isTopologicallyPlanar_iff

private lemma starBotVertex_injective {f : V → ℕ} (hf : Injective f) :
    Injective (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) (fun v : V ↦ (⟨1, (f v : ℝ)⟩ : ℂ))) := by
  rintro (a | u) (b | v) h
  · rfl
  · exfalso; have hre := congrArg Complex.re h; simp at hre
  · exfalso; have hre := congrArg Complex.re h; simp at hre
  · have him := congrArg Complex.im h
    simp only [Sum.elim_inr] at him
    exact congrArg Sum.inr (hf (Nat.cast_injective him))

private lemma starBot_segment_re_im {f : V → ℕ} {x y : Unit ⊕ V}
    (h : ((⊤ : SimpleGraph Unit).join (⊥ : SimpleGraph V)).Adj x y) {z : ℂ}
    (hz : z ∈ _root_.Path.segment
      (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) (fun v : V ↦ ⟨1, (f v : ℝ)⟩) x)
      (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) (fun v : V ↦ ⟨1, (f v : ℝ)⟩) y) ''
        Ioo (0 : unitInterval) 1) :
    ∃ (v : V) (s : ℝ), s(x, y) = s(.inl (), .inr v) ∧ 0 < s ∧ s < 1 ∧
      z.re = s ∧ z.im = s * (f v : ℝ) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rcases x with u | u <;> rcases y with w | w
  · rw [join_adj_inl, top_adj] at h
    exact (h (Subsingleton.elim u w)).elim
  · refine ⟨w, (t : ℝ), rfl, ht0, ht1, ?_, ?_⟩
    · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp
    · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp
  · refine ⟨u, 1 - (t : ℝ), Sym2.eq_swap, by linarith, by linarith, ?_, ?_⟩
    · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp
    · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp
  · rw [join_adj_inr, bot_adj] at h
    exact h.elim

/-- Every edgeless simple graph `⊥` on a countable (in particular, finite) vertex type is
outerplanar. -/
theorem isOuterplanar_bot [Countable V] : IsOuterplanar (⊥ : SimpleGraph V) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  let ν : Unit ⊕ V → ℂ := Sum.elim (fun _ ↦ 0) (fun v ↦ ⟨1, (f v : ℝ)⟩)
  have hν : Injective ν := starBotVertex_injective hf
  let γ : ∀ ⦃x y : Unit ⊕ V⦄,
      ((⊤ : SimpleGraph Unit).join (⊥ : SimpleGraph V)).Adj x y →
        _root_.Path (ν x) (ν y) :=
    fun x y _ ↦ _root_.Path.segment (ν x) (ν y)
  rw [isOuterplanar_iff, isTopologicallyPlanar_iff]
  refine ⟨ν, γ, isPlanarDrawing_iff.mpr
    ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; dsimp [γ]; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro x y h w hz
    obtain ⟨_, s, _, hs0, hs1, hre, _⟩ := starBot_segment_re_im h hz
    cases w with
    | inl u => simp [ν] at hre; linarith
    | inr v => simp [ν] at hre; linarith
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨v₁, s₁, he₁, hs₁, _, hre₁, him₁⟩ := starBot_segment_re_im h₁ hz₁
    obtain ⟨v₂, s₂, he₂, _, _, hre₂, him₂⟩ := starBot_segment_re_im h₂ hz₂
    have hs_eq : s₁ = s₂ := hre₁.symm.trans hre₂
    have hfv : (f v₁ : ℝ) = (f v₂ : ℝ) :=
      mul_left_cancel₀ hs₁.ne' (him₁.symm.trans (by rw [hs_eq, him₂]))
    have hv : v₁ = v₂ := hf (Nat.cast_injective hfv)
    exact hne (he₁.trans (hv ▸ he₂.symm))

/-- Every finite simple graph on at most `3` vertices is outerplanar. -/
theorem isOuterplanar_of_card_le_three [Finite V] (G : SimpleGraph V) (hcard : Nat.card V ≤ 3) :
    IsOuterplanar G := by
  rw [isOuterplanar_iff]
  refine isTopologicallyPlanar_of_card_le_four _ ?_
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unique, ← Nat.card_eq_fintype_card]
  omega

/-- **Euler's Outerplanar Edge Bound**: every finite outerplanar simple graph `G` with
`2 ≤ Nat.card V` satisfies `|E(G)| + 3 ≤ 2 |V|`. -/
theorem IsOuterplanar.ncard_edgeSet_add_three_le [Finite V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 ≤ 2 * Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  let J := (⊤ : SimpleGraph Unit).join G
  have hJ : J.IsTopologicallyPlanar := isOuterplanar_iff.mp hG
  have hcard_J : Nat.card (Unit ⊕ V) = 1 + Nat.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unique,
      ← Nat.card_eq_fintype_card]
  have hedge_J : J.edgeSet.ncard = G.edgeSet.ncard + Nat.card V := by
    rw [← J.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_join,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_unique, Nat.choose_eq_zero_of_lt
        (by omega), zero_add, one_mul, ← G.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card, add_comm]
  have hEuler := hJ.euler_edge_bounds.1 (by omega : 3 ≤ Nat.card (Unit ⊕ V))
  rw [hcard_J, hedge_J] at hEuler
  omega

/-- `Fintype` / `edgeFinset` version of Euler's outerplanar edge bound: every finite outerplanar
simple graph `G` with `2 ≤ Fintype.card V` satisfies
`G.edgeFinset.card + 3 ≤ 2 * Fintype.card V`. -/
theorem IsOuterplanar.card_edgeFinset_add_three_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsOuterplanar G) (hV : 2 ≤ Fintype.card V) :
    G.edgeFinset.card + 3 ≤ 2 * Fintype.card V := by
  rw [← Set.ncard_coe_finset, G.coe_edgeFinset, ← Nat.card_eq_fintype_card]
  exact hG.ncard_edgeSet_add_three_le (by rwa [Nat.card_eq_fintype_card])

end OuterplanarDefs

/-! ### 2. Open neighborhoods and forbidden configurations -/

section NeighborhoodsAndObstructions

variable {V : Type*}

/-- Every open neighborhood induced subgraph `G.induce (G.neighborSet v)` of a topologically planar
graph `G` is outerplanar. -/
theorem IsTopologicallyPlanar.isOuterplanar_induce_neighborSet {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (v : V) :
    IsOuterplanar (G.induce (G.neighborSet v)) := by
  rw [isOuterplanar_iff]
  let f : Copy ((⊤ : SimpleGraph Unit).join (G.induce (G.neighborSet v))) G :=
    { toHom :=
        { toFun := Sum.elim (fun _ ↦ v) Subtype.val
          map_rel' := by
            rintro (a | u) (b | w) h
            · rw [join_adj_inl, top_adj] at h
              exact (h (Subsingleton.elim a b)).elim
            · exact w.2
            · exact u.2.symm
            · exact h }
      injective' := by
        rintro (a | u) (b | w) h
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact (w.2.ne h).elim
        · exact (u.2.ne h.symm).elim
        · exact congrArg Sum.inr (Subtype.ext h) }
  exact f.isTopologicallyPlanar hG

/-- In a finite topologically planar graph `G`, the open neighborhood induced subgraph at any vertex
`v` of degree at least `2` has at most `2 * G.degree v - 3` edges. -/
theorem IsTopologicallyPlanar.card_edgeFinset_induce_neighborSet_add_three_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {v : V}
    (hv : 2 ≤ G.degree v) :
    (G.induce (G.neighborSet v)).edgeFinset.card + 3 ≤ 2 * G.degree v := by
  have houter :=
    (IsTopologicallyPlanar.isOuterplanar_induce_neighborSet hG v).card_edgeFinset_add_three_le
      (by rwa [card_neighborSet_eq_degree])
  rwa [card_neighborSet_eq_degree] at houter

/-- Every open neighborhood induced subgraph `G.induce (G.neighborSet v)` of an outerplanar graph
`G` is acyclic (a forest). -/
theorem IsOuterplanar.isAcyclic_induce_neighborSet {G : SimpleGraph V} (hG : IsOuterplanar G)
    (v : V) : (G.induce (G.neighborSet v)).IsAcyclic := by
  classical
  by_contra hnot
  obtain ⟨w₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ w₁ _ h₀₁ c₁ =>
    cases c₁ with
    | nil => simp at hlen
    | @cons _ w₂ _ h₁₂ q =>
      have hq_tail : (Walk.cons h₁₂ q).IsPath := hc.isPath_tail
      rw [Walk.cons_isPath_iff] at hq_tail
      rcases hq_tail with ⟨hq_path, hw₁_notMem⟩
      have hq_not_nil : ¬ q.Nil := by
        intro hnil
        cases hnil
        simp at hlen
      have hw₀₂ : w₂ ≠ w₀ := hq_path.nil_iff_eq.not.mp hq_not_nil
      let J := (⊤ : SimpleGraph Unit).join G
      let φ : G.induce (G.neighborSet v) →g J :=
        (Embedding.joinInr (G := (⊤ : SimpleGraph Unit)) (H := G)).toHom.comp
          (Embedding.induce (G.neighborSet v)).toHom
      have hφ_inj : Injective φ := Sum.inr_injective.comp Subtype.val_injective
      let qJ := q.map φ
      have hqJ_path : qJ.IsPath := hq_path.map hφ_inj
      have hqJ_mem : ∀ {z : Unit ⊕ V}, z ∈ qJ.support →
          ∃ w : G.neighborSet v, w ∈ q.support ∧ z = .inr w.1 := by
        intro z hz
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨w, hw, rfl⟩
      let f : Fin 5 → Unit ⊕ V
        | 0 => .inl ()
        | 1 => .inr v
        | 2 => .inr w₀.1
        | 3 => .inr w₁.1
        | 4 => .inr w₂.1
      have hf_inj : Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        all_goals dsimp [f] at hab
        all_goals first
          | rfl
          | cases hab
          | exact absurd (Sum.inr.inj hab) w₀.2.ne
          | exact absurd (Sum.inr.inj hab) w₁.2.ne
          | exact absurd (Sum.inr.inj hab) w₂.2.ne
          | exact absurd (Sum.inr.inj hab).symm w₀.2.ne
          | exact absurd (Sum.inr.inj hab).symm w₁.2.ne
          | exact absurd (Sum.inr.inj hab).symm w₂.2.ne
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) h₀₁.ne
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) hw₀₂.symm
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) h₀₁.ne.symm
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) h₁₂.ne
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) hw₀₂
          | exact absurd (Subtype.ext (Sum.inr.inj hab)) h₁₂.ne.symm
      have hadj_direct : ∀ {i j : Fin 5}, i ≠ j → s(i, j) ≠ s(2, 4) → J.Adj (f i) (f j) := by
        intro i j hij hne
        fin_cases i <;> fin_cases j <;> dsimp [f]
        all_goals first
          | exact absurd rfl hij
          | exact absurd rfl hne
          | exact absurd Sym2.eq_swap hne
          | exact join_adj_inl_inr _ _
          | exact join_adj_inr_inl _ _
          | exact join_adj_inr.mpr w₀.2
          | exact join_adj_inr.mpr w₁.2
          | exact join_adj_inr.mpr w₂.2
          | exact join_adj_inr.mpr w₀.2.symm
          | exact join_adj_inr.mpr w₁.2.symm
          | exact join_adj_inr.mpr w₂.2.symm
          | exact join_adj_inr.mpr h₀₁
          | exact join_adj_inr.mpr h₀₁.symm
          | exact join_adj_inr.mpr h₁₂
          | exact join_adj_inr.mpr h₁₂.symm
      let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → J.Walk (f i) (f j) :=
        fun i j hij ↦
          if h24 : i = 2 ∧ j = 4 then
            qJ.reverse.copy (by simp [f, φ, h24.1]) (by simp [f, φ, h24.2])
          else if h42 : i = 4 ∧ j = 2 then
            qJ.copy (by simp [f, φ, h42.1]) (by simp [f, φ, h42.2])
          else
            (hadj_direct hij (fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h24 ⟨h1, h2⟩
              · exact h42 ⟨h1, h2⟩)).toWalk
      have hP_avoid : ∀ ⦃i j : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj i j) (k : Fin 5),
          f k ∈ (P h).support → k = i ∨ k = j := by
        intro i j hij k hk
        dsimp [P] at hk
        split_ifs at hk with h24 h42
        · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hk
          obtain ⟨w, hw, hfw⟩ := hqJ_mem hk
          fin_cases k <;> dsimp [f] at hfw
          · cases hfw
          · exact absurd (Sum.inr.inj hfw) w.2.ne
          · exact Or.inl h24.1.symm
          · exact absurd (Subtype.ext (Sum.inr.inj hfw) ▸ hw) hw₁_notMem
          · exact Or.inr h24.2.symm
        · rw [Walk.support_copy] at hk
          obtain ⟨w, hw, hfw⟩ := hqJ_mem hk
          fin_cases k <;> dsimp [f] at hfw
          · cases hfw
          · exact absurd (Sum.inr.inj hfw) w.2.ne
          · exact Or.inr h42.2.symm
          · exact absurd (Subtype.ext (Sum.inr.inj hfw) ▸ hw) hw₁_notMem
          · exact Or.inl h42.1.symm
        · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          exact hk.imp (fun h1 ↦ hf_inj h1) (fun h2 ↦ hf_inj h2)
      have hmodel : IsTopologicalMinorModel (completeGraph (Fin 5)) J f := by
        refine IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ hP_avoid ?_
        · intro i j hij
          dsimp [P]
          split_ifs
          · rw [Walk.isPath_copy]; exact hqJ_path.reverse
          · rw [Walk.isPath_copy]; exact hqJ_path
          · exact Adj.isPath_toWalk _
        · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
          by_cases hs₁ : s(i₁, j₁) = s(2, 4)
          · have hs₂ : s(i₂, j₂) ≠ s(2, 4) := fun h ↦ hne (hs₁.trans h.symm)
            have h2_not : ¬ ((i₂ = 2 ∧ j₂ = 4) ∨ (i₂ = 4 ∧ j₂ = 2)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hs₂ rfl
              · exact hs₂ Sym2.eq_swap
            have hz₂' : z = f i₂ ∨ z = f j₂ := by
              dsimp [P] at hz₂
              rw [dite_eq_right (fun h ↦ (h2_not (Or.inl h)).elim),
                dite_eq_right (fun h ↦ (h2_not (Or.inr h)).elim)] at hz₂
              simpa [Adj.toWalk] using hz₂
            refine ⟨?_, hz₂'⟩
            rcases hz₂' with rfl | rfl
            · exact (hP_avoid h₁ i₂ hz₁).imp (congrArg f) (congrArg f)
            · exact (hP_avoid h₁ j₂ hz₁).imp (congrArg f) (congrArg f)
          · have h1_not : ¬ ((i₁ = 2 ∧ j₁ = 4) ∨ (i₁ = 4 ∧ j₁ = 2)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hs₁ rfl
              · exact hs₁ Sym2.eq_swap
            have hz₁' : z = f i₁ ∨ z = f j₁ := by
              dsimp [P] at hz₁
              rw [dite_eq_right (fun h ↦ (h1_not (Or.inl h)).elim),
                dite_eq_right (fun h ↦ (h1_not (Or.inr h)).elim)] at hz₁
              simpa [Adj.toWalk] using hz₁
            refine ⟨hz₁', ?_⟩
            rcases hz₁' with rfl | rfl
            · exact (hP_avoid h₂ i₁ hz₂).imp (congrArg f) (congrArg f)
            · exact (hP_avoid h₂ j₁ hz₂).imp (congrArg f) (congrArg f)
      exact (isOuterplanar_iff.mp hG).not_isTopologicalMinor_completeGraph_fin5 ⟨f, hmodel⟩

/-- In a finite outerplanar graph `G`, the open neighborhood induced subgraph at any vertex `v`
having at least one neighbor satisfies `(G.induce (G.neighborSet v)).edgeSet.ncard + 1 ≤
(G.neighborSet v).ncard`. -/
theorem IsOuterplanar.ncard_edgeSet_induce_neighborSet_le [Finite V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) {v : V} (hv : 1 ≤ (G.neighborSet v).ncard) :
    (G.induce (G.neighborSet v)).edgeSet.ncard + 1 ≤ (G.neighborSet v).ncard := by
  have hne_set : (G.neighborSet v).Nonempty := (Set.ncard_pos (G.neighborSet v).toFinite).mp hv
  have hne : Nonempty (G.neighborSet v) := hne_set.to_subtype
  have hle := (hG.isAcyclic_induce_neighborSet v).ncard_edgeSet_add_one_le_card
  rwa [Nat.card_coe_set_eq] at hle

/-- In a finite outerplanar graph `G`, the open neighborhood induced subgraph at any vertex `v` of
degree at least `1` satisfies
`(G.induce (G.neighborSet v)).edgeFinset.card + 1 ≤ G.degree v`. -/
theorem IsOuterplanar.card_edgeFinset_induce_neighborSet_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsOuterplanar G) (v : V) (hv : 1 ≤ G.degree v) :
    (G.induce (G.neighborSet v)).edgeFinset.card + 1 ≤ G.degree v := by
  have hle := hG.ncard_edgeSet_induce_neighborSet_le (by rwa [ncard_neighborSet])
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ← ncard_neighborSet]
  exact hle

/-- Every outerplanar simple graph is $K_4$-free (`G.CliqueFree 4`). -/
theorem IsOuterplanar.cliqueFree_four {G : SimpleGraph V} (hG : IsOuterplanar G) :
    G.CliqueFree 4 := by
  by_contra hnot
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp hnot
  let g : Copy (completeGraph (Fin 5)) ((⊤ : SimpleGraph Unit).join G) :=
    { toHom :=
        { toFun := Fin.cases (.inl ()) (fun j : Fin 4 ↦ .inr (f j))
          map_rel' := by
            intro i j hij
            induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact (hij rfl).elim
              | succ j => simp [join_adj_inl_inr]
            | succ i =>
              induction j using Fin.cases with
              | zero => simp [join_adj_inr_inl]
              | succ j =>
                simp only [Fin.cases_succ, join_adj_inr]
                exact f.toHom.map_adj (by simpa [Fin.succ_inj] using hij) }
      injective' := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j => exact (Sum.inl_ne_inr hij).elim
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (Sum.inr_ne_inl hij).elim
          | succ j => exact congrArg Fin.succ (f.injective (Sum.inr.inj hij)) }
  exact not_isTopologicallyPlanar_completeGraph_fin5
    (g.isTopologicallyPlanar (isOuterplanar_iff.mp hG))

/-- Every outerplanar simple graph has clique number at most `3` (`G.cliqueNum ≤ 3`). -/
theorem IsOuterplanar.cliqueNum_le_three {G : SimpleGraph V} (hG : IsOuterplanar G) :
    G.cliqueNum ≤ 3 := by
  by_contra hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (n := 4) (by rw [hs.card_eq]; omega)
  exact hG.cliqueFree_four t ⟨hs.isClique.subset hts, htcard⟩

/-- Every outerplanar simple graph is $K_{2,3}$-free
(`(completeBipartiteGraph (Fin 2) (Fin 3)).Free G`). -/
theorem IsOuterplanar.free_completeBipartiteGraph_fin2_fin3 {G : SimpleGraph V}
    (hG : IsOuterplanar G) : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G := by
  intro ⟨f⟩
  let g : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) ((⊤ : SimpleGraph Unit).join G) :=
    { toHom :=
        { toFun := Sum.elim (Fin.cases (.inl ()) (fun i : Fin 2 ↦ .inr (f (.inl i))))
            (fun j : Fin 3 ↦ .inr (f (.inr j)))
          map_rel' := by
            rintro (i | j) (i' | j') h
            · simp at h
            · induction i using Fin.cases with
              | zero => simp [join_adj_inl_inr]
              | succ i =>
                simp only [Sum.elim_inl, Fin.cases_succ, Sum.elim_inr, join_adj_inr]
                exact f.toHom.map_adj (Or.inl ⟨rfl, rfl⟩)
            · induction i' using Fin.cases with
              | zero => simp [join_adj_inr_inl]
              | succ i' =>
                simp only [Sum.elim_inr, Sum.elim_inl, Fin.cases_succ, join_adj_inr]
                exact f.toHom.map_adj (Or.inr ⟨rfl, rfl⟩)
            · simp at h }
      injective' := by
        rintro (i | j) (i' | j') h
        · induction i using Fin.cases with
          | zero =>
            induction i' using Fin.cases with
            | zero => rfl
            | succ i' => exact (Sum.inl_ne_inr h).elim
          | succ i =>
            induction i' using Fin.cases with
            | zero => exact (Sum.inr_ne_inl h).elim
            | succ i' =>
              exact congrArg (Sum.inl ∘ Fin.succ) (Sum.inl.inj (f.injective (Sum.inr.inj h)))
        · induction i using Fin.cases with
          | zero => exact (Sum.inl_ne_inr h).elim
          | succ i => exact (Sum.inl_ne_inr (f.injective (Sum.inr.inj h))).elim
        · induction i' using Fin.cases with
          | zero => exact (Sum.inr_ne_inl h).elim
          | succ i' => exact (Sum.inr_ne_inl (f.injective (Sum.inr.inj h))).elim
        · exact congrArg Sum.inr (Sum.inr.inj (f.injective (Sum.inr.inj h))) }
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3
    (g.isTopologicallyPlanar (isOuterplanar_iff.mp hG))

end NeighborhoodsAndObstructions

/-! ### 3. Outerplanar models ($C_n$, $P_n$) and concrete witnesses -/

section ModelsAndWitnesses

private noncomputable def cycleVertex (n : ℕ) (k : Fin n) : ℂ :=
  (Circle.exp (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℂ)

private noncomputable def cycleSuccArc (n : ℕ) (k : Fin (n + 3)) :
    _root_.Path (cycleVertex (n + 3) k) (cycleVertex (n + 3) (k + 1)) where
  toFun t := (Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ)) / ((n + 3 : ℕ) : ℝ)) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp [cycleVertex]
  target' := by
    dsimp [cycleVertex]
    by_cases hk : k.val + 1 < n + 3
    · have hk' : k < Fin.last (n + 2) := Fin.lt_def.mpr (by simpa using hk)
      push_cast [Fin.val_add_one_of_lt hk']; rfl
    · have hlast : k.val + 1 = n + 3 := by omega
      have hk_eq : k = Fin.last (n + 2) := Fin.ext (by simp; omega)
      have hval : ((k + 1 : Fin (n + 3)) : ℕ) = 0 := by rw [hk_eq, Fin.last_add_one]; rfl
      have hexp : 2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ) = 2 * Real.pi := by
        have hcast : ((k : ℝ) + 1) = ((n + 3 : ℕ) : ℝ) := by exact_mod_cast hlast
        rw [hcast, mul_div_cancel_right₀ _ (by positivity)]
      have hcirc : Circle.exp (2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ)) =
          Circle.exp
            (2 * Real.pi * (((k + 1 : Fin (n + 3)) : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
        rw [hval, Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero, hexp, Circle.exp_two_pi]
      simpa using congrArg (Subtype.val : Circle → ℂ) hcirc

private lemma norm_cycleVertex (n : ℕ) (k : Fin n) : ‖cycleVertex n k‖ = 1 :=
  Circle.norm_coe _

private lemma norm_cycleSuccArc (n : ℕ) (k : Fin (n + 3)) (t : unitInterval) :
    ‖cycleSuccArc n k t‖ = 1 :=
  Circle.norm_coe _

private lemma angle_mem_Ico_two_pi {n : ℕ} (k : Fin (n + 3)) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * Real.pi * ((k : ℝ) + x) / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi) := by
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hN).mpr ?_⟩
  have hk : (k : ℝ) + 1 ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

private lemma eq_of_circle_exp_div_eq {n : ℕ} {x y : ℝ}
    (hx : 2 * Real.pi * x / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi))
    (hy : 2 * Real.pi * y / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi))
    (h : (Circle.exp (2 * Real.pi * x / ((n + 3 : ℕ) : ℝ)) : ℂ) =
      (Circle.exp (2 * Real.pi * y / ((n + 3 : ℕ) : ℝ)) : ℂ)) : x = y := by
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have heq := Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) hx hy (Subtype.ext h)
  exact mul_left_cancel₀ (by positivity) ((div_left_inj₀ hN.ne').mp heq)

private lemma injective_cycleVertex (n : ℕ) : Injective (cycleVertex (n + 3)) := by
  intro i j hij
  have hij_real : (i : ℝ) = (j : ℝ) := by
    simpa using eq_of_circle_exp_div_eq
      (by simpa using angle_mem_Ico_two_pi i le_rfl zero_lt_one)
      (by simpa using angle_mem_Ico_two_pi j le_rfl zero_lt_one) hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) hij_real)

private lemma injective_cycleSuccArc (n : ℕ) (k : Fin (n + 3)) :
    Injective (cycleSuccArc n k) := by
  intro s t hst
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  set a := 2 * Real.pi * (k : ℝ) / ((n + 3 : ℕ) : ℝ)
  set b := 2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ)
  have hba : b - a < 2 * Real.pi := by
    have hdiff : b - a = 2 * Real.pi / ((n + 3 : ℕ) : ℝ) := by dsimp [a, b]; ring
    rw [hdiff, div_lt_iff₀ hN]
    have h3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
    nlinarith [Real.pi_pos]
  have hmem : ∀ u : unitInterval,
      2 * Real.pi * ((k : ℝ) + (u : ℝ)) / ((n + 3 : ℕ) : ℝ) ∈ Icc a b := fun u ↦
    ⟨div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.2.1]) hN.le,
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.2.2]) hN.le⟩
  have heq := Circle.exp_injOn_Icc hba (hmem s) (hmem t) (Subtype.ext hst)
  have hks : (k : ℝ) + (s : ℝ) = (k : ℝ) + (t : ℝ) :=
    mul_left_cancel₀ (by positivity) ((div_left_inj₀ hN.ne').mp heq)
  exact Subtype.ext (by linarith)

private lemma cycleVertex_notMem_cycleSuccArc_Ioo (n : ℕ) (k w : Fin (n + 3)) :
    cycleVertex (n + 3) w ∉ cycleSuccArc n k '' Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hkw : (k : ℝ) + (t : ℝ) = (w : ℝ) := by
    simpa using eq_of_circle_exp_div_eq (angle_mem_Ico_two_pi k ht0.le ht1)
      (by simpa using angle_mem_Ico_two_pi w le_rfl zero_lt_one) htw
  by_cases hle : w.val ≤ k.val
  · have hle' : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  · have hge' : (k : ℝ) + 1 ≤ (w : ℝ) := by
      have hk : k.val + 1 ≤ w.val := by omega
      exact_mod_cast hk
    linarith

private lemma disjoint_cycleSuccArc_Ioo (n : ℕ) {i j : Fin (n + 3)} (hij : i ≠ j) :
    Disjoint (cycleSuccArc n i '' Ioo (0 : unitInterval) 1)
      (cycleSuccArc n j '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hij_eq : (i : ℝ) + (s : ℝ) = (j : ℝ) + (t : ℝ) :=
    eq_of_circle_exp_div_eq (angle_mem_Ico_two_pi i hs0.le hs1)
      (angle_mem_Ico_two_pi j ht0.le ht1) hst.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    linarith

private lemma image_Ioo_symm_of_injective {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  have hαs : Injective α.symm := (_root_.Path.injective_symm_iff α).mpr hα
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hαs,
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]

private lemma mem_spoke_image_Ioo_iff (n : ℕ) (k : Fin (n + 3)) {z : ℂ} :
    z ∈ _root_.Path.segment (0 : ℂ) (cycleVertex (n + 3) k) '' Ioo (0 : unitInterval) 1 →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = r • cycleVertex (n + 3) k ∧ ‖z‖ = r := by
  rintro ⟨t, ht, rfl⟩
  refine ⟨(t : ℝ), ht.1, ht.2, ?_, ?_⟩
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add]
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add,
      norm_smul, Real.norm_of_nonneg (le_of_lt ht.1), norm_cycleVertex, mul_one]

private lemma eq_add_one_or_eq_add_one_cycle {m : ℕ} {u v : Fin (m + 3)}
    (h : (cycleGraph (m + 3)).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at h
  exact h.symm

/-- Every cycle graph `SimpleGraph.cycleGraph n` (`n : ℕ`) is outerplanar. -/
theorem isOuterplanar_cycleGraph (n : ℕ) : IsOuterplanar (cycleGraph n) := by
  match n with
  | 0 | 1 | 2 =>
    exact isOuterplanar_of_card_le_three _ (by rw [Nat.card_fin]; omega)
  | m + 3 =>
    rw [isOuterplanar_iff]
    let ν : Unit ⊕ Fin (m + 3) → ℂ := Sum.elim (fun _ ↦ 0) (cycleVertex (m + 3))
    have hν : Injective ν := by
      rintro (a | i) (b | j) h
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · exfalso
        have hn := congrArg norm h
        simp only [ν, Sum.elim_inl, Sum.elim_inr, norm_zero, norm_cycleVertex] at hn
        norm_num at hn
      · exfalso
        have hn := congrArg norm h
        simp only [ν, Sum.elim_inl, Sum.elim_inr, norm_zero, norm_cycleVertex] at hn
        norm_num at hn
      · exact congrArg Sum.inr (injective_cycleVertex m h)
    let γ : ∀ ⦃x y : Unit ⊕ Fin (m + 3)⦄,
        ((⊤ : SimpleGraph Unit).join (cycleGraph (m + 3))).Adj x y →
          _root_.Path (ν x) (ν y) := fun x y hadj ↦
      match x, y with
      | .inl _, .inl _ => (Subsingleton.elim _ _ |> (join_adj_inl.mp hadj).ne).elim
      | .inl _, .inr k => _root_.Path.segment 0 (cycleVertex (m + 3) k)
      | .inr k, .inl _ => _root_.Path.segment (cycleVertex (m + 3) k) 0
      | .inr u, .inr v =>
        if hv : v = u + 1 then
          (cycleSuccArc m u).cast rfl (congrArg (cycleVertex (m + 3)) hv)
        else
          have hu : u = v + 1 := (eq_add_one_or_eq_add_one_cycle hadj).resolve_left hv
          ((cycleSuccArc m v).symm).cast (congrArg (cycleVertex (m + 3)) hu) rfl
    have hγ_class : ∀ ⦃x y : Unit ⊕ Fin (m + 3)⦄
        (hadj : ((⊤ : SimpleGraph Unit).join (cycleGraph (m + 3))).Adj x y),
        Injective (γ hadj) ∧
          ((∃ k : Fin (m + 3), s(x, y) = s(.inl (), .inr k) ∧
              γ hadj '' Ioo (0 : unitInterval) 1 =
                _root_.Path.segment (0 : ℂ) (cycleVertex (m + 3) k) '' Ioo (0 : unitInterval) 1) ∨
            (∃ k : Fin (m + 3), s(x, y) = s(.inr k, .inr (k + 1)) ∧
              γ hadj '' Ioo (0 : unitInterval) 1 =
                cycleSuccArc m k '' Ioo (0 : unitInterval) 1)) := by
      intro x y hadj
      rcases x with u | u <;> rcases y with w | w
      · exact ((join_adj_inl.mp hadj).ne (Subsingleton.elim u w)).elim
      · cases u
        have hne : (0 : ℂ) ≠ cycleVertex (m + 3) w := fun h ↦ by
          have hn := congrArg norm h
          simp only [norm_zero, norm_cycleVertex] at hn
          norm_num at hn
        exact ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨w, rfl, rfl⟩⟩
      · cases w
        have hne : cycleVertex (m + 3) u ≠ 0 := fun h ↦ by
          have hn := congrArg norm h
          simp only [norm_zero, norm_cycleVertex] at hn
          norm_num at hn
        refine ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨u, Sym2.eq_swap, ?_⟩⟩
        dsimp [γ]
        rw [← _root_.Path.segment_symm (0 : ℂ)]
        exact image_Ioo_symm_of_injective (_root_.Path.segment_injective_of_ne hne.symm)
      · dsimp [γ]
        split_ifs with hv
        · subst hv
          exact ⟨injective_cycleSuccArc m u, Or.inr ⟨u, rfl, rfl⟩⟩
        · have hu : u = w + 1 := (eq_add_one_or_eq_add_one_cycle hadj).resolve_left hv
          subst hu
          exact ⟨(_root_.Path.injective_symm_iff _).mpr (injective_cycleSuccArc m w),
            Or.inr ⟨w, Sym2.eq_swap, image_Ioo_symm_of_injective (injective_cycleSuccArc m w)⟩⟩
    refine IsPlanarDrawing.of_unsymmetrized hν γ (fun _ _ h ↦ (hγ_class h).1) ?_ ?_
    · intro x y h w hz
      rcases (hγ_class h).2 with ⟨k, _, hioo⟩ | ⟨k, _, hioo⟩
      · rw [hioo] at hz
        obtain ⟨_, hr0, hr1, _, hnorm⟩ := mem_spoke_image_Ioo_iff m k hz
        rcases w with _ | j
        · simp only [ν, Sum.elim_inl, norm_zero] at hnorm; linarith
        · simp only [ν, Sum.elim_inr, norm_cycleVertex] at hnorm; linarith
      · rw [hioo] at hz
        rcases w with _ | j
        · obtain ⟨t, _, htw⟩ := hz
          have hn := congrArg norm htw
          simp only [ν, Sum.elim_inl, norm_zero, norm_cycleSuccArc] at hn
          norm_num at hn
        · exact cycleVertex_notMem_cycleSuccArc_Ioo m k j hz
    · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rcases (hγ_class h₁).2 with ⟨k₁, he₁, hioo₁⟩ | ⟨k₁, he₁, hioo₁⟩ <;>
        rcases (hγ_class h₂).2 with ⟨k₂, he₂, hioo₂⟩ | ⟨k₂, he₂, hioo₂⟩
      · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
        obtain ⟨r₁, hr₁, _, hz_eq₁, hn₁⟩ := mem_spoke_image_Ioo_iff m k₁ hz₁
        obtain ⟨r₂, _, _, hz_eq₂, hn₂⟩ := mem_spoke_image_Ioo_iff m k₂ hz₂
        have hr_eq : r₁ = r₂ := hn₁.symm.trans hn₂
        have hv_eq : cycleVertex (m + 3) k₁ = cycleVertex (m + 3) k₂ :=
          smul_right_injective ℂ hr₁.ne' (hz_eq₁.symm.trans (hr_eq ▸ hz_eq₂))
        exact hne (he₁.trans ((injective_cycleVertex m hv_eq) ▸ he₂.symm))
      · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
        obtain ⟨r₁, _, hr₁, _, hn₁⟩ := mem_spoke_image_Ioo_iff m k₁ hz₁
        obtain ⟨t₂, _, rfl⟩ := hz₂
        rw [norm_cycleSuccArc] at hn₁
        linarith
      · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
        obtain ⟨t₁, _, rfl⟩ := hz₁
        obtain ⟨r₂, _, hr₂, _, hn₂⟩ := mem_spoke_image_Ioo_iff m k₂ hz₂
        rw [norm_cycleSuccArc] at hn₂
        linarith
      · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
        have hk_ne : k₁ ≠ k₂ := fun hkk ↦ hne (he₁.trans (hkk ▸ he₂.symm))
        exact Set.disjoint_left.mp (disjoint_cycleSuccArc_Ioo m hk_ne) hz₁ hz₂

/-- Every path graph `SimpleGraph.pathGraph n` (`n : ℕ`) is outerplanar. -/
theorem isOuterplanar_pathGraph (n : ℕ) : IsOuterplanar (pathGraph n) :=
  (isOuterplanar_cycleGraph n).mono pathGraph_le_cycleGraph

/-- A complete graph `completeGraph (Fin n)` is outerplanar if and only if `n ≤ 3`. -/
theorem isOuterplanar_completeGraph_fin_iff (n : ℕ) :
    IsOuterplanar (completeGraph (Fin n)) ↔ n ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ isOuterplanar_of_card_le_three _ (by simpa using hn)⟩
  by_contra hlt
  have h4 : 4 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq h4
  exact h.cliqueFree_four s ⟨fun _ _ _ _ hne ↦ hne, hs⟩

/-- Positive witness: the $4$-cycle `cycleGraph 4` is outerplanar. -/
theorem isOuterplanar_cycleGraph_four : IsOuterplanar (cycleGraph 4) :=
  isOuterplanar_cycleGraph 4

/-- Positive witness: the $3$-vertex path `pathGraph 3` is outerplanar. -/
theorem isOuterplanar_pathGraph_three : IsOuterplanar (pathGraph 3) :=
  isOuterplanar_pathGraph 3

/-- Positive witness: the singleton graph $K_1$ (`completeGraph (Fin 1)`) is outerplanar. -/
theorem isOuterplanar_completeGraph_fin_one : IsOuterplanar (completeGraph (Fin 1)) :=
  (isOuterplanar_completeGraph_fin_iff 1).mpr (by omega)

/-- Positive attainment witness: the triangle $K_3$ (`completeGraph (Fin 3)`) is outerplanar (and
attains both `G.cliqueNum = 3` and equality `|E| + 3 = 2|V|`). -/
theorem isOuterplanar_completeGraph_fin_three : IsOuterplanar (completeGraph (Fin 3)) :=
  (isOuterplanar_completeGraph_fin_iff 3).mpr le_rfl

/-- Negative obstruction witness: the complete graph $K_4$ (`completeGraph (Fin 4)`) is not
outerplanar (despite being topologically planar). -/
theorem not_isOuterplanar_completeGraph_fin4 : ¬ IsOuterplanar (completeGraph (Fin 4)) :=
  fun h ↦ by have := (isOuterplanar_completeGraph_fin_iff 4).mp h; omega

/-- Negative obstruction witness: the complete bipartite graph $K_{2,3}$
(`completeBipartiteGraph (Fin 2) (Fin 3)`) is not outerplanar (despite being topologically
planar). -/
theorem not_isOuterplanar_completeBipartiteGraph_fin2_fin3 :
    ¬ IsOuterplanar (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  fun h ↦ h.free_completeBipartiteGraph_fin2_fin3 IsContained.rfl

/-- Sharpness of the `2 ≤ Nat.card V` hypothesis in `ncard_edgeSet_add_three_le`: the
outerplanar graph $K_1$ (`completeGraph (Fin 1)`) has `Nat.card (Fin 1) = 1 < 2` and fails
`|E(K_1)| + 3 ≤ 2 |V(K_1)|`. -/
theorem not_ncard_edgeSet_add_three_le_completeGraph_fin_one :
    ¬ ((completeGraph (Fin 1)).edgeSet.ncard + 3 ≤ 2 * Nat.card (Fin 1)) := by
  have hempty : (completeGraph (Fin 1)).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [Fin.eq_zero u, Fin.eq_zero v]
  rw [hempty, Set.ncard_empty, Nat.card_fin]
  omega

end ModelsAndWitnesses

end PaperLib.PlanarExtremal
