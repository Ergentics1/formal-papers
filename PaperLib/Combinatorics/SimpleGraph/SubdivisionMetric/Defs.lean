module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Edge Subdivisions, Barycentric Subdivisions, and Complete Bipartite Metric Dimension

This module develops general edge subdivisions, barycentric subdivisions, their graph
isomorphisms, connectedness, and exact shortest-path metrics, together with twin structures and
exact metric dimensions for complete bipartite graphs on canonical `Mathlib` `SimpleGraph`
carriers, proved under standard Lean axioms:

1. **General edge subdivisions and barycentric subdivisions**: `SimpleGraph.subdivideEdges`
   subdividing a prescribed edge subset `M : Set (Sym2 V)` on `V ⊕ M`, with unconditional
   symmetry and looplessness, `@[simp, grind =]` adjacency rules, `DecidableRel` instances, and the
   full barycentric subdivision `SimpleGraph.barycentricSubdivision` (`M = G.edgeSet`), which is
   always bipartite (`SimpleGraph.isBipartite_barycentricSubdivision`).
2. **Isomorphisms, connectedness, and shortest-path metrics**: `SimpleGraph.Iso.subdivideEdges`,
   `SimpleGraph.Iso.barycentricSubdivision`, `SimpleGraph.Connected.subdivideEdges`,
   `SimpleGraph.Connected.barycentricSubdivision`, and exact formulas for
   `G.barycentricSubdivision.edist` and `G.barycentricSubdivision.dist` across all vertex--vertex,
   vertex--edge, and distinct edge--edge pairs.
3. **Complete bipartite graphs**: false-twin characterizations within each part, explicit
   `(a + b - 2)`-element metric generators, the exact formula
   `SimpleGraph.metricDim_completeBipartiteGraph` for `1 ≤ a`, `1 ≤ b`, `3 ≤ a + b`, the boundary
   value `SimpleGraph.metricDim_completeBipartiteGraph_one_one` on `K_{1, 1}`, and the concrete
   benchmark `SimpleGraph.metricDim_completeBipartiteGraph_two_three` on `K_{2, 3}`.

## Main declarations

* `SimpleGraph.subdivideEdges`, `SimpleGraph.subdivideEdges_def`,
  `SimpleGraph.subdivideEdges_adj_inl_inl`, `SimpleGraph.subdivideEdges_adj_inl_inr`,
  `SimpleGraph.subdivideEdges_adj_inr_inl`, `SimpleGraph.not_subdivideEdges_adj_inr_inr`,
  `SimpleGraph.subdivideEdges_adj_inl_inr_of_subset`,
  `SimpleGraph.subdivideEdges_adj_inr_inl_of_subset`,
  `SimpleGraph.instDecidableRelSubdivideEdgesAdj`.
* `SimpleGraph.barycentricSubdivision`, `SimpleGraph.barycentricSubdivision_def`,
  `SimpleGraph.barycentricSubdivision_adj_inl_inl`,
  `SimpleGraph.barycentricSubdivision_adj_inl_inr`,
  `SimpleGraph.barycentricSubdivision_adj_inr_inl`,
  `SimpleGraph.not_barycentricSubdivision_adj_inr_inr`,
  `SimpleGraph.instDecidableRelBarycentricSubdivisionAdj`,
  `SimpleGraph.isBipartite_barycentricSubdivision`.
* `SimpleGraph.Iso.subdivideEdges`, `SimpleGraph.Iso.subdivideEdges_apply_inl`,
  `SimpleGraph.Iso.subdivideEdges_apply_inr`, `SimpleGraph.Iso.subdivideEdges_symm_apply_inl`,
  `SimpleGraph.Iso.subdivideEdges_symm_apply_inr`, `SimpleGraph.Iso.barycentricSubdivision`,
  `SimpleGraph.Iso.barycentricSubdivision_apply_inl`,
  `SimpleGraph.Iso.barycentricSubdivision_apply_inr`,
  `SimpleGraph.Iso.barycentricSubdivision_symm_apply_inl`,
  `SimpleGraph.Iso.barycentricSubdivision_symm_apply_inr`.
* `SimpleGraph.Connected.subdivideEdges`, `SimpleGraph.Connected.barycentricSubdivision`,
  `SimpleGraph.barycentricSubdivision_edist_inl_inl`,
  `SimpleGraph.barycentricSubdivision_dist_inl_inl`,
  `SimpleGraph.barycentricSubdivision_edist_inl_inr`,
  `SimpleGraph.barycentricSubdivision_edist_inr_inl`,
  `SimpleGraph.barycentricSubdivision_dist_inl_inr`,
  `SimpleGraph.barycentricSubdivision_dist_inr_inl`,
  `SimpleGraph.Connected.barycentricSubdivision_dist_inl_inr`,
  `SimpleGraph.Connected.barycentricSubdivision_dist_inr_inl`,
  `SimpleGraph.barycentricSubdivision_edist_inr_inr_of_ne`,
  `SimpleGraph.barycentricSubdivision_edist_inr_inr_mk_of_ne`,
  `SimpleGraph.barycentricSubdivision_edist_inr_inr_eq_two_iff`,
  `SimpleGraph.four_le_barycentricSubdivision_edist_inr_inr_of_disjoint`,
  `SimpleGraph.Connected.barycentricSubdivision_dist_inr_inr_of_ne`,
  `SimpleGraph.Connected.barycentricSubdivision_dist_inr_inr_mk_of_ne`,
  `SimpleGraph.Connected.barycentricSubdivision_dist_inr_inr_eq_two_iff`,
  `SimpleGraph.Connected.four_le_barycentricSubdivision_dist_inr_inr_of_disjoint`.
* `SimpleGraph.isTwin_completeBipartiteGraph_inl_inl`,
  `SimpleGraph.isTwin_completeBipartiteGraph_inr_inr`,
  `SimpleGraph.isMetricGenerator_completeBipartiteGraph_compl_pair`,
  `SimpleGraph.isMetricGenerator_completeBipartiteGraph_pair_compl`,
  `SimpleGraph.isMetricGenerator_completeBipartiteGraph_range_union`,
  `SimpleGraph.card_sub_two_le_metricDim_completeBipartiteGraph`,
  `SimpleGraph.metricDim_completeBipartiteGraph_of_card`,
  `SimpleGraph.metricDim_completeBipartiteGraph`,
  `SimpleGraph.metricDim_completeBipartiteGraph_one_one`,
  `SimpleGraph.metricDim_completeBipartiteGraph_two_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General Edge Subdivision and Barycentric Subdivision -/

section SubdivisionDefs

variable {V : Type*}

/-- The edge subdivision `G.subdivideEdges M` on `V ⊕ M`, obtained by replacing each edge
`e ∈ M ∩ G.edgeSet` with a degree-2 subdivision vertex `.inr e` adjacent to its two endpoints,
while leaving all pairs in `M \ G.edgeSet` isolated. -/
def subdivideEdges (G : SimpleGraph V) (M : Set (Sym2 V)) : SimpleGraph (V ⊕ M) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ M
    | .inl u, .inr e => e.1 ∈ G.edgeSet ∧ u ∈ e.1
    | .inr e, .inl u => e.1 ∈ G.edgeSet ∧ u ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
      | inr e => exact h
    | inr e =>
      cases y with
      | inl v => exact h
      | inr e' => exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h.1
    | inr e => exact h⟩

/-- Definitional expansion of `SimpleGraph.subdivideEdges`. -/
theorem subdivideEdges_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.subdivideEdges M =
      { Adj := fun x y ↦
          match x, y with
          | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ M
          | .inl u, .inr e => e.1 ∈ G.edgeSet ∧ u ∈ e.1
          | .inr e, .inl u => e.1 ∈ G.edgeSet ∧ u ∈ e.1
          | .inr _, .inr _ => False
        symm := ⟨fun x y h ↦ by
          cases x with
          | inl u =>
            cases y with
            | inl v => exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
            | inr e => exact h
          | inr e =>
            cases y with
            | inl v => exact h
            | inr e' => exact h⟩
        loopless := ⟨fun x h ↦ by
          cases x with
          | inl u => exact G.loopless.irrefl u h.1
          | inr e => exact h⟩ } :=
  rfl

/-- Adjacency between two original vertices in `G.subdivideEdges M`. -/
@[simp, grind =] theorem subdivideEdges_adj_inl_inl (G : SimpleGraph V) (M : Set (Sym2 V))
    (u v : V) : (G.subdivideEdges M).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ s(u, v) ∉ M :=
  Iff.rfl

/-- Adjacency between an original vertex and a subdivision vertex in `G.subdivideEdges M`. -/
@[simp, grind =] theorem subdivideEdges_adj_inl_inr (G : SimpleGraph V) (M : Set (Sym2 V))
    (u : V) (e : M) :
    (G.subdivideEdges M).Adj (.inl u) (.inr e) ↔ e.1 ∈ G.edgeSet ∧ u ∈ e.1 :=
  Iff.rfl

/-- Adjacency between a subdivision vertex and an original vertex in `G.subdivideEdges M`. -/
@[simp, grind =] theorem subdivideEdges_adj_inr_inl (G : SimpleGraph V) (M : Set (Sym2 V))
    (e : M) (u : V) :
    (G.subdivideEdges M).Adj (.inr e) (.inl u) ↔ e.1 ∈ G.edgeSet ∧ u ∈ e.1 :=
  Iff.rfl

/-- No two subdivision vertices are adjacent in `G.subdivideEdges M`. -/
@[simp] theorem not_subdivideEdges_adj_inr_inr (G : SimpleGraph V) (M : Set (Sym2 V))
    (e₁ e₂ : M) : ¬ (G.subdivideEdges M).Adj (.inr e₁) (.inr e₂) :=
  id

/-- Simplified `.inl`–`.inr` adjacency in `G.subdivideEdges M` when `M ⊆ G.edgeSet`. -/
theorem subdivideEdges_adj_inl_inr_of_subset {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : M ⊆ G.edgeSet) (u : V) (e : M) :
    (G.subdivideEdges M).Adj (.inl u) (.inr e) ↔ u ∈ e.1 :=
  and_iff_right (hM e.2)

/-- Simplified `.inr`–`.inl` adjacency in `G.subdivideEdges M` when `M ⊆ G.edgeSet`. -/
theorem subdivideEdges_adj_inr_inl_of_subset {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : M ⊆ G.edgeSet) (e : M) (u : V) :
    (G.subdivideEdges M).Adj (.inr e) (.inl u) ↔ u ∈ e.1 :=
  and_iff_right (hM e.2)

/-- Decidable adjacency for `SimpleGraph.subdivideEdges`. -/
instance instDecidableRelSubdivideEdgesAdj (G : SimpleGraph V) (M : Set (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ M)] :
    DecidableRel (G.subdivideEdges M).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ∉ M))
  | .inl u, .inr e => inferInstanceAs (Decidable (e.1 ∈ G.edgeSet ∧ u ∈ e.1))
  | .inr e, .inl u => inferInstanceAs (Decidable (e.1 ∈ G.edgeSet ∧ u ∈ e.1))
  | .inr _, .inr _ => isFalse id

/-- The *barycentric subdivision* (or full edge subdivision) `G.barycentricSubdivision` on
`V ⊕ G.edgeSet`, subdividing every edge of `G`. -/
def barycentricSubdivision (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  G.subdivideEdges G.edgeSet

/-- Definitional expansion of `SimpleGraph.barycentricSubdivision`. -/
theorem barycentricSubdivision_def (G : SimpleGraph V) :
    G.barycentricSubdivision = G.subdivideEdges G.edgeSet :=
  rfl

/-- No two original vertices are adjacent in `G.barycentricSubdivision`. -/
@[simp, grind =] theorem barycentricSubdivision_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    G.barycentricSubdivision.Adj (.inl u) (.inl v) ↔ False :=
  ⟨fun ⟨hadj, hnot⟩ ↦ hnot hadj, False.elim⟩

/-- In `G.barycentricSubdivision`, `.inl u` is adjacent to `.inr e` iff `u ∈ e.1`. -/
@[simp, grind =] theorem barycentricSubdivision_adj_inl_inr (G : SimpleGraph V) (u : V)
    (e : G.edgeSet) : G.barycentricSubdivision.Adj (.inl u) (.inr e) ↔ u ∈ e.1 :=
  subdivideEdges_adj_inl_inr_of_subset Set.Subset.rfl u e

/-- In `G.barycentricSubdivision`, `.inr e` is adjacent to `.inl u` iff `u ∈ e.1`. -/
@[simp, grind =] theorem barycentricSubdivision_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet)
    (u : V) : G.barycentricSubdivision.Adj (.inr e) (.inl u) ↔ u ∈ e.1 :=
  subdivideEdges_adj_inr_inl_of_subset Set.Subset.rfl e u

/-- No two edge-subdivision vertices are adjacent in `G.barycentricSubdivision`. -/
@[simp] theorem not_barycentricSubdivision_adj_inr_inr (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) : ¬ G.barycentricSubdivision.Adj (.inr e₁) (.inr e₂) :=
  id

/-- Decidable adjacency for `SimpleGraph.barycentricSubdivision`. -/
instance instDecidableRelBarycentricSubdivisionAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel G.barycentricSubdivision.Adj :=
  instDecidableRelSubdivideEdgesAdj G G.edgeSet

/-- Every barycentric subdivision `G.barycentricSubdivision` is bipartite. -/
theorem isBipartite_barycentricSubdivision (G : SimpleGraph V) :
    G.barycentricSubdivision.IsBipartite :=
  ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) fun {x y} hadj ↦ by
    cases x <;> cases y <;> simp_all⟩

end SubdivisionDefs

/-! ### 2. Isomorphisms, Connectedness, and Distances on Subdivisions -/

section SubdivisionIsoAndConnected

variable {V W : Type*}

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between `G.subdivideEdges M` and
`H.subdivideEdges (Sym2.map e '' M)`. -/
def Iso.subdivideEdges {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (M : Set (Sym2 V)) : G.subdivideEdges M ≃g H.subdivideEdges (Sym2.map e '' M) where
  toFun
    | .inl v => .inl (e v)
    | .inr x => .inr ⟨Sym2.map e x.1, Set.mem_image_of_mem _ x.2⟩
  invFun
    | .inl w => .inl (e.symm w)
    | .inr y => .inr ⟨Sym2.map e.symm y.1, by
        obtain ⟨m, hm, hmy⟩ := y.2
        rw [← hmy]
        induction m using Sym2.ind with | _ a b => simpa using hm⟩
  left_inv
    | .inl v => by simp
    | .inr x => congrArg Sum.inr (Subtype.ext (by
        rcases x with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b => simp))
  right_inv
    | .inl w => by simp
    | .inr y => congrArg Sum.inr (Subtype.ext (by
        rcases y with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b => simp))
  map_rel_iff' := by
    rintro (u | x) (v | y)
    · have him : s(e u, e v) ∈ Sym2.map e '' M ↔ s(u, v) ∈ M := by
        constructor
        · rintro ⟨m, hm, hme⟩
          have hmem : Sym2.map e s(u, v) = Sym2.map e m := by simpa using hme.symm
          exact (Sym2.map.injective e.injective hmem) ▸ hm
        · intro hm
          exact ⟨s(u, v), hm, rfl⟩
      simp [e.map_adj_iff, him]
    · simp [e.map_mem_edgeSet_iff]
    · simp [e.map_mem_edgeSet_iff]
    · simp

@[simp, grind =] theorem Iso.subdivideEdges_apply_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : Set (Sym2 V)) (v : V) :
    e.subdivideEdges M (.inl v) = .inl (e v) := rfl

@[simp, grind =] theorem Iso.subdivideEdges_apply_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : Set (Sym2 V)) (x : M) :
    e.subdivideEdges M (.inr x) = .inr ⟨Sym2.map e x.1, Set.mem_image_of_mem _ x.2⟩ := rfl

@[simp, grind =] theorem Iso.subdivideEdges_symm_apply_inl {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (M : Set (Sym2 V)) (w : W) :
    (e.subdivideEdges M).symm (.inl w) = .inl (e.symm w) := rfl

@[simp, grind =] theorem Iso.subdivideEdges_symm_apply_inr {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (M : Set (Sym2 V))
    (y : (Sym2.map e '' M : Set (Sym2 W))) :
    (e.subdivideEdges M).symm (.inr y) =
      .inr ⟨Sym2.map e.symm y.1, by
        obtain ⟨m, hm, hmy⟩ := y.2
        rw [← hmy]
        induction m using Sym2.ind with | _ a b => simpa using hm⟩ := rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism
`G.barycentricSubdivision ≃g H.barycentricSubdivision`. -/
def Iso.barycentricSubdivision {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.barycentricSubdivision ≃g H.barycentricSubdivision where
  toEquiv := Equiv.sumCongr e.toEquiv e.mapEdgeSet
  map_rel_iff' := by
    rintro (u | x) (v | y)
    · simp
    · simp [Iso.mapEdgeSet]
    · simp [Iso.mapEdgeSet]
    · simp

@[simp, grind =] theorem Iso.barycentricSubdivision_apply_inl {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e.barycentricSubdivision (.inl v) = .inl (e v) := rfl

@[simp, grind =] theorem Iso.barycentricSubdivision_apply_inr {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x : G.edgeSet) :
    e.barycentricSubdivision (.inr x) = .inr (e.mapEdgeSet x) := rfl

@[simp, grind =] theorem Iso.barycentricSubdivision_symm_apply_inl {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (w : W) :
    e.barycentricSubdivision.symm (.inl w) = .inl (e.symm w) := rfl

@[simp, grind =] theorem Iso.barycentricSubdivision_symm_apply_inr {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (y : H.edgeSet) :
    e.barycentricSubdivision.symm (.inr y) = .inr (e.mapEdgeSet.symm y) := rfl

private lemma subdivideEdges_reachable_inl_of_adj {G : SimpleGraph V} {M : Set (Sym2 V)}
    {u v : V} (hadj : G.Adj u v) : (G.subdivideEdges M).Reachable (.inl u) (.inl v) := by
  by_cases hm : s(u, v) ∈ M
  · let e : M := ⟨s(u, v), hm⟩
    have h1 : (G.subdivideEdges M).Adj (.inl u) (.inr e) := ⟨hadj, Sym2.mem_mk_left u v⟩
    have h2 : (G.subdivideEdges M).Adj (.inr e) (.inl v) := ⟨hadj, Sym2.mem_mk_right u v⟩
    exact h1.reachable.trans h2.reachable
  · exact Adj.reachable ⟨hadj, hm⟩

private lemma subdivideEdges_reachable_inl_of_walk {G : SimpleGraph V} {M : Set (Sym2 V)}
    {u v : V} (p : G.Walk u v) : (G.subdivideEdges M).Reachable (.inl u) (.inl v) := by
  induction p with
  | nil => exact Reachable.rfl
  | cons hadj _ ih => exact (subdivideEdges_reachable_inl_of_adj hadj).trans ih

/-- If `G` is connected and `M ⊆ G.edgeSet`, then `G.subdivideEdges M` is connected. -/
theorem Connected.subdivideEdges {G : SimpleGraph V} (hG : G.Connected) {M : Set (Sym2 V)}
    (hM : M ⊆ G.edgeSet) : (G.subdivideEdges M).Connected := by
  have hbase : ∀ u v : V, (G.subdivideEdges M).Reachable (.inl u) (.inl v) := fun u v ↦
    let ⟨p⟩ := hG u v; subdivideEdges_reachable_inl_of_walk p
  have hreach_inl : ∀ x : V ⊕ M, ∃ u : V, (G.subdivideEdges M).Reachable x (.inl u) := by
    rintro (u | ⟨s, hs⟩)
    · exact ⟨u, Reachable.rfl⟩
    · have hsG : s ∈ G.edgeSet := hM hs
      induction s using Sym2.ind with
      | _ a b =>
        exact ⟨a, Adj.reachable ((subdivideEdges_adj_inr_inl G M ⟨s(a, b), hs⟩ a).mpr
          ⟨hsG, Sym2.mem_mk_left a b⟩)⟩
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, hG.nonempty.map Sum.inl⟩
  obtain ⟨u, hxu⟩ := hreach_inl x
  obtain ⟨v, hyv⟩ := hreach_inl y
  exact hxu.trans ((hbase u v).trans hyv.symm)

/-- The barycentric subdivision of a connected graph is connected. -/
theorem Connected.barycentricSubdivision {G : SimpleGraph V} (hG : G.Connected) :
    G.barycentricSubdivision.Connected :=
  hG.subdivideEdges Set.Subset.rfl

end SubdivisionIsoAndConnected

section BarycentricDistances

variable {V : Type*}

private def liftWalkBarycentric {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → G.barycentricSubdivision.Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, .cons (v := b) hadj p =>
    let e : G.edgeSet := ⟨s(u, b), hadj⟩
    have h1 : G.barycentricSubdivision.Adj (.inl u) (.inr e) :=
      (barycentricSubdivision_adj_inl_inr G u e).mpr (Sym2.mem_mk_left u b)
    have h2 : G.barycentricSubdivision.Adj (.inr e) (.inl b) :=
      (barycentricSubdivision_adj_inr_inl G e b).mpr (Sym2.mem_mk_right u b)
    .cons h1 (.cons h2 (liftWalkBarycentric p))

private lemma length_liftWalkBarycentric {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (liftWalkBarycentric p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkBarycentric, ih]; omega

private lemma exists_walk_of_barycentric_inl_inl {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.barycentricSubdivision.Walk (.inl u) (.inl v)),
      ∃ p : G.Walk u v, 2 * p.length ≤ w.length
  | _, _, .nil => ⟨.nil, by simp⟩
  | _, _, .cons (v := .inl _) h _ => False.elim ((barycentricSubdivision_adj_inl_inl G _ _).mp h)
  | u, _, .cons (v := .inr e) h₁ (.cons (v := .inl u') h₂ w₂) => by
    have hmem₁ : u ∈ e.1 := (barycentricSubdivision_adj_inl_inr G u e).mp h₁
    have hmem₂ : u' ∈ e.1 := (barycentricSubdivision_adj_inr_inl G e u').mp h₂
    obtain ⟨p, hp⟩ := exists_walk_of_barycentric_inl_inl w₂
    by_cases hu : u = u'
    · subst hu
      exact ⟨p, by simp only [Walk.length_cons]; omega⟩
    · have hadj : G.Adj u u' := G.adj_iff_exists_edge.mpr ⟨hu, e.1, e.2, hmem₁, hmem₂⟩
      exact ⟨.cons hadj p, by simp only [Walk.length_cons]; omega⟩
  | _, _, .cons (v := .inr _) _ (.cons (v := .inr _) h₂ _) => False.elim h₂
termination_by _ _ w => w.length

/-- Extended distance between two original vertices in `G.barycentricSubdivision` equals
`2 * G.edist u v`. -/
@[simp, grind =] theorem barycentricSubdivision_edist_inl_inl (G : SimpleGraph V) (u v : V) :
    G.barycentricSubdivision.edist (.inl u) (.inl v) = 2 * G.edist u v := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (G.edist u v) ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
      calc G.barycentricSubdivision.edist (.inl u) (.inl v)
          ≤ ((liftWalkBarycentric p).length : ℕ∞) := edist_le _
        _ = (2 : ℕ∞) * (p.length : ℕ∞) := by
            rw [length_liftWalkBarycentric, Nat.cast_mul, Nat.cast_ofNat]
        _ = 2 * G.edist u v := by rw [hp]
  · refine le_iInf fun w ↦ ?_
    obtain ⟨p, hp⟩ := exists_walk_of_barycentric_inl_inl w
    calc (2 : ℕ∞) * G.edist u v
        ≤ (2 : ℕ∞) * (p.length : ℕ∞) := mul_le_mul_right (edist_le p) 2
      _ = ((2 * p.length : ℕ) : ℕ∞) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ (w.length : ℕ∞) := Nat.cast_le.mpr hp

/-- Natural-number distance between two original vertices in `G.barycentricSubdivision` equals
`2 * G.dist u v`. -/
@[simp, grind =] theorem barycentricSubdivision_dist_inl_inl (G : SimpleGraph V) (u v : V) :
    G.barycentricSubdivision.dist (.inl u) (.inl v) = 2 * G.dist u v := by
  rw [dist, barycentricSubdivision_edist_inl_inl, dist, ENat.toNat_mul, ENat.toNat_ofNat]

private lemma add_mul_min_enat (c d x y : ℕ∞) :
    c + d * min x y = min (c + d * x) (c + d * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (by gcongr)]
  · rw [min_eq_right h, min_eq_right (by gcongr)]

private lemma edgeEDist_le_edist_of_mem {G : SimpleGraph V} {u v : V} {e : Sym2 V}
    (hv : v ∈ e) : G.edgeEDist u e ≤ G.edist u v := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeEDist_mk]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma reachable_both_of_mem_edgeSet {G : SimpleGraph V} {u v : V} {e : G.edgeSet}
    (h : ∃ w ∈ e.1, G.Reachable u w) (hv : v ∈ e.1) : G.Reachable u v := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := hs
    obtain ⟨w, hw, huw⟩ := h
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact huw
    · exact huw.trans hadj.reachable
    · exact huw.trans hadj.symm.reachable
    · exact huw

private lemma coe_edgeDist_eq_edgeEDist_of_reachable {G : SimpleGraph V} {u : V} {e : G.edgeSet}
    (h : ∃ w ∈ e.1, G.Reachable u w) : (G.edgeDist u e.1 : ℕ∞) = G.edgeEDist u e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have ha : G.Reachable u a := reachable_both_of_mem_edgeSet h (Sym2.mem_mk_left a b)
    have hb : G.Reachable u b := reachable_both_of_mem_edgeSet h (Sym2.mem_mk_right a b)
    simp only [edgeDist_mk, edgeEDist_mk, ← ha.coe_dist_eq_edist, ← hb.coe_dist_eq_edist]
    rcases le_total (G.dist u a) (G.dist u b) with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.cast_le.mpr hle)]
    · rw [min_eq_right hle, min_eq_right (Nat.cast_le.mpr hle)]

/-- Extended distance between an original vertex `.inl u` and a subdivision vertex `.inr e` in
`G.barycentricSubdivision` equals `1 + 2 * G.edgeEDist u e.1`. -/
@[simp, grind =] theorem barycentricSubdivision_edist_inl_inr (G : SimpleGraph V) (u : V)
    (e : G.edgeSet) :
    G.barycentricSubdivision.edist (.inl u) (.inr e) = 1 + 2 * G.edgeEDist u e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    let e : G.edgeSet := ⟨s(a, b), hs⟩
    have ha : G.barycentricSubdivision.Adj (.inl a) (.inr e) :=
      (barycentricSubdivision_adj_inl_inr G a e).mpr (Sym2.mem_mk_left a b)
    have hb : G.barycentricSubdivision.Adj (.inl b) (.inr e) :=
      (barycentricSubdivision_adj_inl_inr G b e).mpr (Sym2.mem_mk_right a b)
    refine le_antisymm ?_ ?_
    · have hle_a : G.barycentricSubdivision.edist (.inl u) (.inr e) ≤ 1 + 2 * G.edist u a := by
        calc G.barycentricSubdivision.edist (.inl u) (.inr e)
            ≤ G.barycentricSubdivision.edist (.inl u) (.inl a) +
                G.barycentricSubdivision.edist (.inl a) (.inr e) :=
              G.barycentricSubdivision.edist_triangle
          _ = 2 * G.edist u a + 1 := by
              rw [barycentricSubdivision_edist_inl_inl, edist_eq_one_iff_adj.mpr ha]
          _ = 1 + 2 * G.edist u a := add_comm _ _
      have hle_b : G.barycentricSubdivision.edist (.inl u) (.inr e) ≤ 1 + 2 * G.edist u b := by
        calc G.barycentricSubdivision.edist (.inl u) (.inr e)
            ≤ G.barycentricSubdivision.edist (.inl u) (.inl b) +
                G.barycentricSubdivision.edist (.inl b) (.inr e) :=
              G.barycentricSubdivision.edist_triangle
          _ = 2 * G.edist u b + 1 := by
              rw [barycentricSubdivision_edist_inl_inl, edist_eq_one_iff_adj.mpr hb]
          _ = 1 + 2 * G.edist u b := add_comm _ _
      rw [edgeEDist_mk, add_mul_min_enat]
      exact le_min hle_a hle_b
    · refine le_iInf fun w ↦ ?_
      cases hrev : w.reverse with
      | @cons _ z _ hadj w' =>
        cases z with
        | inr _ => exact False.elim hadj
        | inl v =>
          have hv : v ∈ e.1 := (barycentricSubdivision_adj_inr_inl G e v).mp hadj
          have hlen : w.length = w'.length + 1 := by
            rw [← Walk.length_reverse w, hrev, Walk.length_cons]
          have hle_v : 2 * G.edist u v ≤ (w'.length : ℕ∞) := by
            rw [← barycentricSubdivision_edist_inl_inl, ← w'.length_reverse]
            exact edist_le w'.reverse
          calc 1 + 2 * G.edgeEDist u e.1
              ≤ 1 + 2 * G.edist u v := by gcongr; exact edgeEDist_le_edist_of_mem hv
            _ ≤ 1 + (w'.length : ℕ∞) := by gcongr
            _ = (w.length : ℕ∞) := by rw [hlen, Nat.cast_add, Nat.cast_one, add_comm]

/-- Extended distance between a subdivision vertex `.inr e` and an original vertex `.inl u` in
`G.barycentricSubdivision` equals `1 + 2 * G.edgeEDist u e.1`. -/
@[simp, grind =] theorem barycentricSubdivision_edist_inr_inl (G : SimpleGraph V) (e : G.edgeSet)
    (u : V) :
    G.barycentricSubdivision.edist (.inr e) (.inl u) = 1 + 2 * G.edgeEDist u e.1 := by
  rw [edist_comm, barycentricSubdivision_edist_inl_inr]

/-- Natural-number distance between `.inl u` and `.inr e` in `G.barycentricSubdivision` when `u`
reaches an endpoint of `e`. -/
theorem barycentricSubdivision_dist_inl_inr {G : SimpleGraph V} {u : V} {e : G.edgeSet}
    (h : ∃ w ∈ e.1, G.Reachable u w) :
    G.barycentricSubdivision.dist (.inl u) (.inr e) = 1 + 2 * G.edgeDist u e.1 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [dist, ENat.natCast_toNat, barycentricSubdivision_edist_inl_inr,
    ← coe_edgeDist_eq_edgeEDist_of_reachable h]
  · simp
  · rw [barycentricSubdivision_edist_inl_inr, ← coe_edgeDist_eq_edgeEDist_of_reachable h]
    exact_mod_cast ENat.natCast_ne_top (1 + 2 * G.edgeDist u e.1)

/-- Natural-number distance between `.inr e` and `.inl u` in `G.barycentricSubdivision` when `u`
reaches an endpoint of `e`. -/
theorem barycentricSubdivision_dist_inr_inl {G : SimpleGraph V} {e : G.edgeSet} {u : V}
    (h : ∃ w ∈ e.1, G.Reachable u w) :
    G.barycentricSubdivision.dist (.inr e) (.inl u) = 1 + 2 * G.edgeDist u e.1 := by
  rw [dist_comm, barycentricSubdivision_dist_inl_inr h]

/-- On a connected graph,
`G.barycentricSubdivision.dist (.inl u) (.inr e) = 1 + 2 * G.edgeDist u e.1`. -/
theorem Connected.barycentricSubdivision_dist_inl_inr {G : SimpleGraph V} (hG : G.Connected)
    (u : V) (e : G.edgeSet) :
    G.barycentricSubdivision.dist (.inl u) (.inr e) = 1 + 2 * G.edgeDist u e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => exact SimpleGraph.barycentricSubdivision_dist_inl_inr ⟨a, Sym2.mem_mk_left a b, hG u a⟩

/-- On a connected graph,
`G.barycentricSubdivision.dist (.inr e) (.inl u) = 1 + 2 * G.edgeDist u e.1`. -/
theorem Connected.barycentricSubdivision_dist_inr_inl {G : SimpleGraph V} (hG : G.Connected)
    (e : G.edgeSet) (u : V) :
    G.barycentricSubdivision.dist (.inr e) (.inl u) = 1 + 2 * G.edgeDist u e.1 := by
  rw [dist_comm, hG.barycentricSubdivision_dist_inl_inr]

private lemma exists_mem_sym2_eq_lift_min (s : Sym2 V) (f : V → ℕ∞) :
    (∀ u ∈ s, s.lift ⟨fun a b ↦ min (f a) (f b), fun _ _ ↦ min_comm _ _⟩ ≤ f u) ∧
      ∃ u ∈ s, f u = s.lift ⟨fun a b ↦ min (f a) (f b), fun _ _ ↦ min_comm _ _⟩ := by
  induction s using Sym2.ind with
  | _ a b =>
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    · rcases le_total (f a) (f b) with hle | hle
      · exact ⟨a, Sym2.mem_mk_left a b, (min_eq_left hle).symm⟩
      · exact ⟨b, Sym2.mem_mk_right a b, (min_eq_right hle).symm⟩

/-- Extended distance between two distinct subdivision vertices `.inr e₁` and `.inr e₂` in
`G.barycentricSubdivision`. -/
theorem barycentricSubdivision_edist_inr_inr_of_ne (G : SimpleGraph V) {e₁ e₂ : G.edgeSet}
    (he : e₁ ≠ e₂) :
    G.barycentricSubdivision.edist (.inr e₁) (.inr e₂) =
      2 + 2 * e₁.1.lift
        ⟨fun a b ↦ min (G.edgeEDist a e₂.1) (G.edgeEDist b e₂.1), fun _ _ ↦ min_comm _ _⟩ := by
  let m : ℕ∞ := e₁.1.lift
    ⟨fun a b ↦ min (G.edgeEDist a e₂.1) (G.edgeEDist b e₂.1), fun _ _ ↦ min_comm _ _⟩
  obtain ⟨hm_le, u₀, hu₀, hu₀_eq⟩ := exists_mem_sym2_eq_lift_min e₁.1 (fun u ↦ G.edgeEDist u e₂.1)
  refine le_antisymm ?_ ?_
  · have hadj : G.barycentricSubdivision.Adj (.inr e₁) (.inl u₀) :=
      (barycentricSubdivision_adj_inr_inl G e₁ u₀).mpr hu₀
    calc G.barycentricSubdivision.edist (.inr e₁) (.inr e₂)
        ≤ G.barycentricSubdivision.edist (.inr e₁) (.inl u₀) +
            G.barycentricSubdivision.edist (.inl u₀) (.inr e₂) :=
          G.barycentricSubdivision.edist_triangle
      _ = 1 + (1 + 2 * G.edgeEDist u₀ e₂.1) := by
          rw [edist_eq_one_iff_adj.mpr hadj, barycentricSubdivision_edist_inl_inr]
      _ = 2 + 2 * m := by
          rw [hu₀_eq, ← add_assoc, one_add_one_eq_two]
  · refine le_iInf fun w ↦ ?_
    cases w with
    | nil => exact (he rfl).elim
    | @cons _ z _ hadj w' =>
      cases z with
      | inr _ => exact False.elim hadj
      | inl u =>
        have hu : u ∈ e₁.1 := (barycentricSubdivision_adj_inr_inl G e₁ u).mp hadj
        have hle_w' : 1 + 2 * G.edgeEDist u e₂.1 ≤ (w'.length : ℕ∞) := by
          rw [← barycentricSubdivision_edist_inl_inr]
          exact edist_le w'
        calc 2 + 2 * m
            ≤ 2 + 2 * G.edgeEDist u e₂.1 := by gcongr; exact hm_le u hu
          _ = 1 + (1 + 2 * G.edgeEDist u e₂.1) := by rw [← add_assoc, one_add_one_eq_two]
          _ ≤ 1 + (w'.length : ℕ∞) := by gcongr
          _ = (w'.length + 1 : ℕ) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Explicit endpoint-minimum formula for the extended distance between distinct edges
`s(a, b) ≠ s(c, d)` in `G.barycentricSubdivision`. -/
theorem barycentricSubdivision_edist_inr_inr_mk_of_ne (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hs : s(a, b) ≠ s(c, d)) :
    G.barycentricSubdivision.edist (.inr ⟨s(a, b), hab⟩) (.inr ⟨s(c, d), hcd⟩) =
      2 + 2 * min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) := by
  have he : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd⟩ := fun h ↦
    hs (congrArg Subtype.val h)
  rw [barycentricSubdivision_edist_inr_inr_of_ne G he]
  rfl

/-- Two edge vertices `.inr e₁` and `.inr e₂` are at extended distance `2` in
`G.barycentricSubdivision` if and only if `e₁ ≠ e₂` and they share an endpoint in `G`. -/
theorem barycentricSubdivision_edist_inr_inr_eq_two_iff (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    G.barycentricSubdivision.edist (.inr e₁) (.inr e₂) = 2 ↔
      e₁ ≠ e₂ ∧ ∃ u : V, u ∈ e₁.1 ∧ u ∈ e₂.1 := by
  constructor
  · intro h
    have hne : e₁ ≠ e₂ := by
      rintro rfl
      simp at h
    refine ⟨hne, ?_⟩
    rw [barycentricSubdivision_edist_inr_inr_of_ne G hne] at h
    obtain ⟨_, u, hu₁, hu_eq⟩ := exists_mem_sym2_eq_lift_min e₁.1 (fun u ↦ G.edgeEDist u e₂.1)
    rw [← hu_eq] at h
    have h0 : G.edgeEDist u e₂.1 = 0 := by
      rcases eq_or_ne (G.edgeEDist u e₂.1) 0 with hz | hnz
      · exact hz
      · have hpos : 1 ≤ G.edgeEDist u e₂.1 := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hnz)
        have h4 : (4 : ℕ∞) ≤ 2 + 2 * G.edgeEDist u e₂.1 := by
          calc (4 : ℕ∞) = 2 + 2 * 1 := by decide
            _ ≤ 2 + 2 * G.edgeEDist u e₂.1 := by gcongr
        rw [h] at h4
        exact absurd h4 (by decide)
    exact ⟨u, hu₁, (G.edgeEDist_eq_zero_iff).mp h0⟩
  · rintro ⟨hne, u, hu₁, hu₂⟩
    rw [barycentricSubdivision_edist_inr_inr_of_ne G hne]
    obtain ⟨hm_le, _, _, _⟩ := exists_mem_sym2_eq_lift_min e₁.1 (fun v ↦ G.edgeEDist v e₂.1)
    have hle0 := hm_le u hu₁
    rw [(G.edgeEDist_eq_zero_iff).mpr hu₂, le_zero_iff] at hle0
    rw [hle0]
    simp

/-- Disjoint distinct edges lie at extended distance at least `4` in `G.barycentricSubdivision`. -/
theorem four_le_barycentricSubdivision_edist_inr_inr_of_disjoint (G : SimpleGraph V)
    {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂) (hdisj : ∀ u : V, u ∈ e₁.1 → u ∉ e₂.1) :
    4 ≤ G.barycentricSubdivision.edist (.inr e₁) (.inr e₂) := by
  rw [barycentricSubdivision_edist_inr_inr_of_ne G he]
  obtain ⟨_, u, hu₁, hu_eq⟩ := exists_mem_sym2_eq_lift_min e₁.1 (fun u ↦ G.edgeEDist u e₂.1)
  rw [← hu_eq]
  have hnz : G.edgeEDist u e₂.1 ≠ 0 := fun h0 ↦
    hdisj u hu₁ ((G.edgeEDist_eq_zero_iff).mp h0)
  have h1 : 1 ≤ G.edgeEDist u e₂.1 := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hnz)
  calc (4 : ℕ∞) = 2 + 2 * 1 := by decide
    _ ≤ 2 + 2 * G.edgeEDist u e₂.1 := by gcongr

/-- On a connected graph, the natural-number distance between distinct subdivision vertices
`.inr e₁` and `.inr e₂` in `G.barycentricSubdivision`. -/
theorem Connected.barycentricSubdivision_dist_inr_inr_of_ne {G : SimpleGraph V} (hG : G.Connected)
    {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂) :
    G.barycentricSubdivision.dist (.inr e₁) (.inr e₂) =
      2 + 2 * e₁.1.lift
        ⟨fun a b ↦ min (G.edgeDist a e₂.1) (G.edgeDist b e₂.1), fun _ _ ↦ min_comm _ _⟩ := by
  have hcast :
      ((e₁.1.lift
          ⟨fun a b ↦ min (G.edgeDist a e₂.1) (G.edgeDist b e₂.1), fun _ _ ↦ min_comm _ _⟩ : ℕ) :
          ℕ∞) =
        e₁.1.lift
          ⟨fun a b ↦ min (G.edgeEDist a e₂.1) (G.edgeEDist b e₂.1), fun _ _ ↦ min_comm _ _⟩ := by
    rcases e₁ with ⟨s₁, hs₁⟩
    induction s₁ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, ← hG.coe_edgeDist_eq_edgeEDist a e₂.1,
        ← hG.coe_edgeDist_eq_edgeEDist b e₂.1]
      rcases le_total (G.edgeDist a e₂.1) (G.edgeDist b e₂.1) with hle | hle
      · rw [min_eq_left hle, min_eq_left (Nat.cast_le.mpr hle)]
      · rw [min_eq_right hle, min_eq_right (Nat.cast_le.mpr hle)]
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hG.barycentricSubdivision (.inr e₁) (.inr e₂)).coe_dist_eq_edist,
    barycentricSubdivision_edist_inr_inr_of_ne G he, ← hcast]
  simp

/-- On a connected graph, explicit endpoint-minimum formula for the natural-number distance between
distinct edges `s(a, b) ≠ s(c, d)` in `G.barycentricSubdivision`. -/
theorem Connected.barycentricSubdivision_dist_inr_inr_mk_of_ne {G : SimpleGraph V}
    (hG : G.Connected) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hs : s(a, b) ≠ s(c, d)) :
    G.barycentricSubdivision.dist (.inr ⟨s(a, b), hab⟩) (.inr ⟨s(c, d), hcd⟩) =
      2 + 2 * min (min (G.dist a c) (G.dist a d)) (min (G.dist b c) (G.dist b d)) := by
  have he : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd⟩ := fun h ↦
    hs (congrArg Subtype.val h)
  rw [hG.barycentricSubdivision_dist_inr_inr_of_ne he]
  rfl

/-- On a connected graph, two edge vertices `.inr e₁` and `.inr e₂` lie at distance `2` in
`G.barycentricSubdivision` iff `e₁ ≠ e₂` and they share an endpoint. -/
theorem Connected.barycentricSubdivision_dist_inr_inr_eq_two_iff {G : SimpleGraph V}
    (hG : G.Connected) (e₁ e₂ : G.edgeSet) :
    G.barycentricSubdivision.dist (.inr e₁) (.inr e₂) = 2 ↔
      e₁ ≠ e₂ ∧ ∃ u : V, u ∈ e₁.1 ∧ u ∈ e₂.1 := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_ofNat,
    (hG.barycentricSubdivision (.inr e₁) (.inr e₂)).coe_dist_eq_edist,
    barycentricSubdivision_edist_inr_inr_eq_two_iff]

/-- On a connected graph, disjoint distinct edges lie at distance at least `4` in
`G.barycentricSubdivision`. -/
theorem Connected.four_le_barycentricSubdivision_dist_inr_inr_of_disjoint {G : SimpleGraph V}
    (hG : G.Connected) {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂)
    (hdisj : ∀ u : V, u ∈ e₁.1 → u ∉ e₂.1) :
    4 ≤ G.barycentricSubdivision.dist (.inr e₁) (.inr e₂) := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_ofNat,
    (hG.barycentricSubdivision (.inr e₁) (.inr e₂)).coe_dist_eq_edist]
  exact four_le_barycentricSubdivision_edist_inr_inr_of_disjoint G he hdisj

end BarycentricDistances

/-! ### 3. Complete Bipartite Graph Twins and Metric Dimension -/

section CompleteBipartiteMetric

/-- Distinct left vertices of `completeBipartiteGraph α β` are false twins (hence twins). -/
theorem isTwin_completeBipartiteGraph_inl_inl {α β : Type*} {a₁ a₂ : α} (h : a₁ ≠ a₂) :
    (completeBipartiteGraph α β).IsTwin (.inl a₁) (.inl a₂) := by
  refine Or.inl (isFalseTwin_iff_neighborSet_eq.mpr ⟨Sum.inl_injective.ne h, Set.ext fun w ↦ ?_⟩)
  cases w <;> simp

/-- Distinct right vertices of `completeBipartiteGraph α β` are false twins (hence twins). -/
theorem isTwin_completeBipartiteGraph_inr_inr {α β : Type*} {b₁ b₂ : β} (h : b₁ ≠ b₂) :
    (completeBipartiteGraph α β).IsTwin (.inr b₁) (.inr b₂) := by
  refine Or.inl (isFalseTwin_iff_neighborSet_eq.mpr ⟨Sum.inr_injective.ne h, Set.ext fun w ↦ ?_⟩)
  cases w <;> simp

/-- Removing one vertex from each part of `completeBipartiteGraph α β` leaves a metric generator
whenever at least one part has size at least `2`. -/
theorem isMetricGenerator_completeBipartiteGraph_compl_pair {α β : Type*} (u : α) (v : β)
    (hnt : Nontrivial α ∨ Nontrivial β) :
    (completeBipartiteGraph α β).IsMetricGenerator ({Sum.inl u, Sum.inr v}ᶜ : Set (α ⊕ β)) := by
  have hnonA : Nonempty α := ⟨u⟩
  have hnonB : Nonempty β := ⟨v⟩
  have hconn : (completeBipartiteGraph α β).Connected := connected_completeBipartiteGraph
  rw [hconn.isMetricGenerator_iff_dist]
  let S : Set (α ⊕ β) := {Sum.inl u, Sum.inr v}ᶜ
  intro x y hxy
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
  · by_cases hy : y ∈ S
    · exact ⟨y, hy, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
    · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
        at hx hy
      have sep_inl_inr : ∃ w ∈ S,
          (completeBipartiteGraph α β).dist w (.inl u) ≠
            (completeBipartiteGraph α β).dist w (.inr v) := by
        rcases hnt with hntA | hntB
        · obtain ⟨u', hu'⟩ := exists_ne u
          refine ⟨.inl u', ?_, ?_⟩
          · simp [S, hu']
          · rw [dist_completeBipartiteGraph_inl_inl_of_ne hu',
              dist_completeBipartiteGraph_inl_inr]
            decide
        · obtain ⟨v', hv'⟩ := exists_ne v
          refine ⟨.inr v', ?_, ?_⟩
          · simp [S, hv']
          · rw [dist_completeBipartiteGraph_inr_inl,
              dist_completeBipartiteGraph_inr_inr_of_ne hv']
            decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact sep_inl_inr
      · obtain ⟨w, hw, hdiff⟩ := sep_inl_inr
        exact ⟨w, hw, hdiff.symm⟩
      · exact (hxy rfl).elim

/-- On `completeBipartiteGraph (Fin a) (Fin b)` with `1 ≤ a`, `1 ≤ b`, and `3 ≤ a + b`, the
complement of `{Sum.inl ⟨a - 1, _⟩, Sum.inr ⟨b - 1, _⟩}` is a metric generator. -/
theorem isMetricGenerator_completeBipartiteGraph_pair_compl {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 3 ≤ a + b) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsMetricGenerator
      ({Sum.inl ⟨a - 1, by omega⟩, Sum.inr ⟨b - 1, by omega⟩}ᶜ : Set (Fin a ⊕ Fin b)) := by
  have hnt : Nontrivial (Fin a) ∨ Nontrivial (Fin b) := by
    by_cases ha2 : 2 ≤ a
    · exact Or.inl (Fin.nontrivial_iff_two_le.mpr ha2)
    · exact Or.inr (Fin.nontrivial_iff_two_le.mpr (by omega))
  exact isMetricGenerator_completeBipartiteGraph_compl_pair ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ hnt

/-- Explicit range-union form of `isMetricGenerator_completeBipartiteGraph_pair_compl`. -/
theorem isMetricGenerator_completeBipartiteGraph_range_union {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 3 ≤ a + b) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsMetricGenerator
      (Set.range (fun i : Fin (a - 1) ↦ Sum.inl (⟨i.1, by omega⟩ : Fin a)) ∪
        Set.range (fun j : Fin (b - 1) ↦ Sum.inr (⟨j.1, by omega⟩ : Fin b))) := by
  have hset :
      (Set.range (fun i : Fin (a - 1) ↦ Sum.inl (⟨i.1, by omega⟩ : Fin a)) ∪
          Set.range (fun j : Fin (b - 1) ↦ Sum.inr (⟨j.1, by omega⟩ : Fin b))) =
        ({Sum.inl ⟨a - 1, by omega⟩, Sum.inr ⟨b - 1, by omega⟩}ᶜ : Set (Fin a ⊕ Fin b)) := by
    ext (i | j)
    · refine ⟨?_, fun hi ↦ ?_⟩
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · have hkval : k.1 = i.1 := congrArg Fin.val (Sum.inl.inj hk)
          intro hmem
          rcases hmem with h1 | h2
          · have hival : i.1 = a - 1 := congrArg Fin.val (Sum.inl.inj h1)
            omega
          · exact Sum.inl_ne_inr h2
        · exact False.elim (Sum.inr_ne_inl hk)
      · have hine : i.1 ≠ a - 1 := fun h ↦ hi (Or.inl (congrArg Sum.inl (Fin.ext h)))
        exact Or.inl ⟨⟨i.1, by omega⟩, rfl⟩
    · refine ⟨?_, fun hj ↦ ?_⟩
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact False.elim (Sum.inl_ne_inr hk)
        · have hkval : k.1 = j.1 := congrArg Fin.val (Sum.inr.inj hk)
          intro hmem
          rcases hmem with h1 | h2
          · exact Sum.inr_ne_inl h1
          · have hjval : j.1 = b - 1 := congrArg Fin.val (Sum.inr.inj h2)
            omega
      · have hjne : j.1 ≠ b - 1 := fun h ↦ hj (Or.inr (congrArg Sum.inr (Fin.ext h)))
        exact Or.inr ⟨⟨j.1, by omega⟩, rfl⟩
  rw [hset]
  exact isMetricGenerator_completeBipartiteGraph_pair_compl ha hb hab

private lemma card_part_sub_one_le_of_twin_inter {γ : Type*} [Fintype γ] {S : Finset γ}
    (htw : ∀ ⦃x y : γ⦄, x ≠ y → x ∈ S ∨ y ∈ S) :
    Fintype.card γ - 1 ≤ S.card := by
  classical
  have hout_le : (Finset.univ \ S).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    rw [Finset.mem_sdiff] at hx hy
    by_contra hxy
    rcases htw hxy with hxS | hyS
    · exact hx.2 hxS
    · exact hy.2 hyS
  have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ S)
  rw [Finset.card_univ] at hsub
  have hle : S.card ≤ Fintype.card γ := Finset.card_le_univ S
  omega

/-- Lower bound `Fintype.card α + Fintype.card β - 2 ≤ metricDim` for any finite complete
bipartite graph with nonempty parts. -/
theorem card_sub_two_le_metricDim_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    Fintype.card α + Fintype.card β - 2 ≤ (completeBipartiteGraph α β).metricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph α β).exists_finset_card_eq_metricDim
  let SL : Finset α := Finset.univ.filter fun a ↦ Sum.inl a ∈ S
  let SR : Finset β := Finset.univ.filter fun b ↦ Sum.inr b ∈ S
  have hL : Fintype.card α - 1 ≤ SL.card := card_part_sub_one_le_of_twin_inter fun a₁ a₂ ha ↦ by
    obtain ⟨w, hwS, hmem⟩ :=
      hS.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inl_inl (β := β) ha)
    rcases hmem with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
  have hR : Fintype.card β - 1 ≤ SR.card := card_part_sub_one_le_of_twin_inter fun b₁ b₂ hb ↦ by
    obtain ⟨w, hwS, hmem⟩ :=
      hS.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inr_inr (α := α) hb)
    rcases hmem with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
  have hsub : SL.image Sum.inl ∪ SR.image Sum.inr ⊆ S := by
    rintro x hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxL
      exact (Finset.mem_filter.mp ha).2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxR
      exact (Finset.mem_filter.mp hb).2
  have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨b, -, hEq⟩ := Finset.mem_image.mp hxR
    exact Sum.inr_ne_inl hEq
  have hcard_le : SL.card + SR.card ≤ S.card := by
    calc SL.card + SR.card
        = (SL.image Sum.inl).card + (SR.image Sum.inr).card := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
      _ = (SL.image Sum.inl ∪ SR.image Sum.inr).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have ha1 : 1 ≤ Fintype.card α := Fintype.card_pos
  have hb1 : 1 ≤ Fintype.card β := Fintype.card_pos
  omega

/-- Exact metric dimension of `completeBipartiteGraph α β` for arbitrary finite nonempty parts of
total size at least `3`. -/
theorem metricDim_completeBipartiteGraph_of_card {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (hcard : 3 ≤ Fintype.card α + Fintype.card β) :
    (completeBipartiteGraph α β).metricDim = Fintype.card α + Fintype.card β - 2 := by
  classical
  apply le_antisymm _ card_sub_two_le_metricDim_completeBipartiteGraph
  obtain ⟨u⟩ := ‹Nonempty α›
  obtain ⟨v⟩ := ‹Nonempty β›
  have hnt : Nontrivial α ∨ Nontrivial β := by
    by_cases ha : 2 ≤ Fintype.card α
    · exact Or.inl (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
    · exact Or.inr (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
  let W : Finset (α ⊕ β) := Finset.univ \ {Sum.inl u, Sum.inr v}
  have hW_coe : (W : Set (α ⊕ β)) = ({Sum.inl u, Sum.inr v}ᶜ : Set (α ⊕ β)) := by
    ext x
    simp [W]
  have hgen : (completeBipartiteGraph α β).IsMetricGenerator (W : Set (α ⊕ β)) :=
    hW_coe ▸ isMetricGenerator_completeBipartiteGraph_compl_pair u v hnt
  have hpair_card : ({Sum.inl u, Sum.inr v} : Finset (α ⊕ β)).card = 2 :=
    Finset.card_pair Sum.inl_ne_inr
  have hW_card : W.card = Fintype.card α + Fintype.card β - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
      hpair_card]
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hW_card

/-- Exact metric dimension `(completeBipartiteGraph (Fin a) (Fin b)).metricDim = a + b - 2` for
`1 ≤ a`, `1 ≤ b`, and `3 ≤ a + b`. -/
theorem metricDim_completeBipartiteGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    (completeBipartiteGraph (Fin a) (Fin b)).metricDim = a + b - 2 := by
  let _ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  simpa using metricDim_completeBipartiteGraph_of_card (α := Fin a) (β := Fin b) (by simpa)

/-- Boundary value on `K_{1, 1}`: `(completeBipartiteGraph (Fin 1) (Fin 1)).metricDim = 1`
(showing `3 ≤ a + b` is sharp in `metricDim_completeBipartiteGraph`). -/
theorem metricDim_completeBipartiteGraph_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).metricDim = 1 := by
  let _ : Nontrivial (Fin 1 ⊕ Fin 1) := ⟨.inl 0, .inr 0, Sum.inl_ne_inr⟩
  apply le_antisymm _ (one_le_metricDim_of_nontrivial _)
  have hgen : (completeBipartiteGraph (Fin 1) (Fin 1)).IsMetricGenerator
      (({Sum.inl 0} : Finset (Fin 1 ⊕ Fin 1)) : Set (Fin 1 ⊕ Fin 1)) := by
    intro x y hxy
    refine ⟨.inl 0, by simp, ?_⟩
    rcases x with a | b <;> rcases y with a' | b'
    · exact (hxy (congrArg Sum.inl (Subsingleton.elim a a'))).elim
    · rw [Subsingleton.elim a 0, edist_self, edist_completeBipartiteGraph_inl_inr]
      decide
    · rw [Subsingleton.elim a' 0, edist_completeBipartiteGraph_inl_inr, edist_self]
      decide
    · exact (hxy (congrArg Sum.inr (Subsingleton.elim b b'))).elim
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (Finset.card_singleton _)

/-- Concrete benchmark on `K_{2, 3}`:
`(completeBipartiteGraph (Fin 2) (Fin 3)).metricDim = 3`. -/
theorem metricDim_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).metricDim = 3 :=
  metricDim_completeBipartiteGraph (by decide) (by decide) (by decide)

end CompleteBipartiteMetric

end SimpleGraph
