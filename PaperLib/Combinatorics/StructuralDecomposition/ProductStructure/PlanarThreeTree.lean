module

public import PaperLib.Combinatorics.GraphMinor.TTree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Planar $3$-Trees (Stacked Plane Triangulations)

This module develops **planar $3$-trees** (also called *stacked plane triangulations*, *Apollonian
networks*, or *simple $3$-trees*; Beineke & Pippert 1971, Dujmović et al. 2020, Alam et al. 2020)
on canonical `SimpleGraph` carriers:

1. **Maximal planar $3$-trees (`SimpleGraph.IsMaximalPlanarThreeTree`)**:
   inductively defined via `SimpleGraph.IsStackedTriangulationState` starting from $K_3$ with one
   active interior triangular face `(⟨0⟩, ⟨1⟩, ⟨2⟩)` and repeatedly attaching a fresh vertex
   `none` adjacent to one active face `(a, b, c) ∈ F`, retiring `(a, b, c)`, and activating the
   three sub-triangles `(none, some a, some b)`, `(none, some b, some c)`, `(none, some c, some a)`,
   up to graph isomorphism.
2. **Structural, chordal, and treewidth properties**:
   every maximal planar $3$-tree is a finite $3$-tree (`SimpleGraph.IsTTree 3`), hence chordal,
   admits a perfect elimination ordering, has `cliqueNum ≤ 4`, `HasTreewidthLe 3`, exact treewidth
   `3` on at least `4` vertices, a simplicial vertex of degree `3` when `4 ≤ Nat.card V`, and
   satisfies Euler's triangulation edge identity `G.edgeSet.ncard + 6 = 3 * Nat.card V`.
   Moreover, every active face of a stacked triangulation state has at most one common neighbor,
   combinatorially excluding $K_{3,3}$ as a subgraph.
3. **Partial planar $3$-trees (`SimpleGraph.IsPlanarThreeTree`) and separation witnesses**:
   subgraphs of maximal planar $3$-trees (`SimpleGraph.IsPlanarThreeTree`, simple treewidth `≤ 3`)
   inherit `IsPartialTTree 3`, `HasTreewidthLe 3`, and Euler's bound
   `G.edgeSet.ncard + 6 ≤ 3 * Nat.card V` (`3 ≤ Nat.card V`). Explicit witnesses separate
   `IsMaximalPlanarThreeTree` (`K_3`, `K_4`, and a `5`-vertex stacked triangulation) from
   non-maximal `IsPlanarThreeTree` (`cycleGraph 4`), and separate `IsPlanarThreeTree` from general
   `IsPartialTTree 3` (`K_{3,3}` has treewidth `3` yet is not a planar $3$-tree, and `K_5` is not
   a planar $3$-tree).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Inductive Stacked Triangulations and Maximal Planar $3$-Trees -/

section MaximalPlanarThreeTree

universe u v

private def mapTriple {V : Type u} {W : Type v} (f : V → W) (t : V × V × V) : W × W × W :=
  (f t.1, f t.2.1, f t.2.2)

private lemma mapTriple_injective {V : Type u} {W : Type v} {f : V → W}
    (hf : Function.Injective f) : Function.Injective (mapTriple f) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  simp only [mapTriple, Prod.mk.injEq] at h
  simp [hf h.1, hf h.2.1, hf h.2.2]

/-- Active-face state invariant for stacked plane triangulations (maximal planar $3$-trees). -/
inductive IsStackedTriangulationState : ∀ {V : Type u}, SimpleGraph V → Set (V × V × V) → Prop
  | base :
      IsStackedTriangulationState (⊤ : SimpleGraph (ULift.{u} (Fin 3)))
        {(⟨(0 : Fin 3)⟩, ⟨(1 : Fin 3)⟩, ⟨(2 : Fin 3)⟩)}
  | stack {V : Type u} {G : SimpleGraph V} {F : Set (V × V × V)} {a b c : V} :
      IsStackedTriangulationState G F → (a, b, c) ∈ F →
      IsStackedTriangulationState (attachCliqueGraph G {a, b, c})
        (((fun t : V × V × V ↦ (some t.1, some t.2.1, some t.2.2)) '' (F \ {(a, b, c)})) ∪
          {(none, some a, some b), (none, some b, some c), (none, some c, some a)})
  | iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {F : Set (V × V × V)} :
      IsStackedTriangulationState G F → (e : G ≃g H) →
      IsStackedTriangulationState H ((fun t : V × V × V ↦ (e t.1, e t.2.1, e t.2.2)) '' F)

/-- A simple graph `G` is a *maximal planar $3$-tree* (stacked plane triangulation) if it arises
from $K_3$ via a valid active-face stacking state. -/
def IsMaximalPlanarThreeTree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ F : Set (V × V × V), IsStackedTriangulationState G F

theorem isMaximalPlanarThreeTree_def {V : Type u} (G : SimpleGraph V) :
    G.IsMaximalPlanarThreeTree = ∃ F : Set (V × V × V), IsStackedTriangulationState G F := rfl

@[simp, grind =]
theorem isMaximalPlanarThreeTree_iff {V : Type u} {G : SimpleGraph V} :
    G.IsMaximalPlanarThreeTree ↔ ∃ F : Set (V × V × V), IsStackedTriangulationState G F :=
  Iff.rfl

/-- Every active face `(a, b, c) ∈ F` in a stacked triangulation state forms a triangle in `G`. -/
theorem IsStackedTriangulationState.face_isTriangle {V : Type u} {G : SimpleGraph V}
    {F : Set (V × V × V)} (h : IsStackedTriangulationState G F) :
    ∀ {a b c : V}, (a, b, c) ∈ F →
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  induction h with
  | base =>
    intro a b c hmem
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩; decide
  | @stack V₀ G₀ F₀ a₀ b₀ c₀ _ habc ih =>
    intro x y z hmem
    have htri := ih habc
    rcases hmem with ⟨⟨a', b', c'⟩, ht, hteq⟩ | hnew
    · have h' := ih ht.1; simp only [Prod.mk.injEq] at hteq; rcases hteq with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [h'.1], by simp [h'.2.1], by simp [h'.2.2.1],
        h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hnew
      rcases hnew with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by simp, by simp [htri.1], by simp, Or.inl rfl, htri.2.2.2.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨by simp, by simp [htri.2.1], by simp, Or.inr (Or.inl rfl), htri.2.2.2.2.1,
          Or.inr (Or.inr rfl)⟩
      · exact ⟨by simp, by simp [htri.2.2.1.symm], by simp, Or.inr (Or.inr rfl),
          htri.2.2.2.2.2.symm, Or.inl rfl⟩
  | @iso V₀ W₀ G₀ H₀ F₀ _ e ih =>
    intro x y z hmem
    rcases hmem with ⟨⟨a', b', c'⟩, hmem', hteq⟩
    have h' := ih hmem'; simp only [Prod.mk.injEq] at hteq; rcases hteq with ⟨rfl, rfl, rfl⟩
    exact ⟨e.injective.ne h'.1, e.injective.ne h'.2.1, e.injective.ne h'.2.2.1,
      e.map_adj_iff.mpr h'.2.2.2.1, e.map_adj_iff.mpr h'.2.2.2.2.1, e.map_adj_iff.mpr h'.2.2.2.2.2⟩

/-- Every stacked triangulation state has a finite vertex type. -/
theorem IsStackedTriangulationState.finite {V : Type u} {G : SimpleGraph V}
    {F : Set (V × V × V)} (h : IsStackedTriangulationState G F) : Finite V := by
  induction h with
  | base => exact Finite.of_equiv (Fin 3) Equiv.ulift.symm
  | @stack V₀ _ _ _ _ _ _ _ ih =>
    have _ : Finite V₀ := ih; have _ : Fintype V₀ := Fintype.ofFinite V₀
    exact Finite.of_fintype (Option V₀)
  | iso _ e ih => exact @Finite.of_equiv _ _ ih e.toEquiv

/-- Every maximal planar $3$-tree has a finite vertex type. -/
theorem IsMaximalPlanarThreeTree.finite {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : Finite V :=
  h.choose_spec.finite

/-- Every maximal planar $3$-tree is a $3$-tree (`SimpleGraph.IsTTree 3`). -/
theorem IsMaximalPlanarThreeTree.isTTree {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.IsTTree 3 := by
  classical
  rcases h with ⟨F, hF⟩
  induction hF with
  | base => exact IsTTree.top_ulift
  | @stack V₀ G₀ F₀ a b c hGF habc ih =>
    have htri := hGF.face_isTriangle habc
    have hS : G₀.IsNClique 3 ({a, b, c} : Finset V₀) := by
      refine ⟨fun x hx y hy hne ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | exact htri.2.2.2.1 | exact htri.2.2.2.1.symm |
            exact htri.2.2.2.2.1 | exact htri.2.2.2.2.1.symm | exact htri.2.2.2.2.2 |
            exact htri.2.2.2.2.2.symm
      · rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1]),
          Finset.card_pair htri.2.1]
    simpa [Finset.coe_insert, Finset.coe_singleton] using IsTTree.attach ih hS
  | iso _ e ih => exact IsTTree.iso ih ⟨e⟩

/-- Cross-universe transport of `IsMaximalPlanarThreeTree` along a graph isomorphism `G ≃g H`. -/
theorem IsMaximalPlanarThreeTree.comp_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsMaximalPlanarThreeTree) (e : G ≃g H) :
    H.IsMaximalPlanarThreeTree := by
  classical
  have key : ∀ {V' : Type u} {G' : SimpleGraph V'} {F' : Set (V' × V' × V')},
      IsStackedTriangulationState.{u} G' F' →
      ∀ {W' : Type v} {H' : SimpleGraph W'} (e' : G' ≃g H'),
        IsStackedTriangulationState.{v} H' (mapTriple e' '' F') := by
    intro V' G' F' hGF'
    induction hGF' with
    | base =>
      intro W' H' e'
      let iso0 : (⊤ : SimpleGraph (ULift.{v} (Fin 3))) ≃g
          (⊤ : SimpleGraph (ULift.{u} (Fin 3))) :=
        { toEquiv := Equiv.ulift.trans Equiv.ulift.symm, map_rel_iff' := by simp [Equiv.ulift] }
      have himg : mapTriple (iso0.trans e') '' {(⟨(0 : Fin 3)⟩, ⟨(1 : Fin 3)⟩, ⟨(2 : Fin 3)⟩)} =
          mapTriple e' '' {(⟨(0 : Fin 3)⟩, ⟨(1 : Fin 3)⟩, ⟨(2 : Fin 3)⟩)} := by
        ext t; simp [mapTriple, iso0, Equiv.ulift]
      exact himg ▸ IsStackedTriangulationState.iso IsStackedTriangulationState.base (iso0.trans e')
    | @stack V₀ G₀ F₀ a b c _ habc ih =>
      intro W' H' e'
      let v₀ : W' := e' none
      let U : Type v := {w : W' // w ≠ v₀}
      have hg_bij : Function.Bijective (fun x : V₀ ↦
          (⟨e' (some x), fun h ↦ absurd (e'.injective h) (Option.some_ne_none _)⟩ : U)) := by
        refine ⟨fun _ _ h ↦ Option.some_injective _ (e'.injective (Subtype.ext_iff.mp h)),
          fun ⟨w, hw⟩ ↦ ?_⟩
        cases hs : e'.symm w with
        | none => exact (hw (e'.symm_apply_eq.mp hs)).elim
        | some a₀ => exact ⟨a₀, Subtype.ext (e'.symm_apply_eq.mp hs).symm⟩
      let φ : V₀ ≃ U := Equiv.ofBijective _ hg_bij
      let G' : SimpleGraph U := G₀.comap φ.symm
      let ψ : G₀ ≃g G' := { toEquiv := φ, map_rel_iff' := by simp [G'] }
      let eOpt : Option U ≃ W' :=
        { toFun := fun | none => v₀ | some u => u.1
          invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
          left_inv := fun
            | none => by simp
            | some u => by
              dsimp; split_ifs with h
              · exact (u.2 h).elim
              · rfl
          right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
      let χ : attachCliqueGraph G' {φ a, φ b, φ c} ≃g H' :=
        { toEquiv := eOpt
          map_rel_iff' := by
            intro x y; rcases x with _ | u₁ <;> rcases y with _ | u₂
            · simp [eOpt]
            · obtain ⟨x, rfl⟩ := φ.surjective u₂
              change H'.Adj (e' none) (e' (some x)) ↔ φ x ∈ ({φ a, φ b, φ c} : Set U)
              rw [e'.map_adj_iff, attachCliqueGraph_adj_none_some]; simp [φ.injective.eq_iff]
            · obtain ⟨x, rfl⟩ := φ.surjective u₁
              change H'.Adj (e' (some x)) (e' none) ↔ φ x ∈ ({φ a, φ b, φ c} : Set U)
              rw [e'.map_adj_iff, attachCliqueGraph_adj_some_none]; simp [φ.injective.eq_iff]
            · obtain ⟨x₁, rfl⟩ := φ.surjective u₁; obtain ⟨x₂, rfl⟩ := φ.surjective u₂
              change H'.Adj (e' (some x₁)) (e' (some x₂)) ↔ G'.Adj (φ x₁) (φ x₂)
              exact e'.map_adj_iff.trans ψ.map_adj_iff.symm }
      have himg : mapTriple χ ''
          ((mapTriple Option.some '' (mapTriple ψ '' F₀ \ {(φ a, φ b, φ c)})) ∪
            {(none, some (φ a), some (φ b)), (none, some (φ b), some (φ c)),
              (none, some (φ c), some (φ a))}) =
          mapTriple e' '' ((mapTriple Option.some '' (F₀ \ {(a, b, c)})) ∪
            {(none, some a, some b), (none, some b, some c), (none, some c, some a)}) := by
        have hsing : ({(φ a, φ b, φ c)} : Set (U × U × U)) =
            mapTriple ψ '' {(a, b, c)} := by
          ext t; simp [mapTriple, ψ]
        rw [hsing, ← Set.image_sdiff (mapTriple_injective ψ.injective)]
        simp only [Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton]
        rfl
      exact himg ▸ IsStackedTriangulationState.iso
        (IsStackedTriangulationState.stack (ih ψ) ⟨(a, b, c), habc, rfl⟩) χ
    | @iso V₀ W₀ G₀ H₀ F₀ _ e'' ih =>
      intro W' H' e'
      have himg : mapTriple (e''.trans e') '' F₀ =
          mapTriple e' '' ((fun t : V₀ × V₀ × V₀ ↦ (e'' t.1, e'' t.2.1, e'' t.2.2)) '' F₀) := by
        ext t; simp [mapTriple]
      exact himg ▸ ih (e''.trans e')
  rcases hG with ⟨F, hGF⟩
  exact ⟨_, key hGF e⟩

/-- Graph isomorphisms preserve and reflect `IsMaximalPlanarThreeTree`. -/
theorem Iso.isMaximalPlanarThreeTree_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMaximalPlanarThreeTree ↔ H.IsMaximalPlanarThreeTree :=
  ⟨fun h ↦ h.comp_iso e, fun h ↦ h.comp_iso e.symm⟩

/-- Every maximal planar $3$-tree has at least `3` vertices. -/
theorem IsMaximalPlanarThreeTree.three_le_natCard {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : 3 ≤ Nat.card V :=
  h.isTTree.le_natCard

/-- Every maximal planar $3$-tree is chordal. -/
theorem IsMaximalPlanarThreeTree.isChordal {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.IsChordal :=
  h.isTTree.isChordal

/-- Every maximal planar $3$-tree has clique number at most `4`. -/
theorem IsMaximalPlanarThreeTree.cliqueNum_le {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.cliqueNum ≤ 4 :=
  h.isTTree.cliqueNum_le

/-- Every maximal planar $3$-tree has treewidth at most `3`. -/
theorem IsMaximalPlanarThreeTree.hasTreewidthLe {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.HasTreewidthLe 3 :=
  h.isTTree.hasTreewidthLe

/-- On a finite vertex type, every maximal planar $3$-tree satisfies `G.treewidth ≤ 3`. -/
theorem IsMaximalPlanarThreeTree.treewidth_le {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.treewidth ≤ 3 :=
  h.isTTree.treewidth_le

/-- Every maximal planar $3$-tree on at least `4` vertices has treewidth equal to `3`. -/
theorem IsMaximalPlanarThreeTree.treewidth_eq_of_four_le {V : Type u} [Finite V]
    {G : SimpleGraph V} (h : G.IsMaximalPlanarThreeTree) (hV : 4 ≤ Nat.card V) :
    G.treewidth = 3 :=
  h.isTTree.treewidth_eq_of_lt_natCard (by omega)

/-- Every maximal planar $3$-tree admits a perfect elimination ordering. -/
theorem IsMaximalPlanarThreeTree.exists_isPerfectElimination {V : Type u} [Fintype V]
    {G : SimpleGraph V} (h : G.IsMaximalPlanarThreeTree) :
    ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ :=
  isChordal_iff_exists_isPerfectElimination.mp h.isChordal

/-- Every maximal planar $3$-tree on at least `4` vertices has a simplicial vertex of degree `3`. -/
theorem IsMaximalPlanarThreeTree.exists_simplicial_degree_three {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) (hV : 4 ≤ Nat.card V) :
    ∃ v : V, G.IsSimplicial v ∧ (G.neighborSet v).ncard = 3 := by
  classical
  rcases h with ⟨F, hGF⟩
  induction hGF with
  | base => simp [Nat.card_eq_fintype_card, Fintype.card_ulift] at hV
  | @stack V₀ G₀ F₀ a b c hGF₀ habc _ =>
    have htri := hGF₀.face_isTriangle habc
    refine ⟨none, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [mem_neighborSet] at hx hy
      rcases x with _ | u; · exact absurd hx (by simp)
      rcases y with _ | w; · exact absurd hy (by simp)
      rw [attachCliqueGraph_adj_none_some] at hx hy
      have huw : u ≠ w := fun heq ↦ hxy (congrArg some heq)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [attachCliqueGraph_adj_some_some]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (huw rfl).elim | exact htri.2.2.2.1 | exact htri.2.2.2.1.symm |
          exact htri.2.2.2.2.1 | exact htri.2.2.2.2.1.symm | exact htri.2.2.2.2.2 |
          exact htri.2.2.2.2.2.symm
    · have hset : (attachCliqueGraph G₀ {a, b, c}).neighborSet none = {some a, some b, some c} := by
        ext x; rcases x with _ | w <;> simp [mem_neighborSet]
      rw [hset, Set.ncard_insert_of_notMem (by simp [htri.1, htri.2.2.1]),
        Set.ncard_pair (by simp [htri.2.1])]
  | @iso V₀ W₀ G₀ H₀ F₀ _ e ih =>
    have hV₀ : 4 ≤ Nat.card V₀ := by rwa [Nat.card_congr e.toEquiv]
    obtain ⟨v, hv_simp, hv_deg⟩ := ih hV₀
    refine ⟨e v, (e.isSimplicial_iff v).mpr hv_simp, ?_⟩
    have hbij : (G₀.neighborSet v) ≃ (H₀.neighborSet (e v)) :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨e u, by simpa [mem_neighborSet, e.map_adj_iff] using hu⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w,
          by simpa [mem_neighborSet] using e.symm.map_adj_iff.mpr hw⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.symm_apply_apply u)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
    rw [← Nat.card_coe_set_eq (H₀.neighborSet (e v)), ← Nat.card_congr hbij,
      Nat.card_coe_set_eq (G₀.neighborSet v), hv_deg]

private lemma sym2_map_pair_ne_none {V : Type u} (x y : V) (z : Option V) :
    Sym2.map Option.some s(x, y) ≠ s(none, z) := by
  intro heq
  rcases Sym2.eq_iff.mp (heq : s(some x, some y) = s(none, z)) with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Option.some_ne_none x h1
  · exact Option.some_ne_none y h2

private lemma ncard_edgeSet_attachCliqueGraph_triangle {V : Type u} [Finite V]
    {G : SimpleGraph V} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (attachCliqueGraph G {a, b, c}).edgeSet.ncard = G.edgeSet.ncard + 3 := by
  classical
  let f : V → Sym2 (Option V) := fun z ↦ s(none, some z)
  have hf_inj : Function.Injective f := fun x y h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact Option.some.inj h
    · exact absurd h.symm (Option.some_ne_none _)
  have hdisj : Disjoint (Sym2.map Option.some '' G.edgeSet) (f '' {a, b, c}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₀, _, rfl⟩ ⟨z, _, hz⟩
    induction e₀ using Sym2.ind with | _ x y => exact sym2_map_pair_ne_none x y (some z) hz.symm
  have hunion : (attachCliqueGraph G {a, b, c}).edgeSet =
      (Sym2.map Option.some '' G.edgeSet) ∪ (f '' {a, b, c}) := by
    ext e; induction e using Sym2.ind with | _ x y =>
    rcases x with _ | x <;> rcases y with _ | y
    · simp only [mem_edgeSet, attachCliqueGraph_adj_none_none, Set.mem_union, Set.mem_image,
        false_iff, not_or, not_exists, not_and]
      refine ⟨fun e₀ _ he ↦ ?_, fun z _ hz ↦ ?_⟩
      · induction e₀ using Sym2.ind with | _ p q => exact sym2_map_pair_ne_none p q none he
      · rcases Sym2.eq_iff.mp hz with ⟨_, h⟩ | ⟨_, h⟩
        · exact Option.some_ne_none z h
        · exact Option.some_ne_none z h
    · simp only [mem_edgeSet, attachCliqueGraph_adj_none_some, Set.mem_union, Set.mem_image]
      refine ⟨fun hy ↦ Or.inr ⟨y, hy, rfl⟩, ?_⟩
      rintro (⟨e₀, _, he⟩ | ⟨z, hz, h⟩)
      · induction e₀ using Sym2.ind with | _ p q =>
          exact (sym2_map_pair_ne_none p q (some y) he).elim
      · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
        · exact Option.some.inj h ▸ hz
        · exact absurd h.symm (Option.some_ne_none _)
    · simp only [mem_edgeSet, attachCliqueGraph_adj_some_none, Set.mem_union, Set.mem_image]
      refine ⟨fun hx ↦ Or.inr ⟨x, hx, Sym2.eq_swap⟩, ?_⟩
      rintro (⟨e₀, _, he⟩ | ⟨z, hz, h⟩)
      · induction e₀ using Sym2.ind with | _ p q =>
          exact (sym2_map_pair_ne_none p q (some x) (he.trans Sym2.eq_swap)).elim
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h.symm (Option.some_ne_none _)
        · exact Option.some.inj h ▸ hz
    · simp only [mem_edgeSet, attachCliqueGraph_adj_some_some, Set.mem_union, Set.mem_image]
      refine ⟨fun h ↦ Or.inl ⟨s(x, y), h, rfl⟩, ?_⟩
      rintro (⟨e₀, he₀, he⟩ | ⟨z, _, hz⟩)
      · induction e₀ using Sym2.ind with | _ p q =>
        rcases Sym2.eq_iff.mp (he : s(some p, some q) = s(some x, some y)) with
          ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [← Option.some.inj hp, ← Option.some.inj hq]; exact he₀
        · rw [← Option.some.inj hp, ← Option.some.inj hq]; exact he₀.symm
      · exact (sym2_map_pair_ne_none x y (some z) hz.symm).elim
  have h3 : (f '' ({a, b, c} : Set V)).ncard = 3 := by
    rw [Set.ncard_image_of_injective _ hf_inj,
      Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h3,
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective (α := V)))]

/-- Euler triangulation edge identity for maximal planar $3$-trees: `|E(G)| + 6 = 3 * |V(G)|`. -/
theorem IsMaximalPlanarThreeTree.ncard_edgeSet_add_six {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.edgeSet.ncard + 6 = 3 * Nat.card V := by
  rcases h with ⟨F, hF⟩
  induction hF with
  | base =>
    let e : (⊤ : SimpleGraph (ULift.{u} (Fin 3))) ≃g completeGraph (Fin 3) :=
      { toEquiv := Equiv.ulift, map_rel_iff' := by simp }
    have hedge : (⊤ : SimpleGraph (ULift.{u} (Fin 3))).edgeSet.ncard =
        (completeGraph (Fin 3)).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e.mapEdgeSet
    have hfin3 : (completeGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← coe_edgeFinset (completeGraph (Fin 3)), Set.ncard_coe_finset]; decide
    rw [hedge, hfin3, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
  | @stack V₀ G₀ F₀ a b c hGF habc ih =>
    have _ : Finite V₀ := hGF.finite; have _ : Fintype V₀ := Fintype.ofFinite V₀
    have htri := hGF.face_isTriangle habc
    rw [ncard_edgeSet_attachCliqueGraph_triangle htri.1 htri.2.1 htri.2.2.1,
      Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    omega
  | @iso V₀ W₀ G₀ H₀ _ _ e ih =>
    have hedge : H₀.edgeSet.ncard = G₀.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr e.mapEdgeSet).symm
    rw [hedge, ← Nat.card_congr e.toEquiv]; exact ih

end MaximalPlanarThreeTree

/-! ### 2. Combinatorial Face Invariant and $K_{3,3}$ Exclusion -/

section K33Exclusion

universe u

private lemma IsStackedTriangulationState.face_invariant {V : Type u} {G : SimpleGraph V}
    {F : Set (V × V × V)} (h : IsStackedTriangulationState G F) :
    (∀ {a b c : V}, (a, b, c) ∈ F →
      ({x : V | G.Adj x a ∧ G.Adj x b ∧ G.Adj x c} : Set V).Subsingleton) ∧
    (∀ {t₁ t₂ : V × V × V}, t₁ ∈ F → t₂ ∈ F →
      ({t₁.1, t₁.2.1, t₁.2.2} : Set V) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂) := by
  classical
  induction h with
  | base =>
    refine ⟨?_, ?_⟩
    · intro a b c hmem x hx _ _
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      rcases x with ⟨i⟩
      fin_cases i <;> simp at hx
    · intro t₁ t₂ h₁ h₂ _
      simp only [Set.mem_singleton_iff] at h₁ h₂
      exact h₁.trans h₂.symm
  | @stack V₀ G₀ F₀ a b c hGF habc ih =>
    have htri := hGF.face_isTriangle habc
    refine ⟨?_, ?_⟩
    · intro x y z hmem u hu v hv
      rcases hmem with ⟨⟨a', b', c'⟩, ht, hteq⟩ | hnew
      · simp only [Prod.mk.injEq] at hteq
        rcases hteq with ⟨rfl, rfl, rfl⟩
        have htri' := hGF.face_isTriangle ht.1
        have hnot_none : ¬ ((attachCliqueGraph G₀ {a, b, c}).Adj none (some a') ∧
            (attachCliqueGraph G₀ {a, b, c}).Adj none (some b') ∧
            (attachCliqueGraph G₀ {a, b, c}).Adj none (some c')) := by
          rintro ⟨ha', hb', hc'⟩
          rw [attachCliqueGraph_adj_none_some] at ha' hb' hc'
          have hsub : ({a', b', c'} : Finset V₀) ⊆ {a, b, c} := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with rfl | rfl | rfl
            · simpa using ha'
            · simpa using hb'
            · simpa using hc'
          have hcard1 : ({a', b', c'} : Finset V₀).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [htri'.1, htri'.2.2.1]),
              Finset.card_pair htri'.2.1]
          have hcard2 : ({a, b, c} : Finset V₀).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1]),
              Finset.card_pair htri.2.1]
          have hfeq : ({a', b', c'} : Finset V₀) = {a, b, c} :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hseq : ({a', b', c'} : Set V₀) = {a, b, c} := by
            simpa [Finset.coe_insert, Finset.coe_singleton] using
              congrArg (fun s : Finset V₀ ↦ (s : Set V₀)) hfeq
          exact ht.2 (ih.2 ht.1 habc hseq)
        rcases u with _ | u
        · exact (hnot_none hu).elim
        · rcases v with _ | v
          · exact (hnot_none hv).elim
          · exact congrArg some (ih.1 ht.1 hu hv)
      · have new_eq {p q r : V₀} (hpq : ({a, b, c} : Set V₀) = {p, q, r})
            {w : Option V₀} (hw : (attachCliqueGraph G₀ {a, b, c}).Adj w none ∧
              (attachCliqueGraph G₀ {a, b, c}).Adj w (some p) ∧
              (attachCliqueGraph G₀ {a, b, c}).Adj w (some q)) : w = some r := by
          rcases w with _ | w
          · exact absurd hw.1 (by simp)
          · have hmem' : w ∈ ({p, q, r} : Set V₀) := hpq ▸ hw.1
            have hwp : w ≠ p := fun h ↦ hw.2.1.ne (congrArg some h)
            have hwq : w ≠ q := fun h ↦ hw.2.2.ne (congrArg some h)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
            rcases hmem' with rfl | rfl | rfl
            · exact (hwp rfl).elim
            · exact (hwq rfl).elim
            · rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hnew
        rcases hnew with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact (new_eq rfl hu).trans (new_eq rfl hv).symm
        · have hset : ({a, b, c} : Set V₀) = {b, c, a} := by ext w; simp; tauto
          exact (new_eq hset hu).trans (new_eq hset hv).symm
        · have hset : ({a, b, c} : Set V₀) = {c, a, b} := by ext w; simp; tauto
          exact (new_eq hset hu).trans (new_eq hset hv).symm
    · intro t₁ t₂ ht₁ ht₂ hset
      rcases ht₁ with ⟨s₁, hs₁, rfl⟩ | h1 | h2 | h3 <;>
        rcases ht₂ with ⟨s₂, hs₂, rfl⟩ | k1 | k2 | k3
      · have hs : ({s₁.1, s₁.2.1, s₁.2.2} : Set V₀) = {s₂.1, s₂.2.1, s₂.2.2} := by
          ext w
          have hw := Set.ext_iff.mp hset (some w)
          simpa using hw
        rw [ih.2 hs₁.1 hs₂.1 hs]
      · subst k1; have := Set.ext_iff.mp hset none; simp at this
      · subst k2; have := Set.ext_iff.mp hset none; simp at this
      · rw [Set.mem_singleton_iff] at k3; subst k3; have := Set.ext_iff.mp hset none; simp at this
      · subst h1; have := Set.ext_iff.mp hset none; simp at this
      · exact h1.trans k1.symm
      · subst h1 k2; have := Set.ext_iff.mp hset (some a); simp [htri.1, htri.2.2.1] at this
      · rw [Set.mem_singleton_iff] at k3; subst h1 k3
        have := Set.ext_iff.mp hset (some b); simp [htri.2.1, htri.1.symm] at this
      · subst h2; have := Set.ext_iff.mp hset none; simp at this
      · subst h2 k1
        have := Set.ext_iff.mp hset (some c); simp [htri.2.2.1.symm, htri.2.1.symm] at this
      · exact h2.trans k2.symm
      · rw [Set.mem_singleton_iff] at k3; subst h2 k3
        have := Set.ext_iff.mp hset (some b); simp [htri.2.1, htri.1.symm] at this
      · rw [Set.mem_singleton_iff] at h3; subst h3; have := Set.ext_iff.mp hset none; simp at this
      · rw [Set.mem_singleton_iff] at h3; subst h3 k1
        have := Set.ext_iff.mp hset (some c); simp [htri.2.2.1.symm, htri.2.1.symm] at this
      · rw [Set.mem_singleton_iff] at h3; subst h3 k2
        have := Set.ext_iff.mp hset (some a); simp [htri.1, htri.2.2.1] at this
      · rw [Set.mem_singleton_iff] at h3 k3; exact h3.trans k3.symm
  | @iso V₀ W₀ G₀ H₀ F₀ _ e ih =>
    refine ⟨?_, ?_⟩
    · intro x y z ⟨⟨a', b', c'⟩, hmem, hteq⟩ u hu v hv
      simp only [Prod.mk.injEq] at hteq
      rcases hteq with ⟨rfl, rfl, rfl⟩
      have hu' : G₀.Adj (e.symm u) a' ∧ G₀.Adj (e.symm u) b' ∧ G₀.Adj (e.symm u) c' :=
        ⟨by simpa using e.symm.map_adj_iff.mpr hu.1,
          by simpa using e.symm.map_adj_iff.mpr hu.2.1,
          by simpa using e.symm.map_adj_iff.mpr hu.2.2⟩
      have hv' : G₀.Adj (e.symm v) a' ∧ G₀.Adj (e.symm v) b' ∧ G₀.Adj (e.symm v) c' :=
        ⟨by simpa using e.symm.map_adj_iff.mpr hv.1,
          by simpa using e.symm.map_adj_iff.mpr hv.2.1,
          by simpa using e.symm.map_adj_iff.mpr hv.2.2⟩
      exact e.symm.injective (ih.1 hmem hu' hv')
    · rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ hset
      have hs : ({s₁.1, s₁.2.1, s₁.2.2} : Set V₀) = {s₂.1, s₂.2.1, s₂.2.2} := by
        ext w
        have hw := Set.ext_iff.mp hset (e w)
        simpa [e.injective.eq_iff] using hw
      rw [ih.2 hs₁ hs₂ hs]

/-- Every active face `(a, b, c) ∈ F` in a stacked triangulation state has at most one common
neighbor in `G`. -/
theorem IsStackedTriangulationState.face_commonNeighbors_subsingleton {V : Type u}
    {G : SimpleGraph V} {F : Set (V × V × V)} (h : IsStackedTriangulationState G F)
    {a b c : V} (habc : (a, b, c) ∈ F) :
    ({x : V | G.Adj x a ∧ G.Adj x b ∧ G.Adj x c} : Set V).Subsingleton :=
  h.face_invariant.1 habc

/-- No stacked triangulation contains $K_{3,3}$ as a subgraph. -/
theorem IsStackedTriangulationState.not_completeBipartiteGraph_fin_three_isContained
    {V : Type u} {G : SimpleGraph V} {F : Set (V × V × V)}
    (h : IsStackedTriangulationState G F) :
    ¬ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G := by
  classical
  induction h with
  | base =>
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_ulift] at hcard
    omega
  | @stack V₀ G₀ F₀ a b c hGF habc ih =>
    rintro ⟨f⟩
    have htri := hGF.face_isTriangle habc
    have hcontra_inl : ∀ (g : Copy (completeBipartiteGraph (Fin 3) (Fin 3))
        (attachCliqueGraph G₀ {a, b, c})) (i : Fin 3), g (Sum.inl i) = none → False := by
      intro g i hi
      have hadj : ∀ j : Fin 3, (attachCliqueGraph G₀ {a, b, c}).Adj none (g (Sum.inr j)) := by
        intro j
        rw [← hi]
        exact g.toHom.map_adj (Or.inl ⟨rfl, rfl⟩)
      have hne : ∀ j : Fin 3, g (Sum.inr j) ≠ none := fun j hj ↦ by
        have h0 := hadj j
        rw [hj] at h0
        exact absurd h0 (by simp)
      let w : Fin 3 → V₀ := fun j ↦ (g (Sum.inr j)).get (Option.isSome_iff_ne_none.mpr (hne j))
      have hw_eq : ∀ j : Fin 3, some (w j) = g (Sum.inr j) := fun j ↦ Option.some_get _
      have hw_mem : ∀ j : Fin 3, w j ∈ ({a, b, c} : Set V₀) := fun j ↦ by
        have h0 := hadj j
        rw [← hw_eq j, attachCliqueGraph_adj_none_some] at h0
        exact h0
      have hw_inj : Function.Injective w := fun j₁ j₂ heq ↦ by
        have h0 := g.injective ((hw_eq j₁).symm.trans ((congrArg some heq).trans (hw_eq j₂)))
        exact Sum.inr.inj h0
      have hsub : Finset.univ.image w ⊆ ({a, b, c} : Finset V₀) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        simpa using hw_mem j
      have hcard1 : (Finset.univ.image w).card = 3 := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
      have hcard2 : ({a, b, c} : Finset V₀).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1]),
          Finset.card_pair htri.2.1]
      have himg : Finset.univ.image w = ({a, b, c} : Finset V₀) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hadj_all : ∀ {k : Fin 3} {u : V₀}, g (Sum.inl k) = some u →
          G₀.Adj u a ∧ G₀.Adj u b ∧ G₀.Adj u c := by
        intro k u hu
        have hadj_mem : ∀ {x : V₀}, x ∈ ({a, b, c} : Finset V₀) → G₀.Adj u x := by
          intro x hx
          rcases Finset.mem_image.mp (himg.symm ▸ hx) with ⟨j, _, rfl⟩
          have h0 : (attachCliqueGraph G₀ {a, b, c}).Adj (g (Sum.inl k)) (g (Sum.inr j)) :=
            g.toHom.map_adj (Or.inl ⟨rfl, rfl⟩)
          rw [hu, ← hw_eq j, attachCliqueGraph_adj_some_some] at h0
          exact h0
        exact ⟨hadj_mem (by simp), hadj_mem (by simp), hadj_mem (by simp)⟩
      have hex : ∃ i₁ i₂ : Fin 3, i₁ ≠ i ∧ i₂ ≠ i ∧ i₁ ≠ i₂ := by
        fin_cases i
        · exact ⟨1, 2, by decide⟩
        · exact ⟨0, 2, by decide⟩
        · exact ⟨0, 1, by decide⟩
      rcases hex with ⟨i₁, i₂, hi₁, hi₂, h12⟩
      have hne1 : g (Sum.inl i₁) ≠ none :=
        fun h0 ↦ hi₁ (Sum.inl.inj (g.injective (h0.trans hi.symm)))
      have hne2 : g (Sum.inl i₂) ≠ none :=
        fun h0 ↦ hi₂ (Sum.inl.inj (g.injective (h0.trans hi.symm)))
      obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp hne1
      obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hne2
      have hu_eq : u₁ = u₂ :=
        hGF.face_commonNeighbors_subsingleton habc (hadj_all hu₁) (hadj_all hu₂)
      exact h12 (Sum.inl.inj (g.injective (hu₁.trans ((congrArg some hu_eq).trans hu₂.symm))))
    by_cases hnone : none ∈ Set.range f
    · rcases hnone with ⟨v, hv⟩
      rcases v with i | j
      · exact hcontra_inl f i hv
      · let swapIso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
            completeBipartiteGraph (Fin 3) (Fin 3) :=
          { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
            map_rel_iff' := by
              rintro (a | a) (b | b) <;> simp [completeBipartiteGraph] }
        exact hcontra_inl (f.comp swapIso.toCopy) j (by simpa [swapIso] using hv)
    · have hne : ∀ v, f v ≠ none := fun v hv ↦ hnone ⟨v, hv⟩
      let gFun : Fin 3 ⊕ Fin 3 → V₀ := fun v ↦ (f v).get (Option.isSome_iff_ne_none.mpr (hne v))
      have hg_eq : ∀ v, some (gFun v) = f v := fun v ↦ Option.some_get _
      refine ih ⟨⟨⟨gFun, ?_⟩, ?_⟩⟩
      · intro u v huv
        have h0 : (attachCliqueGraph G₀ {a, b, c}).Adj (f u) (f v) := f.toHom.map_adj huv
        rw [← hg_eq u, ← hg_eq v, attachCliqueGraph_adj_some_some] at h0
        exact h0
      · intro u v huv
        exact f.injective ((hg_eq u).symm.trans ((congrArg some huv).trans (hg_eq v)))
  | @iso V₀ W₀ G₀ H₀ _ _ e ih =>
    rintro ⟨f⟩
    exact ih ⟨e.symm.toCopy.comp f⟩

end K33Exclusion

/-! ### 3. Planar $3$-Trees (Partial Planar $3$-Trees / Simple Treewidth $\le 3$) -/

section PlanarThreeTree

universe u v

/-- A simple graph `G` is a *planar $3$-tree* (or *partial planar $3$-tree*, i.e. has simple
treewidth at most `3`) if it is contained as a subgraph in a finite maximal planar $3$-tree. -/
def IsPlanarThreeTree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsMaximalPlanarThreeTree ∧ G ⊑ H

theorem isPlanarThreeTree_def {V : Type u} (G : SimpleGraph V) :
    G.IsPlanarThreeTree =
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsMaximalPlanarThreeTree ∧ G ⊑ H := rfl

@[simp, grind =]
theorem isPlanarThreeTree_iff {V : Type u} {G : SimpleGraph V} :
    G.IsPlanarThreeTree ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsMaximalPlanarThreeTree ∧ G ⊑ H := Iff.rfl

/-- Every maximal planar $3$-tree is a planar $3$-tree. -/
theorem IsMaximalPlanarThreeTree.isPlanarThreeTree {V : Type u} {G : SimpleGraph V}
    (h : G.IsMaximalPlanarThreeTree) : G.IsPlanarThreeTree := by
  have _ : Finite V := h.finite; have _ : Fintype V := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H := { toEquiv := e, map_rel_iff' := by simp [H] }
  exact ⟨Fintype.card V, H, h.comp_iso iso, iso.isContained⟩

/-- Subgraph containment antitonicity for `IsPlanarThreeTree`. -/
theorem IsPlanarThreeTree.of_isContained {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hle : G ⊑ H) (h : H.IsPlanarThreeTree) :
    G.IsPlanarThreeTree := by
  rcases h with ⟨n, K, hK, hHK⟩; exact ⟨n, K, hK, hle.trans hHK⟩

/-- Spanning-subgraph monotonicity for `IsPlanarThreeTree`. -/
theorem IsPlanarThreeTree.of_le {V : Type u} {G H : SimpleGraph V}
    (hle : G ≤ H) (h : H.IsPlanarThreeTree) : G.IsPlanarThreeTree :=
  h.of_isContained (IsContained.of_le hle)

/-- Induced-embedding antitonicity for `IsPlanarThreeTree`. -/
theorem IsPlanarThreeTree.of_embedding {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (h : H.IsPlanarThreeTree) :
    G.IsPlanarThreeTree :=
  h.of_isContained ⟨f.toCopy⟩

/-- Graph isomorphisms preserve and reflect `IsPlanarThreeTree`. -/
theorem Iso.isPlanarThreeTree_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPlanarThreeTree ↔ H.IsPlanarThreeTree :=
  ⟨fun h ↦ h.of_isContained e.symm.isContained, fun h ↦ h.of_isContained e.isContained⟩

/-- Every planar $3$-tree has a finite vertex type. -/
theorem IsPlanarThreeTree.finite {V : Type u} {G : SimpleGraph V}
    (h : G.IsPlanarThreeTree) : Finite V := by
  rcases h with ⟨n, _, _, ⟨f⟩⟩; exact Finite.of_injective f f.injective

/-- Every planar $3$-tree is a partial $3$-tree. -/
theorem IsPlanarThreeTree.isPartialTTree {V : Type u} {G : SimpleGraph V}
    (h : G.IsPlanarThreeTree) : G.IsPartialTTree 3 := by
  rcases h with ⟨n, H, hH, hGH⟩; exact ⟨n, H, hH.isTTree, hGH⟩

/-- Every planar $3$-tree has treewidth at most `3`. -/
theorem IsPlanarThreeTree.hasTreewidthLe {V : Type u} {G : SimpleGraph V}
    (h : G.IsPlanarThreeTree) : G.HasTreewidthLe 3 :=
  h.isPartialTTree.hasTreewidthLe

/-- On a finite vertex type, every planar $3$-tree satisfies `G.treewidth ≤ 3`. -/
theorem IsPlanarThreeTree.treewidth_le {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : G.IsPlanarThreeTree) : G.treewidth ≤ 3 :=
  treewidth_le_iff_hasTreewidthLe.mpr h.hasTreewidthLe

private lemma ncard_edgeSet_induce_le_three {V : Type u} [Finite V] (G : SimpleGraph V)
    {S : Set V} (hS : S.ncard = 3) : (G.induce S).edgeSet.ncard ≤ 3 := by
  classical
  have _ : Finite (↥S) := Subtype.finite; have _ : Fintype (↥S) := Fintype.ofFinite (↥S)
  have hcard : Fintype.card (↥S) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hS]
  have hsub : (G.induce S).edgeSet ⊆ (⊤ : SimpleGraph (↥S)).edgeSet := fun e he ↦ by
    induction e with | h x y => exact Subtype.ext_iff.not.mpr he.ne
  have htop : (⊤ : SimpleGraph (↥S)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset (⊤ : SimpleGraph (↥S)), Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard]
    decide
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans htop.le

private lemma ncard_edgeSet_induce_le_of_state {V : Type u} {G : SimpleGraph V}
    {F : Set (V × V × V)} (h : IsStackedTriangulationState G F) :
    ∀ S : Set V, 3 ≤ S.ncard → (G.induce S).edgeSet.ncard + 6 ≤ 3 * S.ncard := by
  classical
  induction h with
  | base =>
    intro S hS
    have hsub := Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at hsub
    have hedge := ncard_edgeSet_induce_le_three
      (⊤ : SimpleGraph (ULift.{u} (Fin 3))) (S := S) (by omega)
    omega
  | @stack V₀ G₀ F₀ a b c hGF _ ih =>
    intro S hS
    have _ : Finite V₀ := hGF.finite
    let S₀ : Set V₀ := Option.some ⁻¹' S
    by_cases hnone : none ∈ S
    · have hScard : S.ncard = S₀.ncard + 1 := by
        have hS_eq : S = insert none (Option.some '' S₀) := by
          ext x; rcases x with _ | v <;> simp [S₀, hnone]
        rw [hS_eq, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective (α := V₀))]
      by_cases h3 : 3 ≤ S₀.ncard
      · have ihS₀ := ih S₀ h3
        let ι : ↥S₀ → ↥S := fun ⟨v, hv⟩ ↦ ⟨some v, hv⟩
        let spokes : Set (Sym2 (↥S)) :=
          (fun x : ↥S ↦ s(⟨none, hnone⟩, x)) ''
            {x : ↥S | x.1 = some a ∨ x.1 = some b ∨ x.1 = some c}
        have hspokes : spokes.ncard ≤ 3 := by
          have himg : Subtype.val '' {x : ↥S | x.1 = some a ∨ x.1 = some b ∨ x.1 = some c} ⊆
              {some a, some b, some c} := by rintro _ ⟨x, hx, rfl⟩; exact hx
          have hnc : ({x : ↥S | x.1 = some a ∨ x.1 = some b ∨
              x.1 = some c} : Set (↥S)).ncard ≤ 3 := by
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans
              ((Set.ncard_insert_le _ _).trans (by
                have h2 := Set.ncard_insert_le (some b) ({some c} : Set (Option V₀))
                simp at h2 ⊢; omega))
          exact (Set.ncard_image_le (Set.toFinite _)).trans hnc
        have hunion : ((attachCliqueGraph G₀ {a, b, c}).induce S).edgeSet ⊆
            (Sym2.map ι '' (G₀.induce S₀).edgeSet) ∪ spokes := by
          intro e he; induction e with | h x y =>
          rcases x with ⟨_ | u, hx⟩ <;> rcases y with ⟨_ | w, hy⟩
          · simp at he
          · exact Or.inr ⟨⟨some w, hy⟩, by simpa using he, rfl⟩
          · exact Or.inr ⟨⟨some u, hx⟩, by simpa using he, Sym2.eq_swap⟩
          · exact Or.inl ⟨s(⟨u, hx⟩, ⟨w, hy⟩), he, rfl⟩
        have hle := (Set.ncard_le_ncard hunion (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_image_of_injective _ (Sym2.map.injective (fun x y hxy ↦
          Subtype.ext (Option.some_injective _ (congrArg Subtype.val hxy))))] at hle
        omega
      · have hedge := ncard_edgeSet_induce_le_three
          (attachCliqueGraph G₀ {a, b, c}) (S := S) (by omega)
        omega
    · have hS₀_card : S₀.ncard = S.ncard := by
        have hS_eq : S = Option.some '' S₀ := by ext x; rcases x with _ | v <;> simp [S₀, hnone]
        rw [hS_eq, Set.ncard_image_of_injective _ (Option.some_injective (α := V₀))]
      let iso : G₀.induce S₀ ≃g (attachCliqueGraph G₀ {a, b, c}).induce S :=
        { toFun := fun ⟨v, hv⟩ ↦ ⟨some v, hv⟩
          invFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | none, hx => (hnone hx).elim
            | some v, hv => ⟨v, hv⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨x, hx⟩ ↦ match x, hx with
            | none, hx => (hnone hx).elim
            | some _, _ => rfl
          map_rel_iff' := by intro ⟨u, _⟩ ⟨w, _⟩; rfl }
      have hedge : ((attachCliqueGraph G₀ {a, b, c}).induce S).edgeSet.ncard =
          (G₀.induce S₀).edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq,
          ← Nat.card_coe_set_eq]; exact (Nat.card_congr iso.mapEdgeSet).symm
      rw [hedge, ← hS₀_card]; exact ih S₀ (by omega)
  | @iso V₀ W₀ G₀ H₀ _ hGF e ih =>
    intro S hS
    have _ : Finite V₀ := hGF.finite
    let S₀ : Set V₀ := e ⁻¹' S
    have hS₀_card : S₀.ncard = S.ncard := by
      have himg : (e : V₀ → W₀) '' S₀ = S := e.toEquiv.image_preimage S
      rw [← himg, Set.ncard_image_of_injective _ e.injective]
    let isoS : G₀.induce S₀ ≃g H₀.induce S :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [S₀] using hw⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
        map_rel_iff' := by intro ⟨u, _⟩ ⟨w, _⟩; simp [e.map_adj_iff] }
    have hedge : (H₀.induce S).edgeSet.ncard = (G₀.induce S₀).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr isoS.mapEdgeSet).symm
    rw [hedge, ← hS₀_card]; exact ih S₀ (by omega)

/-- Euler upper bound for planar $3$-trees on `3 ≤ Nat.card V` vertices:
`|E(G)| + 6 ≤ 3 * |V(G)|`. -/
theorem IsPlanarThreeTree.ncard_edgeSet_add_six_le {V : Type u} {G : SimpleGraph V}
    (h : G.IsPlanarThreeTree) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  rcases h with ⟨n, H, ⟨F, hHF⟩, ⟨f⟩⟩
  have _ : Finite V := Finite.of_injective f f.injective
  let S : Set (Fin n) := Set.range f
  have hS_card : S.ncard = Nat.card V := Set.ncard_range_of_injective f.injective
  let g : G.edgeSet → (H.induce S).edgeSet := fun ⟨e, he⟩ ↦
    ⟨Sym2.map (fun v ↦ ⟨f v, ⟨v, rfl⟩⟩) e, by induction e with | h u v => exact f.toHom.map_adj he⟩
  have hg_inj : Function.Injective g := fun ⟨e₁, _⟩ ⟨e₂, _⟩ hge ↦
    Subtype.ext ((Sym2.map.injective fun x y hxy ↦
      f.injective (congrArg Subtype.val hxy)) (congrArg Subtype.val hge))
  have hedge_le : G.edgeSet.ncard ≤ (H.induce S).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective g hg_inj
  have hbound := ncard_edgeSet_induce_le_of_state hHF S (by omega)
  omega

end PlanarThreeTree

/-! ### 4. Concrete Witnesses and Hierarchy Separation -/

section Witnesses

private lemma isStackedTriangulationState_completeGraph_fin3 :
    IsStackedTriangulationState (completeGraph (Fin 3)) {((0 : Fin 3), 1, 2)} := by
  let e : (⊤ : SimpleGraph (ULift.{0} (Fin 3))) ≃g completeGraph (Fin 3) :=
    { toEquiv := Equiv.ulift, map_rel_iff' := by simp }
  have himg : (fun t : ULift.{0} (Fin 3) × ULift.{0} (Fin 3) × ULift.{0} (Fin 3) ↦
      (e t.1, e t.2.1, e t.2.2)) '' {(⟨(0 : Fin 3)⟩, ⟨(1 : Fin 3)⟩, ⟨(2 : Fin 3)⟩)} =
      {((0 : Fin 3), 1, 2)} := by ext t; simp [e]
  exact himg ▸ IsStackedTriangulationState.iso IsStackedTriangulationState.base e

/-- $K_3$ (`completeGraph (Fin 3)`) is a maximal planar $3$-tree. -/
theorem isMaximalPlanarThreeTree_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsMaximalPlanarThreeTree :=
  ⟨_, isStackedTriangulationState_completeGraph_fin3⟩

/-- $K_4$ (`completeGraph (Fin 4)`) is a maximal planar $3$-tree. -/
theorem isMaximalPlanarThreeTree_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsMaximalPlanarThreeTree := by
  have h4 := IsStackedTriangulationState.stack
    isStackedTriangulationState_completeGraph_fin3 (Set.mem_singleton ((0 : Fin 3), 1, 2))
  let eFin : Option (Fin 3) ≃ Fin 4 :=
    { toFun := fun | none => 3 | some i => i.castSucc
      invFun := fun i ↦ if hi : i.1 < 3 then some ⟨i.1, hi⟩ else none
      left_inv := fun | none => by simp | some i => by simp [i.isLt]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let iso : attachCliqueGraph (completeGraph (Fin 3)) {(0 : Fin 3), 1, 2} ≃g
      completeGraph (Fin 4) :=
    { toEquiv := eFin
      map_rel_iff' := by
        intro a b; rcases a with _ | a <;> rcases b with _ | b
        · simp [eFin]
        · fin_cases b <;> simp [eFin]
        · fin_cases a <;> simp [eFin]
        · simp [eFin, Fin.castSucc_inj] }
  exact IsMaximalPlanarThreeTree.comp_iso ⟨_, h4⟩ iso

/-- There exists a `5`-vertex maximal planar $3$-tree (triangular dipyramid $K_5 \setminus \{e\}$)
with `9` edges and exact treewidth `3`. -/
theorem exists_isMaximalPlanarThreeTree_card_five :
    ∃ G : SimpleGraph (Fin 5),
      G.IsMaximalPlanarThreeTree ∧ G.edgeSet.ncard = 9 ∧ G.treewidth = 3 := by
  have h4 := IsStackedTriangulationState.stack
    isStackedTriangulationState_completeGraph_fin3 (Set.mem_singleton ((0 : Fin 3), 1, 2))
  have h5 := IsStackedTriangulationState.stack h4
    (by simp : (none, some (0 : Fin 3), some (1 : Fin 3)) ∈ _)
  let eFin : Option (Option (Fin 3)) ≃ Fin 5 :=
    { toFun := fun | none => 4 | some none => 3 | some (some i) => ⟨i.1, by omega⟩
      invFun := fun
        | 0 => some (some 0) | 1 => some (some 1) | 2 => some (some 2)
        | 3 => some none | 4 => none
      left_inv := fun | none => rfl | some none => rfl | some (some i) => by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let G5 := (attachCliqueGraph (attachCliqueGraph (completeGraph (Fin 3)) {(0 : Fin 3), 1, 2})
    {none, some 0, some 1}).comap eFin.symm
  let iso : attachCliqueGraph (attachCliqueGraph (completeGraph (Fin 3)) {(0 : Fin 3), 1, 2})
      {none, some 0, some 1} ≃g G5 :=
    { toEquiv := eFin, map_rel_iff' := by intro x y; simp [G5] }
  have hmax : G5.IsMaximalPlanarThreeTree := IsMaximalPlanarThreeTree.comp_iso ⟨_, h5⟩ iso
  have hedge : G5.edgeSet.ncard = 9 := by
    have h6 := hmax.ncard_edgeSet_add_six
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
    omega
  exact ⟨G5, hmax, hedge,
    hmax.treewidth_eq_of_four_le (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)⟩

/-- The $4$-cycle `cycleGraph 4` is a planar $3$-tree. -/
theorem isPlanarThreeTree_cycleGraph_four : (cycleGraph 4).IsPlanarThreeTree :=
  isMaximalPlanarThreeTree_completeGraph_fin_four.isPlanarThreeTree.of_le fun _ _ h ↦ h.ne

/-- The $4$-cycle `cycleGraph 4` is not chordal and therefore not a maximal planar $3$-tree. -/
theorem not_isMaximalPlanarThreeTree_cycleGraph_four :
    ¬ (cycleGraph 4).IsMaximalPlanarThreeTree :=
  fun h ↦ (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp h.isChordal 4 le_rfl).false
    SimpleGraph.Embedding.refl

/-- $K_5$ (`completeGraph (Fin 5)`) is not a planar $3$-tree. -/
theorem not_isPlanarThreeTree_completeGraph_fin_five :
    ¬ (completeGraph (Fin 5)).IsPlanarThreeTree := by
  intro h
  have hle := h.ncard_edgeSet_add_six_le (by rw [Nat.card_eq_fintype_card]; decide)
  have h5 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← coe_edgeFinset (completeGraph (Fin 5)), Set.ncard_coe_finset]; decide
  rw [h5, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) is not a planar $3$-tree, even though
it is a partial $3$-tree of treewidth `3`. -/
theorem not_isPlanarThreeTree_completeBipartiteGraph_fin_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanarThreeTree := by
  rintro ⟨_, _, ⟨_, hF⟩, hle⟩
  exact hF.not_completeBipartiteGraph_fin_three_isContained hle

/-- Separation witness across the $3$-tree hierarchy: `K_4` is a maximal planar $3$-tree,
`cycleGraph 4` is a non-maximal planar $3$-tree, `K_{3,3}` is a partial $3$-tree (treewidth `3`)
that is not a planar $3$-tree, and `K_5` is not a planar $3$-tree. -/
theorem exists_planarThreeTree_separation_witnesses :
    (completeGraph (Fin 4)).IsMaximalPlanarThreeTree ∧
      (cycleGraph 4).IsPlanarThreeTree ∧ ¬ (cycleGraph 4).IsMaximalPlanarThreeTree ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsPartialTTree 3 ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanarThreeTree ∧
      ¬ (completeGraph (Fin 5)).IsPlanarThreeTree := by
  refine ⟨isMaximalPlanarThreeTree_completeGraph_fin_four, isPlanarThreeTree_cycleGraph_four,
    not_isMaximalPlanarThreeTree_cycleGraph_four, ?_,
    not_isPlanarThreeTree_completeBipartiteGraph_fin_three,
    not_isPlanarThreeTree_completeGraph_fin_five⟩
  simp [treewidth_completeBipartiteGraph_fin]

end Witnesses

end SimpleGraph
