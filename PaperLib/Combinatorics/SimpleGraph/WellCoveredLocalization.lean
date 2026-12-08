module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.WellCovered
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Localization, Shedding Vertices, and Differential for Well-Covered Graphs

This module extends the canonical `SimpleGraph.IsWellCovered`, `SimpleGraph.closedNeighborSet`,
`SimpleGraph.setClosedNeighborSet`, and `SimpleGraph.deleteVertex` APIs with localization
operations, shedding vertices, and the graph differential on finite simple graphs:

1. **Open neighborhoods and localization operations**:
   - `SimpleGraph.openNeighborSet`, `SimpleGraph.openNeighborFinset`: open neighborhood
     $N_G(S) = \{v \in V \setminus S \mid \exists u \in S,\; G.\mathrm{Adj}\ u\ v\}$.
   - `SimpleGraph.deleteVertices` ($G - S$), `SimpleGraph.localize` ($G_S = G - N_G[S]$),
     `SimpleGraph.localizeVertex` ($G_v = G - N_G[v]$), and `SimpleGraph.edgeLocalize`
     ($G_{ab} = G - (N_G(a) \cup N_G(b))$).
   - Commutativity of localization (`SimpleGraph.localizeCommIso`) and commutation with vertex
     deletion (`SimpleGraph.localizeDeleteVertexIsoOfNotAdj`,
     `SimpleGraph.localizeDeleteVertexIsoOfAdj`, `SimpleGraph.localizeDeleteVerticesIso`).
2. **Well-covered graph characterizations via finsets and localization**:
   - Equivalence between `G.IsWellCovered` and extendability of every independent finset to a
     maximum independent finset (`SimpleGraph.isWellCovered_iff_forall_exists_isMaximumIndepSet`),
     and finset-level maximal-cardinality criteria
     (`SimpleGraph.isWellCovered_iff_forall_finset_card_eq_indepNum`,
     `SimpleGraph.isWellCovered_iff_forall_maximal_card_eq`).
   - Recursive localization characterization (`SimpleGraph.isWellCovered_iff_forall_localizeVertex`
     and `SimpleGraph.IsWellCovered.localize`).
   - Non-isolated vertex deletion preserves independence number in well-covered graphs
     (`SimpleGraph.IsWellCovered.indepNum_deleteVertex_eq`).
3. **Shedding vertices and differential (`SimpleGraph.IsShedding`, `SimpleGraph.differential`)**:
   - Characterization of when $G - v$ remains well-covered
     (`SimpleGraph.isWellCovered_deleteVertex_iff`,
     `SimpleGraph.isWellCovered_deleteVertex_iff_nonempty_sdiff`).
   - Positive witness (`SimpleGraph.isShedding_completeGraph`).

## Main declarations

* `SimpleGraph.openNeighborSet`, `SimpleGraph.openNeighborFinset`, `SimpleGraph.deleteVertices`,
  `SimpleGraph.localize`, `SimpleGraph.localizeVertex`, `SimpleGraph.edgeLocalize`,
  `SimpleGraph.edgeLocalizeIsoLocalizePair`, `SimpleGraph.localizeVertexIsoLocalizeSingleton`,
  `SimpleGraph.localizeCommIso`, `SimpleGraph.localizeDeleteVertexIsoOfNotAdj`,
  `SimpleGraph.localizeDeleteVertexIsoOfAdj`, `SimpleGraph.localizeDeleteVerticesIso`.
* `SimpleGraph.exists_maximal_isIndepSet_sup`, `SimpleGraph.maximal_isIndepSet_finset_iff`,
  `SimpleGraph.isWellCovered_iff_forall_finset_card_eq_indepNum`,
  `SimpleGraph.isWellCovered_iff_forall_maximal_card_eq`,
  `SimpleGraph.isWellCovered_iff_forall_exists_isMaximumIndepSet`,
  `SimpleGraph.isWellCovered_iff_forall_localizeVertex`,
  `SimpleGraph.IsWellCovered.localize`, `SimpleGraph.IsWellCovered.indepNum_deleteVertex_eq`.
* `SimpleGraph.IsShedding`, `SimpleGraph.isShedding_iff`, `SimpleGraph.sheddingSet`,
  `SimpleGraph.sheddingSet_def`, `SimpleGraph.mem_sheddingSet_iff`, `SimpleGraph.differential`,
  `SimpleGraph.differential_def`, `SimpleGraph.isWellCovered_deleteVertex_iff`,
  `SimpleGraph.isWellCovered_deleteVertex_iff_nonempty_sdiff`,
  `SimpleGraph.isShedding_completeGraph`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Open Neighborhoods, Deletions, and Localizations -/

section NeighborhoodsAndOperations

variable {V : Type*}

/-- The open neighborhood $N_G(S) = \{v \in V \setminus S \mid \exists u \in S,\,
G.\mathrm{Adj}\ u\ v\}$ of a vertex set `S`. -/
def openNeighborSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

@[simp, grind =]
lemma mem_openNeighborSet_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.openNeighborSet S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v :=
  Iff.rfl

lemma openNeighborSet_union_self (G : SimpleGraph V) (S : Set V) :
    S ∪ G.openNeighborSet S = G.setClosedNeighborSet S := by
  ext v
  simp only [Set.mem_union, mem_openNeighborSet_iff, mem_setClosedNeighborSet]
  tauto

/-- The open neighborhood finset $N_G(S)$ of a vertex finset `S`. -/
noncomputable def openNeighborFinset [Finite V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  @Set.toFinset V (G.openNeighborSet (S : Set V)) (Fintype.ofFinite _)

@[simp, grind =]
lemma mem_openNeighborFinset_iff [Finite V] {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ G.openNeighborFinset S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  rw [openNeighborFinset,
    @Set.mem_toFinset V (G.openNeighborSet (S : Set V)) (Fintype.ofFinite _),
    mem_openNeighborSet_iff]
  simp only [Finset.mem_coe]

/-- The subset-deleted induced subgraph $G - S = G[V \setminus S]$. -/
abbrev deleteVertices (G : SimpleGraph V) (S : Set V) : SimpleGraph ({x : V // x ∈ Sᶜ}) :=
  G.induce Sᶜ

/-- The localization $G_S = G - N_G[S]$ of `G` at a vertex set `S`. -/
abbrev localize (G : SimpleGraph V) (S : Set V) :
    SimpleGraph ({x : V // x ∈ (G.setClosedNeighborSet S)ᶜ}) :=
  G.induce (G.setClosedNeighborSet S)ᶜ

/-- The single-vertex localization $G_v = G - N_G[v]$ of `G` at a vertex `v`. -/
abbrev localizeVertex (G : SimpleGraph V) (v : V) :
    SimpleGraph ({x : V // x ∈ (G.closedNeighborSet v)ᶜ}) :=
  G.induce (G.closedNeighborSet v)ᶜ

/-- The edge localization $G_{ab} = G - (N_G(a) \cup N_G(b))$ of `G` at an edge `ab`. -/
abbrev edgeLocalize (G : SimpleGraph V) (a b : V) :
    SimpleGraph ({x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ}) :=
  G.induce (G.neighborSet a ∪ G.neighborSet b)ᶜ

lemma setClosedNeighborSet_pair_eq_of_adj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    G.setClosedNeighborSet {a, b} = G.neighborSet a ∪ G.neighborSet b := by
  ext x
  simp only [mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_union, mem_neighborSet]
  constructor
  · rintro ((rfl | rfl) | ⟨u, rfl | rfl, hux⟩)
    · exact Or.inr hab.symm
    · exact Or.inl hab
    · exact Or.inl hux
    · exact Or.inr hux
  · rintro (hax | hbx)
    · exact Or.inr ⟨a, Or.inl rfl, hax⟩
    · exact Or.inr ⟨b, Or.inr rfl, hbx⟩

/-- Canonical isomorphism between `G_{ab}` and `G_{\{a, b\}}` when `G.Adj a b`. -/
def edgeLocalizeIsoLocalizePair {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    G.edgeLocalize a b ≃g G.localize {a, b} where
  toFun
    | ⟨y, hy⟩ => ⟨y, by
        simp only [Set.mem_compl_iff] at hy ⊢
        rwa [setClosedNeighborSet_pair_eq_of_adj hab]⟩
  invFun
    | ⟨y, hy⟩ => ⟨y, by
        simp only [Set.mem_compl_iff] at hy ⊢
        rwa [setClosedNeighborSet_pair_eq_of_adj hab] at hy⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Canonical isomorphism between `G_v` and `G_{\{v\}}`. -/
def localizeVertexIsoLocalizeSingleton (G : SimpleGraph V) (v : V) :
    G.localizeVertex v ≃g G.localize {v} where
  toFun
    | ⟨y, hy⟩ => ⟨y, by
        simp only [Set.mem_compl_iff] at hy ⊢
        rwa [setClosedNeighborSet_singleton]⟩
  invFun
    | ⟨y, hy⟩ => ⟨y, by
        simp only [Set.mem_compl_iff] at hy ⊢
        rwa [setClosedNeighborSet_singleton] at hy⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Commutativity of localization: if $N_G[S] \cap T = \emptyset$, then
$(G_S)_T \simeq_g G_{S \cup T}$. -/
def localizeCommIso {G : SimpleGraph V} {S T : Set V}
    (hST : Disjoint (G.setClosedNeighborSet S) T) :
    (G.localize S).localize {x : {y : V // y ∈ (G.setClosedNeighborSet S)ᶜ} | x.1 ∈ T} ≃g
      G.localize (S ∪ T) where
  toFun x := ⟨x.1.1, by
    have hx1 := x.1.2
    have hx2 := x.2
    simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_union, not_or, not_exists,
      not_and, comap_adj, Function.Embedding.coe_subtype, Set.mem_ofPred_eq] at hx1 hx2 ⊢
    refine ⟨⟨hx1.1, fun hT ↦ hx2.1 hT⟩, fun u hu hux ↦ ?_⟩
    rcases hu with huS | huT
    · exact hx1.2 u huS hux
    · have hu_not_S : u ∉ G.setClosedNeighborSet S :=
        Set.disjoint_right.mp hST huT
      exact hx2.2 ⟨u, hu_not_S⟩ huT hux⟩
  invFun x := ⟨⟨x.1, by
    have hx := x.2
    simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_union, not_or, not_exists,
      not_and] at hx ⊢
    exact ⟨hx.1.1, fun u huS hux ↦ hx.2 u (Or.inl huS) hux⟩⟩, by
    have hx := x.2
    simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_union, not_or, not_exists,
      not_and, comap_adj, Function.Embedding.coe_subtype, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1.2, fun u huT hux ↦ hx.2 u.1 (Or.inr huT) hux⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Commuting vertex deletion and localization when $v \notin N_G[x]$ ($v \ne x$ and
$\neg G.\mathrm{Adj}\ x\ v$): $(G - v)_x \simeq_g G_x - v$. -/
def localizeDeleteVertexIsoOfNotAdj {G : SimpleGraph V} {v x : V}
    (hvx : v ∉ G.closedNeighborSet x) :
    (G.deleteVertex v).localizeVertex ⟨x, fun h ↦ hvx (h ▸ Or.inl rfl)⟩ ≃g
      (G.localizeVertex x).deleteVertex ⟨v, hvx⟩ where
  toFun y := ⟨⟨y.1.1, by
    have hy2 := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, deleteVertex_adj] at hy2 ⊢
    exact ⟨fun h ↦ hy2.1 (Subtype.ext h), hy2.2⟩⟩, by
    have hy1 := y.1.2
    simp only [ne_eq, Subtype.mk.injEq] at hy1 ⊢
    exact hy1⟩
  invFun y := ⟨⟨y.1.1, by
    have hy2 := y.2
    exact fun h ↦ hy2 (Subtype.ext h)⟩, by
    have hy1 := y.1.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, deleteVertex_adj,
      Subtype.mk.injEq] at hy1 ⊢
    exact ⟨hy1.1, hy1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- When $G.\mathrm{Adj}\ v\ x$, deleting $v$ before localizing at $x$ yields
$(G - v)_x \simeq_g G_x$. -/
def localizeDeleteVertexIsoOfAdj {G : SimpleGraph V} {v x : V} (hvx : G.Adj v x) :
    (G.deleteVertex v).localizeVertex ⟨x, hvx.ne.symm⟩ ≃g G.localizeVertex x where
  toFun y := ⟨y.1.1, by
    have hy2 := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, deleteVertex_adj] at hy2 ⊢
    exact ⟨fun h ↦ hy2.1 (Subtype.ext h), hy2.2⟩⟩
  invFun y := ⟨⟨y.1, by
    have hy := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
    rintro rfl
    exact hy.2 hvx.symm⟩, by
    have hy := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, deleteVertex_adj,
      Subtype.mk.injEq] at hy ⊢
    exact ⟨hy.1, hy.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Deleting a subset `A` commutes with localization at `x ∉ A`:
`(G - A)_x ≃g G_x - (A ∩ V(G_x))`. -/
def localizeDeleteVerticesIso {G : SimpleGraph V} (A : Set V) {x : V} (hxA : x ∉ A) :
    (G.deleteVertices A).localizeVertex ⟨x, hxA⟩ ≃g
      (G.localizeVertex x).deleteVertices
        {y : {z : V // z ∈ (G.closedNeighborSet x)ᶜ} | y.1 ∈ A} where
  toFun y := ⟨⟨y.1.1, by
    have hy2 := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, comap_adj,
      Function.Embedding.coe_subtype] at hy2 ⊢
    exact ⟨fun h ↦ hy2.1 (Subtype.ext h), hy2.2⟩⟩, y.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, by
    have hy1 := y.1.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, comap_adj,
      Function.Embedding.coe_subtype, Subtype.mk.injEq] at hy1 ⊢
    exact ⟨hy1.1, hy1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end NeighborhoodsAndOperations

/-! ### 2. Well-Covered Graph Characterizations via Finsets and Localization -/

section WellCovered

variable {V : Type*}

/-- Every independent finset in a finite simple graph extends to a maximal independent finset. -/
theorem exists_maximal_isIndepSet_sup [Finite V] (G : SimpleGraph V) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) :
    ∃ S : Finset V, Maximal G.IsIndepSet (S : Set V) ∧ A ⊆ S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V) ∧ A ⊆ S
  have hAF : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, Finset.Subset.rfl⟩
  obtain ⟨S, hSF, hSmax⟩ := Finset.exists_max_image F Finset.card ⟨A, hAF⟩
  rcases Finset.mem_filter.mp hSF with ⟨-, hSind, hAS⟩
  refine ⟨S, ⟨hSind, fun T hT hST x hxT ↦ ?_⟩, hAS⟩
  by_contra hxS
  have hins_ind : G.IsIndepSet ((insert x S : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact hT.mono (Set.insert_subset hxT hST)
  have hins_mem : insert x S ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_ind, hAS.trans (Finset.subset_insert x S)⟩
  have hle := hSmax (insert x S) hins_mem
  rw [Finset.card_insert_of_notMem hxS] at hle
  omega

/-- Characterization of maximal independent finsets via domination. -/
lemma maximal_isIndepSet_finset_iff {G : SimpleGraph V} {S : Finset V} :
    Maximal G.IsIndepSet (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ x : V, x ∉ S → ∃ y ∈ S, G.Adj y x := by
  rw [maximal_isIndepSet_iff_isDominatingSet, isDominatingSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [or_iff_not_imp_left]
  exact imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ adj_comm G x y

/-- A finite simple graph `G` is well-covered if and only if every maximal independent finset has
cardinality equal to `G.indepNum`. -/
theorem isWellCovered_iff_forall_finset_card_eq_indepNum [Finite V] (G : SimpleGraph V) :
    G.IsWellCovered ↔ ∀ S : Finset V, Maximal G.IsIndepSet (S : Set V) → S.card = G.indepNum := by
  rw [isWellCovered_iff_forall_card_eq_indepNum]
  exact forall_congr' fun S ↦ by rw [mem_maximalIndepFinsets_iff]

/-- `G` is well-covered if and only if any two maximal independent finsets have equal size. -/
theorem isWellCovered_iff_forall_maximal_card_eq [Finite V] (G : SimpleGraph V) :
    G.IsWellCovered ↔
      ∀ S T : Finset V, Maximal G.IsIndepSet (S : Set V) →
        Maximal G.IsIndepSet (T : Set V) → S.card = T.card := by
  rw [isWellCovered_iff_maximalIndepFinsets]
  exact ⟨fun h S T hS hT ↦ h S ((G.mem_maximalIndepFinsets_iff S).mpr hS) T
      ((G.mem_maximalIndepFinsets_iff T).mpr hT),
    fun h S hS T hT ↦ h S T ((G.mem_maximalIndepFinsets_iff S).mp hS)
      ((G.mem_maximalIndepFinsets_iff T).mp hT)⟩

/-- `G` is well-covered if and only if every independent set is contained in a maximum
independent set. -/
theorem isWellCovered_iff_forall_exists_isMaximumIndepSet [Finite V] (G : SimpleGraph V) :
    G.IsWellCovered ↔
      ∀ A : Finset V, G.IsIndepSet (A : Set V) → ∃ S : Finset V, G.IsMaximumIndepSet S ∧ A ⊆ S := by
  rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
  constructor
  · intro hwc A hA
    obtain ⟨S, hSmax, hAS⟩ := G.exists_maximal_isIndepSet_sup hA
    have hScard : S.card = G.indepNum := hwc S hSmax
    refine ⟨S, ⟨hSmax.1, fun T hT ↦ ?_⟩, hAS⟩
    rw [hScard]
    exact hT.card_le_indepNum
  · intro hext S hSmax
    obtain ⟨M, hM, hSM⟩ := hext S hSmax.1
    have hSeqM : S = M := Finset.Subset.antisymm hSM fun x hxM ↦
      hSmax.2 hM.isIndepSet hSM hxM
    rw [hSeqM]
    exact maximumIndepSet_card_eq_indepNum M hM

private lemma isIndepSet_insert_of_localizeVertex {G : SimpleGraph V} {v : V}
    {I : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}}
    (hI : (G.localizeVertex v).IsIndepSet
      (I : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})) :
    by
      classical
      exact G.IsIndepSet
        ((insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) := by
  classical
  intro a ha b hb hab
  rw [Finset.coe_insert] at ha hb
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe] at ha hb
  rcases ha with rfl | ⟨u, huI, rfl⟩ <;> rcases hb with rfl | ⟨w, hwI, rfl⟩
  · exact (hab rfl).elim
  · have hw := w.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hw
    exact hw.2
  · have hu := u.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hu
    exact fun h ↦ hu.2 h.symm
  · exact hI huI hwI (fun h ↦ hab (congrArg Subtype.val h))

private lemma maximal_insert_of_maximal_localizeVertex {G : SimpleGraph V} {v : V}
    {I : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}}
    (hI : Maximal (G.localizeVertex v).IsIndepSet
      (I : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})) :
    by
      classical
      exact Maximal G.IsIndepSet
        ((insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) := by
  classical
  rw [maximal_isIndepSet_finset_iff] at hI ⊢
  refine ⟨isIndepSet_insert_of_localizeVertex hI.1, fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, not_or,
    not_exists, not_and] at hx
  by_cases hadj : G.Adj v x
  · exact ⟨v, Finset.mem_insert_self v _, hadj⟩
  · have hx_loc : x ∈ (G.closedNeighborSet v)ᶜ := by
      simp [hx.1, hadj]
    have hxI : (⟨x, hx_loc⟩ : {z : V // z ∈ (G.closedNeighborSet v)ᶜ}) ∉ I :=
      fun h ↦ hx.2 ⟨x, hx_loc⟩ h rfl
    obtain ⟨y, hyI, hyx⟩ := hI.2 ⟨x, hx_loc⟩ hxI
    exact ⟨y.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyI, rfl⟩), hyx⟩

/-- **Recursive localization characterization**: Let `G` be a finite graph with `1 < G.indepNum`.
Then `G` is well-covered if and only if `G_v` is well-covered and
`(G_v).indepNum = G.indepNum - 1` for every `v : V`. -/
theorem isWellCovered_iff_forall_localizeVertex [Finite V] {G : SimpleGraph V}
    (hα : 1 < G.indepNum) :
    G.IsWellCovered ↔
      ∀ v : V, (G.localizeVertex v).IsWellCovered ∧
        (G.localizeVertex v).indepNum = G.indepNum - 1 := by
  classical
  constructor
  · intro hwc v
    have hwc' := (isWellCovered_iff_forall_finset_card_eq_indepNum G).mp hwc
    have hv_not : ∀ I : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        v ∉ I.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro I
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro u _ huv
      have hu := u.2
      simp [huv] at hu
    have hcard : ∀ I : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        Maximal (G.localizeVertex v).IsIndepSet
          (I : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) →
        I.card = G.indepNum - 1 := by
      intro I hI
      have hmaxG := maximal_insert_of_maximal_localizeVertex hI
      have hc := hwc' (insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩)) hmaxG
      rw [Finset.card_insert_of_notMem (hv_not I), Finset.card_map] at hc
      omega
    obtain ⟨M, hM⟩ := (G.localizeVertex v).maximumIndepSet_exists
    have hMcard := hcard M (hM.isMaximalIndepSet M)
    rw [maximumIndepSet_card_eq_indepNum M hM] at hMcard
    refine ⟨(isWellCovered_iff_forall_finset_card_eq_indepNum (G.localizeVertex v)).mpr
      fun I hI ↦ ?_, hMcard⟩
    rw [hcard I hI, hMcard]
  · intro h
    rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
    intro S hS
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
      have hMcard : M.card = G.indepNum := maximumIndepSet_card_eq_indepNum M hM
      obtain ⟨x, hxM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      exact Finset.notMem_empty x (hS.2 hM.isIndepSet (Finset.empty_subset _) hxM)
    obtain ⟨v, hvS⟩ := hSne
    let I : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ} :=
      (S.erase v).subtype (fun x ↦ x ∈ (G.closedNeighborSet v)ᶜ)
    have hI_mem : ∀ x ∈ S.erase v, x ∈ (G.closedNeighborSet v)ᶜ := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
      exact ⟨hxv, hS.1 hvS hxS hxv.symm⟩
    have hI_card : I.card = S.card - 1 := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem hI_mem, Finset.card_erase_of_mem hvS]
    have hI_max : Maximal (G.localizeVertex v).IsIndepSet
        (I : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) := by
      rw [maximal_isIndepSet_finset_iff] at hS ⊢
      refine ⟨fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at ha hb
        exact hS.1 ha.2 hb.2 (fun h ↦ hab (Subtype.ext h))
      · have hxS : x.1 ∉ S := by
          intro hmem
          have hne : x.1 ≠ v := fun h ↦ x.2 (by simp [h])
          exact hx (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hne, hmem⟩))
        obtain ⟨y, hyS, hyx⟩ := hS.2 x.1 hxS
        have hyv : y ≠ v := by
          rintro rfl
          exact x.2 (Or.inr hyx)
        refine ⟨⟨y, hI_mem y (Finset.mem_erase.mpr ⟨hyv, hyS⟩)⟩, ?_, hyx⟩
        exact Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hyv, hyS⟩)
    obtain ⟨hwc_v, hα_v⟩ := h v
    have hc := (isWellCovered_iff_forall_finset_card_eq_indepNum _).mp hwc_v I hI_max
    rw [hI_card, hα_v] at hc
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
    omega

/-- **Localization stability of well-coveredness**: If `G` is well-covered and `S` is an
independent finset with `S.card < G.indepNum`, then `G_S` is well-covered and
`(G_S).indepNum + S.card = G.indepNum`. -/
theorem IsWellCovered.localize [Finite V] {G : SimpleGraph V} (hwc : G.IsWellCovered) :
    ∀ {S : Finset V}, G.IsIndepSet (S : Set V) → S.card < G.indepNum →
      (G.localize (S : Set V)).IsWellCovered ∧
        (G.localize (S : Set V)).indepNum + S.card = G.indepNum := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    let eEmpty : G.localize ((∅ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨eEmpty.isWellCovered_iff.mpr hwc, ?_⟩
    rw [Finset.card_empty, add_zero]
    exact (G.localize ((∅ : Finset V) : Set V)).indepNum_congr eEmpty
  | @insert v S' hvS' ih =>
    intro hSind hScard
    have hS'ind : G.IsIndepSet (S' : Set V) :=
      hSind.mono (Finset.coe_subset.mpr (Finset.subset_insert v S'))
    have hS'lt : S'.card < G.indepNum := by
      rw [Finset.card_insert_of_notMem hvS'] at hScard
      omega
    obtain ⟨hwc_S', hα_S'⟩ := ih hS'ind hS'lt
    have hv_loc : v ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ := by
      simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Finset.mem_coe, not_or, not_exists,
        not_and]
      refine ⟨hvS', fun u huS' huv ↦ ?_⟩
      have hne : u ≠ v := fun h ↦ hvS' (h ▸ huS')
      exact hSind (Finset.mem_coe.mpr (Finset.mem_insert_of_mem huS'))
        (Finset.mem_coe.mpr (Finset.mem_insert_self v S')) hne huv
    have hα_S'_gt1 : 1 < (G.localize (S' : Set V)).indepNum := by
      rw [Finset.card_insert_of_notMem hvS'] at hScard
      omega
    obtain ⟨hwc_v, hα_v⟩ :=
      (isWellCovered_iff_forall_localizeVertex hα_S'_gt1).mp hwc_S' ⟨v, hv_loc⟩
    have hdisj : Disjoint (G.setClosedNeighborSet (S' : Set V)) ({v} : Set V) :=
      Set.disjoint_singleton_right.mpr hv_loc
    have hset_eq : (S' : Set V) ∪ ({v} : Set V) = ((insert v S' : Finset V) : Set V) := by
      ext x
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_insert]
      tauto
    let eSingleton : (G.localize (S' : Set V)).localize ({⟨v, hv_loc⟩} :
        Set {y : V // y ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ}) ≃g
        (G.localize (S' : Set V)).localize
          {x : {y : V // y ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ} | x.1 ∈ ({v} : Set V)} :=
      { toFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_singleton_iff,
            Subtype.ext_iff, Set.mem_ofPred_eq, comap_adj,
            Function.Embedding.coe_subtype] at hx ⊢
          exact hx⟩
        invFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_singleton_iff,
            Subtype.ext_iff, Set.mem_ofPred_eq, comap_adj,
            Function.Embedding.coe_subtype] at hx ⊢
          exact hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eTail : G.localize ((S' : Set V) ∪ ({v} : Set V)) ≃g
        G.localize ((insert v S' : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Set.mem_compl_iff] at hx ⊢
          rw [← hset_eq]
          exact hx⟩
        invFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Set.mem_compl_iff] at hx ⊢
          rw [hset_eq]
          exact hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eStep : ((G.localize (S' : Set V)).localizeVertex ⟨v, hv_loc⟩) ≃g
        G.localize ((insert v S' : Finset V) : Set V) :=
      (localizeVertexIsoLocalizeSingleton (G.localize (S' : Set V)) ⟨v, hv_loc⟩).trans
        (eSingleton.trans ((localizeCommIso hdisj).trans eTail))
    refine ⟨eStep.isWellCovered_iff.mp hwc_v, ?_⟩
    rw [← ((G.localize (S' : Set V)).localizeVertex ⟨v, hv_loc⟩).indepNum_congr eStep,
      hα_v, Finset.card_insert_of_notMem hvS']
    omega

/-- In a well-covered graph, deleting a non-isolated vertex preserves the independence number. -/
theorem IsWellCovered.indepNum_deleteVertex_eq [Finite V] {G : SimpleGraph V}
    (hwc : G.IsWellCovered) {v : V} (hv : ¬ G.IsIsolated v) :
    (G.deleteVertex v).indepNum = G.indepNum := by
  classical
  have hle : (G.deleteVertex v).indepNum ≤ G.indepNum := by
    let emb : G.deleteVertex v ↪g G :=
      ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
    exact emb.indepNum_le
  rw [IsIsolated] at hv
  push Not at hv
  obtain ⟨w, hvw⟩ := hv
  have hw_ind : G.IsIndepSet (({w} : Finset V) : Set V) := by simp
  obtain ⟨S, hSmax, hwS⟩ := (isWellCovered_iff_forall_exists_isMaximumIndepSet G).mp hwc {w} hw_ind
  have hw_mem : w ∈ S := Finset.singleton_subset_iff.mp hwS
  have hv_not_S : v ∉ S := fun hvS ↦ hSmax.isIndepSet hvS hw_mem (G.ne_of_adj hvw) hvw
  let S' : Finset {x : V // x ≠ v} := S.subtype (fun x ↦ x ≠ v)
  have hS'_ind : (G.deleteVertex v).IsIndepSet (S' : Set {x : V // x ≠ v}) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
    exact hSmax.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
  have hS'_card : S'.card = S.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    intro x hx
    exact fun h ↦ hv_not_S (h ▸ hx)
  have hge : G.indepNum ≤ (G.deleteVertex v).indepNum := by
    rw [← maximumIndepSet_card_eq_indepNum S hSmax, ← hS'_card]
    exact hS'_ind.card_le_indepNum
  exact le_antisymm hle hge

end WellCovered

/-! ### 3. Shedding Vertices, Differential, and Vertex Deletion -/

section Shedding

variable {V : Type*}

/-- A vertex `v` is a *shedding vertex* of `G` if for every independent set `S` of `G_v`, there
exists a neighbor $u \in N_G(v)$ such that $S \cup \{u\}$ is independent in `G`. -/
def IsShedding (G : SimpleGraph V) (v : V) : Prop :=
  ∀ S : Set V, S ⊆ (G.closedNeighborSet v)ᶜ → G.IsIndepSet S →
    ∃ u ∈ G.neighborSet v, G.IsIndepSet (insert u S)

theorem isShedding_iff (G : SimpleGraph V) (v : V) :
    G.IsShedding v ↔
      ∀ S : Set V, S ⊆ (G.closedNeighborSet v)ᶜ → G.IsIndepSet S →
        ∃ u ∈ G.neighborSet v, G.IsIndepSet (insert u S) :=
  Iff.rfl

/-- The set of shedding vertices of `G`. -/
def sheddingSet (G : SimpleGraph V) : Set V :=
  {v | G.IsShedding v}

/-- Definitional unfolding of `SimpleGraph.sheddingSet`. -/
theorem sheddingSet_def (G : SimpleGraph V) : G.sheddingSet = {v | G.IsShedding v} := rfl

/-- Membership characterization for `SimpleGraph.sheddingSet`. -/
@[simp, grind =]
theorem mem_sheddingSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.sheddingSet ↔ G.IsShedding v :=
  Iff.rfl

/-- The *differential* $\partial(A) = |N_G(A) \setminus A| - |A|$ of a vertex finset `A`. -/
noncomputable def differential [Finite V] (G : SimpleGraph V) (A : Finset V) : ℤ :=
  ((G.openNeighborFinset A).card : ℤ) - (A.card : ℤ)

/-- Definitional unfolding of `SimpleGraph.differential`. -/
theorem differential_def [Finite V] (G : SimpleGraph V) (A : Finset V) :
    G.differential A = ((G.openNeighborFinset A).card : ℤ) - (A.card : ℤ) :=
  rfl

/-- **Shedding characterization of vertex deletion**: Let `G` be a well-covered finite graph and
`v` a non-isolated vertex. Then `G - v` is well-covered if and only if `v` is a shedding vertex. -/
theorem isWellCovered_deleteVertex_iff [Finite V] {G : SimpleGraph V} (hwc : G.IsWellCovered)
    {v : V} (hv : ¬ G.IsIsolated v) :
    (G.deleteVertex v).IsWellCovered ↔ G.IsShedding v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hα_eq : (G.deleteVertex v).indepNum = G.indepNum := hwc.indepNum_deleteVertex_eq hv
  constructor
  · intro hwc_del S hS_sub hS_ind
    let S_fin : Finset V := S.toFinset
    have hS_fin_ind : G.IsIndepSet (S_fin : Set V) := by simpa [S_fin] using hS_ind
    let S_del : Finset {x : V // x ≠ v} := S_fin.subtype (fun x ↦ x ≠ v)
    have hS_del_ind : (G.deleteVertex v).IsIndepSet (S_del : Set {x : V // x ≠ v}) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact hS_fin_ind ha hb (fun h ↦ hab (Subtype.ext h))
    obtain ⟨I, hImax, hS_del_sub⟩ :=
      (isWellCovered_iff_forall_exists_isMaximumIndepSet (G.deleteVertex v)).mp hwc_del
        S_del hS_del_ind
    have hIcard : I.card = G.indepNum := by
      rw [maximumIndepSet_card_eq_indepNum I hImax, hα_eq]
    let I_G : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_G_ind : G.IsIndepSet (I_G : Set V) := by
      intro a ha b hb hab
      simp only [I_G, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨w, hw, rfl⟩
      exact hImax.isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
    have hv_not_IG : v ∉ I_G := by
      simp only [I_G, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro u _ huv
      exact u.2 huv
    by_cases hdom : ∃ u ∈ I_G, G.Adj v u
    · obtain ⟨u, huIG, hvu⟩ := hdom
      refine ⟨u, hvu, fun a ha b hb hab ↦ ?_⟩
      have hS_sub_IG : S ⊆ (I_G : Set V) := by
        intro z hz
        have hz_fin : z ∈ S_fin := Set.mem_toFinset.mpr hz
        have hzv : z ≠ v := fun h ↦ hS_sub hz (h ▸ Or.inl rfl)
        have hz_del : (⟨z, hzv⟩ : {x : V // x ≠ v}) ∈ S_del :=
          Finset.mem_subtype.mpr hz_fin
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨z, hzv⟩, hS_del_sub hz_del, rfl⟩)
      have ha' : a ∈ (I_G : Set V) := by
        rcases ha with rfl | haS
        · exact huIG
        · exact hS_sub_IG haS
      have hb' : b ∈ (I_G : Set V) := by
        rcases hb with rfl | hbS
        · exact huIG
        · exact hS_sub_IG hbS
      exact hI_G_ind ha' hb' hab
    · push Not at hdom
      have hins_ind : G.IsIndepSet ((insert v I_G : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hdom b hb
        · exact fun h ↦ hdom a ha h.symm
        · exact hI_G_ind ha hb hab
      have hle := hins_ind.card_le_indepNum
      rw [Finset.card_insert_of_notMem hv_not_IG, Finset.card_map, hIcard] at hle
      omega
  · intro hshed
    rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
    intro I hImax
    rw [hα_eq]
    let I_G : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
    have hv_not_IG : v ∉ I_G := by
      simp only [I_G, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro u _ huv
      exact u.2 huv
    have hI_G_max : Maximal G.IsIndepSet (I_G : Set V) := by
      rw [maximal_isIndepSet_finset_iff] at hImax ⊢
      refine ⟨fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
      · simp only [I_G, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨w, hw, rfl⟩
        exact hImax.1 hu hw (fun h ↦ hab (congrArg Subtype.val h))
      · by_cases hxv : x = v
        · subst hxv
          by_contra hno
          push Not at hno
          have hsub : (I_G : Set V) ⊆ (G.closedNeighborSet x)ᶜ := by
            intro z hz
            simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
            exact ⟨fun h ↦ hv_not_IG (h ▸ hz), fun h ↦ hno z hz h.symm⟩
          have hind : G.IsIndepSet (I_G : Set V) := by
            intro a ha b hb hab
            simp only [I_G, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
              Finset.mem_coe] at ha hb
            rcases ha with ⟨u, hu, rfl⟩
            rcases hb with ⟨w, hw, rfl⟩
            exact hImax.1 hu hw (fun h ↦ hab (congrArg Subtype.val h))
          obtain ⟨u, hvu, hu_ind⟩ := hshed (I_G : Set V) hsub hind
          have huv : u ≠ x := (G.ne_of_adj hvu).symm
          have hu_not_I : (⟨u, huv⟩ : {z : V // z ≠ x}) ∉ I := by
            intro huI
            have huIG : u ∈ (I_G : Set V) :=
              Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨u, huv⟩, huI, rfl⟩)
            exact hno u huIG hvu.symm
          obtain ⟨y, hyI, hyu⟩ := hImax.2 ⟨u, huv⟩ hu_not_I
          have hyIG : y.1 ∈ (I_G : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hyI, rfl⟩)
          exact hu_ind (Set.mem_insert_of_mem _ hyIG) (Set.mem_insert u _)
            (fun h ↦ (G.ne_of_adj hyu) h) hyu
        · have hxI : (⟨x, hxv⟩ : {z : V // z ≠ v}) ∉ I :=
            fun h ↦ hx (Finset.mem_map.mpr ⟨⟨x, hxv⟩, h, rfl⟩)
          obtain ⟨y, hyI, hyx⟩ := hImax.2 ⟨x, hxv⟩ hxI
          exact ⟨y.1, Finset.mem_map.mpr ⟨y, hyI, rfl⟩, hyx⟩
    have hc := (isWellCovered_iff_forall_finset_card_eq_indepNum G).mp hwc I_G hI_G_max
    rwa [Finset.card_map] at hc

/-- Equivalent form of `isWellCovered_deleteVertex_iff` in terms of `N_G(v) \ N_G(S)`. -/
theorem isWellCovered_deleteVertex_iff_nonempty_sdiff [Finite V] {G : SimpleGraph V}
    (hwc : G.IsWellCovered) {v : V} (hv : ¬ G.IsIsolated v) :
    (G.deleteVertex v).IsWellCovered ↔
      ∀ S : Finset V, (S : Set V) ⊆ (G.closedNeighborSet v)ᶜ → G.IsIndepSet (S : Set V) →
        ((G.neighborSet v \ G.openNeighborSet (S : Set V))).Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isWellCovered_deleteVertex_iff hwc hv]
  constructor
  · intro hshed S hS_sub hS_ind
    obtain ⟨u, hvu, hu_ind⟩ := hshed (S : Set V) hS_sub hS_ind
    refine ⟨u, hvu, ?_⟩
    rw [mem_openNeighborSet_iff]
    rintro ⟨-, w, hwS, hwu⟩
    have huw : u ≠ w := G.ne_of_adj hwu.symm
    exact hu_ind (Set.mem_insert u _) (Set.mem_insert_of_mem _ hwS) huw hwu.symm
  · intro h S hS_sub hS_ind
    let S_fin : Finset V := S.toFinset
    have hS_fin_sub : (S_fin : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
      simpa [S_fin] using hS_sub
    have hS_fin_ind : G.IsIndepSet (S_fin : Set V) := by
      simpa [S_fin] using hS_ind
    obtain ⟨u, hvu, hu_not⟩ := h S_fin hS_fin_sub hS_fin_ind
    rw [mem_openNeighborSet_iff] at hu_not
    refine ⟨u, hvu, fun a ha b hb hab ↦ ?_⟩
    simp only [Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    · exact (hab rfl).elim
    · have hbS' : b ∈ S_fin := Set.mem_toFinset.mpr hbS
      exact fun hadj ↦ hu_not
        ⟨fun haS' ↦ hS_sub (Set.mem_toFinset.mp haS') (Or.inr hvu), b, hbS', hadj.symm⟩
    · have haS' : a ∈ S_fin := Set.mem_toFinset.mpr haS
      exact fun hadj ↦ hu_not
        ⟨fun hbS' ↦ hS_sub (Set.mem_toFinset.mp hbS') (Or.inr hvu), a, haS', hadj⟩
    · exact hS_ind haS hbS hab

/-! ### 4. Positive Witness -/

/-- Positive witness: every vertex of a complete graph on at least two vertices is shedding. -/
theorem isShedding_completeGraph [Nontrivial V] (v : V) : (completeGraph V).IsShedding v := by
  intro S hS_sub _
  obtain ⟨u, huv⟩ := exists_ne v
  have hS_empty : S = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxS
    have hnot := hS_sub hxS
    rw [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hnot
    by_cases hxv : x = v
    · exact hnot.1 hxv
    · exact hnot.2 (Ne.symm hxv)
  subst hS_empty
  exact ⟨u, huv.symm, by simp⟩

end Shedding

end SimpleGraph
