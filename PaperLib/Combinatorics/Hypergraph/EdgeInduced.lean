module

public import PaperLib.Combinatorics.Hypergraph.EdgeCover
public import PaperLib.Combinatorics.Hypergraph.Girth
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sperner Hypergraphs, Edge-Induced Subhypergraphs, Edge Covers, and Generating Series

Sperner (clutter) hypergraphs (`Hypergraph.IsSperner`), isolated-free hypergraphs
(`Hypergraph.HasNoIsolated`), edge-induced subhypergraphs `Hypergraph.edgeInduce`
(`Hypergraph.edgeInducedSubs`), hypergraph edge covers (`Hypergraph.IsEdgeCover`,
`Hypergraph.edgeCovers`) and their canonical bijection onto spanning edge-induced subhypergraphs
together with inclusion–exclusion counting, and the general multivariate edge-induced counting
series `Hypergraph.edgeInducedSeries` on arbitrary (possibly infinite) vertex types `V` along with
its locally finite weighted univariate specialization `Hypergraph.weightedEdgeInducedSeries`.

## Main declarations

- `Hypergraph.IsSperner`, `Hypergraph.isSperner_def`, `Hypergraph.isSperner_iff`,
  `Hypergraph.IsSperner.not_ssubset`, `Hypergraph.IsSperner.eq_of_subset`,
  `Hypergraph.IsSubhypergraph.isSperner`, `Hypergraph.IsUniform.isSperner`,
  `Hypergraph.IsSperner.hasNonemptyEdges_of_exists_nonempty`,
  `Hypergraph.IsSperner.hasNonemptyEdges_of_nontrivial`: Sperner (clutter) hypergraphs.
- `Hypergraph.HasNoIsolated`, `Hypergraph.hasNoIsolated_def`,
  `Hypergraph.hasNoIsolated_iff_forall_not_isIsolated`,
  `Hypergraph.hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet`,
  `Hypergraph.HasNoIsolated.edgeInduce_edgeSet_self`, `Hypergraph.instHasNoIsolatedEdgeInduce`:
  hypergraphs without isolated vertices (`⋃₀ E(H) = V(H)`).
- `Hypergraph.edgeInduce_empty`, `Hypergraph.edgeInduce_eq_bot_iff`,
  `Hypergraph.edgeInduce_eq_edgeInduce_iff`, `Hypergraph.edgeInduce_injOn_powerset_edgeSet`,
  `Hypergraph.edgeInducedSubs`, `Hypergraph.mem_edgeInducedSubs_iff`,
  `Hypergraph.card_edgeInducedSubs`: algebraic laws and `2 ^ H.size` edge-induced subhypergraphs.
- `Hypergraph.isEdgeCover_iff_edgeInduce_vertexSet_eq`,
  `Hypergraph.isEdgeCover_edgeSet_iff_hasNoIsolated`, `Hypergraph.edgeCovers`,
  `Hypergraph.edgeCoversEquivSpanningEdgeInduced`,
  `Hypergraph.card_edgeCovers_eq_card_filter_edgeInducedSubs`,
  `Hypergraph.card_edgeCovers_eq_alternating_sum`: edge covers, bijection, inclusion–exclusion.
- `Hypergraph.finiteEdgesOn`, `Hypergraph.spanningEdgeFamilies`,
  `Hypergraph.spanningEdgeFamiliesEquivFiniteEdgeInduce`,
  `Hypergraph.mem_spanningEdgeFamilies_induce_iff`: arbitrary-`V` finite edge-induced bridge.
- `Hypergraph.edgeInducedSeries`, `Hypergraph.edgeInducedPolySeries`,
  `Hypergraph.map_evalRingHom_edgeInducedPolySeries`, `Hypergraph.coeff_edgeInducedSeries`,
  `Hypergraph.edgeInducedSeries_eq_sum_powerset_of_fintype`,
  `Hypergraph.weightedEdgeInducedSeries`, `Hypergraph.coeff_weightedEdgeInducedSeries`:
  multivariable edge-induced counting series `S_H(v, y)` and weighted `q`-series.
- `Hypergraph.exists_isSperner_witness`, `Hypergraph.exists_not_isSperner_witness`,
  `Hypergraph.exists_hasNoIsolated_witness`, `Hypergraph.exists_not_hasNoIsolated_witness`,
  `Hypergraph.exists_isEdgeCover_witness`, `Hypergraph.exists_not_isEdgeCover_witness`:
  `[Nontrivial V]` positive and negative witnesses.
-/

@[expose] public section

open scoped Finset Polynomial PowerSeries

namespace Hypergraph

section Sperner

variable {V : Type*}

/-- A hypergraph `H` is *Sperner* (or a *clutter*) if `E(H)` is an inclusion antichain. -/
class IsSperner (H : Hypergraph V) : Prop where
  isAntichain_edgeSet : IsAntichain (· ⊆ ·) E(H)

/-- Definitional unfolding of `Hypergraph.IsSperner`. -/
lemma isSperner_def (H : Hypergraph V) : H.IsSperner ↔ IsAntichain (· ⊆ ·) E(H) :=
  ⟨fun h ↦ h.isAntichain_edgeSet, fun h ↦ ⟨h⟩⟩

/-- Pairwise non-containment characterization of `Hypergraph.IsSperner`. -/
@[simp, grind =]
theorem isSperner_iff {H : Hypergraph V} :
    H.IsSperner ↔ ∀ ⦃e₁⦄, e₁ ∈ E(H) → ∀ ⦃e₂⦄, e₂ ∈ E(H) → e₁ ≠ e₂ → ¬ e₁ ⊆ e₂ :=
  isSperner_def H

/-- In a Sperner hypergraph, no hyperedge is a strict subset of another hyperedge. -/
theorem IsSperner.not_ssubset {H : Hypergraph V} [hS : H.IsSperner] {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) : ¬ e₁ ⊂ e₂ :=
  fun hss ↦ hS.isAntichain_edgeSet he₁ he₂ hss.ne hss.subset

/-- If two hyperedges of a Sperner hypergraph satisfy `e₁ ⊆ e₂`, then `e₁ = e₂`. -/
theorem IsSperner.eq_of_subset {H : Hypergraph V} [hS : H.IsSperner] {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hsub : e₁ ⊆ e₂) : e₁ = e₂ :=
  hS.isAntichain_edgeSet.eq he₁ he₂ hsub

/-- The empty hypergraph `⊥` is Sperner. -/
instance instIsSpernerBot : (⊥ : Hypergraph V).IsSperner := ⟨by simp [IsAntichain]⟩

/-- Every edgeless hypergraph `trivialOn s` is Sperner. -/
theorem trivialOn_isSperner (s : Set V) : (trivialOn s).IsSperner := ⟨by simp [IsAntichain]⟩

/-- Any subhypergraph of a Sperner hypergraph is Sperner. -/
theorem IsSubhypergraph.isSperner {H' H : Hypergraph V} (hsub : H'.IsSubhypergraph H)
    [hS : H.IsSperner] : H'.IsSperner := ⟨hS.isAntichain_edgeSet.subset hsub.2⟩

/-- Every edge-induced subhypergraph of a Sperner hypergraph is Sperner. -/
instance instIsSpernerEdgeInduce {H : Hypergraph V} [H.IsSperner] (F : Set (Set V)) :
    (H.edgeInduce F).IsSperner := (H.isSubhypergraph_edgeInduce F).isSperner

/-- Every vertex-induced subhypergraph of a Sperner hypergraph is Sperner. -/
instance instIsSpernerInduce {H : Hypergraph V} [H.IsSperner] (X : Set V) :
    (H.induce X).IsSperner := (H.isSubhypergraph_induce X).isSperner

/-- Every spanning subhypergraph of a Sperner hypergraph is Sperner. -/
instance instIsSpernerSpanningSub {H : Hypergraph V} [H.IsSperner] (S : Set (Set V)) :
    (H.spanningSub S).IsSperner := (H.isSubhypergraph_spanningSub S).isSperner

/-- Every `r`-uniform hypergraph is Sperner. -/
theorem IsUniform.isSperner {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) : H.IsSperner :=
  ⟨fun _ he₁ _ he₂ hne hsub ↦ hne <| Set.eq_of_subset_of_ncard_le hsub
    ((hu.ncard_eq he₂).trans_le (hu.ncard_eq he₁).symm.le) (hu.finite_of_mem he₂)⟩

/-- If a Sperner hypergraph contains at least one nonempty hyperedge, then `H.HasNonemptyEdges`. -/
theorem IsSperner.hasNonemptyEdges_of_exists_nonempty {H : Hypergraph V} [H.IsSperner]
    (hne : ∃ e ∈ E(H), e.Nonempty) : H.HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff_empty_notMem]
  exact fun hemp ↦ let ⟨e, he, hnon⟩ := hne
    hnon.ne_empty (IsSperner.eq_of_subset hemp he (Set.empty_subset e)).symm

/-- If a Sperner hypergraph has `E(H).Nontrivial`, then every hyperedge of `H` is nonempty. -/
theorem IsSperner.hasNonemptyEdges_of_nontrivial {H : Hypergraph V} [H.IsSperner]
    (hE : E(H).Nontrivial) : H.HasNonemptyEdges := by
  rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
  by_cases h₁ : e₁.Nonempty
  · exact IsSperner.hasNonemptyEdges_of_exists_nonempty ⟨e₁, he₁, h₁⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h₁
    exact IsSperner.hasNonemptyEdges_of_exists_nonempty
      ⟨e₂, he₂, Set.nonempty_iff_ne_empty.mpr fun h₂ ↦ hne (h₁.trans h₂.symm)⟩

end Sperner

section HasNoIsolated

variable {V : Type*}

/-- A hypergraph `H` *has no isolated vertices* if every `x ∈ V(H)` belongs to some `e ∈ E(H)`. -/
class HasNoIsolated (H : Hypergraph V) : Prop where
  forall_not_isIsolated : ∀ x ∈ V(H), ¬ H.IsIsolated x

/-- Definitional unfolding of `Hypergraph.HasNoIsolated`. -/
lemma hasNoIsolated_def (H : Hypergraph V) : H.HasNoIsolated ↔ ∀ x ∈ V(H), ¬ H.IsIsolated x :=
  ⟨fun h ↦ h.forall_not_isIsolated, fun h ↦ ⟨h⟩⟩

/-- Pointwise non-isolation characterization of `Hypergraph.HasNoIsolated`. -/
@[simp, grind =]
theorem hasNoIsolated_iff_forall_not_isIsolated {H : Hypergraph V} :
    H.HasNoIsolated ↔ ∀ x ∈ V(H), ¬ H.IsIsolated x := hasNoIsolated_def H

/-- A hypergraph `H` has no isolated vertices if and only if `⋃₀ E(H) = V(H)`. -/
theorem hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet {H : Hypergraph V} :
    H.HasNoIsolated ↔ ⋃₀ E(H) = V(H) :=
  (hasNoIsolated_def H).trans H.sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.symm

/-- In a hypergraph with no isolated vertices, `⋃₀ E(H) = V(H)`. -/
theorem HasNoIsolated.sUnion_edgeSet_eq_vertexSet (H : Hypergraph V) [hI : H.HasNoIsolated] :
    ⋃₀ E(H) = V(H) := hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet.mp hI

/-- Every vertex `x ∈ V(H)` of an isolated-free hypergraph belongs to some hyperedge `e ∈ E(H)`. -/
theorem HasNoIsolated.exists_mem_edgeSet {H : Hypergraph V} [H.HasNoIsolated] {x : V}
    (hx : x ∈ V(H)) : ∃ e ∈ E(H), x ∈ e :=
  Set.mem_sUnion.mp (HasNoIsolated.sUnion_edgeSet_eq_vertexSet H ▸ hx)

/-- The empty hypergraph `⊥` has no isolated vertices. -/
instance instHasNoIsolatedBot : (⊥ : Hypergraph V).HasNoIsolated := ⟨by simp⟩

/-- An edgeless hypergraph `trivialOn s` has no isolated vertices if and only if `s = ∅`. -/
theorem trivialOn_hasNoIsolated_iff {s : Set V} : (trivialOn s).HasNoIsolated ↔ s = ∅ := by
  rw [hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]; simp [eq_comm]

/-- Every edge-induced subhypergraph `H.edgeInduce F` has no isolated vertices. -/
instance instHasNoIsolatedEdgeInduce (H : Hypergraph V) (F : Set (Set V)) :
    (H.edgeInduce F).HasNoIsolated :=
  hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet.mpr (H.sUnion_edgeSet_edgeInduce F)

/-- If `H` has no isolated vertices, then `H.edgeInduce E(H) = H`. -/
@[simp]
theorem HasNoIsolated.edgeInduce_edgeSet_self (H : Hypergraph V) [H.HasNoIsolated] :
    H.edgeInduce E(H) = H := H.edgeInduce_edgeSet_self (HasNoIsolated.sUnion_edgeSet_eq_vertexSet H)

/-- A hypergraph `H` equals `H.edgeInduce E(H)` if and only if `H` has no isolated vertices. -/
theorem edgeInduce_edgeSet_eq_self_iff {H : Hypergraph V} :
    H.edgeInduce E(H) = H ↔ H.HasNoIsolated := by
  rw [hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]
  exact ⟨fun h ↦ by simpa using congrArg Hypergraph.vertexSet h, H.edgeInduce_edgeSet_self⟩

end HasNoIsolated

section EdgeInducedSubhypergraphs

variable {V : Type*}

/-- Edge-inducing by the empty hyperedge family yields `⊥`. -/
@[simp]
theorem edgeInduce_empty (H : Hypergraph V) : H.edgeInduce ∅ = ⊥ := by ext <;> simp

/-- Edge-inducing on `⊥` by any family yields `⊥`. -/
@[simp]
theorem bot_edgeInduce (F : Set (Set V)) : (⊥ : Hypergraph V).edgeInduce F = ⊥ := by ext <;> simp

/-- Edge-inducing on `trivialOn s` by any family yields `⊥`. -/
@[simp]
theorem trivialOn_edgeInduce (s : Set V) (F : Set (Set V)) :
    (trivialOn s).edgeInduce F = ⊥ := by ext <;> simp

/-- Edge-inducing by `Set.univ` equals `H.edgeInduce E(H)`. -/
@[simp]
theorem edgeInduce_univ (H : Hypergraph V) : H.edgeInduce Set.univ = H.edgeInduce E(H) := by
  ext <;> simp

/-- Intersecting `F` with `E(H)` leaves `H.edgeInduce F` unchanged. -/
@[simp]
theorem edgeInduce_inter_edgeSet (H : Hypergraph V) (F : Set (Set V)) :
    H.edgeInduce (F ∩ E(H)) = H.edgeInduce F := by ext <;> simp

/-- `H.edgeInduce F = ⊥` if and only if `F ∩ E(H) = ∅`. -/
theorem edgeInduce_eq_bot_iff {H : Hypergraph V} {F : Set (Set V)} :
    H.edgeInduce F = ⊥ ↔ F ∩ E(H) = ∅ :=
  ⟨fun h ↦ by simpa using congrArg Hypergraph.edgeSet h, fun h ↦ by ext <;> simp [h]⟩

/-- When `H.HasNonemptyEdges`, `V(H.edgeInduce F) = ∅` if and only if `F ∩ E(H) = ∅`. -/
theorem edgeInduce_vertexSet_eq_empty_iff_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {F : Set (Set V)} :
    V(H.edgeInduce F) = ∅ ↔ F ∩ E(H) = ∅ := by
  rw [edgeInduce_vertexSet, Set.sUnion_eq_empty]
  exact ⟨fun hall ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
    (hne e he.2).ne_empty (hall e he), fun hemp e he ↦ False.elim (by simp [hemp] at he)⟩

/-- Monotonicity of `edgeInduce`. -/
theorem edgeInduce_mono (H : Hypergraph V) {F₁ F₂ : Set (Set V)} (h : F₁ ⊆ F₂) :
    (H.edgeInduce F₁).IsSubhypergraph (H.edgeInduce F₂) :=
  ⟨Set.sUnion_mono (Set.inter_subset_inter_left E(H) h), Set.inter_subset_inter_left E(H) h⟩

/-- Two edge-induced subhypergraphs of `H` are equal iff their intersections with `E(H)` agree. -/
theorem edgeInduce_eq_edgeInduce_iff {H : Hypergraph V} {F₁ F₂ : Set (Set V)} :
    H.edgeInduce F₁ = H.edgeInduce F₂ ↔ F₁ ∩ E(H) = F₂ ∩ E(H) :=
  ⟨fun h ↦ by simpa using congrArg Hypergraph.edgeSet h, fun h ↦ by
    rw [← H.edgeInduce_inter_edgeSet F₁, ← H.edgeInduce_inter_edgeSet F₂, h]⟩

/-- `H.edgeInduce` is injective on subfamilies `F ⊆ E(H)`. -/
theorem edgeInduce_injOn_powerset_edgeSet (H : Hypergraph V) :
    Set.InjOn H.edgeInduce (𝒫 E(H)) := fun _ hF₁ _ hF₂ heq ↦ by
  have hint := edgeInduce_eq_edgeInduce_iff.mp heq
  rwa [Set.inter_eq_self_of_subset_left hF₁, Set.inter_eq_self_of_subset_left hF₂] at hint

/-- Every subhypergraph of a linear hypergraph is linear. -/
theorem IsSubhypergraph.isLinear {H' H : Hypergraph V} (hsub : H'.IsSubhypergraph H)
    (hlin : H.IsLinear) : H'.IsLinear := by
  rw [isLinear_def]
  exact fun _ he₁ _ he₂ hne ↦ hlin.inter_subsingleton (hsub.2 he₁) (hsub.2 he₂) hne

/-- Every edge-induced subhypergraph of a linear hypergraph is linear. -/
theorem IsLinear.edgeInduce {H : Hypergraph V} (hlin : H.IsLinear) (F : Set (Set V)) :
    (H.edgeInduce F).IsLinear := (H.isSubhypergraph_edgeInduce F).isLinear hlin

/-- On a `Fintype` vertex type `V`, the finite collection of all edge-induced subhypergraphs of
`H`. -/
noncomputable def edgeInducedSubs [Fintype V] (H : Hypergraph V) : Finset (Hypergraph V) :=
  @Finset.image (Finset (Set V)) (Hypergraph V) (Classical.decEq _)
    (fun F ↦ H.edgeInduce (F : Set (Set V))) (Set.toFinite E(H)).toFinset.powerset

/-- Definitional unfolding of `Hypergraph.edgeInducedSubs`. -/
lemma edgeInducedSubs_def [Fintype V] (H : Hypergraph V) :
    H.edgeInducedSubs =
      @Finset.image (Finset (Set V)) (Hypergraph V) (Classical.decEq _)
        (fun F ↦ H.edgeInduce (F : Set (Set V))) (Set.toFinite E(H)).toFinset.powerset := rfl

/-- Membership characterization for `Hypergraph.edgeInducedSubs`. -/
@[simp, grind =]
theorem mem_edgeInducedSubs_iff [Fintype V] {H H' : Hypergraph V} :
    H' ∈ H.edgeInducedSubs ↔ ∃ F ⊆ E(H), H.edgeInduce F = H' := by
  rw [edgeInducedSubs_def, @Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨fun ⟨F, hF, h⟩ ↦ ⟨(F : Set (Set V)), fun _ he ↦
      (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hF he), h⟩,
    fun ⟨F, hF, h⟩ ↦ ⟨(Set.toFinite F).toFinset, Finset.mem_powerset.mpr fun _ he ↦
      (Set.Finite.mem_toFinset _).mpr (hF ((Set.Finite.mem_toFinset _).mp he)), by simpa using h⟩⟩

/-- `H' ∈ H.edgeInducedSubs` iff `H' = H.edgeInduce F` for some `F : Set (Set V)`. -/
theorem mem_edgeInducedSubs_iff_exists_edgeInduce [Fintype V] {H H' : Hypergraph V} :
    H' ∈ H.edgeInducedSubs ↔ ∃ F : Set (Set V), H.edgeInduce F = H' := by
  rw [mem_edgeInducedSubs_iff]
  exact ⟨fun ⟨F, _, hF⟩ ↦ ⟨F, hF⟩,
    fun ⟨F, hF⟩ ↦ ⟨F ∩ E(H), Set.inter_subset_right, (H.edgeInduce_inter_edgeSet F).trans hF⟩⟩

/-- Intrinsic characterization of `H.edgeInducedSubs`: `E(H') ⊆ E(H)` and `H'.HasNoIsolated`. -/
theorem mem_edgeInducedSubs_iff_subset_edgeSet_and_hasNoIsolated [Fintype V]
    {H H' : Hypergraph V} :
    H' ∈ H.edgeInducedSubs ↔ E(H') ⊆ E(H) ∧ H'.HasNoIsolated := by
  rw [mem_edgeInducedSubs_iff]
  refine ⟨?_, fun ⟨hsub, _⟩ ↦ ⟨E(H'), hsub, ?_⟩⟩
  · rintro ⟨_, _, rfl⟩; exact ⟨by simp, inferInstance⟩
  · have h1 := H.edgeInduce_eq_of_subset hsub
    exact Hypergraph.ext (h1.1.trans (HasNoIsolated.sUnion_edgeSet_eq_vertexSet H')) h1.2

/-- The number of edge-induced subhypergraphs of `H` on a `Fintype` vertex type is `2 ^ H.size`. -/
theorem card_edgeInducedSubs [Fintype V] (H : Hypergraph V) :
    H.edgeInducedSubs.card = 2 ^ H.size := by
  classical
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  have hinj : Set.InjOn (fun F : Finset (Set V) ↦ H.edgeInduce (F : Set (Set V)))
      (E₀.powerset : Set (Finset (Set V))) := fun F₁ hF₁ F₂ hF₂ hEq ↦ Finset.coe_injective <|
    H.edgeInduce_injOn_powerset_edgeSet
      (fun _ he ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hF₁ he))
      (fun _ he ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hF₂ he)) hEq
  change (E₀.powerset.image (fun F : Finset (Set V) ↦ H.edgeInduce (F : Set (Set V)))).card =
    2 ^ H.size
  rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, size_def,
    Set.ncard_eq_toFinset_card E(H) (Set.toFinite E(H))]

end EdgeInducedSubhypergraphs

section EdgeCoversAndBijection

variable {V : Type*}

/-- The union of all hyperedges in an edge cover `F` of `H` equals `V(H)`. -/
theorem IsEdgeCover.sUnion_eq_vertexSet {H : Hypergraph V} {F : Set (Set V)}
    (hF : H.IsEdgeCover F) : ⋃₀ F = V(H) := hF.2

/-- `F` is an edge cover of `H` iff `F ⊆ E(H)` and `V(H.edgeInduce F) = V(H)`. -/
theorem isEdgeCover_iff_edgeInduce_vertexSet_eq {H : Hypergraph V} {F : Set (Set V)} :
    H.IsEdgeCover F ↔ F ⊆ E(H) ∧ V(H.edgeInduce F) = V(H) :=
  and_congr_right fun hF ↦ by rw [(H.edgeInduce_eq_of_subset hF).1]

/-- `H.edgeInduce F = H.spanningSub F` iff `⋃₀ (F ∩ E(H)) = V(H)`. -/
theorem edgeInduce_eq_spanningSub_iff {H : Hypergraph V} {F : Set (Set V)} :
    H.edgeInduce F = H.spanningSub F ↔ ⋃₀ (F ∩ E(H)) = V(H) := by simp [Hypergraph.ext_iff]

/-- If `F` is an edge cover of `H`, then `H.edgeInduce F = H.spanningSub F`. -/
theorem IsEdgeCover.edgeInduce_eq_spanningSub {H : Hypergraph V} {F : Set (Set V)}
    (hF : H.IsEdgeCover F) : H.edgeInduce F = H.spanningSub F := by
  rw [edgeInduce_eq_spanningSub_iff, Set.inter_eq_self_of_subset_left hF.1, hF.2]

/-- `E(H)` is an edge cover of `H` iff `H.HasNoIsolated`. -/
theorem isEdgeCover_edgeSet_iff_hasNoIsolated {H : Hypergraph V} :
    H.IsEdgeCover E(H) ↔ H.HasNoIsolated := by
  rw [isEdgeCover_iff, hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]
  exact and_iff_right Set.Subset.rfl

/-- `H` admits an edge cover iff `H.HasNoIsolated`. -/
theorem exists_isEdgeCover_iff_hasNoIsolated {H : Hypergraph V} :
    (∃ F, H.IsEdgeCover F) ↔ H.HasNoIsolated :=
  ⟨fun ⟨_, hF⟩ ↦ isEdgeCover_edgeSet_iff_hasNoIsolated.mp (hF.mono hF.1 Set.Subset.rfl),
    fun hI ↦ ⟨E(H), isEdgeCover_edgeSet_iff_hasNoIsolated.mpr hI⟩⟩

/-- `∅` is an edge cover of `H` iff `V(H) = ∅`. -/
theorem isEdgeCover_empty_iff_vertexSet_eq_empty {H : Hypergraph V} :
    H.IsEdgeCover ∅ ↔ V(H) = ∅ := by simp [isEdgeCover_iff, eq_comm (a := (∅ : Set V))]

/-- When `H.HasNonemptyEdges`, `∅` is an edge cover of `H` iff `H = ⊥`. -/
theorem isEdgeCover_empty_iff_eq_bot_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) : H.IsEdgeCover ∅ ↔ H = ⊥ := by
  rw [isEdgeCover_empty_iff_vertexSet_eq_empty]
  exact ⟨fun hV ↦ Hypergraph.ext hV (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
    (hne e he).ne_empty (Set.eq_empty_of_subset (H.subset_vertexSet_of_mem_edgeSet he) hV)),
    fun h ↦ by simp [h]⟩

/-- On a `Fintype` vertex type `V`, the finite collection of all edge covers of `H`. -/
noncomputable def edgeCovers [Fintype V] (H : Hypergraph V) : Finset (Finset (Set V)) :=
  @Finset.filter (Finset (Set V)) (fun F ↦ H.IsEdgeCover (F : Set (Set V)))
    (Classical.decPred _) (Set.toFinite E(H)).toFinset.powerset

/-- Definitional unfolding of `Hypergraph.edgeCovers`. -/
lemma edgeCovers_def [Fintype V] (H : Hypergraph V) :
    H.edgeCovers =
      @Finset.filter (Finset (Set V)) (fun F ↦ H.IsEdgeCover (F : Set (Set V)))
        (Classical.decPred _) (Set.toFinite E(H)).toFinset.powerset := rfl

/-- Membership characterization for `Hypergraph.edgeCovers`. -/
@[simp, grind =]
theorem mem_edgeCovers_iff [Fintype V] {H : Hypergraph V} {F : Finset (Set V)} :
    F ∈ H.edgeCovers ↔ H.IsEdgeCover (F : Set (Set V)) := by
  rw [edgeCovers_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ he ↦ (Set.Finite.mem_toFinset _).mpr (h.1 he), h⟩⟩

/-- Canonical bijection (`Equiv`) between `H.edgeCovers` and spanning edge-induced subhypergraphs
of `H`. -/
noncomputable def edgeCoversEquivSpanningEdgeInduced [Fintype V] (H : Hypergraph V) :
    {F : Finset (Set V) // F ∈ H.edgeCovers} ≃
      {H' : Hypergraph V // H' ∈ H.edgeInducedSubs ∧ V(H') = V(H)} where
  toFun F := ⟨H.edgeInduce (F.1 : Set (Set V)),
    ⟨mem_edgeInducedSubs_iff.mpr
      ⟨(F.1 : Set (Set V)), (mem_edgeCovers_iff.mp F.2).subset_edgeSet, rfl⟩,
      (isEdgeCover_iff_edgeInduce_vertexSet_eq.mp (mem_edgeCovers_iff.mp F.2)).2⟩⟩
  invFun H' := ⟨(Set.toFinite E(H'.1)).toFinset, by
    obtain ⟨F, hF, hEq⟩ := mem_edgeInducedSubs_iff.mp H'.2.1
    have hcoe : ((Set.toFinite E(H'.1)).toFinset : Set (Set V)) = F := by
      rw [Set.Finite.coe_toFinset, ← hEq, (H.edgeInduce_eq_of_subset hF).2]
    exact mem_edgeCovers_iff.mpr <| hcoe.symm ▸
      isEdgeCover_iff_edgeInduce_vertexSet_eq.mpr ⟨hF, hEq ▸ H'.2.2⟩⟩
  left_inv F := Subtype.ext <| Finset.coe_injective <| by
    rw [Set.Finite.coe_toFinset,
      (H.edgeInduce_eq_of_subset (mem_edgeCovers_iff.mp F.2).subset_edgeSet).2]
  right_inv H' := by
    obtain ⟨F, hF, hEq⟩ := mem_edgeInducedSubs_iff.mp H'.2.1
    apply Subtype.ext; dsimp only
    rw [Set.Finite.coe_toFinset, ← hEq, (H.edgeInduce_eq_of_subset hF).2]

/-- Evaluating `edgeCoversEquivSpanningEdgeInduced` on `F` yields `H.edgeInduce ↑F`. -/
@[simp, grind =]
theorem edgeCoversEquivSpanningEdgeInduced_apply_coe [Fintype V] (H : Hypergraph V)
    (F : {F : Finset (Set V) // F ∈ H.edgeCovers}) :
    (edgeCoversEquivSpanningEdgeInduced H F : Hypergraph V) = H.edgeInduce (F.1 : Set (Set V)) :=
  rfl

/-- Inverse evaluation of `edgeCoversEquivSpanningEdgeInduced` recovers `(E(H')).toFinset`. -/
@[simp, grind =]
theorem edgeCoversEquivSpanningEdgeInduced_symm_apply_coe [Fintype V] (H : Hypergraph V)
    (H' : {H' : Hypergraph V // H' ∈ H.edgeInducedSubs ∧ V(H') = V(H)}) :
    ((edgeCoversEquivSpanningEdgeInduced H).symm H' : Finset (Set V)) =
      (Set.toFinite E(H'.1)).toFinset :=
  rfl

/-- `H.edgeCovers.card` equals the number of spanning edge-induced subhypergraphs of `H`. -/
theorem card_edgeCovers_eq_card_filter_edgeInducedSubs [Fintype V] (H : Hypergraph V)
    [DecidablePred (fun H' : Hypergraph V ↦ V(H') = V(H))] :
    H.edgeCovers.card = (H.edgeInducedSubs.filter (fun H' ↦ V(H') = V(H))).card := by
  refine Finset.card_nbij' (fun F ↦ H.edgeInduce (F : Set (Set V)))
    (fun H' ↦ (Set.toFinite E(H')).toFinset) ?_ ?_ ?_ ?_
  · intro F hF
    have hcov := mem_edgeCovers_iff.mp (Finset.mem_coe.mp hF)
    exact Finset.mem_coe.mpr <| Finset.mem_filter.mpr
      ⟨mem_edgeInducedSubs_iff.mpr ⟨(F : Set (Set V)), hcov.subset_edgeSet, rfl⟩,
        (isEdgeCover_iff_edgeInduce_vertexSet_eq.mp hcov).2⟩
  · intro H' hH'; dsimp only
    obtain ⟨hmem, hV⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH')
    obtain ⟨F, hF, rfl⟩ := mem_edgeInducedSubs_iff.mp hmem
    rw [Finset.mem_coe, mem_edgeCovers_iff, Set.Finite.coe_toFinset,
      (H.edgeInduce_eq_of_subset hF).2]
    exact isEdgeCover_iff_edgeInduce_vertexSet_eq.mpr ⟨hF, hV⟩
  · intro F hF; dsimp only; apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset,
      (H.edgeInduce_eq_of_subset (mem_edgeCovers_iff.mp (Finset.mem_coe.mp hF)).subset_edgeSet).2]
  · intro H' hH'; dsimp only
    obtain ⟨F, hF, rfl⟩ :=
      mem_edgeInducedSubs_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hH')).1
    rw [Set.Finite.coe_toFinset, (H.edgeInduce_eq_of_subset hF).2]

/-- **Inclusion–exclusion formula for the number of edge covers of a hypergraph.** -/
theorem card_edgeCovers_eq_alternating_sum [Fintype V] (H : Hypergraph V) :
    (H.edgeCovers.card : ℤ) =
      ∑ X ∈ (Set.toFinite V(H)).toFinset.powerset,
        (-1 : ℤ) ^ X.card *
          (2 : ℤ) ^ ((Set.toFinite {e ∈ E(H) | Disjoint e (X : Set V)}).toFinset.card) := by
  classical
  let V₀ : Finset V := (Set.toFinite V(H)).toFinset
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  let uncovered : Finset (Set V) → Finset V := fun F ↦ V₀.filter (fun v ↦ ∀ e ∈ F, v ∉ e)
  have hcov_iff : ∀ F ∈ E₀.powerset, F ∈ H.edgeCovers ↔ uncovered F = ∅ := fun F hFE ↦ by
    have hFsub : (F : Set (Set V)) ⊆ E(H) := fun _ he ↦
      (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hFE he)
    rw [mem_edgeCovers_iff, isEdgeCover_iff_forall_mem, and_iff_right hFsub,
      Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hall v hv
      obtain ⟨e, heF, hve⟩ := hall v ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hv).1)
      exact (Finset.mem_filter.mp hv).2 e heF hve
    · intro hno v hv
      by_contra! hmiss
      exact hno v (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv, hmiss⟩)
  have hX_iff : ∀ X ∈ V₀.powerset, ∀ F ∈ E₀.powerset,
      X ⊆ uncovered F ↔ F ⊆ E₀.filter (fun e ↦ Disjoint e (X : Set V)) := fun X hXV F hFE ↦
    ⟨fun hXsub e heF ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hFE heF,
        Set.disjoint_left.mpr fun _ hve hvX ↦ (Finset.mem_filter.mp (hXsub hvX)).2 e heF hve⟩,
      fun hFsub _ hvX ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hXV hvX, fun e heF hve ↦
        Set.disjoint_left.mp (Finset.mem_filter.mp (hFsub heF)).2 hve hvX⟩⟩
  have hcard_filter : ∀ X ∈ V₀.powerset,
      (E₀.powerset.filter (fun F ↦ X ⊆ uncovered F)).card =
        2 ^ ((Set.toFinite {e ∈ E(H) | Disjoint e (X : Set V)}).toFinset.card) := fun X hXV ↦ by
    have hfeq : E₀.powerset.filter (fun F ↦ X ⊆ uncovered F) =
        (E₀.filter (fun e ↦ Disjoint e (X : Set V))).powerset := by
      ext F; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hFE, hX⟩ ↦ (hX_iff X hXV F (Finset.mem_powerset.mpr hFE)).mp hX,
        fun hF ↦ ⟨hF.trans (Finset.filter_subset _ _),
          (hX_iff X hXV F (Finset.mem_powerset.mpr (hF.trans (Finset.filter_subset _ _)))).mpr
            hF⟩⟩
    have heqE : E₀.filter (fun e ↦ Disjoint e (X : Set V)) =
        (Set.toFinite {e ∈ E(H) | Disjoint e (X : Set V)}).toFinset := by ext e; simp [E₀]
    rw [hfeq, Finset.card_powerset, heqE]
  have hRHS :
      (∑ X ∈ V₀.powerset, (-1 : ℤ) ^ X.card *
        (2 : ℤ) ^ ((Set.toFinite {e ∈ E(H) | Disjoint e (X : Set V)}).toFinset.card)) =
      ∑ F ∈ E₀.powerset, ∑ X ∈ (uncovered F).powerset, (-1 : ℤ) ^ X.card := by
    calc
      (∑ X ∈ V₀.powerset, (-1 : ℤ) ^ X.card *
          (2 : ℤ) ^ ((Set.toFinite {e ∈ E(H) | Disjoint e (X : Set V)}).toFinset.card))
        = ∑ X ∈ V₀.powerset,
            (-1 : ℤ) ^ X.card * ((E₀.powerset.filter (fun F ↦ X ⊆ uncovered F)).card : ℤ) :=
          Finset.sum_congr rfl fun X hX ↦ by rw [hcard_filter X hX, Nat.cast_pow, Nat.cast_ofNat]
      _ = ∑ X ∈ V₀.powerset, ∑ F ∈ E₀.powerset,
            if X ⊆ uncovered F then (-1 : ℤ) ^ X.card else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
      _ = ∑ F ∈ E₀.powerset, ∑ X ∈ V₀.powerset,
            if X ⊆ uncovered F then (-1 : ℤ) ^ X.card else 0 := Finset.sum_comm
      _ = ∑ F ∈ E₀.powerset, ∑ X ∈ (uncovered F).powerset, (-1 : ℤ) ^ X.card :=
          Finset.sum_congr rfl fun F _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext X
            simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
  rw [hRHS]
  have hinner : ∀ F ∈ E₀.powerset,
      (∑ X ∈ (uncovered F).powerset, (-1 : ℤ) ^ X.card) = if F ∈ H.edgeCovers then 1 else 0 :=
    fun F hFE ↦ by
      rw [Finset.sum_powerset_neg_one_pow_card]
      by_cases hcov : F ∈ H.edgeCovers
      · rw [ite_eq_left ((hcov_iff F hFE).mp hcov), ite_eq_left hcov]
      · rw [ite_eq_right (mt (hcov_iff F hFE).mpr hcov), ite_eq_right hcov]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext F
  simp only [Finset.mem_filter, Finset.mem_powerset, mem_edgeCovers_iff]
  exact ⟨fun h ↦ ⟨fun _ he ↦ (Set.Finite.mem_toFinset _).mpr (h.1 he), h⟩, fun h ↦ h.2⟩

end EdgeCoversAndBijection

section ArbitraryVertexEdgeInducedSeries

variable {V : Type*}

/-- The finite collection of hyperedges of `H` contained in a finite vertex subset `U : Finset V`,
represented as elements of `Finset V`. No `[Fintype V]` assumption is needed! -/
noncomputable def finiteEdgesOn (H : Hypergraph V) (U : Finset V) : Finset (Finset V) :=
  let _ := Classical.decEq V
  @Finset.filter (Finset V) (fun s ↦ (s : Set V) ∈ E(H)) (Classical.decPred _) U.powerset

/-- Definitional unfolding of `Hypergraph.finiteEdgesOn`. -/
lemma finiteEdgesOn_def (H : Hypergraph V) (U : Finset V) :
    H.finiteEdgesOn U =
      let _ := Classical.decEq V
      @Finset.filter (Finset V) (fun s ↦ (s : Set V) ∈ E(H)) (Classical.decPred _) U.powerset :=
  rfl

/-- Membership characterization for `Hypergraph.finiteEdgesOn`. -/
@[simp, grind =]
theorem mem_finiteEdgesOn_iff {H : Hypergraph V} {U s : Finset V} :
    s ∈ H.finiteEdgesOn U ↔ (s : Set V) ⊆ (U : Set V) ∧ (s : Set V) ∈ E(H) := by
  classical
  rw [finiteEdgesOn_def]
  convert @Finset.mem_filter (Finset V) (fun s ↦ (s : Set V) ∈ E(H))
    (Classical.decPred _) U.powerset s
  rw [Finset.mem_powerset, Finset.coe_subset]

/-- Equivalence with `H.induce ↑U`: `s ∈ H.finiteEdgesOn U` iff `(s : Set V) ∈ E(H.induce ↑U)`. -/
theorem mem_finiteEdgesOn_iff_mem_induce {H : Hypergraph V} {U s : Finset V} :
    s ∈ H.finiteEdgesOn U ↔ (s : Set V) ∈ E(H.induce (U : Set V)) := by
  rw [mem_finiteEdgesOn_iff, mem_induce_edgeSet_iff, and_comm]

/-- When `H.HasNonemptyEdges`, `H.finiteEdgesOn ∅ = ∅`. -/
theorem finiteEdgesOn_empty_of_hasNonemptyEdges {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.finiteEdgesOn ∅ = ∅ := by
  ext s
  simp only [mem_finiteEdgesOn_iff, Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl; simpa using hasNonemptyEdges_iff_empty_notMem.mp hne

/-- The finite collection `H.spanningEdgeFamilies U` of all finite hyperedge subfamilies
`F ⊆ H.finiteEdgesOn U` whose union equals `U` (`F.biUnion id = U`). -/
noncomputable def spanningEdgeFamilies (H : Hypergraph V) (U : Finset V) :
    Finset (Finset (Finset V)) :=
  let _ := Classical.decEq V
  @Finset.filter (Finset (Finset V)) (fun F ↦ F.biUnion id = U)
    (Classical.decPred _) (H.finiteEdgesOn U).powerset

/-- Definitional unfolding of `Hypergraph.spanningEdgeFamilies`. -/
lemma spanningEdgeFamilies_def (H : Hypergraph V) (U : Finset V) :
    H.spanningEdgeFamilies U =
      let _ := Classical.decEq V
      @Finset.filter (Finset (Finset V)) (fun F ↦ F.biUnion id = U)
        (Classical.decPred _) (H.finiteEdgesOn U).powerset := rfl

/-- Membership characterization for `Hypergraph.spanningEdgeFamilies`. -/
@[simp, grind =]
theorem mem_spanningEdgeFamilies_iff {H : Hypergraph V} {U : Finset V}
    {F : Finset (Finset V)} :
    F ∈ H.spanningEdgeFamilies U ↔
      F ⊆ H.finiteEdgesOn U ∧
        (@Finset.biUnion (Finset V) V (Classical.decEq V) F id) = U := by
  classical
  rw [spanningEdgeFamilies_def]
  convert @Finset.mem_filter (Finset (Finset V)) (fun F ↦ F.biUnion id = U)
    (Classical.decPred _) (H.finiteEdgesOn U).powerset F
  rw [Finset.mem_powerset]

/-- Unconditional characterization of `H.spanningEdgeFamilies ∅`. -/
theorem spanningEdgeFamilies_empty (H : Hypergraph V) :
    H.spanningEdgeFamilies ∅ =
      let _ := Classical.decEq V
      @ite _ ((∅ : Set V) ∈ E(H)) (Classical.propDecidable _) {∅, {∅}} {∅} := by
  classical
  dsimp only
  by_cases h0 : (∅ : Set V) ∈ E(H)
  · rw [ite_eq_left h0]
    ext F
    rw [mem_spanningEdgeFamilies_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hFsub, _⟩ ↦ Finset.subset_singleton_iff.mp fun s hs ↦ ?_, ?_⟩
    · have hs0 := (mem_finiteEdgesOn_iff.mp (hFsub hs)).1
      rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hs0
      exact Finset.mem_singleton.mpr hs0
    · rintro (rfl | rfl)
      · simp
      · refine ⟨fun s hs ↦ ?_, by simp⟩
        rw [Finset.mem_singleton.mp hs, mem_finiteEdgesOn_iff]
        exact ⟨Set.Subset.rfl, by simpa using h0⟩
  · rw [ite_eq_right h0]
    ext F
    rw [mem_spanningEdgeFamilies_iff]
    simp only [Finset.mem_singleton]
    refine ⟨fun ⟨hFsub, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_,
      fun hF ↦ hF ▸ ⟨Finset.empty_subset _, by simp⟩⟩
    obtain ⟨hs0, hsE⟩ := mem_finiteEdgesOn_iff.mp (hFsub hs)
    rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hs0
    subst hs0; exact h0 (by simpa using hsE)

/-- When `H.HasNonemptyEdges`, `H.spanningEdgeFamilies ∅ = {∅}`. -/
theorem spanningEdgeFamilies_empty_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) : H.spanningEdgeFamilies ∅ = {∅} := by
  classical
  rw [spanningEdgeFamilies_empty]
  exact ite_eq_right (hasNonemptyEdges_iff_empty_notMem.mp hne)

/-- Every finite edge-induced subhypergraph with vertex set `↑U` lives inside `H.induce ↑U`. -/
theorem mem_spanningEdgeFamilies_induce_iff {H : Hypergraph V} {U : Finset V}
    {F : Finset (Finset V)} :
    F ∈ (H.induce (U : Set V)).spanningEdgeFamilies U ↔ F ∈ H.spanningEdgeFamilies U := by
  simp only [mem_spanningEdgeFamilies_iff]
  refine and_congr_left fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨hsub, he⟩ := mem_finiteEdgesOn_iff.mp (h hs)
    exact mem_finiteEdgesOn_iff.mpr ⟨hsub, he.1⟩
  · obtain ⟨hsub, he⟩ := mem_finiteEdgesOn_iff.mp (h hs)
    exact mem_finiteEdgesOn_iff.mpr ⟨hsub, ⟨he, hsub⟩⟩

/-- Canonical equality `H.edgeInduce ((↑) '' ↑F) = (H.induce ↑U).edgeInduce ((↑) '' ↑F)` whenever
`F ∈ H.spanningEdgeFamilies U`. -/
theorem edgeInduce_induce_eq {H : Hypergraph V} {U : Finset V} {F : Finset (Finset V)}
    (hF : F ∈ H.spanningEdgeFamilies U) :
    H.edgeInduce ((fun s : Finset V ↦ (s : Set V)) '' (F : Set (Finset V))) =
      (H.induce (U : Set V)).edgeInduce
        ((fun s : Finset V ↦ (s : Set V)) '' (F : Set (Finset V))) := by
  ext
  · simp only [edgeInduce_vertexSet, Set.mem_sUnion, Set.mem_inter_iff, Set.mem_image,
      Finset.mem_coe, mem_induce_edgeSet_iff]
    exact ⟨fun ⟨_, ⟨⟨s, hs, rfl⟩, he⟩, hxe⟩ ↦ ⟨(s : Set V), ⟨⟨s, hs, rfl⟩,
      ⟨he, (mem_finiteEdgesOn_iff.mp ((mem_spanningEdgeFamilies_iff.mp hF).1 hs)).1⟩⟩, hxe⟩,
      fun ⟨_, ⟨⟨s, hs, rfl⟩, ⟨he, _⟩⟩, hxe⟩ ↦ ⟨(s : Set V), ⟨⟨s, hs, rfl⟩, he⟩, hxe⟩⟩
  · simp only [edgeInduce_edgeSet, Set.mem_inter_iff, Set.mem_image, Finset.mem_coe,
      mem_induce_edgeSet_iff]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, he⟩
      exact ⟨⟨s, hs, rfl⟩, ⟨he, (mem_finiteEdgesOn_iff.mp
        ((mem_spanningEdgeFamilies_iff.mp hF).1 hs)).1⟩⟩
    · rintro ⟨⟨s, hs, rfl⟩, ⟨he, _⟩⟩
      exact ⟨⟨s, hs, rfl⟩, he⟩

/-- **Arbitrary-`V` bijection between `H.spanningEdgeFamilies U` and finite edge-induced
subhypergraphs of `H` with vertex set `↑U`.** -/
noncomputable def spanningEdgeFamiliesEquivFiniteEdgeInduce (H : Hypergraph V) (U : Finset V) :
    {F : Finset (Finset V) // F ∈ H.spanningEdgeFamilies U} ≃
      {L : Hypergraph V // E(L).Finite ∧ V(L) = (U : Set V) ∧
        ∃ F ⊆ E(H), H.edgeInduce F = L} where
  toFun F :=
    let _ := Classical.decEq V
    let E' : Set (Set V) := (fun s : Finset V ↦ (s : Set V)) '' (F.1 : Set (Finset V))
    have hE'sub : E' ⊆ E(H) := fun _ ⟨s, hs, h⟩ ↦
      h ▸ (mem_finiteEdgesOn_iff.mp ((mem_spanningEdgeFamilies_iff.mp F.2).1 hs)).2
    have hE'fin : E'.Finite := F.1.finite_toSet.image _
    have hV : V(H.edgeInduce E') = (U : Set V) := by
      rw [(H.edgeInduce_eq_of_subset hE'sub).1, ← (mem_spanningEdgeFamilies_iff.mp F.2).2]
      ext x; simp [E']
    ⟨H.edgeInduce E', ⟨by rwa [(H.edgeInduce_eq_of_subset hE'sub).2], hV, E', hE'sub, rfl⟩⟩
  invFun L :=
    let _ := Classical.propDecidable
    ⟨((L.2.1.image (fun e : Set V ↦
        if he : e.Finite then he.toFinset else ∅)).toFinset), by
      obtain ⟨hLfin, hLV, F₀, hF₀sub, hLeq⟩ := L.2
      have hEeq : E(L.1) = F₀ := hLeq ▸ (H.edgeInduce_eq_of_subset hF₀sub).2
      have hsubU : ∀ e ∈ F₀, e ⊆ (U : Set V) := fun e he ↦ by
        rw [← hLV, ← hLeq, (H.edgeInduce_eq_of_subset hF₀sub).1]
        exact Set.subset_sUnion_of_mem he
      have hfin_e : ∀ e ∈ F₀, e.Finite := fun e he ↦ U.finite_toSet.subset (hsubU e he)
      rw [mem_spanningEdgeFamilies_iff]
      constructor
      · intro s hs
        rcases (Set.Finite.mem_toFinset _).mp hs with ⟨e, heL, hes⟩
        have heF₀ : e ∈ F₀ := hEeq ▸ heL
        have hefin := hfin_e e heF₀
        have hes' : hefin.toFinset = s := by simpa [dite_eq_left hefin] using hes
        rw [← hes', mem_finiteEdgesOn_iff, Set.Finite.coe_toFinset]
        exact ⟨hsubU e heF₀, hF₀sub heF₀⟩
      · ext x; simp only [Finset.mem_biUnion, id_eq, Set.Finite.mem_toFinset, Set.mem_image]
        constructor
        · rintro ⟨s, ⟨e, heL, hes⟩, hxs⟩
          have heF₀ : e ∈ F₀ := hEeq ▸ heL
          have hefin := hfin_e e heF₀
          have hes' : hefin.toFinset = s := by simpa [dite_eq_left hefin] using hes
          rw [← hes', Set.Finite.mem_toFinset] at hxs
          exact hsubU e heF₀ hxs
        · intro hxU
          have hxV : x ∈ V(H.edgeInduce F₀) := by rw [hLeq, hLV]; exact hxU
          rw [(H.edgeInduce_eq_of_subset hF₀sub).1, Set.mem_sUnion] at hxV
          rcases hxV with ⟨e, heF₀, hxe⟩
          have hefin := hfin_e e heF₀
          refine ⟨hefin.toFinset, ⟨e, hEeq.symm ▸ heF₀, dite_eq_left hefin⟩,
            (Set.Finite.mem_toFinset hefin).mpr hxe⟩⟩
  left_inv F := by
    classical
    apply Subtype.ext; ext s
    have hE'sub : ((fun s : Finset V ↦ (s : Set V)) '' (F.1 : Set (Finset V))) ⊆ E(H) := fun _
      ⟨t, ht, h⟩ ↦ h ▸ (mem_finiteEdgesOn_iff.mp ((mem_spanningEdgeFamilies_iff.mp F.2).1 ht)).2
    rw [Set.Finite.mem_toFinset, Set.mem_image]
    simp only [(H.edgeInduce_eq_of_subset hE'sub).2, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hs ↦ ⟨(s : Set V), ⟨s, hs, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hts⟩
      have hts' : t.finite_toSet.toFinset = s := by simpa [dite_eq_left t.finite_toSet] using hts
      have : t = s := by rw [← hts']; ext x; simp
      exact this ▸ ht
    · rw [dite_eq_left s.finite_toSet]; ext x; simp
  right_inv L := by
    classical
    obtain ⟨hLfin, hLV, F₀, hF₀sub, hLeq⟩ := L.2
    apply Subtype.ext
    have hEeq : E(L.1) = F₀ := hLeq ▸ (H.edgeInduce_eq_of_subset hF₀sub).2
    have hfin_e : ∀ e ∈ F₀, e.Finite := fun e he ↦ U.finite_toSet.subset <| by
      rw [← hLV, ← hLeq, (H.edgeInduce_eq_of_subset hF₀sub).1]
      exact Set.subset_sUnion_of_mem he
    have himg : ((fun s : Finset V ↦ (s : Set V)) ''
        (((hLfin.image (fun e : Set V ↦
          if he : e.Finite then he.toFinset else ∅)).toFinset : Finset (Finset V)) :
          Set (Finset V))) = F₀ := by
      ext e; simp only [Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset]
      refine ⟨?_, fun heF₀ ↦ ?_⟩
      · rintro ⟨s, ⟨e', he'L, hes⟩, rfl⟩
        have he'F₀ : e' ∈ F₀ := hEeq ▸ he'L
        have he'fin := hfin_e e' he'F₀
        have hes' : he'fin.toFinset = s := by simpa [dite_eq_left he'fin] using hes
        rw [← hes', Set.Finite.coe_toFinset]; exact he'F₀
      · have hefin := hfin_e e heF₀
        exact ⟨hefin.toFinset, ⟨e, hEeq.symm ▸ heF₀, dite_eq_left hefin⟩,
          Set.Finite.coe_toFinset hefin⟩
    change H.edgeInduce _ = L.1
    rw [himg, hLeq]

/-- Forward evaluation of `spanningEdgeFamiliesEquivFiniteEdgeInduce` on `F`. -/
@[simp, grind =]
theorem spanningEdgeFamiliesEquivFiniteEdgeInduce_apply_coe (H : Hypergraph V) (U : Finset V)
    (F : {F : Finset (Finset V) // F ∈ H.spanningEdgeFamilies U}) :
    (H.spanningEdgeFamiliesEquivFiniteEdgeInduce U F : Hypergraph V) =
      H.edgeInduce ((fun s : Finset V ↦ (s : Set V)) '' (F.1 : Set (Finset V))) :=
  rfl

/-- Inverse evaluation of `spanningEdgeFamiliesEquivFiniteEdgeInduce`: `s` belongs to the preimage
finset of `L` if and only if `(s : Set V) ∈ E(L)`. -/
@[simp, grind =]
theorem mem_spanningEdgeFamiliesEquivFiniteEdgeInduce_symm_iff (H : Hypergraph V) (U : Finset V)
    (L : {L : Hypergraph V // E(L).Finite ∧ V(L) = (U : Set V) ∧ ∃ F ⊆ E(H), H.edgeInduce F = L})
    (s : Finset V) :
    s ∈ ((H.spanningEdgeFamiliesEquivFiniteEdgeInduce U).symm L : Finset (Finset V)) ↔
      (s : Set V) ∈ E(L.1) := by
  classical
  obtain ⟨hLfin, hLV, F₀, hF₀sub, hLeq⟩ := L.2
  have hEeq : E(L.1) = F₀ := hLeq ▸ (H.edgeInduce_eq_of_subset hF₀sub).2
  have hfin_e : ∀ e ∈ E(L.1), e.Finite := fun e he ↦ U.finite_toSet.subset <| by
    rw [← hLV, ← hLeq, (H.edgeInduce_eq_of_subset hF₀sub).1]
    exact Set.subset_sUnion_of_mem (hEeq ▸ he)
  change s ∈ (hLfin.image (fun e : Set V ↦
    @dite _ e.Finite (Classical.propDecidable _) (fun he ↦ he.toFinset) (fun _ ↦ ∅))).toFinset ↔
      (s : Set V) ∈ E(L.1)
  rw [Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ⟨e, heL, hes⟩
    have hefin := hfin_e e heL
    have hes' : hefin.toFinset = s := by simpa [dite_eq_left hefin] using hes
    rwa [← hes', Set.Finite.coe_toFinset]
  · intro hsL
    exact ⟨(s : Set V), hsL, by rw [dite_eq_left s.finite_toSet]; ext x; simp⟩

/-- Inverse evaluation of `spanningEdgeFamiliesEquivFiniteEdgeInduce` on `L`. -/
theorem spanningEdgeFamiliesEquivFiniteEdgeInduce_symm_apply_coe (H : Hypergraph V) (U : Finset V)
    (L : {L : Hypergraph V // E(L).Finite ∧ V(L) = (U : Set V) ∧ ∃ F ⊆ E(H), H.edgeInduce F = L}) :
    ((H.spanningEdgeFamiliesEquivFiniteEdgeInduce U).symm L : Finset (Finset V)) =
      (L.2.1.image (fun e : Set V ↦
        @dite _ e.Finite (Classical.propDecidable _)
          (fun he ↦ he.toFinset) (fun _ ↦ ∅))).toFinset :=
  rfl

/-- Every finite edge-induced subhypergraph `L` of `H` with vertex set `↑U` has edge count
matching its preimage `F ∈ H.spanningEdgeFamilies U`. -/
@[simp]
theorem card_eq_ncard_spanningEdgeFamiliesEquivFiniteEdgeInduce (H : Hypergraph V) (U : Finset V)
    (F : {F : Finset (Finset V) // F ∈ H.spanningEdgeFamilies U}) :
    F.1.card = E((H.spanningEdgeFamiliesEquivFiniteEdgeInduce U F).1).ncard := by
  have hE'sub : ((fun s : Finset V ↦ (s : Set V)) '' (F.1 : Set (Finset V))) ⊆ E(H) :=
    fun _ ⟨s, hs, h⟩ ↦ h ▸ (mem_finiteEdgesOn_iff.mp ((mem_spanningEdgeFamilies_iff.mp F.2).1 hs)).2
  rw [spanningEdgeFamiliesEquivFiniteEdgeInduce_apply_coe,
    (H.edgeInduce_eq_of_subset hE'sub).2,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

end ArbitraryVertexEdgeInducedSeries

section EdgeInducedGeneratingSeries

variable {V R : Type*} [CommSemiring R]

/-- The general multivariable edge-induced counting series of a hypergraph `H` over an arbitrary
(possibly infinite) vertex type `V` and commutative semiring `R`:
`S_H(v, y) = ∑_{L finite edge-induced} (∏_{x ∈ V(L)} v_x) y^{|E(L)|}`. -/
noncomputable def edgeInducedSeries (H : Hypergraph V) (y : R) : MvPowerSeries V R :=
  fun d ↦
    @ite R (∀ v, d v ≤ 1) (Classical.propDecidable _)
      (∑ F ∈ H.spanningEdgeFamilies d.support, y ^ F.card) 0

/-- Definitional unfolding of `Hypergraph.edgeInducedSeries`. -/
lemma edgeInducedSeries_def (H : Hypergraph V) (y : R) :
    H.edgeInducedSeries y = fun d ↦
      @ite R (∀ v, d v ≤ 1) (Classical.propDecidable _)
        (∑ F ∈ H.spanningEdgeFamilies d.support, y ^ F.card) 0 := rfl

/-- Exact coefficient formula for `Hypergraph.edgeInducedSeries`. -/
theorem coeff_edgeInducedSeries (H : Hypergraph V) (y : R) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (H.edgeInducedSeries y) =
      @ite R (∀ v, d v ≤ 1) (Classical.propDecidable _)
        (∑ F ∈ H.spanningEdgeFamilies d.support, y ^ F.card) 0 := rfl

/-- Squarefree coefficient formula for `Hypergraph.edgeInducedSeries` at an indicator exponent. -/
@[simp]
theorem coeff_edgeInducedSeries_indicator (H : Hypergraph V) (y : R) (U : Finset V) :
    MvPowerSeries.coeff (Finsupp.indicator U (fun _ _ ↦ 1)) (H.edgeInducedSeries y) =
      ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card := by
  classical
  have hle : ∀ v, (Finsupp.indicator U (fun _ _ ↦ (1 : ℕ))) v ≤ 1 := fun v ↦ by
    by_cases hv : v ∈ U <;> simp [Finsupp.indicator_apply, hv]
  have hsupp : (Finsupp.indicator U (fun _ _ ↦ (1 : ℕ))).support = U := by
    ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
  rw [coeff_edgeInducedSeries]
  convert ite_eq_left hle; rw [hsupp]

/-- Squarefree coefficient formula for arbitrary `d : V →₀ ℕ` satisfying `∀ v, d v ≤ 1`. -/
theorem coeff_edgeInducedSeries_of_squarefree (H : Hypergraph V) (y : R) {d : V →₀ ℕ}
    (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (H.edgeInducedSeries y) =
      ∑ F ∈ H.spanningEdgeFamilies d.support, y ^ F.card := by
  classical rw [coeff_edgeInducedSeries]; exact ite_eq_left hd

/-- Vanishing of non-squarefree coefficients of `Hypergraph.edgeInducedSeries`. -/
theorem coeff_edgeInducedSeries_of_two_le (H : Hypergraph V) (y : R) {d : V →₀ ℕ} {v : V}
    (hv : 2 ≤ d v) : MvPowerSeries.coeff d (H.edgeInducedSeries y) = 0 := by
  classical rw [coeff_edgeInducedSeries]
  exact ite_eq_right fun h ↦ absurd (hv.trans (h v)) (by decide)

/-- Constant coefficient of `H.edgeInducedSeries y` when `H.HasNonemptyEdges`: equals `1`. -/
theorem constantCoeff_edgeInducedSeries_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (y : R) :
    MvPowerSeries.constantCoeff (H.edgeInducedSeries y) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
    coeff_edgeInducedSeries_of_squarefree H y (fun _ ↦ by simp), Finsupp.support_zero,
    spanningEdgeFamilies_empty_of_hasNonemptyEdges hne]
  simp

/-- Polynomial-coefficient version `H.edgeInducedPolySeries : MvPowerSeries V R[X]`. -/
noncomputable def edgeInducedPolySeries (H : Hypergraph V) : MvPowerSeries V R[X] :=
  H.edgeInducedSeries (Polynomial.X : R[X])

/-- Definitional unfolding of `Hypergraph.edgeInducedPolySeries`. -/
lemma edgeInducedPolySeries_def (H : Hypergraph V) :
    H.edgeInducedPolySeries (R := R) = H.edgeInducedSeries (Polynomial.X : R[X]) := rfl

/-- Specializing `Polynomial.X ↦ y` via `MvPowerSeries.map (Polynomial.evalRingHom y)` maps
`H.edgeInducedPolySeries` to `H.edgeInducedSeries y`. -/
@[simp]
theorem map_evalRingHom_edgeInducedPolySeries (H : Hypergraph V) (y : R) :
    MvPowerSeries.map (Polynomial.evalRingHom y) (H.edgeInducedPolySeries (R := R)) =
      H.edgeInducedSeries y := by
  ext d; classical
  rw [MvPowerSeries.coeff_map, edgeInducedPolySeries_def, coeff_edgeInducedSeries,
    coeff_edgeInducedSeries]
  split_ifs with hd <;> simp [map_sum, map_pow]

/-- When `[Fintype V]`, `H.edgeInducedSeries y` admits the explicit finite sum expansion over all
subsets `F` of `H.finiteEdgesOn Finset.univ`. -/
theorem edgeInducedSeries_eq_sum_powerset_of_fintype [Fintype V] (H : Hypergraph V) (y : R) :
    H.edgeInducedSeries y =
      let _ := Classical.decEq V
      ∑ F ∈ (H.finiteEdgesOn Finset.univ).powerset,
        MvPowerSeries.C (y ^ F.card) * ∏ x ∈ F.biUnion id, MvPowerSeries.X x := by
  classical
  ext d
  change MvPowerSeries.coeff d (H.edgeInducedSeries y) =
    MvPowerSeries.coeff d
      (∑ F ∈ (H.finiteEdgesOn Finset.univ).powerset,
        MvPowerSeries.C (y ^ F.card) * ∏ x ∈ F.biUnion id, MvPowerSeries.X x)
  rw [map_sum]
  have hterm : ∀ F ∈ (H.finiteEdgesOn Finset.univ).powerset,
      MvPowerSeries.coeff d
          (MvPowerSeries.C (y ^ F.card) * ∏ x ∈ F.biUnion id, MvPowerSeries.X x) =
        if d = Finsupp.indicator (F.biUnion id) (fun _ _ ↦ 1) then y ^ F.card else 0 := by
    intro F _
    have hprod : (∏ x ∈ F.biUnion id, (MvPowerSeries.X x : MvPowerSeries V R)) =
        MvPowerSeries.monomial (Finsupp.indicator (F.biUnion id) (fun _ _ ↦ 1)) (1 : R) := by
      have hsing : ∀ x ∈ F.biUnion id, (MvPowerSeries.X x : MvPowerSeries V R) =
          MvPowerSeries.monomial (Finsupp.single x 1) (1 : R) := fun _ _ ↦ rfl
      rw [Finset.prod_congr rfl hsing, MvPowerSeries.prod_monomial, Finset.prod_const_one]
      have hexp : (∑ x ∈ F.biUnion id, Finsupp.single x (1 : ℕ)) =
          Finsupp.indicator (F.biUnion id) (fun _ _ ↦ 1) := by
        ext v; rw [Finset.sum_apply']
        by_cases hv : v ∈ F.biUnion id
        · rw [Finsupp.indicator_of_mem hv, Finset.sum_eq_single v]
          · simp
          · intro b _ hbv; simp [hbv]
          · intro hnv; exact False.elim (hnv hv)
        · rw [Finsupp.indicator_of_notMem hv, Finset.sum_eq_zero]
          intro b hb; simp [show b ≠ v from fun h ↦ hv (h ▸ hb)]
      rw [hexp]
    rw [hprod, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, coeff_edgeInducedSeries]
  by_cases hd : ∀ v, d v ≤ 1
  · rw [ite_eq_left hd]
    have hsum_eq : (∑ F ∈ (H.finiteEdgesOn Finset.univ).powerset,
          if d = Finsupp.indicator (F.biUnion id) (fun _ _ ↦ 1) then y ^ F.card else 0) =
        ∑ F ∈ (H.finiteEdgesOn Finset.univ).powerset.filter
          (fun F ↦ F.biUnion id = d.support), y ^ F.card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have heq_iff : d = Finsupp.indicator (F.biUnion id) (fun _ _ ↦ (1 : ℕ)) ↔
          F.biUnion id = d.support := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [h]; ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
        · ext v
          by_cases hv : v ∈ F.biUnion id
          · rw [Finsupp.indicator_of_mem hv]
            have := Finsupp.mem_support_iff.mp (h ▸ hv); have := hd v; omega
          · rw [Finsupp.indicator_of_notMem hv]; exact Finsupp.notMem_support_iff.mp (h ▸ hv)
      by_cases h1 : F.biUnion id = d.support
      · rw [ite_eq_left (heq_iff.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (mt heq_iff.mp h1), ite_eq_right h1]
    rw [hsum_eq]
    refine Finset.sum_bij (fun F _ ↦ F) (fun F hF ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun F hF ↦ ⟨F, ?_, rfl⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, Finset.mem_powerset]
      have hU := (mem_spanningEdgeFamilies_iff.mp hF).1
      exact ⟨fun e he ↦ mem_finiteEdgesOn_iff.mpr
        ⟨by simp, (mem_finiteEdgesOn_iff.mp (hU he)).2⟩, (mem_spanningEdgeFamilies_iff.mp hF).2⟩
    · rw [Finset.mem_filter, Finset.mem_powerset] at hF
      rw [mem_spanningEdgeFamilies_iff]
      refine ⟨fun e he ↦ mem_finiteEdgesOn_iff.mpr ⟨fun v hv ↦ ?_,
        (mem_finiteEdgesOn_iff.mp (hF.1 he)).2⟩, ?_⟩
      · rw [← hF.2]; exact Finset.mem_biUnion.mpr ⟨e, he, hv⟩
      · exact hF.2
  · rw [ite_eq_right hd, Finset.sum_eq_zero]
    intro F _; rw [ite_eq_right]; intro heq; apply hd; intro v; rw [heq]
    by_cases hv : v ∈ F.biUnion id <;> simp [Finsupp.indicator_apply, hv]

/-- Given a vertex weight function `w : V → ℕ` whose lower-level sets `{v : V | w v ≤ n}` are
finite for every `n`, the *weighted univariate edge-induced specialization*
`H.weightedEdgeInducedSeries w hw_fin y : PowerSeries R` has `n`-th coefficient summing
`∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card` over finite subsets `U ⊆ {v | w v ≤ n}` of total
weight `∑ v ∈ U, w v = n`. -/
noncomputable def weightedEdgeInducedSeries (H : Hypergraph V) (w : V → ℕ)
    (hw_fin : ∀ n : ℕ, {v : V | w v ≤ n}.Finite) (y : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    let _ := Classical.decEq V
    ∑ U ∈ (hw_fin n).toFinset.powerset with (∑ v ∈ U, w v = n),
      ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card

/-- Definitional unfolding of `Hypergraph.weightedEdgeInducedSeries`. -/
lemma weightedEdgeInducedSeries_def (H : Hypergraph V) (w : V → ℕ)
    (hw_fin : ∀ n : ℕ, {v : V | w v ≤ n}.Finite) (y : R) :
    H.weightedEdgeInducedSeries w hw_fin y = PowerSeries.mk fun n ↦
      let _ := Classical.decEq V
      ∑ U ∈ (hw_fin n).toFinset.powerset with (∑ v ∈ U, w v = n),
        ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card := rfl

/-- Vertex-stratified `n`-th coefficient formula for `Hypergraph.weightedEdgeInducedSeries`. -/
@[simp]
theorem coeff_weightedEdgeInducedSeries (H : Hypergraph V) (w : V → ℕ)
    (hw_fin : ∀ n : ℕ, {v : V | w v ≤ n}.Finite) (y : R) (n : ℕ) :
    PowerSeries.coeff n (H.weightedEdgeInducedSeries w hw_fin y) =
      let _ := Classical.decEq V
      ∑ U ∈ (hw_fin n).toFinset.powerset with (∑ v ∈ U, w v = n),
        ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card := by
  classical rw [weightedEdgeInducedSeries_def, PowerSeries.coeff_mk]

/-- Independence of ambient bound: for any `M ≥ n`, summing over subsets `U ⊆ {v | w v ≤ M}` of
total weight `n` yields `[q^n] S_H(q^w, y)`. -/
theorem coeff_weightedEdgeInducedSeries_eq_sum_powerset_of_le (H : Hypergraph V) (w : V → ℕ)
    (hw_fin : ∀ n : ℕ, {v : V | w v ≤ n}.Finite) (y : R) {n M : ℕ} (hM : n ≤ M) :
    PowerSeries.coeff n (H.weightedEdgeInducedSeries w hw_fin y) =
      let _ := Classical.decEq V
      ∑ U ∈ (hw_fin M).toFinset.powerset with (∑ v ∈ U, w v = n),
        ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card := by
  classical
  rw [coeff_weightedEdgeInducedSeries]
  dsimp only
  refine Finset.sum_bij (fun U _ ↦ U) (fun U hU ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun U hU ↦ ⟨U, ?_, rfl⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
    refine ⟨fun v hv ↦ ?_, hU.2⟩
    have hvn : w v ≤ n := by simpa using (Set.Finite.mem_toFinset _).mp (hU.1 hv)
    exact (Set.Finite.mem_toFinset _).mpr (hvn.trans hM)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
    refine ⟨fun v hv ↦ ?_, hU.2⟩
    exact (Set.Finite.mem_toFinset _).mpr
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv).trans_eq hU.2)

/-- Constant term `[q^0] S_H(q^w, y) = 1` whenever `1 ≤ w v` for all `v : V` and
`H.HasNonemptyEdges`. -/
theorem constantCoeff_weightedEdgeInducedSeries_of_pos_weight {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {w : V → ℕ} (hw_pos : ∀ v : V, 1 ≤ w v)
    (hw_fin : ∀ n : ℕ, {v : V | w v ≤ n}.Finite) (y : R) :
    PowerSeries.constantCoeff (H.weightedEdgeInducedSeries w hw_fin y) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_weightedEdgeInducedSeries]
  have hfilt : ((hw_fin 0).toFinset.powerset.filter (fun U ↦ ∑ v ∈ U, w v = 0)) = {∅} := by
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsum⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_,
      fun hU ↦ hU ▸ ⟨Finset.empty_subset _, by simp⟩⟩
    have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv).trans_eq hsum
    have := hw_pos v; omega
  convert_to (∑ U ∈ (hw_fin 0).toFinset.powerset with (∑ v ∈ U, w v = 0),
    ∑ F ∈ H.spanningEdgeFamilies U, y ^ F.card) = 1 using 0
  rw [hfilt, Finset.sum_singleton, spanningEdgeFamilies_empty_of_hasNonemptyEdges hne]; simp

end EdgeInducedGeneratingSeries

section Witnesses

variable {V : Type*}

/-- Positive `[Nontrivial V]` witness for `Hypergraph.IsSperner`. -/
theorem exists_isSperner_witness [Nontrivial V] :
    ∃ H : Hypergraph V, E(H).Nontrivial ∧ H.IsSperner := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⟨{u, v}, {{u}, {v}}, by rintro e (rfl | rfl) x hx <;> simp_all⟩,
    ⟨{u}, Or.inl rfl, {v}, Or.inr rfl, fun h ↦ huv (Set.singleton_eq_singleton_iff.mp h)⟩,
    ⟨fun e₁ he₁ e₂ he₂ hne hsub ↦ ?_⟩⟩
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · exact hne rfl
  · exact huv (Set.mem_singleton_iff.mp (hsub (Set.mem_singleton u)))
  · exact huv (Set.mem_singleton_iff.mp (hsub (Set.mem_singleton v))).symm
  · exact hne rfl

/-- Negative `[Nontrivial V]` witness for `Hypergraph.IsSperner`. -/
theorem exists_not_isSperner_witness [Nontrivial V] :
    ∃ H : Hypergraph V, H.HasNonemptyEdges ∧ ¬ H.IsSperner := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⟨{u, v}, {{u}, {u, v}}, by rintro e (rfl | rfl) x hx <;> simp_all⟩,
    by rintro e (rfl | rfl) <;> simp, fun hS ↦ ?_⟩
  have hne : ({u} : Set V) ≠ {u, v} := fun h ↦
    huv (Set.mem_singleton_iff.mp (h ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))).symm
  exact hS.isAntichain_edgeSet (Or.inl rfl) (Or.inr rfl) hne
    (fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ Set.mem_insert u {v})

/-- Positive `[Nontrivial V]` witness for `Hypergraph.HasNoIsolated`. -/
theorem exists_hasNoIsolated_witness [Nontrivial V] :
    ∃ H : Hypergraph V, V(H).Nontrivial ∧ H.HasNoIsolated := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⟨{u, v}, {{u, v}}, by rintro e rfl x hx; exact hx⟩,
    ⟨u, Set.mem_insert u {v}, v, Set.mem_insert_of_mem u (Set.mem_singleton v), huv⟩, ?_⟩
  rw [hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]; simp

/-- Negative `[Nontrivial V]` witness for `Hypergraph.HasNoIsolated`. -/
theorem exists_not_hasNoIsolated_witness [Nontrivial V] :
    ∃ H : Hypergraph V, E(H).Nonempty ∧ ¬ H.HasNoIsolated := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let H : Hypergraph V := ⟨{u, v}, {{u}}, by
    rintro e rfl x hx; rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_insert u {v}⟩
  refine ⟨H, ⟨{u}, Set.mem_singleton {u}⟩, ?_⟩
  rw [hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]
  intro h
  have hv : v ∈ ⋃₀ ({{u}} : Set (Set V)) :=
    h.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  simp [huv.symm] at hv

/-- Positive `[Nontrivial V]` witness for `Hypergraph.IsEdgeCover`. -/
theorem exists_isEdgeCover_witness [Nontrivial V] :
    ∃ (H : Hypergraph V) (F : Set (Set V)), V(H).Nontrivial ∧ F ⊂ E(H) ∧ H.IsEdgeCover F := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let H : Hypergraph V := ⟨{u, v}, {{u}, {v}, {u, v}}, by
    rintro e (rfl | rfl | rfl) x hx <;> simp_all⟩
  refine ⟨H, {{u}, {v}}, ⟨u, Set.mem_insert u {v}, v,
    Set.mem_insert_of_mem u (Set.mem_singleton v), huv⟩, ⟨?_, fun hall ↦ ?_⟩, ⟨?_, ?_⟩⟩
  · rintro e (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · rcases hall (Or.inr (Or.inr rfl)) with h1 | h2
    · exact huv (Set.mem_singleton_iff.mp
        (h1 ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))).symm
    · exact huv (Set.mem_singleton_iff.mp
        ((Set.mem_singleton_iff.mp h2) ▸ Set.mem_insert u {v}))
  · rintro e (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · ext x; simp [H, or_comm]

/-- Negative `[Nontrivial V]` witness for `Hypergraph.IsEdgeCover`. -/
theorem exists_not_isEdgeCover_witness [Nontrivial V] :
    ∃ (H : Hypergraph V) (F : Set (Set V)),
      H.HasNoIsolated ∧ F.Nonempty ∧ F ⊆ E(H) ∧ ¬ H.IsEdgeCover F := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let H : Hypergraph V := ⟨{u, v}, {{u}, {v}}, by rintro e (rfl | rfl) x hx <;> simp_all⟩
  refine ⟨H, {{u}}, ?_, ⟨{u}, Set.mem_singleton {u}⟩, fun _ h ↦ h ▸ Or.inl rfl, ?_⟩
  · rw [hasNoIsolated_iff_sUnion_edgeSet_eq_vertexSet]; ext x; simp [H, or_comm]
  · rw [isEdgeCover_iff]; rintro ⟨_, hU⟩
    have hv : v ∈ ⋃₀ ({{u}} : Set (Set V)) :=
      hU.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
    simp [huv.symm] at hv

end Witnesses

end Hypergraph
