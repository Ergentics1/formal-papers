module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Maximal Independent Set Counts and Exact Recurrences on Paths and Cycles

This module develops foundational counting theory for inclusion-maximal independent sets of finite
simple graphs:

1. **Maximal independent set finsets and count (`misCount`)**: the finset
   `SimpleGraph.maximalIndepFinsets` of inclusion-maximal independent subsets, its cardinality
   `SimpleGraph.misCount`, isomorphism invariance, comparison with the Merrifield–Simmons index,
   and exact values on edgeless, subsingleton, empty, and complete graphs.
2. **Closed neighborhood cardinality and deletion / subset recurrences**: exact cardinality
   `|N[v]| = d(v) + 1` for `SimpleGraph.closedNeighborFinset`, exact bijection between maximal
   independent sets containing a fixed independent set `I` (or vertex `v`) and maximal independent
   sets of `G - N[I]` (or `G - N[v]`), the subset branching bound over independent subsets of any
   `J : Finset V`, and the vertex-deletion inequality `mis(G) ≤ mis(G - v) + mis(G - N[v])`.
3. **Disjoint unions, connected-component factorization, and degree-`≤ 1` graphs**: multiplicativity
   `mis(G ⊕g H) = mis(G) * mis(H)`, product over connected components
   `mis(G) = ∏ c, mis(G[c])`, and the exact formula `mis(G) = 2 ^ |E(G)|` whenever `Δ(G) ≤ 1`.
4. **Füredi's exact recurrences for paths and cycles**: small values for `pathGraph 0..3` and
   `cycleGraph 3..5`, the path recurrence `mis(P_n) = mis(P_{n - 2}) + mis(P_{n - 3})` for `n ≥ 3`,
   the cycle-to-path decomposition `mis(C_n) = mis(P_{n - 3}) + mis(P_{n - 5}) + 2 * mis(P_{n - 6})`
   for `n ≥ 6`, and the cycle recurrence `mis(C_n) = mis(C_{n - 2}) + mis(C_{n - 3})` for `n ≥ 6`.

Note: the path-or-cycle classification of finite connected graphs of maximum degree `≤ 2`
(`SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two`) is publicly
re-exported from `PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure`.

## Main declarations

* `SimpleGraph.maximalIndepFinsets`, `SimpleGraph.maximalIndepFinsets_def`,
  `SimpleGraph.mem_maximalIndepFinsets_iff`, `SimpleGraph.maximalIndepFinsets_subset_indepFinsets`,
  `SimpleGraph.misCount`, `SimpleGraph.misCount_def`,
  `SimpleGraph.misCount_le_merrifieldSimmonsIndex`, `SimpleGraph.misCount_congr`,
  `SimpleGraph.misCount_bot`, `SimpleGraph.misCount_eq_one_of_subsingleton`,
  `SimpleGraph.misCount_of_isEmpty`, `SimpleGraph.misCount_top`,
  `SimpleGraph.exists_maximal_isIndepSet`, `SimpleGraph.misCount_pos`,
  `SimpleGraph.misCount_le_two_pow`.
* `SimpleGraph.card_closedNeighborFinset`,
  `SimpleGraph.card_filter_subset_maximalIndepFinsets`,
  `SimpleGraph.card_filter_mem_maximalIndepFinsets`,
  `SimpleGraph.misCount_le_sum_induce_sdiff_subset`,
  `SimpleGraph.misCount_le_two_pow_mul_of_subset`,
  `SimpleGraph.misCount_le_add_induce_compl`.
* `SimpleGraph.misCount_sum`, `SimpleGraph.misCount_eq_prod_connectedComponent`,
  `SimpleGraph.two_mul_card_edgeFinset_eq_card_sub_isolated_of_forall_degree_le_one`,
  `SimpleGraph.misCount_eq_two_pow_card_edgeFinset_of_forall_degree_le_one`.
* `SimpleGraph.misCount_pathGraph_zero`, `SimpleGraph.misCount_pathGraph_one`,
  `SimpleGraph.misCount_pathGraph_two`, `SimpleGraph.misCount_pathGraph_eq_add`,
  `SimpleGraph.misCount_pathGraph_three`, `SimpleGraph.misCount_cycleGraph_three`,
  `SimpleGraph.misCount_cycleGraph_four`, `SimpleGraph.misCount_cycleGraph_five`,
  `SimpleGraph.misCount_cycleGraph_eq_sum_pathGraph`, `SimpleGraph.misCount_cycleGraph_eq_add`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Maximal Independent Set Count and Basic API -/

section Basic

variable {V W : Type*}

private lemma maximal_isIndepSet_coe_iff_aux {G : SimpleGraph V} {S : Finset V} :
    Maximal G.IsIndepSet (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ w, w ∉ S → ∃ u ∈ S, G.Adj u w := by
  rw [isMaximalIndepSet_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun w hw ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hins : G.IsIndepSet (insert w (S : Set V)) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact fun hwb ↦ hno b hb hwb.symm
      · exact hno a ha
      · exact hS ha hb hab
    exact hw (hmax (insert w (S : Set V)) hins (Set.subset_insert w _) (Set.mem_insert w _))
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun T hT hST w hwT ↦ ?_⟩
    by_contra hwS
    obtain ⟨u, huS, huw⟩ := hdom w hwS
    exact hT (hST huS) hwT huw.ne huw

/-- The finset of all inclusion-maximal independent vertex subsets of a finite simple graph `G`. -/
noncomputable def maximalIndepFinsets [Finite V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun S : Finset V ↦ Maximal G.IsIndepSet (S : Set V)

/-- Definitional expansion of `SimpleGraph.maximalIndepFinsets`. -/
lemma maximalIndepFinsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ Maximal G.IsIndepSet (S : Set V)] :
    G.maximalIndepFinsets =
      Finset.univ.filter fun S : Finset V ↦ Maximal G.IsIndepSet (S : Set V) := by
  classical
  ext S
  simp [maximalIndepFinsets]

@[simp, grind =]
lemma mem_maximalIndepFinsets_iff [Finite V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.maximalIndepFinsets ↔ Maximal G.IsIndepSet (S : Set V) := by
  classical
  simp [maximalIndepFinsets]

/-- Every maximal independent finset is in particular an independent finset. -/
lemma maximalIndepFinsets_subset_indepFinsets [Fintype V] (G : SimpleGraph V) :
    G.maximalIndepFinsets ⊆ G.indepFinsets := fun S hS ↦
  (G.mem_indepFinsets S).mpr ((G.mem_maximalIndepFinsets_iff S).mp hS).1

/-- The number of inclusion-maximal independent sets of a finite simple graph `G`. -/
noncomputable def misCount [Finite V] (G : SimpleGraph V) : ℕ :=
  G.maximalIndepFinsets.card

/-- Definitional expansion of `SimpleGraph.misCount`. -/
lemma misCount_def [Finite V] (G : SimpleGraph V) :
    G.misCount = G.maximalIndepFinsets.card := rfl

/-- The number of maximal independent sets is at most the Merrifield–Simmons index. -/
theorem misCount_le_merrifieldSimmonsIndex [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ G.merrifieldSimmonsIndex :=
  Finset.card_le_card G.maximalIndepFinsets_subset_indepFinsets

private lemma Iso.maximal_isIndepSet_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    Maximal H.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      Maximal G.IsIndepSet (S : Set V) := by
  simp only [maximal_isIndepSet_coe_iff_aux, IsIndepSet, Set.Pairwise, Finset.mem_coe,
    Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨hind, hdom⟩
    refine ⟨fun a ha b hb hab hadj ↦
      hind ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab) (e.map_adj_iff.mpr hadj),
      fun w hw ↦ ?_⟩
    have hew : ¬ ∃ a ∈ S, e a = e w := fun ⟨a, ha, h⟩ ↦ hw (e.injective h ▸ ha)
    obtain ⟨_, ⟨a, ha, rfl⟩, hadj⟩ := hdom (e w) hew
    exact ⟨a, ha, e.map_adj_iff.mp hadj⟩
  · rintro ⟨hind, hdom⟩
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hind ha hb (fun h ↦ hab (congrArg e h)) (e.map_adj_iff.mp hadj)
    · have hsw : e.symm w ∉ S := fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
      obtain ⟨a, ha, hadj⟩ := hdom (e.symm w) hsw
      exact ⟨e a, ⟨a, ha, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩

/-- Isomorphic finite graphs have the same number of maximal independent sets. -/
theorem misCount_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.misCount = H.misCount := by
  classical
  have hmap_id : ∀ T : Finset W,
      (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = T := by
    intro T
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ (by simpa using h : b = w) ▸ hb,
      fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  simp only [misCount_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding)
    (fun S hS ↦ (H.mem_maximalIndepFinsets_iff _).mpr
      ((e.maximal_isIndepSet_map_iff S).mpr ((G.mem_maximalIndepFinsets_iff S).mp hS)))
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h)
    (fun T hT ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, hmap_id T⟩)
  refine (G.mem_maximalIndepFinsets_iff _).mpr ((e.maximal_isIndepSet_map_iff _).mp ?_)
  rw [hmap_id T]
  exact (H.mem_maximalIndepFinsets_iff T).mp hT

private lemma misCount_induce_congr [Finite V] (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    (G.induce s).misCount = (G.induce t).misCount := by
  subst h
  rfl

/-- An edgeless finite graph has a unique maximal independent set, namely the whole vertex set. -/
theorem misCount_bot [Finite V] : (⊥ : SimpleGraph V).misCount = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hset : (⊥ : SimpleGraph V).maximalIndepFinsets = {Finset.univ} := by
    ext S
    simp only [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff_aux, Finset.mem_singleton,
      bot_adj, and_false, exists_false, imp_false, not_not]
    exact ⟨fun ⟨_, hdom⟩ ↦ Finset.eq_univ_iff_forall.mpr hdom,
      fun h ↦ h ▸ ⟨fun _ _ _ _ _ ↦ id, fun w ↦ Finset.mem_univ w⟩⟩
  rw [misCount_def, hset, Finset.card_singleton]

/-- Every simple graph on a subsingleton vertex type has exactly one maximal independent set. -/
theorem misCount_eq_one_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.misCount = 1 := by
  rw [Subsingleton.elim G ⊥]
  exact misCount_bot

/-- Every simple graph on an empty vertex type has exactly one maximal independent set (`∅`). -/
theorem misCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.misCount = 1 :=
  G.misCount_eq_one_of_subsingleton

/-- A nonempty finite complete graph has `Fintype.card V` maximal independent sets (the
singletons). -/
theorem misCount_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).misCount = Fintype.card V := by
  classical
  have hset : (⊤ : SimpleGraph V).maximalIndepFinsets =
      Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    ext S
    simp only [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff_aux, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hind, hdom⟩
      obtain ⟨v⟩ := ‹Nonempty V›
      have hne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        obtain ⟨u, hu, _⟩ := hdom v (by simp [h])
        simp [h] at hu
      obtain ⟨u, hu⟩ := hne
      refine ⟨u, ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ hx ▸ hu, fun hx ↦ ?_⟩
      by_contra hxu
      exact hind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hu) hxu hxu
    · rintro ⟨v, rfl⟩
      refine ⟨by simp [IsIndepSet], fun w hw ↦ ⟨v, Finset.mem_singleton_self v, ?_⟩⟩
      simp only [Finset.mem_singleton] at hw
      exact Ne.symm hw
  rw [misCount_def, hset, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ]

/-- Every finite simple graph admits at least one inclusion-maximal independent set. -/
theorem exists_maximal_isIndepSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, Maximal G.IsIndepSet (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image G.indepFinsets Finset.card
    ⟨∅, G.empty_mem_indepFinsets⟩
  refine ⟨S, maximal_isIndepSet_coe_iff_aux.mpr ⟨(G.mem_indepFinsets S).mp hS, fun w hw ↦ ?_⟩⟩
  by_contra hno
  push Not at hno
  have hins : insert w S ∈ G.indepFinsets := by
    rw [mem_indepFinsets]
    rintro a ha b hb hab hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hno b hb hadj.symm
    · exact hno a ha hadj
    · exact (G.mem_indepFinsets S).mp hS ha hb hab hadj
  have hle := hmax (insert w S) hins
  rw [Finset.card_insert_of_notMem hw] at hle
  omega

/-- Every finite simple graph has at least one maximal independent set. -/
theorem misCount_pos [Finite V] (G : SimpleGraph V) : 0 < G.misCount := by
  obtain ⟨S, hS⟩ := G.exists_maximal_isIndepSet
  exact Finset.card_pos.mpr ⟨S, (G.mem_maximalIndepFinsets_iff S).mpr hS⟩

/-- The number of maximal independent sets of a finite graph is at most `2 ^ Fintype.card V`. -/
theorem misCount_le_two_pow [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ 2 ^ Fintype.card V := by
  rw [misCount_def]
  calc
    G.maximalIndepFinsets.card ≤ (Finset.univ : Finset (Finset V)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card V := by rw [Finset.card_univ, Fintype.card_finset]

end Basic

/-! ### 2. Closed Neighborhood Cardinality and Deletion / Subset Recurrences -/

section Recurrences

variable {V : Type*}

/-- The closed neighborhood finset $N[v] = \{v\} \cup N(v)$ has cardinality `G.degree v + 1`. -/
theorem card_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.closedNeighborFinset v).card = G.degree v + 1 := by
  rw [G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree v]

/-- Exact bijection between maximal independent sets of `G` containing an independent set `I`
and maximal independent sets of the induced subgraph on `(G.setClosedNeighborSet I)ᶜ`. -/
theorem card_filter_subset_maximalIndepFinsets [Finite V] (G : SimpleGraph V) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) [DecidablePred fun S : Finset V ↦ I ⊆ S] :
    (G.maximalIndepFinsets.filter fun S ↦ I ⊆ S).card =
      (G.induce (G.setClosedNeighborSet (I : Set V))ᶜ).misCount := by
  classical
  let U : Set V := (G.setClosedNeighborSet (I : Set V))ᶜ
  rw [misCount_def]
  refine Finset.card_bij
    (fun S _ ↦ S.preimage (Subtype.val : U → V) Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSmax, hIS⟩
    rcases maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff S).mp hSmax) with
      ⟨hSind, hSdom⟩
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff_aux]
    refine ⟨fun a ha b hb hab hadj ↦ hSind (by simpa using ha) (by simpa using hb)
      (Subtype.coe_ne_coe.mpr hab) hadj, fun w hw ↦ ?_⟩
    obtain ⟨u, huS, huw⟩ := hSdom w.1 (by simpa using hw)
    have huU : u ∈ U := fun hucl ↦ by
      rcases (G.mem_setClosedNeighborSet (I : Set V) u).mp hucl with huI | ⟨x, hxI, hxu⟩
      · exact w.2 ((G.mem_setClosedNeighborSet (I : Set V) w.1).mpr (Or.inr ⟨u, huI, huw⟩))
      · exact hSind (hIS hxI) huS hxu.ne hxu
    exact ⟨⟨u, huU⟩, by simpa using huS, huw⟩
  · intro S₁ hS₁ S₂ hS₂ hpre
    rcases Finset.mem_filter.mp hS₁ with ⟨hS₁max, hIS₁⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨hS₂max, hIS₂⟩
    have hS₁ind := ((G.mem_maximalIndepFinsets_iff S₁).mp hS₁max).1
    have hS₂ind := ((G.mem_maximalIndepFinsets_iff S₂).mp hS₂max).1
    ext x
    by_cases hxcl : x ∈ G.setClosedNeighborSet (I : Set V)
    · rcases (G.mem_setClosedNeighborSet (I : Set V) x).mp hxcl with hxI | ⟨u, huI, hux⟩
      · exact ⟨fun _ ↦ hIS₂ hxI, fun _ ↦ hIS₁ hxI⟩
      · exact ⟨fun h₁ ↦ (hS₁ind (hIS₁ huI) h₁ hux.ne hux).elim,
          fun h₂ ↦ (hS₂ind (hIS₂ huI) h₂ hux.ne hux).elim⟩
    · simpa using Finset.ext_iff.mp hpre ⟨x, hxcl⟩
  · intro T hT
    rcases maximal_isIndepSet_coe_iff_aux.mp
      (((G.induce U).mem_maximalIndepFinsets_iff T).mp hT) with ⟨hTind, hTdom⟩
    let S : Finset V := I ∪ T.map (Function.Embedding.subtype _)
    refine ⟨S, Finset.mem_filter.mpr ⟨(G.mem_maximalIndepFinsets_iff S).mpr ?_,
      Finset.subset_union_left⟩, ?_⟩
    · rw [maximal_isIndepSet_coe_iff_aux]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab hadj
        simp only [S, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_map,
          Function.Embedding.coe_subtype] at ha hb
        rcases ha with haI | ⟨a', ha'T, rfl⟩ <;> rcases hb with hbI | ⟨b', hb'T, rfl⟩
        · exact hI haI hbI hab hadj
        · exact b'.2 ((G.mem_setClosedNeighborSet (I : Set V) b'.1).mpr (Or.inr ⟨a, haI, hadj⟩))
        · exact a'.2 ((G.mem_setClosedNeighborSet (I : Set V) a'.1).mpr
            (Or.inr ⟨b, hbI, hadj.symm⟩))
        · exact hTind ha'T hb'T (Subtype.coe_ne_coe.mp hab) hadj
      · intro w hw
        by_cases hwcl : w ∈ G.setClosedNeighborSet (I : Set V)
        · rcases (G.mem_setClosedNeighborSet (I : Set V) w).mp hwcl with hwI | ⟨u, huI, huw⟩
          · exact (hw (Finset.mem_union_left _ hwI)).elim
          · exact ⟨u, Finset.mem_union_left _ huI, huw⟩
        · obtain ⟨u, huT, huw⟩ := hTdom ⟨w, hwcl⟩ fun h ↦
            hw (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨w, hwcl⟩, h, rfl⟩))
          exact ⟨u.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, huT, rfl⟩), huw⟩
    · ext x
      simp only [S, Finset.mem_preimage, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        x.2, exists_true_left]
      exact ⟨fun h ↦ h.resolve_left fun hxI ↦
        x.2 ((G.mem_setClosedNeighborSet (I : Set V) x.1).mpr (Or.inl hxI)), Or.inr⟩

/-- The maximal independent sets of `G` containing a fixed vertex `v` are in bijection with
the maximal independent sets of `G.induce (G.closedNeighborSet v)ᶜ`. -/
theorem card_filter_mem_maximalIndepFinsets [Finite V] (G : SimpleGraph V) (v : V)
    [DecidablePred fun S : Finset V ↦ v ∈ S] :
    (G.maximalIndepFinsets.filter fun S ↦ v ∈ S).card =
      (G.induce (G.closedNeighborSet v)ᶜ).misCount := by
  classical
  have hfilt : (G.maximalIndepFinsets.filter fun S ↦ v ∈ S) =
      G.maximalIndepFinsets.filter fun S ↦ ({v} : Finset V) ⊆ S := by
    ext S; simp
  rw [hfilt, G.card_filter_subset_maximalIndepFinsets (I := {v}) (by simp [IsIndepSet])]
  refine G.misCount_induce_congr ?_
  rw [Finset.coe_singleton, G.setClosedNeighborSet_singleton v]

/-- Subset branching bound for `misCount`: partitioning maximal independent sets by their
intersection `I = S ∩ J` with any vertex finset `J` yields
`G.misCount ≤ ∑ I ∈ J.powerset.filter G.IsIndepSet, (G.induce (J ∪ N(I))ᶜ).misCount`. -/
theorem misCount_le_sum_induce_sdiff_subset [Finite V] (G : SimpleGraph V) (J : Finset V)
    [DecidablePred fun I : Finset V ↦ G.IsIndepSet (I : Set V)] :
    G.misCount ≤ ∑ I ∈ J.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)),
      (G.induce ((J : Set V) ∪ ⋃ v ∈ I, G.neighborSet v)ᶜ).misCount := by
  classical
  let U : Finset V → Set V := fun I ↦ ((J : Set V) ∪ ⋃ v ∈ I, G.neighborSet v)ᶜ
  let F : Finset (Finset V) := J.powerset.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  have hcard_sigma :
      ∑ I ∈ F, (G.induce (U I)).misCount =
        (F.sigma fun I ↦ (G.induce (U I)).maximalIndepFinsets).card := by
    rw [Finset.card_sigma]; rfl
  rw [misCount_def, hcard_sigma]
  refine Finset.card_le_card_of_injOn
    (fun S ↦ (⟨S ∩ J, S.preimage (Subtype.val : U (S ∩ J) → V) Subtype.val_injective.injOn⟩ :
      Σ I : Finset V, Finset (U I))) ?_ ?_
  · intro S hS
    rcases maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff S).mp hS) with
      ⟨hSind, hSdom⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      Finset.inter_subset_right, fun a ha b hb hab ↦
        hSind (Finset.inter_subset_left ha) (Finset.inter_subset_left hb) hab⟩, ?_⟩
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff_aux]
    refine ⟨fun a ha b hb hab hadj ↦ hSind (by simpa using ha) (by simpa using hb)
      (Subtype.coe_ne_coe.mpr hab) hadj, fun w hw ↦ ?_⟩
    obtain ⟨u, huS, huw⟩ := hSdom w.1 (by simpa using hw)
    have huU : u ∈ U (S ∩ J) := fun hu_bad ↦ by
      rcases hu_bad with huJ | huN
      · exact w.2 (Or.inr (Set.mem_biUnion (Finset.mem_inter.mpr ⟨huS, huJ⟩) huw))
      · rcases Set.mem_iUnion₂.mp huN with ⟨v, hvSJ, hvu⟩
        exact hSind (Finset.mem_inter.mp hvSJ).1 huS hvu.ne hvu
    exact ⟨⟨u, huU⟩, by simpa using huS, huw⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁ind := ((G.mem_maximalIndepFinsets_iff S₁).mp hS₁).1
    have hS₂ind := ((G.mem_maximalIndepFinsets_iff S₂).mp hS₂).1
    have hI : S₁ ∩ J = S₂ ∩ J := congrArg Sigma.fst heq
    ext x
    by_cases hxJ : x ∈ J
    · simpa [Finset.mem_inter, hxJ] using Finset.ext_iff.mp hI x
    · by_cases hxN : x ∈ ⋃ v ∈ S₁ ∩ J, G.neighborSet v
      · rcases Set.mem_iUnion₂.mp hxN with ⟨v, hv₁, hvx⟩
        have hv₂ : v ∈ S₂ ∩ J := hI ▸ hv₁
        exact ⟨fun h₁ ↦ (hS₁ind (Finset.mem_inter.mp hv₁).1 h₁ hvx.ne hvx).elim,
          fun h₂ ↦ (hS₂ind (Finset.mem_inter.mp hv₂).1 h₂ hvx.ne hvx).elim⟩
      · have hxU₁ : x ∈ U (S₁ ∩ J) := fun h ↦ h.elim hxJ hxN
        have hheq := (Sigma.ext_iff.mp heq).2
        have hcast : ∀ {I₁ I₂ : Finset V} (h : I₁ = I₂) {T₁ : Finset (U I₁)} {T₂ : Finset (U I₂)},
            HEq T₁ T₂ → ∀ z : U I₁, z ∈ T₁ ↔ (⟨z.1, h ▸ z.2⟩ : U I₂) ∈ T₂ := by
          rintro I₁ _ rfl T₁ _ hT z
          cases eq_of_heq hT
          rfl
        simpa using hcast hI hheq ⟨x, hxU₁⟩

/-- Uniform upper-bound corollary of `SimpleGraph.misCount_le_sum_induce_sdiff_subset`: if every
independent subset `I ⊆ J` leaves at most `M` maximal independent sets in `G - (J ∪ N(I))`,
then `G.misCount ≤ 2 ^ J.card * M`. -/
theorem misCount_le_two_pow_mul_of_subset [Finite V] (G : SimpleGraph V) (J : Finset V) {M : ℕ}
    (hM : ∀ I ⊆ J, G.IsIndepSet (I : Set V) →
      (G.induce ((J : Set V) ∪ ⋃ v ∈ I, G.neighborSet v)ᶜ).misCount ≤ M) :
    G.misCount ≤ 2 ^ J.card * M := by
  classical
  calc
    G.misCount ≤ ∑ I ∈ J.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)),
        (G.induce ((J : Set V) ∪ ⋃ v ∈ I, G.neighborSet v)ᶜ).misCount :=
      G.misCount_le_sum_induce_sdiff_subset J
    _ ≤ ∑ _I ∈ J.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)), M :=
      Finset.sum_le_sum fun I hI ↦
        hM I (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1) (Finset.mem_filter.mp hI).2
    _ = (J.powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card * M := by simp
    _ ≤ J.powerset.card * M := Nat.mul_le_mul_right M (Finset.card_filter_le _ _)
    _ = 2 ^ J.card * M := by rw [Finset.card_powerset]

/-- Fundamental vertex-deletion inequality for maximal independent sets:
`G.misCount ≤ (G.induce ({v}ᶜ)).misCount + (G.induce (G.closedNeighborSet v)ᶜ).misCount`. -/
theorem misCount_le_add_induce_compl [Finite V] (G : SimpleGraph V) (v : V) :
    G.misCount ≤ (G.induce ({v}ᶜ : Set V)).misCount +
      (G.induce (G.closedNeighborSet v)ᶜ).misCount := by
  classical
  have hle := G.misCount_le_sum_induce_sdiff_subset ({v} : Finset V)
  have hfilt : ({v} : Finset V).powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)) =
      {∅, {v}} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [IsIndepSet]⟩
    · exact ⟨Or.inr rfl, by simp [IsIndepSet]⟩
  rw [hfilt, Finset.sum_pair (Finset.singleton_ne_empty v).symm] at hle
  have h0 : ((({v} : Finset V) : Set V) ∪ ⋃ u ∈ (∅ : Finset V), G.neighborSet u)ᶜ =
      ({v}ᶜ : Set V) := by ext x; simp
  have h1 : ((({v} : Finset V) : Set V) ∪ ⋃ u ∈ ({v} : Finset V), G.neighborSet u)ᶜ =
      (G.closedNeighborSet v)ᶜ := by ext x; simp [mem_closedNeighborSet]
  rwa [G.misCount_induce_congr h0, G.misCount_induce_congr h1] at hle

end Recurrences

/-! ### 3. Disjoint Unions, Connected Components, and Maximum Degree `≤ 1` -/

section Components

variable {V W : Type*}

/-- `misCount` is multiplicative under disjoint unions of graphs. -/
theorem misCount_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).misCount = G.misCount * H.misCount := by
  classical
  rw [misCount_def, misCount_def, misCount_def, ← Finset.card_product]
  refine Finset.card_bij
    (fun S _ ↦ (S.preimage Sum.inl Sum.inl_injective.injOn,
      S.preimage Sum.inr Sum.inr_injective.injOn)) ?_ ?_ ?_
  · intro S hS
    rcases maximal_isIndepSet_coe_iff_aux.mp (((G ⊕g H).mem_maximalIndepFinsets_iff S).mp hS) with
      ⟨hSind, hSdom⟩
    refine Finset.mem_product.mpr ⟨(G.mem_maximalIndepFinsets_iff _).mpr ?_,
      (H.mem_maximalIndepFinsets_iff _).mpr ?_⟩
    · rw [maximal_isIndepSet_coe_iff_aux]
      refine ⟨fun a ha b hb hab hadj ↦
          hSind (by simpa using ha) (by simpa using hb) (Sum.inl_injective.ne hab) hadj,
        fun w hw ↦ ?_⟩
      obtain ⟨u | u, huS, huw⟩ := hSdom (Sum.inl w) (by simpa using hw)
      · exact ⟨u, by simpa using huS, huw⟩
      · simp at huw
    · rw [maximal_isIndepSet_coe_iff_aux]
      refine ⟨fun a ha b hb hab hadj ↦
          hSind (by simpa using ha) (by simpa using hb) (Sum.inr_injective.ne hab) hadj,
        fun w hw ↦ ?_⟩
      obtain ⟨u | u, huS, huw⟩ := hSdom (Sum.inr w) (by simpa using hw)
      · simp at huw
      · exact ⟨u, by simpa using huS, huw⟩
  · intro S₁ _ S₂ _ heq
    rcases Prod.mk.inj heq with ⟨hl, hr⟩
    ext (v | w)
    · simpa using Finset.ext_iff.mp hl v
    · simpa using Finset.ext_iff.mp hr w
  · rintro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rcases maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff A).mp hA) with
      ⟨hAind, hAdom⟩
    rcases maximal_isIndepSet_coe_iff_aux.mp ((H.mem_maximalIndepFinsets_iff B).mp hB) with
      ⟨hBind, hBdom⟩
    refine ⟨A.disjSum B, ((G ⊕g H).mem_maximalIndepFinsets_iff _).mpr ?_, by ext x <;> simp⟩
    rw [maximal_isIndepSet_coe_iff_aux]
    refine ⟨?_, ?_⟩
    · rintro (a | a) ha (b | b) hb hab hadj
      · exact hAind (by simpa using ha) (by simpa using hb) (fun h ↦ hab (congrArg _ h)) hadj
      · simp at hadj
      · simp at hadj
      · exact hBind (by simpa using ha) (by simpa using hb) (fun h ↦ hab (congrArg _ h)) hadj
    · rintro (w | w) hw
      · obtain ⟨u, huA, huw⟩ := hAdom w (by simpa using hw)
        exact ⟨Sum.inl u, by simpa using huA, huw⟩
      · obtain ⟨u, huB, huw⟩ := hBdom w (by simpa using hw)
        exact ⟨Sum.inr u, by simpa using huB, huw⟩

/-- Connected-component factorization: the number of maximal independent sets of a finite graph
equals the product of the counts over its connected components. -/
theorem misCount_eq_prod_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.misCount = ∏ c : G.ConnectedComponent, (G.induce c.supp).misCount := by
  classical
  simp only [misCount_def]
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun S _ c ↦ S.preimage (Subtype.val : c.supp → V) Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro S hS
    rcases maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff S).mp hS) with
      ⟨hSind, hSdom⟩
    refine Fintype.mem_piFinset.mpr fun c ↦ ((G.induce c.supp).mem_maximalIndepFinsets_iff _).mpr ?_
    rw [maximal_isIndepSet_coe_iff_aux]
    refine ⟨fun a ha b hb hab hadj ↦
        hSind (by simpa using ha) (by simpa using hb) (Subtype.coe_ne_coe.mpr hab) hadj,
      fun w hw ↦ ?_⟩
    obtain ⟨u, huS, huw⟩ := hSdom w.1 (by simpa using hw)
    exact ⟨⟨u, (c.mem_supp_congr_adj huw).mpr w.2⟩, by simpa using huS, huw⟩
  · intro S₁ _ S₂ _ heq
    ext v
    simpa using Finset.ext_iff.mp (congrFun heq (G.connectedComponentMk v))
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  · intro f hf
    have hfc := Fintype.mem_piFinset.mp hf
    let S : Finset V := Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      (f c).map (Function.Embedding.subtype _)
    have hmemS : ∀ v : V, v ∈ S ↔
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ ∈ f (G.connectedComponentMk v) := by
      intro v
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨c, hvc, hmem⟩ ↦ ?_, fun h ↦
        ⟨G.connectedComponentMk v, ConnectedComponent.connectedComponentMk_mem, h⟩⟩
      have hceq : c = G.connectedComponentMk v := ((c.mem_supp_iff v).mp hvc).symm
      subst hceq
      exact hmem
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (v : V) (hv₁ : v ∈ c₁.supp)
        (hv₂ : v ∈ c₂.supp), (⟨v, hv₁⟩ : c₁.supp) ∈ f c₁ ↔ (⟨v, hv₂⟩ : c₂.supp) ∈ f c₂ := by
      rintro c₁ _ rfl _ _ _
      rfl
    refine ⟨S, (G.mem_maximalIndepFinsets_iff S).mpr ?_, ?_⟩
    · rw [maximal_isIndepSet_coe_iff_aux]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab hadj
        have hcomp : G.connectedComponentMk a = G.connectedComponentMk b :=
          ConnectedComponent.sound hadj.reachable
        have ha' := (hmemS a).mp ha
        have hb' : ⟨b, by rw [ConnectedComponent.mem_supp_iff, hcomp]⟩ ∈
            f (G.connectedComponentMk a) :=
          (hcast hcomp.symm b ConnectedComponent.connectedComponentMk_mem _).mp ((hmemS b).mp hb)
        have hind := (maximal_isIndepSet_coe_iff_aux.mp
          (((G.induce (G.connectedComponentMk a).supp).mem_maximalIndepFinsets_iff _).mp
            (hfc (G.connectedComponentMk a)))).1
        exact hind ha' hb' (by simpa using hab) hadj
      · intro w hw
        have hdom := (maximal_isIndepSet_coe_iff_aux.mp
          (((G.induce (G.connectedComponentMk w).supp).mem_maximalIndepFinsets_iff _).mp
            (hfc (G.connectedComponentMk w)))).2
        obtain ⟨u, hu, huw⟩ := hdom ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
          fun h ↦ hw ((hmemS w).mpr h)
        exact ⟨u.1, by
          simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coe_subtype]
          exact ⟨G.connectedComponentMk w, u, hu, rfl⟩, huw⟩
    · funext c
      ext x
      have hceq : G.connectedComponentMk x.1 = c := (c.mem_supp_iff x.1).mp x.2
      simp only [Finset.mem_preimage, hmemS]
      exact hcast hceq x.1 ConnectedComponent.connectedComponentMk_mem x.2

/-- In a finite graph of maximum degree `≤ 1`, twice the number of edges equals the number of
non-isolated vertices, i.e., `|V| - |{v | d(v) = 0}|`. -/
theorem two_mul_card_edgeFinset_eq_card_sub_isolated_of_forall_degree_le_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 1) :
    2 * G.edgeFinset.card =
      Fintype.card V - (Finset.univ.filter fun v ↦ G.degree v = 0).card := by
  classical
  have hsum : ∑ v : V, G.degree v = (Finset.univ.filter fun v ↦ G.degree v = 1).card := by
    calc
      ∑ v : V, G.degree v = ∑ v : V, if G.degree v = 1 then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by have := hdeg v; split_ifs <;> omega
      _ = (Finset.univ.filter fun v ↦ G.degree v = 1).card := by simp
  have hdisj : Disjoint (Finset.univ.filter fun v ↦ G.degree v = 1)
      (Finset.univ.filter fun v ↦ G.degree v = 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega
  have hunion : (Finset.univ.filter fun v ↦ G.degree v = 1) ∪
      (Finset.univ.filter fun v ↦ G.degree v = 0) = Finset.univ := by
    ext v; have := hdeg v; simp; omega
  have hpart : (Finset.univ.filter fun v ↦ G.degree v = 1).card +
      (Finset.univ.filter fun v ↦ G.degree v = 0).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hhs := G.sum_degrees_eq_twice_card_edges
  omega

private lemma eq_of_adj_of_degree_le_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c : V} (hdeg : G.degree a ≤ 1) (hab : G.Adj a b) (hac : G.Adj a c) : b = c := by
  classical
  by_contra hbc
  have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · exact hy ▸ (G.mem_neighborFinset a b).mpr hab
    · exact hy ▸ (G.mem_neighborFinset a c).mpr hac
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hbc, G.card_neighborFinset_eq_degree] at hle
  omega

/-- Every finite graph of maximum degree `≤ 1` (a disjoint union of isolated vertices and edges)
has exactly `2 ^ G.edgeFinset.card` maximal independent sets. -/
theorem misCount_eq_two_pow_card_edgeFinset_of_forall_degree_le_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 1) :
    G.misCount = 2 ^ G.edgeFinset.card := by
  classical
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).misCount = 2 ^ c.toSimpleGraph.edgeSet.ncard := by
    intro c
    obtain ⟨u, hu⟩ := c.nonempty_supp
    have hdu : G.degree u = 0 ∨ G.degree u = 1 := by have := hdeg u; omega
    rcases hdu with h0 | h1
    · have hsupp : c.supp = {u} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hu⟩
        rcases c.reachable_of_mem_supp hu hx with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ =>
          have hpos : 0 < G.degree u := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
          omega
      have : Subsingleton c.supp := by rw [hsupp]; infer_instance
      have hedge : c.toSimpleGraph.edgeSet = ∅ := by
        ext e
        induction e with | h a b =>
          simp [Subsingleton.elim a b]
      rw [(G.induce c.supp).misCount_eq_one_of_subsingleton, hedge, Set.ncard_empty, pow_zero]
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega :
        0 < (G.neighborFinset u).card)
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      have hwc : w ∈ c.supp := (c.mem_supp_congr_adj huw).mp hu
      have hsupp : c.supp = {u, w} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hwc)⟩
        rcases c.reachable_of_mem_supp hu hx with ⟨p⟩
        suffices h : ∀ {a b : V} (q : G.Walk a b), a ∈ ({u, w} : Set V) → b ∈ ({u, w} : Set V) from
          h p (Or.inl rfl)
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons _ y _ hxy _ ih =>
          refine ih ?_
          rcases ha with ha | ha
          · rw [ha] at hxy; exact Or.inr (eq_of_adj_of_degree_le_one (hdeg u) huw hxy).symm
          · rw [ha] at hxy; exact Or.inl (eq_of_adj_of_degree_le_one (hdeg w) huw.symm hxy).symm
      let u' : c.supp := ⟨u, hu⟩
      let w' : c.supp := ⟨w, hwc⟩
      have huw' : u' ≠ w' := fun h ↦ huw.ne (congrArg Subtype.val h)
      have hmem : ∀ a : c.supp, a = u' ∨ a = w' := fun a ↦
        (hsupp ▸ a.2 : a.1 ∈ ({u, w} : Set V)).elim
          (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))
      have htop : G.induce c.supp = ⊤ := by
        ext a b
        rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
          simp [u', w', huw, huw.symm, huw', huw'.symm]
      have hcard_c : Fintype.card c.supp = 2 := by
        rw [Fintype.card_of_subtype (s := {u, w}) (fun x ↦ by simp [hsupp]),
          Finset.card_pair huw.ne]
      have hedge : c.toSimpleGraph.edgeSet = {s(u', w')} := by
        ext e
        induction e with | h a b =>
          change (G.induce c.supp).Adj a b ↔ s(a, b) = s(u', w')
          rw [htop, top_adj, Sym2.eq_iff]
          rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
            simp [huw', huw'.symm]
      have : Nonempty c.supp := ⟨u'⟩
      rw [htop, misCount_top, hcard_c, hedge, Set.ncard_singleton, pow_one]
  rw [G.misCount_eq_prod_connectedComponent]
  calc
    ∏ c : G.ConnectedComponent, (G.induce c.supp).misCount
      = ∏ c : G.ConnectedComponent, 2 ^ c.toSimpleGraph.edgeSet.ncard :=
        Finset.prod_congr rfl fun c _ ↦ hcomp c
    _ = 2 ^ ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ G.edgeSet.ncard := by rw [G.sum_connectedComponent_ncard_edgeSet]
    _ = 2 ^ G.edgeFinset.card := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

end Components

/-! ### 4. Füredi's Exact Recurrences for Paths and Cycles -/

section PathAndCycle

private def pathGraphInduceIciIso (n k : ℕ) (hk : k ≤ n) :
    (pathGraph n).induce {i : Fin n | k ≤ i.val} ≃g pathGraph (n - k) where
  toFun i := ⟨i.1.val - k, by have hi : k ≤ i.1.val := i.2; have := i.1.isLt; omega⟩
  invFun j := ⟨⟨j.val + k, by have := j.isLt; omega⟩, by simp⟩
  left_inv i := by ext; have hi : k ≤ i.1.val := i.2; dsimp; omega
  right_inv j := by ext; dsimp; omega
  map_rel_iff' := by
    intro a b
    change (pathGraph (n - k)).Adj _ _ ↔ (pathGraph n).Adj a.1 b.1
    simp only [pathGraph_adj]
    have ha : k ≤ a.1.val := a.2; have hb : k ≤ b.1.val := b.2; dsimp; omega

private def cycleGraphInduceIcoIso {n a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n - 1) :
    (cycleGraph n).induce {i : Fin n | a ≤ i.val ∧ i.val < b} ≃g pathGraph (b - a) where
  toFun i := ⟨i.1.val - a, by have hi : a ≤ i.1.val ∧ i.1.val < b := i.2; omega⟩
  invFun j := ⟨⟨j.val + a, by have := j.isLt; omega⟩, by
    have := j.isLt; exact ⟨by simp, by dsimp; omega⟩⟩
  left_inv i := by ext; have hi : a ≤ i.1.val ∧ i.1.val < b := i.2; dsimp; omega
  right_inv j := by ext; dsimp; omega
  map_rel_iff' := by
    intro u v
    change (pathGraph (b - a)).Adj _ _ ↔ (cycleGraph n).Adj u.1 v.1
    rw [pathGraph_adj, cycleGraph_adj']
    have hu : a ≤ u.1.val ∧ u.1.val < b := u.2
    have hv : a ≤ v.1.val ∧ v.1.val < b := v.2
    have := u.1.isLt; have := v.1.isLt; dsimp
    have hsub : ∀ {x y : Fin n}, 1 ≤ x.val → x.val < n - 1 → 1 ≤ y.val → y.val < n - 1 →
        ((x - y).val = 1 ↔ y.val + 1 = x.val) := by
      intro x y hx1 hx2 hy1 hy2
      rcases le_or_gt y x with hyx | hxy
      · rw [Fin.sub_val_of_le hyx]; omega
      · rw [Fin.coe_sub_iff_lt.mpr hxy]; omega
    rw [hsub (by omega) (by omega) (by omega) (by omega),
      hsub (by omega) (by omega) (by omega) (by omega)]
    omega

/-- The empty path `pathGraph 0` has `1` maximal independent set (`∅`). -/
theorem misCount_pathGraph_zero : (pathGraph 0).misCount = 1 :=
  (pathGraph 0).misCount_of_isEmpty

/-- The single-vertex path `pathGraph 1` has `1` maximal independent set. -/
theorem misCount_pathGraph_one : (pathGraph 1).misCount = 1 :=
  (pathGraph 1).misCount_eq_one_of_subsingleton

/-- The edge `pathGraph 2` has `2` maximal independent sets. -/
theorem misCount_pathGraph_two : (pathGraph 2).misCount = 2 := by
  rw [pathGraph_two_eq_top, misCount_top, Fintype.card_fin]

/-- Füredi's recurrence for paths: for every `n ≥ 3`,
`(pathGraph n).misCount = (pathGraph (n - 2)).misCount + (pathGraph (n - 3)).misCount`. -/
theorem misCount_pathGraph_eq_add {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).misCount = (pathGraph (n - 2)).misCount + (pathGraph (n - 3)).misCount := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hadj01 : (pathGraph n).Adj v₀ v₁ := pathGraph_adj.mpr (Or.inl rfl)
  let A₀ := (pathGraph n).maximalIndepFinsets.filter fun S ↦ v₀ ∈ S
  let A₁ := (pathGraph n).maximalIndepFinsets.filter fun S ↦ v₁ ∈ S
  have hunion : (pathGraph n).maximalIndepFinsets = A₀ ∪ A₁ := by
    ext S
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hS ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hv₀ : v₀ ∈ S
    · exact Or.inl ⟨hS, hv₀⟩
    · refine Or.inr ⟨hS, ?_⟩
      obtain ⟨u, huS, huv⟩ := (maximal_isIndepSet_coe_iff_aux.mp
        (((pathGraph n).mem_maximalIndepFinsets_iff S).mp hS)).2 v₀ hv₀
      have hu1 : u = v₁ := by rw [pathGraph_adj] at huv; ext; dsimp [v₀, v₁] at huv ⊢; omega
      exact hu1 ▸ huS
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro S hS₀ hS₁
    have hind := (((pathGraph n).mem_maximalIndepFinsets_iff S).mp (Finset.mem_filter.mp hS₀).1).1
    exact hind (Finset.mem_filter.mp hS₀).2 (Finset.mem_filter.mp hS₁).2 hadj01.ne hadj01
  have hset0 : ((pathGraph n).closedNeighborSet v₀)ᶜ = {i : Fin n | 2 ≤ i.val} := by
    ext i
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, pathGraph_adj, Set.mem_ofPred_eq,
      Fin.ext_iff]
    dsimp [v₀]; omega
  have hset1 : ((pathGraph n).closedNeighborSet v₁)ᶜ = {i : Fin n | 3 ≤ i.val} := by
    ext i
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, pathGraph_adj, Set.mem_ofPred_eq,
      Fin.ext_iff]
    dsimp [v₁]; omega
  rw [misCount_def, hunion, Finset.card_union_of_disjoint hdisj,
    (pathGraph n).card_filter_mem_maximalIndepFinsets v₀,
    (pathGraph n).card_filter_mem_maximalIndepFinsets v₁,
    (pathGraph n).misCount_induce_congr hset0, (pathGraph n).misCount_induce_congr hset1,
    misCount_congr (pathGraphInduceIciIso n 2 (by omega)),
    misCount_congr (pathGraphInduceIciIso n 3 (by omega))]

/-- The 3-vertex path `pathGraph 3` has `2` maximal independent sets. -/
theorem misCount_pathGraph_three : (pathGraph 3).misCount = 2 := by
  rw [misCount_pathGraph_eq_add (le_refl 3), misCount_pathGraph_one, misCount_pathGraph_zero]

/-- The 3-cycle `cycleGraph 3` has `3` maximal independent sets. -/
theorem misCount_cycleGraph_three : (cycleGraph 3).misCount = 3 := by
  rw [cycleGraph_three_eq_top, misCount_top, Fintype.card_fin]

/-- The 4-cycle `cycleGraph 4` has `2` maximal independent sets (`{0, 2}` and `{1, 3}`). -/
theorem misCount_cycleGraph_four : (cycleGraph 4).misCount = 2 := by
  classical
  have hset : (cycleGraph 4).maximalIndepFinsets = {{(0 : Fin 4), 2}, {1, 3}} := by
    ext S
    simp only [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff_aux, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hind, hdom⟩
      by_cases h0 : (0 : Fin 4) ∈ S
      · left
        have h1 : (1 : Fin 4) ∉ S := fun h ↦ hind h0 h (by decide) (by decide)
        have h3 : (3 : Fin 4) ∉ S := fun h ↦ hind h h0 (by decide) (by decide)
        have h2 : (2 : Fin 4) ∈ S := by
          by_contra h2
          obtain ⟨u, huS, hu2⟩ := hdom 2 h2
          fin_cases u <;> first | exact h1 huS | exact h3 huS | exact absurd hu2 (by decide)
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · right
        obtain ⟨u, huS, hu0⟩ := hdom 0 h0
        have h13 : (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S := by
          fin_cases u <;> first | exact Or.inl huS | exact Or.inr huS | exact absurd hu0 (by decide)
        have h2 : (2 : Fin 4) ∉ S := fun h2 ↦ h13.elim
          (fun h1 ↦ hind h1 h2 (by decide) (by decide))
          (fun h3 ↦ hind h2 h3 (by decide) (by decide))
        have h1 : (1 : Fin 4) ∈ S := by
          by_contra h1
          obtain ⟨w, hwS, hw1⟩ := hdom 1 h1
          fin_cases w <;> first | exact h0 hwS | exact h2 hwS | exact absurd hw1 (by decide)
        have h3 : (3 : Fin 4) ∈ S := by
          by_contra h3
          obtain ⟨w, hwS, hw3⟩ := hdom 3 h3
          fin_cases w <;> first | exact h0 hwS | exact h2 hwS | exact absurd hw3 (by decide)
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    · rintro (rfl | rfl)
      · refine ⟨fun a ha b hb _ ↦ ?_, fun w hw ↦ ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
        · fin_cases w
          · simp at hw
          · exact ⟨0, by simp, by decide⟩
          · simp at hw
          · exact ⟨0, by simp, by decide⟩
      · refine ⟨fun a ha b hb _ ↦ ?_, fun w hw ↦ ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
        · fin_cases w
          · exact ⟨1, by simp, by decide⟩
          · simp at hw
          · exact ⟨1, by simp, by decide⟩
          · simp at hw
  rw [misCount_def, hset, Finset.card_pair (by decide)]

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b; have := a.isLt; have := b.isLt
    rcases le_or_gt b a with hba | hab
    · rw [Fin.sub_val_of_le hba]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hab]; omega
  rw [hsub u v, hsub v u]
  tauto

private lemma notMem_setClosedNeighborSet_pair {V : Type*} (G : SimpleGraph V) (x y i : V) :
    i ∉ G.setClosedNeighborSet ({x, y} : Set V) ↔
      i ≠ x ∧ i ≠ y ∧ ¬ G.Adj x i ∧ ¬ G.Adj y i := by
  simp only [mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    not_exists, not_and]
  exact ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨hx, hy, h x (Or.inl rfl), h y (Or.inr rfl)⟩,
    fun ⟨hx, hy, hax, hay⟩ ↦ ⟨⟨hx, hy⟩, fun _ hv ↦ hv.elim (fun h ↦ h ▸ hax) (fun h ↦ h ▸ hay)⟩⟩

private lemma card_filter_pair_cycleGraph {n a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n - 1)
    {x y : Fin n} (hnxy : ¬ (cycleGraph n).Adj x y)
    (hset : ((cycleGraph n).setClosedNeighborSet (({x, y} : Finset (Fin n)) : Set (Fin n)))ᶜ =
      {i : Fin n | a ≤ i.val ∧ i.val < b}) :
    ((cycleGraph n).maximalIndepFinsets.filter fun S ↦ ({x, y} : Finset _) ⊆ S).card =
      (pathGraph (b - a)).misCount := by
  classical
  have hind : (cycleGraph n).IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
    intro p hp q hq hpq hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq rfl
    · exact hnxy hadj
    · exact hnxy hadj.symm
    · exact hpq rfl
  rw [(cycleGraph n).card_filter_subset_maximalIndepFinsets hind,
    (cycleGraph n).misCount_induce_congr hset,
    misCount_congr (cycleGraphInduceIcoIso ha hb)]

private lemma misCount_cycleGraph_eq_sum_pathGraph_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).misCount =
      (pathGraph (n - 3)).misCount + (pathGraph (n - 5)).misCount +
        2 * (pathGraph (n - 6)).misCount := by
  classical
  have hn3 : 3 ≤ n := by omega
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let vm₂ : Fin n := ⟨n - 2, by omega⟩
  let vm₁ : Fin n := ⟨n - 1, by omega⟩
  have hadj01 : (cycleGraph n).Adj v₀ v₁ := (cycleGraph_adj_iff_val hn3 v₀ v₁).mpr (Or.inl rfl)
  have hadj0m1 : (cycleGraph n).Adj v₀ vm₁ :=
    (cycleGraph_adj_iff_val hn3 v₀ vm₁).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hadj12 : (cycleGraph n).Adj v₁ v₂ := (cycleGraph_adj_iff_val hn3 v₁ v₂).mpr (Or.inl rfl)
  have hadjm21 : (cycleGraph n).Adj vm₂ vm₁ :=
    (cycleGraph_adj_iff_val hn3 vm₂ vm₁).mpr (Or.inl (by dsimp [vm₂, vm₁]; omega))
  let A₀ := (cycleGraph n).maximalIndepFinsets.filter fun S ↦ v₀ ∈ S
  let A₁ := (cycleGraph n).maximalIndepFinsets.filter fun S ↦ ({v₁, vm₁} : Finset _) ⊆ S
  let A₂ := (cycleGraph n).maximalIndepFinsets.filter fun S ↦ ({v₁, vm₂} : Finset _) ⊆ S
  let A₃ := (cycleGraph n).maximalIndepFinsets.filter fun S ↦ ({v₂, vm₁} : Finset _) ⊆ S
  have hcov : (cycleGraph n).maximalIndepFinsets = A₀ ∪ (A₁ ∪ (A₂ ∪ A₃)) := by
    ext S
    simp only [A₀, A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    refine ⟨fun hS ↦ ?_, by tauto⟩
    rcases maximal_isIndepSet_coe_iff_aux.mp
      (((cycleGraph n).mem_maximalIndepFinsets_iff S).mp hS) with ⟨_, hdom⟩
    by_cases h0 : v₀ ∈ S
    · exact Or.inl ⟨hS, h0⟩
    · right
      obtain ⟨u, huS, hu0⟩ := hdom v₀ h0
      rw [cycleGraph_adj_iff_val hn3] at hu0
      have h1m1 : v₁ ∈ S ∨ vm₁ ∈ S :=
        (show u.val = 1 ∨ u.val = n - 1 by dsimp [v₀] at hu0; omega).elim
          (fun h ↦ Or.inl ((Fin.ext h : u = v₁) ▸ huS))
          (fun h ↦ Or.inr ((Fin.ext h : u = vm₁) ▸ huS))
      by_cases h1 : v₁ ∈ S
      · by_cases hm1 : vm₁ ∈ S
        · exact Or.inl ⟨hS, h1, hm1⟩
        · refine Or.inr (Or.inl ⟨hS, h1, ?_⟩)
          obtain ⟨w, hwS, hwm1⟩ := hdom vm₁ hm1
          rw [cycleGraph_adj_iff_val hn3] at hwm1
          exact (show w.val = 0 ∨ w.val = n - 2 by dsimp [vm₁] at hwm1; omega).elim
            (fun h ↦ (h0 ((Fin.ext h : w = v₀) ▸ hwS)).elim)
            (fun h ↦ (Fin.ext h : w = vm₂) ▸ hwS)
      · refine Or.inr (Or.inr ⟨hS, ?_, h1m1.resolve_left h1⟩)
        obtain ⟨w, hwS, hw1⟩ := hdom v₁ h1
        rw [cycleGraph_adj_iff_val hn3] at hw1
        exact (show w.val = 0 ∨ w.val = 2 by dsimp [v₁] at hw1; omega).elim
          (fun h ↦ (h0 ((Fin.ext h : w = v₀) ▸ hwS)).elim)
          (fun h ↦ (Fin.ext h : w = v₂) ▸ hwS)
  have hd01 : Disjoint A₀ (A₁ ∪ (A₂ ∪ A₃)) := by
    rw [Finset.disjoint_left]
    intro S hS₀ hS'
    have h0 := (Finset.mem_filter.mp hS₀).2
    have hind := (((cycleGraph n).mem_maximalIndepFinsets_iff S).mp (Finset.mem_filter.mp hS₀).1).1
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at hS'
    rcases hS' with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, hm1⟩
    · exact hind h0 h1 hadj01.ne hadj01
    · exact hind h0 h1 hadj01.ne hadj01
    · exact hind h0 hm1 hadj0m1.ne hadj0m1
  have hd12 : Disjoint A₁ (A₂ ∪ A₃) := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS'
    rcases Finset.mem_filter.mp hS₁ with ⟨hS, h1m1⟩
    have hind := (((cycleGraph n).mem_maximalIndepFinsets_iff S).mp hS).1
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1m1
    simp only [A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at hS'
    rcases hS' with ⟨_, _, hm2⟩ | ⟨_, h2, _⟩
    · exact hind hm2 h1m1.2 hadjm21.ne hadjm21
    · exact hind h1m1.1 h2 hadj12.ne hadj12
  have hd23 : Disjoint A₂ A₃ := by
    rw [Finset.disjoint_left]
    intro S hS₂ hS₃
    rcases Finset.mem_filter.mp hS₂ with ⟨hS, h1m2⟩
    have hind := (((cycleGraph n).mem_maximalIndepFinsets_iff S).mp hS).1
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1m2
    have h2m1 := (Finset.mem_filter.mp hS₃).2
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h2m1
    exact hind h1m2.1 h2m1.1 hadj12.ne hadj12
  have hA₀ : A₀.card = (pathGraph (n - 3)).misCount := by
    rw [(cycleGraph n).card_filter_mem_maximalIndepFinsets v₀]
    have hset : ((cycleGraph n).closedNeighborSet v₀)ᶜ =
        {i : Fin n | 2 ≤ i.val ∧ i.val < n - 1} := by
      ext i
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, cycleGraph_adj_iff_val hn3,
        Set.mem_ofPred_eq, Fin.ext_iff]
      have := i.isLt; dsimp [v₀]; omega
    rw [(cycleGraph n).misCount_induce_congr hset,
      misCount_congr (cycleGraphInduceIcoIso (n := n) (a := 2) (b := n - 1)
        (by omega) (by omega)), show n - 1 - 2 = n - 3 by omega]
  have hpair_set : ∀ (x y : Fin n) (a b : ℕ),
      (∀ i : Fin n, (i.val ≠ x.val ∧ i.val ≠ y.val ∧
          ¬ (x.val + 1 = i.val ∨ i.val + 1 = x.val ∨ (x.val = 0 ∧ i.val = n - 1) ∨
              (i.val = 0 ∧ x.val = n - 1)) ∧
          ¬ (y.val + 1 = i.val ∨ i.val + 1 = y.val ∨ (y.val = 0 ∧ i.val = n - 1) ∨
              (i.val = 0 ∧ y.val = n - 1))) ↔ a ≤ i.val ∧ i.val < b) →
      ((cycleGraph n).setClosedNeighborSet (({x, y} : Finset (Fin n)) : Set (Fin n)))ᶜ =
        {i : Fin n | a ≤ i.val ∧ i.val < b} := by
    intro x y a b hiff
    ext i
    simp only [Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton,
      notMem_setClosedNeighborSet_pair, cycleGraph_adj_iff_val hn3, Set.mem_ofPred_eq,
      ne_eq, Fin.ext_iff]
    exact hiff i
  have hA₁ : A₁.card = (pathGraph (n - 5)).misCount := by
    rw [card_filter_pair_cycleGraph (a := 3) (b := n - 2) (by omega) (by omega)
      (by rw [cycleGraph_adj_iff_val hn3]; dsimp [v₁, vm₁]; omega)
      (hpair_set v₁ vm₁ 3 (n - 2) fun i ↦ by have := i.isLt; dsimp [v₁, vm₁]; omega),
      show n - 2 - 3 = n - 5 by omega]
  have hA₂ : A₂.card = (pathGraph (n - 6)).misCount := by
    rw [card_filter_pair_cycleGraph (a := 3) (b := n - 3) (by omega) (by omega)
      (by rw [cycleGraph_adj_iff_val hn3]; dsimp [v₁, vm₂]; omega)
      (hpair_set v₁ vm₂ 3 (n - 3) fun i ↦ by have := i.isLt; dsimp [v₁, vm₂]; omega),
      show n - 3 - 3 = n - 6 by omega]
  have hA₃ : A₃.card = (pathGraph (n - 6)).misCount := by
    rw [card_filter_pair_cycleGraph (a := 4) (b := n - 2) (by omega) (by omega)
      (by rw [cycleGraph_adj_iff_val hn3]; dsimp [v₂, vm₁]; omega)
      (hpair_set v₂ vm₁ 4 (n - 2) fun i ↦ by have := i.isLt; dsimp [v₂, vm₁]; omega),
      show n - 2 - 4 = n - 6 by omega]
  rw [misCount_def, hcov, Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hd23, hA₀, hA₁, hA₂, hA₃]
  omega

/-- The 5-cycle `cycleGraph 5` has `5` maximal independent sets. -/
theorem misCount_cycleGraph_five : (cycleGraph 5).misCount = 5 := by
  rw [misCount_cycleGraph_eq_sum_pathGraph_ge_five (le_refl 5), misCount_pathGraph_two,
    misCount_pathGraph_zero]

/-- Füredi's cycle-to-path decomposition: for every `n ≥ 6`,
`(cycleGraph n).misCount = (pathGraph (n - 3)).misCount + (pathGraph (n - 5)).misCount +
  2 * (pathGraph (n - 6)).misCount`. -/
theorem misCount_cycleGraph_eq_sum_pathGraph {n : ℕ} (hn : 6 ≤ n) :
    (cycleGraph n).misCount =
      (pathGraph (n - 3)).misCount + (pathGraph (n - 5)).misCount +
        2 * (pathGraph (n - 6)).misCount :=
  misCount_cycleGraph_eq_sum_pathGraph_ge_five (by omega)

/-- Füredi's recurrence for cycles: for every `n ≥ 6`,
`(cycleGraph n).misCount = (cycleGraph (n - 2)).misCount + (cycleGraph (n - 3)).misCount`. -/
theorem misCount_cycleGraph_eq_add {n : ℕ} (hn : 6 ≤ n) :
    (cycleGraph n).misCount = (cycleGraph (n - 2)).misCount + (cycleGraph (n - 3)).misCount := by
  have hP4 : (pathGraph 4).misCount = 3 := by
    rw [misCount_pathGraph_eq_add (by omega), misCount_pathGraph_two, misCount_pathGraph_one]
  have hP5 : (pathGraph 5).misCount = 4 := by
    rw [misCount_pathGraph_eq_add (by omega), misCount_pathGraph_three, misCount_pathGraph_two]
  have hC6 : (cycleGraph 6).misCount = 5 := by
    rw [misCount_cycleGraph_eq_sum_pathGraph (le_refl 6), misCount_pathGraph_three,
      misCount_pathGraph_one, misCount_pathGraph_zero]
  by_cases h9 : 9 ≤ n
  · rw [misCount_cycleGraph_eq_sum_pathGraph hn,
      misCount_cycleGraph_eq_sum_pathGraph (n := n - 2) (by omega),
      misCount_cycleGraph_eq_sum_pathGraph (n := n - 3) (by omega),
      misCount_pathGraph_eq_add (n := n - 3) (by omega),
      misCount_pathGraph_eq_add (n := n - 5) (by omega),
      misCount_pathGraph_eq_add (n := n - 6) (by omega)]
    have h1 : n - 3 - 2 = n - 2 - 3 := by omega
    have h3 : n - 5 - 2 = n - 2 - 5 := by omega
    have h4 : n - 5 - 3 = n - 3 - 5 := by omega
    have h5 : n - 6 - 2 = n - 2 - 6 := by omega
    have h6 : n - 6 - 3 = n - 3 - 6 := by omega
    rw [h1, h3, h4, h5, h6]
    omega
  · have hcases : n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hC6, misCount_cycleGraph_four, misCount_cycleGraph_three]
    · rw [misCount_cycleGraph_eq_sum_pathGraph (by omega), hP4, misCount_pathGraph_two,
        misCount_pathGraph_one, misCount_cycleGraph_five, misCount_cycleGraph_four]
    · rw [misCount_cycleGraph_eq_sum_pathGraph (by omega), hP5, misCount_pathGraph_three,
        misCount_pathGraph_two, hC6, misCount_cycleGraph_five]

end PathAndCycle

end SimpleGraph
