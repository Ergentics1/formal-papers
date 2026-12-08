module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import PaperLib.Combinatorics.SimpleGraph.ErdosKoRado
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Well-Covered Graphs, Pendant Perfect Matchings, and the Holroyd–Talbot Conjecture

This module develops inclusion-maximal independent sets as independent dominating sets, the minimum
maximal independent cardinality `SimpleGraph.minMaximalIndepCard`, well-covered
(`SimpleGraph.IsWellCovered`) and very well-covered (`SimpleGraph.IsVeryWellCovered`) graphs,
closed-neighborhood deletion heredity and inclusion obstructions, the spanning pendant-edge
subgraph `SimpleGraph.pendantEdgeSubgraph`, unit-leaf coronas `SimpleGraph.coronaK1`, and the
Holroyd–Talbot conjecture (`SimpleGraph.HolroydTalbotConjectureFor`,
`SimpleGraph.HolroydTalbotConjecture`).

## Main declarations

- `SimpleGraph.maximal_isIndepSet_iff_isDominatingSet`, `SimpleGraph.minMaximalIndepCard`,
  `SimpleGraph.IsWellCovered`, `SimpleGraph.IsVeryWellCovered`: maximal independent domination,
  `μ(G)`, well-covered and very well-covered graphs, bounds, isomorphism invariance, and `⊥`/`⊤`.
- `SimpleGraph.maximal_isIndepSet_induce_compl_setClosedNeighborSet_iff`,
  `SimpleGraph.IsWellCovered.card_le_card_of_setClosedNeighborSet_subset`,
  `SimpleGraph.IsWellCovered.eq_of_adj_unique_adj`,
  `SimpleGraph.IsWellCovered.induce_compl_setClosedNeighborSet`,
  `SimpleGraph.isWellCovered_iff_forall_connectedComponent`: heredity, inclusion obstruction,
  twin-pendant exclusion, and component decomposition.
- `SimpleGraph.pendantEdgeSubgraph`,
  `SimpleGraph.two_mul_card_eq_of_mem_maximalIndepFinsets_of_isPerfectMatching_pendantEdgeSubgraph`,
  `SimpleGraph.isWellCovered_of_isPerfectMatching_pendantEdgeSubgraph`,
  `SimpleGraph.isVeryWellCovered_of_isPerfectMatching_pendantEdgeSubgraph`: pendant-edge subgraph
  and perfect-matching sufficiency.
- `SimpleGraph.isPerfectMatching_pendantEdgeSubgraph_coronaK1`,
  `SimpleGraph.isWellCovered_coronaK1`, `SimpleGraph.isVeryWellCovered_coronaK1`,
  `SimpleGraph.mem_indepSetsOfCard_card_coronaK1_iff`, `SimpleGraph.coronaK1InduceInlIso`,
  `SimpleGraph.coronaK1InduceInrIsoBot`, `SimpleGraph.isEscapePath_coronaK1_inl_inr`,
  `SimpleGraph.card_indepStar_coronaK1_inl_le_inr`: unit-leaf corona API and star dominance.
- `SimpleGraph.HolroydTalbotConjectureFor`, `SimpleGraph.HolroydTalbotConjecture`,
  `SimpleGraph.HolroydTalbotConjecture.apply`,
  `SimpleGraph.holroydTalbotConjecture_iff_forall_fintype`,
  `SimpleGraph.holroydTalbotConjectureFor_iff_div_two`,
  `SimpleGraph.holroydTalbotConjectureFor_bot`,
  `SimpleGraph.holroydTalbotConjectureFor_of_minMaximalIndepCard_le_three`, and small cycle/path
  classifications.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Minimum Maximal Independent Cardinality, Well-Covered, and Very Well-Covered Graphs -/

section MinMaximalIndepAndWellCovered
variable {V W : Type*}

/-- `S : Set V` is inclusion-maximal independent in `G` iff `S` is independent and dominating. -/
theorem maximal_isIndepSet_iff_isDominatingSet {G : SimpleGraph V} {S : Set V} :
    Maximal G.IsIndepSet S ↔ G.IsIndepSet S ∧ G.IsDominatingSet S := by
  rw [isMaximalIndepSet_iff, isDominatingSet_iff]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun u ↦ or_iff_not_imp_left.mpr fun huS ↦ ?_⟩,
    fun ⟨hS, hdom⟩ ↦ ⟨hS, fun T hT hST u huT ↦ ?_⟩⟩
  · by_contra! hno
    have hins : G.IsIndepSet (insert u S) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      exacts [(hab rfl).elim, hno b hb, fun hadj ↦ hno a ha hadj.symm, hS ha hb hab]
    exact huS (hmax (insert u S) hins (Set.subset_insert u S) (Set.mem_insert u S))
  · by_contra huS; obtain ⟨v, hvS, huv⟩ := (hdom u).resolve_left huS
    exact hT huT (hST hvS) huv.ne huv

/-- Every inclusion-maximal independent set of `G` dominates `G`. -/
theorem isDominatingSet_of_maximal_isIndepSet {G : SimpleGraph V} {S : Set V}
    (h : Maximal G.IsIndepSet S) : G.IsDominatingSet S :=
  (maximal_isIndepSet_iff_isDominatingSet.mp h).2

/-- Every finite simple graph has a nonempty finset `G.maximalIndepFinsets`. -/
theorem maximalIndepFinsets_nonempty [Finite V] (G : SimpleGraph V) :
    G.maximalIndepFinsets.Nonempty :=
  let ⟨S, hS⟩ := G.exists_maximal_isIndepSet; ⟨S, (G.mem_maximalIndepFinsets_iff S).mpr hS⟩

/-- The **minimum maximal independent cardinality** `μ(G)` of a finite simple graph `G`. -/
noncomputable def minMaximalIndepCard [Finite V] (G : SimpleGraph V) : ℕ :=
  (G.maximalIndepFinsets.image Finset.card).min' (G.maximalIndepFinsets_nonempty.image Finset.card)

theorem minMaximalIndepCard_def [Finite V] (G : SimpleGraph V) :
    G.minMaximalIndepCard = (G.maximalIndepFinsets.image Finset.card).min'
      (G.maximalIndepFinsets_nonempty.image Finset.card) := rfl

/-- Every `S ∈ G.maximalIndepFinsets` has cardinality at least `G.minMaximalIndepCard`. -/
theorem minMaximalIndepCard_le_card_of_mem_maximalIndepFinsets [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : S ∈ G.maximalIndepFinsets) : G.minMaximalIndepCard ≤ S.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hS)

/-- Some maximal independent finset `S ∈ G.maximalIndepFinsets` attains `G.minMaximalIndepCard`. -/
theorem exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard [Finite V]
    (G : SimpleGraph V) : ∃ S ∈ G.maximalIndepFinsets, S.card = G.minMaximalIndepCard :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem le_minMaximalIndepCard_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.minMaximalIndepCard ↔ ∀ S ∈ G.maximalIndepFinsets, k ≤ S.card := by
  simp [minMaximalIndepCard_def]

/-- For every finite simple graph `G`, `G.minMaximalIndepCard ≤ G.indepNum`. -/
theorem minMaximalIndepCard_le_indepNum [Finite V] (G : SimpleGraph V) :
    G.minMaximalIndepCard ≤ G.indepNum := by
  obtain ⟨S, hS, hcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  exact hcard ▸ ((G.mem_maximalIndepFinsets_iff S).mp hS).prop.card_le_indepNum

/-- For every finite simple graph `G`, `G.dominationNumber ≤ G.minMaximalIndepCard`. -/
theorem dominationNumber_le_minMaximalIndepCard [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.minMaximalIndepCard := by
  obtain ⟨S, hS, hcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet
    (isDominatingSet_of_maximal_isIndepSet ((G.mem_maximalIndepFinsets_iff S).mp hS))

private lemma maximal_isIndepSet_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : Maximal H.IsIndepSet (e '' S) ↔ Maximal G.IsIndepSet S := by
  rw [maximal_isIndepSet_iff_isDominatingSet, maximal_isIndepSet_iff_isDominatingSet,
    e.isDominatingSet_image_iff]
  refine and_congr_left fun _ ↦ ⟨fun hH x hx y hy hne hadj ↦ hH (Set.mem_image_of_mem e hx)
    (Set.mem_image_of_mem e hy) (e.injective.ne hne) (e.map_adj_iff.mpr hadj),
    fun hG x hx y hy hne hadj ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
  exact hG hx' hy' (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)

/-- Graph isomorphisms map `G.maximalIndepFinsets` onto `H.maximalIndepFinsets`. -/
theorem Iso.map_maximalIndepFinsets [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.maximalIndepFinsets.map e.toEquiv.finsetCongr.toEmbedding = H.maximalIndepFinsets := by
  ext T; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_maximalIndepFinsets_iff]
  refine ⟨?_, fun hT ↦ ⟨e.symm.toEquiv.finsetCongr T, ?_,
    e.toEquiv.finsetCongr.apply_symm_apply T⟩⟩
  · rintro ⟨S, hS, rfl⟩
    have hcoe : ((e.toEquiv.finsetCongr S : Finset W) : Set W) = e '' (S : Set V) := by
      simp [Equiv.finsetCongr_apply]
    exact hcoe ▸ (maximal_isIndepSet_image_iso e).mpr hS
  · have hcoe : ((e.symm.toEquiv.finsetCongr T : Finset V) : Set V) = e.symm '' (T : Set W) := by
      simp [Equiv.finsetCongr_apply]
    exact hcoe ▸ (maximal_isIndepSet_image_iso e.symm).mpr hT

/-- Isomorphic finite graphs have equal `minMaximalIndepCard`. -/
theorem Iso.minMaximalIndepCard_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.minMaximalIndepCard = H.minMaximalIndepCard := by
  refine le_antisymm (le_minMaximalIndepCard_iff.mpr fun T hT ↦ ?_)
    (le_minMaximalIndepCard_iff.mpr fun S hS ↦ ?_)
  · rw [← e.map_maximalIndepFinsets, Finset.mem_map] at hT; obtain ⟨S, hS, rfl⟩ := hT
    simpa [Equiv.finsetCongr_apply] using minMaximalIndepCard_le_card_of_mem_maximalIndepFinsets hS
  · have hT : e.toEquiv.finsetCongr S ∈ H.maximalIndepFinsets := e.map_maximalIndepFinsets ▸
      Finset.mem_map_of_mem e.toEquiv.finsetCongr.toEmbedding hS
    simpa [Equiv.finsetCongr_apply] using minMaximalIndepCard_le_card_of_mem_maximalIndepFinsets hT

@[simp] theorem minMaximalIndepCard_bot [Fintype V] :
    (⊥ : SimpleGraph V).minMaximalIndepCard = Fintype.card V := by
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  have hdom := isDominatingSet_iff.mp
    (isDominatingSet_of_maximal_isIndepSet (((⊥ : SimpleGraph V).mem_maximalIndepFinsets_iff S).mp
      hS))
  have hS_eq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu; obtain ⟨_, _, hadj⟩ := (hdom u).resolve_left hu; exact hadj
  rw [← hcard, hS_eq, Finset.card_univ]

@[simp] theorem minMaximalIndepCard_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.minMaximalIndepCard = 0 := by
  obtain ⟨S, _, hcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  rw [← hcard, Subsingleton.elim S ∅, Finset.card_empty]

@[simp] theorem minMaximalIndepCard_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).minMaximalIndepCard = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (le_minMaximalIndepCard_iff.mpr fun S hS ↦ ?_)
  · have hv₀ : ({v₀} : Finset V) ∈ (⊤ : SimpleGraph V).maximalIndepFinsets := by
      rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_iff_isDominatingSet,
        Finset.coe_singleton, isDominatingSet_iff]
      exact ⟨by simp [IsIndepSet], fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
        ⟨v₀, rfl, Set.notMem_singleton_iff.mp hu⟩⟩
    simpa using minMaximalIndepCard_le_card_of_mem_maximalIndepFinsets hv₀
  · have hdom := isDominatingSet_iff.mp
      (isDominatingSet_of_maximal_isIndepSet
        (((⊤ : SimpleGraph V).mem_maximalIndepFinsets_iff S).mp hS))
    by_cases hvS : v₀ ∈ S
    · exact Finset.card_pos.mpr ⟨v₀, hvS⟩
    · obtain ⟨w, hwS, _⟩ := (hdom v₀).resolve_left hvS; exact Finset.card_pos.mpr ⟨w, hwS⟩

/-- A simple graph `G` is **well-covered** (`G.IsWellCovered`) if all inclusion-maximal independent
sets of `G` have the same extended cardinality `Set.encard`. -/
def IsWellCovered (G : SimpleGraph V) : Prop :=
  ∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T → S.encard = T.encard

theorem isWellCovered_def (G : SimpleGraph V) :
    G.IsWellCovered = (∀ ⦃S T : Set V⦄, Maximal G.IsIndepSet S → Maximal G.IsIndepSet T →
      S.encard = T.encard) := rfl

theorem isWellCovered_iff_maximalIndepFinsets [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔
      ∀ S ∈ G.maximalIndepFinsets, ∀ T ∈ G.maximalIndepFinsets, S.card = T.card := by
  refine ⟨fun hG S hS T hT ↦ ?_, fun h S T hS hT ↦ ?_⟩
  · have heq := hG ((G.mem_maximalIndepFinsets_iff S).mp hS)
      ((G.mem_maximalIndepFinsets_iff T).mp hT)
    rwa [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at heq
  · have hS' : S.toFinite.toFinset ∈ G.maximalIndepFinsets := by simpa using hS
    have hT' : T.toFinite.toFinset ∈ G.maximalIndepFinsets := by simpa using hT
    rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard, h _ hS' _ hT']

private lemma exists_mem_maximalIndepFinsets_card_eq_indepNum [Finite V] (G : SimpleGraph V) :
    ∃ S ∈ G.maximalIndepFinsets, S.card = G.indepNum := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨S, (G.mem_maximalIndepFinsets_iff S).mpr ⟨hS.isIndepSet, fun T hT hST x hxT ↦ ?_⟩,
    hS.card_eq⟩
  classical
  by_contra hxS; let T' := T.toFinite.toFinset
  have hT'_ind : G.IsIndepSet (T' : Set V) := by simpa [T'] using hT
  have hsub : S ⊂ T' := (Finset.ssubset_iff_of_subset fun y hy ↦
    T.toFinite.mem_toFinset.mpr (hST hy)).mpr ⟨x, T.toFinite.mem_toFinset.mpr hxT, hxS⟩
  exact not_le_of_gt (hS.card_eq ▸ Finset.card_lt_card hsub) hT'_ind.card_le_indepNum

theorem isWellCovered_iff_forall_card_eq_indepNum [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔ ∀ S ∈ G.maximalIndepFinsets, S.card = G.indepNum := by
  rw [isWellCovered_iff_maximalIndepFinsets]
  obtain ⟨M, hM, hMcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_indepNum
  exact ⟨fun h S hS ↦ (h S hS M hM).trans hMcard, fun h S hS T hT ↦ (h S hS).trans (h T hT).symm⟩

theorem isWellCovered_iff_minMaximalIndepCard_eq_indepNum [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔ G.minMaximalIndepCard = G.indepNum := by
  rw [isWellCovered_iff_forall_card_eq_indepNum]
  refine ⟨fun h ↦ ?_, fun h S hS ↦ le_antisymm
    (((G.mem_maximalIndepFinsets_iff S).mp hS).prop.card_le_indepNum)
    (h ▸ minMaximalIndepCard_le_card_of_mem_maximalIndepFinsets hS)⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  exact hcard.symm.trans (h S hS)

theorem Iso.isWellCovered_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsWellCovered ↔ H.IsWellCovered := by
  refine ⟨fun hG S T hS hT ↦ ?_, fun hH S T hS hT ↦ ?_⟩
  · simpa [e.symm.injective.encard_image] using hG ((maximal_isIndepSet_image_iso e.symm).mpr hS)
      ((maximal_isIndepSet_image_iso e.symm).mpr hT)
  · simpa [e.injective.encard_image] using hH ((maximal_isIndepSet_image_iso e).mpr hS)
      ((maximal_isIndepSet_image_iso e).mpr hT)

@[simp] theorem isWellCovered_bot : (⊥ : SimpleGraph V).IsWellCovered := by
  intro S T hS hT
  have huniv : ∀ {U : Set V}, Maximal (⊥ : SimpleGraph V).IsIndepSet U → U = Set.univ :=
    fun {U} hU ↦ Set.eq_univ_of_forall fun u ↦ by
      by_contra hu
      obtain ⟨_, _, hadj⟩ :=
        (isDominatingSet_iff.mp (isDominatingSet_of_maximal_isIndepSet hU) u).resolve_left hu
      exact hadj
  rw [huniv hS, huniv hT]

@[simp] theorem isWellCovered_top : (⊤ : SimpleGraph V).IsWellCovered := by
  intro S T hS hT
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hcard1 : ∀ {U : Set V}, Maximal (⊤ : SimpleGraph V).IsIndepSet U → U.encard = 1 := by
      intro U hU
      have hdom := isDominatingSet_iff.mp (isDominatingSet_of_maximal_isIndepSet hU)
      obtain ⟨u, huU⟩ : U.Nonempty := by
        by_cases hvU : v₀ ∈ U; · exact ⟨v₀, hvU⟩
        · obtain ⟨w, hwU, _⟩ := (hdom v₀).resolve_left hvU; exact ⟨w, hwU⟩
      rw [Set.eq_singleton_iff_unique_mem.mpr ⟨huU, fun x hxU ↦
        by_contra fun hxu ↦ hU.prop hxU huU hxu hxu⟩, Set.encard_singleton]
    rw [hcard1 hS, hcard1 hT]
  · rw [not_nonempty_iff] at hne; rw [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty T]

/-- A finite simple graph `G` is **very well-covered** (`G.IsVeryWellCovered`) if `G` is
well-covered, has no isolated vertices, and `2 * G.minMaximalIndepCard = Fintype.card V`. -/
def IsVeryWellCovered [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsWellCovered ∧ G.HasNoIsolatedVertices ∧ 2 * G.minMaximalIndepCard = Fintype.card V

theorem isVeryWellCovered_def [Fintype V] (G : SimpleGraph V) :
    G.IsVeryWellCovered =
      (G.IsWellCovered ∧ G.HasNoIsolatedVertices ∧ 2 * G.minMaximalIndepCard = Fintype.card V) :=
  rfl

theorem isVeryWellCovered_iff [Fintype V] {G : SimpleGraph V} :
    G.IsVeryWellCovered ↔
      G.IsWellCovered ∧ G.HasNoIsolatedVertices ∧ 2 * G.indepNum = Fintype.card V := by
  rw [isVeryWellCovered_def]
  exact and_congr_right fun hwc ↦ and_congr_right fun _ ↦ by
    rw [isWellCovered_iff_minMaximalIndepCard_eq_indepNum.mp hwc]

theorem Iso.isVeryWellCovered_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsVeryWellCovered ↔ H.IsVeryWellCovered := by
  have hiso : G.HasNoIsolatedVertices ↔ H.HasNoIsolatedVertices :=
    ⟨fun h w ↦ let ⟨u, hu⟩ := h (e.symm w); ⟨e u, by simpa using e.map_adj_iff.mpr hu⟩,
      fun h v ↦ let ⟨w, hw⟩ := h (e v); ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw⟩⟩
  rw [isVeryWellCovered_def, isVeryWellCovered_def, e.isWellCovered_iff, hiso,
    e.minMaximalIndepCard_eq, Fintype.card_congr e.toEquiv]

end MinMaximalIndepAndWellCovered

/-! ### 2. Universal Obstruction, Twin-Pendant Exclusion, and Closed-Neighborhood Heredity -/

section HeredityAndObstructions
variable {V : Type*}

private lemma isIndepSet_union_of_subset_compl_setClosedNeighborSet {G : SimpleGraph V}
    {S I : Set V} (hS : G.IsIndepSet S) (hI : G.IsIndepSet I)
    (hsub : I ⊆ (G.setClosedNeighborSet S)ᶜ) : G.IsIndepSet (S ∪ I) := by
  intro a ha b hb hab hadj
  rcases ha with haS | haI <;> rcases hb with hbS | hbI
  exacts [hS haS hbS hab hadj,
    hsub hbI ((G.mem_setClosedNeighborSet S b).mpr (Or.inr ⟨a, haS, hadj⟩)),
    hsub haI ((G.mem_setClosedNeighborSet S a).mpr (Or.inr ⟨b, hbS, hadj.symm⟩)),
    hI haI hbI hab hadj]

/-- For an independent set `S : Set V`, `I` is maximal independent in
`G.induce (G.setClosedNeighborSet S)ᶜ` iff `S ∪ Subtype.val '' I` is maximal independent in `G`. -/
theorem maximal_isIndepSet_induce_compl_setClosedNeighborSet_iff {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {I : Set ↥(G.setClosedNeighborSet S)ᶜ} :
    Maximal (G.induce (G.setClosedNeighborSet S)ᶜ).IsIndepSet I ↔
      Maximal G.IsIndepSet (S ∪ Subtype.val '' I) := by
  rw [maximal_isIndepSet_iff_isDominatingSet, maximal_isIndepSet_iff_isDominatingSet,
    isDominatingSet_iff, isDominatingSet_iff]
  have hind : (G.induce (G.setClosedNeighborSet S)ᶜ).IsIndepSet I ↔
      G.IsIndepSet (S ∪ Subtype.val '' I) := by
    refine ⟨fun hI ↦ isIndepSet_union_of_subset_compl_setClosedNeighborSet hS ?_
      (by rintro _ ⟨x, _, rfl⟩; exact x.2), fun hU a ha b hb hab hadj ↦
        hU (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨b, hb, rfl⟩) (Subtype.coe_ne_coe.mpr hab) hadj⟩
    rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩ hab hadj
    exact hI ha' hb' (Subtype.coe_ne_coe.mp hab) hadj
  refine and_congr hind
    ⟨fun hdom u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
      fun hdom u ↦ or_iff_not_imp_left.mpr fun huI ↦ ?_⟩
  · by_cases hucl : u ∈ G.setClosedNeighborSet S
    · rcases (G.mem_setClosedNeighborSet S u).mp hucl with huS | ⟨v, hvS, hvu⟩
      exacts [(hu (Or.inl huS)).elim, ⟨v, Or.inl hvS, hvu.symm⟩]
    · obtain ⟨v, hvI, huv⟩ :=
        (hdom ⟨u, hucl⟩).resolve_left fun h ↦ hu (Or.inr ⟨⟨u, hucl⟩, h, rfl⟩)
      exact ⟨v.1, Or.inr ⟨v, hvI, rfl⟩, huv⟩
  · have hu_not : u.1 ∉ S ∪ Subtype.val '' I := by
      rintro (huS | ⟨v, hvI, hvu⟩)
      exacts [u.2 ((G.mem_setClosedNeighborSet S u.1).mpr (Or.inl huS)),
        huI (Subtype.ext hvu ▸ hvI)]
    obtain ⟨v, hvS | ⟨v', hv'I, rfl⟩, huv⟩ := (hdom u.1).resolve_left hu_not
    exacts [(u.2 ((G.mem_setClosedNeighborSet S u.1).mpr (Or.inr ⟨v, hvS, huv.symm⟩))).elim,
      ⟨v', hv'I, huv⟩]

/-- **Universal closed-neighborhood inclusion obstruction**: in a finite well-covered graph `G`, if
`S` and `T` are independent finsets with `G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet T`,
then `S.card ≤ T.card`. -/
theorem IsWellCovered.card_le_card_of_setClosedNeighborSet_subset [Finite V] {G : SimpleGraph V}
    (hG : G.IsWellCovered) {S T : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hT : G.IsIndepSet (T : Set V))
    (hsub : G.setClosedNeighborSet (S : Set V) ⊆ G.setClosedNeighborSet (T : Set V)) :
    S.card ≤ T.card := by
  classical
  let U : Set V := (G.setClosedNeighborSet (T : Set V))ᶜ
  obtain ⟨I, hI⟩ := (G.induce U).exists_maximal_isIndepSet
  let I' : Finset V := I.map (Function.Embedding.subtype _)
  have hI'_sub_U : (I' : Set V) ⊆ U := by
    rintro x hx; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
  have hI'_sub_S : (I' : Set V) ⊆ (G.setClosedNeighborSet (S : Set V))ᶜ :=
    hI'_sub_U.trans (Set.compl_subset_compl.mpr hsub)
  have hI'_ind : G.IsIndepSet (I' : Set V) := fun a ha b hb hab hadj ↦ by
    obtain ⟨a', ha'I, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b', hb'I, rfl⟩ := Finset.mem_map.mp hb
    exact hI.prop ha'I hb'I (Subtype.coe_ne_coe.mp hab) hadj
  have hTI_max : T ∪ I' ∈ G.maximalIndepFinsets := by
    rw [mem_maximalIndepFinsets_iff, Finset.coe_union,
      show (I' : Set V) = Subtype.val '' (I : Set U) by ext; simp [I']]
    exact (maximal_isIndepSet_induce_compl_setClosedNeighborSet_iff hT).mp hI
  have hTI_card := (isWellCovered_iff_forall_card_eq_indepNum.mp hG) _ hTI_max
  have hdisjT : Disjoint T I' := Finset.disjoint_left.mpr fun x hxT hxI ↦
    hI'_sub_U hxI ((G.mem_setClosedNeighborSet (T : Set V) x).mpr (Or.inl hxT))
  have hdisjS : Disjoint S I' := Finset.disjoint_left.mpr fun x hxS hxI ↦
    hI'_sub_S hxI ((G.mem_setClosedNeighborSet (S : Set V) x).mpr (Or.inl hxS))
  have hSI_ind : G.IsIndepSet ((S ∪ I' : Finset V) : Set V) := Finset.coe_union S I' ▸
    isIndepSet_union_of_subset_compl_setClosedNeighborSet hS hI'_ind hI'_sub_S
  have hSI_le := hSI_ind.card_le_indepNum
  rw [Finset.card_union_of_disjoint hdisjS, ← hTI_card,
    Finset.card_union_of_disjoint hdisjT] at hSI_le
  omega

/-- **Twin-pendant exclusion**: in a finite well-covered graph `G`, if `v` is adjacent to two
pendant vertices `p₁` and `p₂`, then `p₁ = p₂`. -/
theorem IsWellCovered.eq_of_adj_unique_adj [Finite V] {G : SimpleGraph V} (hG : G.IsWellCovered)
    {v p₁ p₂ : V} (hadj₁ : G.Adj v p₁) (hadj₂ : G.Adj v p₂)
    (hp₁ : ∃! u : V, G.Adj p₁ u) (hp₂ : ∃! u : V, G.Adj p₂ u) : p₁ = p₂ := by
  classical
  by_contra hne; obtain ⟨_, _, hu₁⟩ := hp₁; obtain ⟨_, _, hu₂⟩ := hp₂
  have hp₁_uniq : ∀ w, G.Adj p₁ w → w = v := fun w hw ↦ (hu₁ w hw).trans (hu₁ v hadj₁.symm).symm
  have hp₂_uniq : ∀ w, G.Adj p₂ w → w = v := fun w hw ↦ (hu₂ w hw).trans (hu₂ v hadj₂.symm).symm
  have hS_ind : G.IsIndepSet (({p₁, p₂} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a b
    exacts [hab rfl, hadj₂.ne (hp₁_uniq p₂ hadj).symm, hadj₁.ne (hp₂_uniq p₁ hadj).symm, hab rfl]
  have hsub : G.setClosedNeighborSet (({p₁, p₂} : Finset V) : Set V) ⊆
      G.setClosedNeighborSet (({v} : Finset V) : Set V) := by
    intro x hx; rw [Finset.coe_singleton, G.setClosedNeighborSet_singleton, mem_closedNeighborSet]
    rcases (G.mem_setClosedNeighborSet _ x).mp hx with hxP | ⟨u, huP, hux⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hxP
      rcases hxP with rfl | rfl; exacts [Or.inr hadj₁, Or.inr hadj₂]
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at huP
      rcases huP with rfl | rfl; exacts [Or.inl (hp₁_uniq x hux), Or.inl (hp₂_uniq x hux)]
  have hle := hG.card_le_card_of_setClosedNeighborSet_subset hS_ind (by simp [IsIndepSet]) hsub
  rw [Finset.card_pair hne, Finset.card_singleton] at hle; omega

/-- **Closed-neighborhood deletion heredity**: if `G` is finite and well-covered and `S : Set V` is
independent in `G`, then `G.induce (G.setClosedNeighborSet S)ᶜ` is well-covered. -/
theorem IsWellCovered.induce_compl_setClosedNeighborSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsWellCovered) {S : Set V} (hS : G.IsIndepSet S) :
    (G.induce (G.setClosedNeighborSet S)ᶜ).IsWellCovered := by
  classical
  rw [isWellCovered_iff_maximalIndepFinsets]; intro A hA B hB
  let S' := S.toFinite.toFinset
  have hmax : ∀ {X : Finset ↥(G.setClosedNeighborSet S)ᶜ},
      X ∈ (G.induce (G.setClosedNeighborSet S)ᶜ).maximalIndepFinsets →
      S' ∪ X.map (Function.Embedding.subtype _) ∈ G.maximalIndepFinsets := fun {X} hX ↦ by
    rw [mem_maximalIndepFinsets_iff, Finset.coe_union, S.toFinite.coe_toFinset,
      show ((X.map (Function.Embedding.subtype _) : Finset V) : Set V) =
        Subtype.val '' (X : Set ↥(G.setClosedNeighborSet S)ᶜ) by ext; simp]
    exact (maximal_isIndepSet_induce_compl_setClosedNeighborSet_iff hS).mp
      (((G.induce _).mem_maximalIndepFinsets_iff X).mp hX)
  have hdisj : ∀ X : Finset ↥(G.setClosedNeighborSet S)ᶜ,
      Disjoint S' (X.map (Function.Embedding.subtype _)) := fun X ↦
    Finset.disjoint_left.mpr fun x hxS hxX ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxX
      exact u.2 ((G.mem_setClosedNeighborSet S u.1).mpr
        (Or.inl (S.toFinite.mem_toFinset.mp hxS)))
  have heq := (isWellCovered_iff_maximalIndepFinsets.mp hG) _ (hmax hA) _ (hmax hB)
  rw [Finset.card_union_of_disjoint (hdisj A), Finset.card_union_of_disjoint (hdisj B),
    Finset.card_map, Finset.card_map] at heq; omega

/-- Deleting `G.closedNeighborSet v` preserves well-coveredness on finite graphs. -/
theorem IsWellCovered.induce_compl_closedNeighborSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsWellCovered) (v : V) : (G.induce (G.closedNeighborSet v)ᶜ).IsWellCovered := by
  rw [← G.setClosedNeighborSet_singleton v]
  exact hG.induce_compl_setClosedNeighborSet (by simp [IsIndepSet])

/-- **Connected-component characterization of well-coveredness**: a finite simple graph `G` is
well-covered iff `G.induce c.supp` is well-covered for every `c : G.ConnectedComponent`. -/
theorem isWellCovered_iff_forall_connectedComponent [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).IsWellCovered := by
  refine ⟨fun hG c ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨M, hM⟩ := G.exists_maximal_isIndepSet
    rcases maximal_isIndepSet_iff_isDominatingSet.mp hM with ⟨hMind, hMdom⟩
    let S : Set V := (M : Set V) \ c.supp
    have hS : G.IsIndepSet S := hMind.mono Set.sdiff_subset
    have hcompl : (G.setClosedNeighborSet S)ᶜ = c.supp := by
      ext u; simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, S, Set.mem_sdiff]
      refine ⟨fun h ↦ by_contra fun huc ↦ ?_, fun huc ↦ ?_⟩
      · by_cases huM : u ∈ (M : Set V)
        · exact h (Or.inl ⟨huM, huc⟩)
        · obtain ⟨v, hvM, huv⟩ := (isDominatingSet_iff.mp hMdom u).resolve_left huM
          exact h (Or.inr ⟨v, ⟨hvM, fun hvc ↦ huc ((c.mem_supp_congr_adj huv).mpr hvc)⟩, huv.symm⟩)
      · rintro (⟨_, hnc⟩ | ⟨v, ⟨_, hvc⟩, hvu⟩)
        exacts [hnc huc, hvc ((c.mem_supp_congr_adj hvu).mpr huc)]
    exact hcompl ▸ hG.induce_compl_setClosedNeighborSet hS
  · classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    have hpre : ∀ {S : Set V} (hS : Maximal G.IsIndepSet S) (c : G.ConnectedComponent),
        Maximal (G.induce c.supp).IsIndepSet (Subtype.val ⁻¹' S) := fun hS c ↦ by
      rcases maximal_isIndepSet_iff_isDominatingSet.mp hS with ⟨hSind, hSdom⟩
      rw [maximal_isIndepSet_iff_isDominatingSet, isDominatingSet_iff]
      refine ⟨fun a ha b hb hab hadj ↦ hSind ha hb (Subtype.coe_ne_coe.mpr hab) hadj,
        fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
      obtain ⟨v, hvS, huv⟩ := (isDominatingSet_iff.mp hSdom u.1).resolve_left hu
      exact ⟨⟨v, (c.mem_supp_congr_adj huv).mp u.2⟩, hvS, huv⟩
    rw [isWellCovered_iff_maximalIndepFinsets]; intro S hS T hT
    have hpart : ∀ U : Finset V,
        U.card = ∑ c : G.ConnectedComponent, (U.filter (· ∈ c.supp)).card := fun U ↦ by
      have hd : ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent
          ).PairwiseDisjoint (fun c ↦ U.filter (· ∈ c.supp)) := fun c₁ _ c₂ _ hne ↦
        Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
            (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
      rw [← Finset.card_biUnion hd]; congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨G.connectedComponentMk v, hv, ConnectedComponent.connectedComponentMk_mem⟩,
        fun ⟨_, hv, _⟩ ↦ hv⟩
    rw [hpart S, hpart T]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcard_pre : ∀ U : Finset V, (U.filter (· ∈ c.supp)).card =
        (U.preimage (Subtype.val : c.supp → V) Subtype.val_injective.injOn).card := fun U ↦ by
      rw [← Finset.card_map (Function.Embedding.subtype _)]; congr 1; ext; simp
    rw [hcard_pre S, hcard_pre T]
    have hSpre : S.preimage Subtype.val Subtype.val_injective.injOn ∈
        (G.induce c.supp).maximalIndepFinsets := by
      rw [mem_maximalIndepFinsets_iff, Finset.coe_preimage]
      exact hpre ((G.mem_maximalIndepFinsets_iff S).mp hS) c
    have hTpre : T.preimage Subtype.val Subtype.val_injective.injOn ∈
        (G.induce c.supp).maximalIndepFinsets := by
      rw [mem_maximalIndepFinsets_iff, Finset.coe_preimage]
      exact hpre ((G.mem_maximalIndepFinsets_iff T).mp hT) c
    exact (isWellCovered_iff_maximalIndepFinsets.mp (hcomp c)) _ hSpre _ hTpre

end HeredityAndObstructions

/-! ### 3. Pendant-Edge Subgraphs and Perfect-Matching Sufficiency -/

section PendantEdgeSubgraph
variable {V W : Type*}

/-- The spanning **pendant-edge subgraph** `G.pendantEdgeSubgraph` of `G`, whose edges are edges
`u ~ v` of `G` with at least one endpoint having a unique neighbor in `G`. -/
def pendantEdgeSubgraph (G : SimpleGraph V) : G.Subgraph where
  verts := Set.univ
  Adj u v := G.Adj u v ∧ ((∃! w : V, G.Adj u w) ∨ (∃! w : V, G.Adj v w))
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

theorem pendantEdgeSubgraph_def (G : SimpleGraph V) :
    G.pendantEdgeSubgraph = ⟨Set.univ,
      fun u v ↦ G.Adj u v ∧ ((∃! w : V, G.Adj u w) ∨ (∃! w : V, G.Adj v w)),
      fun h ↦ h.1, fun _ ↦ Set.mem_univ _, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩ := rfl

@[simp] theorem pendantEdgeSubgraph_verts (G : SimpleGraph V) :
    G.pendantEdgeSubgraph.verts = Set.univ := rfl

@[simp, grind =] theorem pendantEdgeSubgraph_adj (G : SimpleGraph V) (u v : V) :
    G.pendantEdgeSubgraph.Adj u v ↔
      G.Adj u v ∧ ((∃! w : V, G.Adj u w) ∨ (∃! w : V, G.Adj v w)) := Iff.rfl

private lemma existsUnique_adj_iff_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : (∃! w : W, H.Adj (e u) w) ↔ ∃! w : V, G.Adj u w :=
  ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw,
      fun z hz ↦ e.injective (by simpa using huniq (e z) (e.map_adj_iff.mpr hz))⟩,
    fun ⟨z, hz, huniq⟩ ↦ ⟨e z, e.map_adj_iff.mpr hz, fun w hw ↦ by
      have h := huniq (e.symm w) (by simpa using e.symm.map_adj_iff.mpr hw)
      exact (e.apply_symm_apply w).symm.trans (congrArg e h)⟩⟩

private lemma Iso.isPerfectMatching_pendantEdgeSubgraph_mp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.pendantEdgeSubgraph.IsPerfectMatching) :
    H.pendantEdgeSubgraph.IsPerfectMatching := by
  have hadj : ∀ u v, H.pendantEdgeSubgraph.Adj (e u) (e v) ↔ G.pendantEdgeSubgraph.Adj u v :=
    fun u v ↦ by simp only [pendantEdgeSubgraph_adj, e.map_adj_iff, existsUnique_adj_iff_iso e]
  refine ⟨fun w _ ↦ ?_, fun _ ↦ trivial⟩
  obtain ⟨z, hz, huniq⟩ := hG.1 (Set.mem_univ (e.symm w))
  refine ⟨e z, by simpa using (hadj (e.symm w) z).mpr hz, fun w' hw' ↦ ?_⟩
  exact (e.apply_symm_apply w').symm.trans
    (congrArg e (huniq _ ((hadj _ _).mp (by simpa using hw'))))

theorem Iso.isPerfectMatching_pendantEdgeSubgraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.pendantEdgeSubgraph.IsPerfectMatching ↔ H.pendantEdgeSubgraph.IsPerfectMatching :=
  ⟨e.isPerfectMatching_pendantEdgeSubgraph_mp, e.symm.isPerfectMatching_pendantEdgeSubgraph_mp⟩

/-- If `G.pendantEdgeSubgraph` is a perfect matching on a finite graph `G`, then every maximal
independent finset `S ∈ G.maximalIndepFinsets` satisfies `2 * S.card = Fintype.card V`. -/
theorem two_mul_card_eq_of_mem_maximalIndepFinsets_of_isPerfectMatching_pendantEdgeSubgraph
    [Fintype V] {G : SimpleGraph V} (hM : G.pendantEdgeSubgraph.IsPerfectMatching) {S : Finset V}
    (hS : S ∈ G.maximalIndepFinsets) : 2 * S.card = Fintype.card V := by
  classical
  have hall : ∀ v : V, ∃! w : V, G.pendantEdgeSubgraph.Adj v w := fun v ↦ hM.1 (Set.mem_univ v)
  choose f hf_adj hf_uniq using hall
  have hf_inv : ∀ v : V, f (f v) = v := fun v ↦ (hf_uniq (f v) v (hf_adj v).symm).symm
  rcases maximal_isIndepSet_iff_isDominatingSet.mp ((G.mem_maximalIndepFinsets_iff S).mp hS) with
    ⟨hSind, hSdom⟩
  have hdom := isDominatingSet_iff.mp hSdom
  have hxor : ∀ v : V, v ∈ S ↔ f v ∉ S := fun v ↦ by
    refine ⟨fun hv hfv ↦ hSind hv hfv (hf_adj v).1.ne (hf_adj v).1, fun hfv ↦ ?_⟩
    by_contra hv
    rcases (hf_adj v).2 with ⟨_, _, hu_uniq⟩ | ⟨_, _, hfu_uniq⟩
    · obtain ⟨w, hwS, hvw⟩ := (hdom v).resolve_left hv
      exact hfv (((hu_uniq w hvw).trans (hu_uniq (f v) (hf_adj v).1).symm) ▸ hwS)
    · obtain ⟨w, hwS, hfvw⟩ := (hdom (f v)).resolve_left hfv
      exact hv (((hfu_uniq w hfvw).trans (hfu_uniq v (hf_adj v).1.symm).symm) ▸ hwS)
  have hcompl_card : Sᶜ.card = S.card :=
    Finset.card_bij (fun x _ ↦ f x)
      (fun x hx ↦ (hxor (f x)).mpr (by rw [hf_inv]; exact Finset.mem_compl.mp hx))
      (fun x _ y _ hxy ↦ by rw [← hf_inv x, hxy, hf_inv y])
      (fun y hy ↦ ⟨f y, Finset.mem_compl.mpr ((hxor y).mp hy), hf_inv y⟩)
  have hsum := Finset.card_add_card_compl S; omega

/-- If `G.pendantEdgeSubgraph` is a perfect matching on `[Finite V]`, then `G` is well-covered. -/
theorem isWellCovered_of_isPerfectMatching_pendantEdgeSubgraph [Finite V] {G : SimpleGraph V}
    (hM : G.pendantEdgeSubgraph.IsPerfectMatching) : G.IsWellCovered := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isWellCovered_iff_maximalIndepFinsets]; intro S hS T hT
  have h1 :=
    two_mul_card_eq_of_mem_maximalIndepFinsets_of_isPerfectMatching_pendantEdgeSubgraph hM hS
  have h2 :=
    two_mul_card_eq_of_mem_maximalIndepFinsets_of_isPerfectMatching_pendantEdgeSubgraph hM hT
  omega

/-- If `G.pendantEdgeSubgraph` is a perfect matching on `[Fintype V]`, then `G` is very
well-covered. -/
theorem isVeryWellCovered_of_isPerfectMatching_pendantEdgeSubgraph [Fintype V] {G : SimpleGraph V}
    (hM : G.pendantEdgeSubgraph.IsPerfectMatching) : G.IsVeryWellCovered := by
  obtain ⟨S, hS, hcard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  refine ⟨isWellCovered_of_isPerfectMatching_pendantEdgeSubgraph hM, fun v ↦ ?_, hcard ▸
    two_mul_card_eq_of_mem_maximalIndepFinsets_of_isPerfectMatching_pendantEdgeSubgraph hM hS⟩
  obtain ⟨w, hw, _⟩ := hM.1 (Set.mem_univ v); exact ⟨w, hw.1⟩

end PendantEdgeSubgraph

/-! ### 4. Unit-Leaf Coronas and Pendant Star Dominance -/

section CoronaK1
variable {V : Type*}

private lemma existsUnique_coronaK1_adj_inr (G : SimpleGraph V) (u : V) :
    ∃! w : V ⊕ V, G.coronaK1.Adj (.inr u) w :=
  ⟨.inl u, (G.coronaK1_adj_inr_inl u u).mpr rfl, fun w hw ↦ by
    cases w with
    | inl v => exact congrArg Sum.inl ((G.coronaK1_adj_inr_inl u v).mp hw).symm
    | inr v => exact (G.not_coronaK1_adj_inr_inr u v hw).elim⟩

@[simp high] theorem pendantEdgeSubgraph_coronaK1_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    ¬ G.coronaK1.pendantEdgeSubgraph.Adj (.inl u) (.inl v) := by
  rintro ⟨hadj, ⟨_, _, huniq⟩ | ⟨_, _, huniq⟩⟩
  · exact Sum.inl_ne_inr
      ((huniq (.inl v) hadj).trans (huniq (.inr u) ((G.coronaK1_adj_inl_inr u u).mpr rfl)).symm)
  · exact Sum.inl_ne_inr ((huniq (.inl u) hadj.symm).trans
      (huniq (.inr v) ((G.coronaK1_adj_inl_inr v v).mpr rfl)).symm)

@[simp high, grind =]
theorem pendantEdgeSubgraph_coronaK1_adj_inl_inr (G : SimpleGraph V) (u v : V) :
    G.coronaK1.pendantEdgeSubgraph.Adj (.inl u) (.inr v) ↔ u = v :=
  ⟨fun h ↦ (G.coronaK1_adj_inl_inr u v).mp h.1, fun h ↦
    h ▸ ⟨(G.coronaK1_adj_inl_inr u u).mpr rfl, Or.inr (existsUnique_coronaK1_adj_inr G u)⟩⟩

@[simp high, grind =]
theorem pendantEdgeSubgraph_coronaK1_adj_inr_inl (G : SimpleGraph V) (u v : V) :
    G.coronaK1.pendantEdgeSubgraph.Adj (.inr u) (.inl v) ↔ u = v :=
  ⟨fun h ↦ (G.coronaK1_adj_inr_inl u v).mp h.1, fun h ↦
    h ▸ ⟨(G.coronaK1_adj_inr_inl u u).mpr rfl, Or.inl (existsUnique_coronaK1_adj_inr G u)⟩⟩

@[simp high] theorem pendantEdgeSubgraph_coronaK1_adj_inr_inr (G : SimpleGraph V) (u v : V) :
    ¬ G.coronaK1.pendantEdgeSubgraph.Adj (.inr u) (.inr v) :=
  fun h ↦ G.not_coronaK1_adj_inr_inr u v h.1

/-- For every simple graph `G`, `G.coronaK1.pendantEdgeSubgraph` is a perfect matching. -/
theorem isPerfectMatching_pendantEdgeSubgraph_coronaK1 (G : SimpleGraph V) :
    G.coronaK1.pendantEdgeSubgraph.IsPerfectMatching := by
  refine ⟨?_, fun _ ↦ trivial⟩
  rintro (u | u) _
  · exact ⟨.inr u, by simp, by rintro (v | v) hy <;> simp_all⟩
  · exact ⟨.inl u, by simp, by rintro (v | v) hy <;> simp_all⟩

/-- For every simple graph `G`, `G.coronaK1` has no isolated vertices. -/
theorem hasNoIsolatedVertices_coronaK1 (G : SimpleGraph V) : G.coronaK1.HasNoIsolatedVertices :=
  fun x ↦ match x with
  | .inl u => ⟨.inr u, (G.coronaK1_adj_inl_inr u u).mpr rfl⟩
  | .inr u => ⟨.inl u, (G.coronaK1_adj_inr_inl u u).mpr rfl⟩

/-- For every simple graph `G`, `G.coronaK1` is unconditionally well-covered. -/
theorem isWellCovered_coronaK1 (G : SimpleGraph V) : G.coronaK1.IsWellCovered := by
  have hencard : ∀ {S : Set (V ⊕ V)}, Maximal G.coronaK1.IsIndepSet S → S.encard = ENat.card V := by
    intro S hS; classical
    rcases maximal_isIndepSet_iff_isDominatingSet.mp hS with ⟨hSind, hSdom⟩
    have hdom := isDominatingSet_iff.mp hSdom
    have hxor : ∀ u : V, (Sum.inl u : V ⊕ V) ∉ S ↔ (Sum.inr u : V ⊕ V) ∈ S := fun u ↦
      ⟨fun hinl ↦ by_contra fun hinr ↦ by
        obtain ⟨v | v, hwS, hadj⟩ := (hdom (.inr u)).resolve_left hinr
        exacts [hinl ((G.coronaK1_adj_inr_inl u v).mp hadj ▸ hwS),
          G.not_coronaK1_adj_inr_inr u v hadj],
        fun hinr hinl ↦ hSind hinl hinr Sum.inl_ne_inr ((G.coronaK1_adj_inl_inr u u).mpr rfl)⟩
    let e : ↥S ≃ V :=
      { toFun := fun x ↦ Sum.elim id id x.1
        invFun := fun u ↦ if h : (Sum.inl u : V ⊕ V) ∈ S then ⟨.inl u, h⟩ else
          ⟨.inr u, (hxor u).mp h⟩
        left_inv := by rintro ⟨u | u, hx⟩ <;> [simp [hx]; simp [(hxor u).mpr hx]]
        right_inv := fun u ↦ by by_cases h : (Sum.inl u : V ⊕ V) ∈ S <;> simp [h] }
    rw [Set.encard, ENat.card_congr e]
  exact fun S T hS hT ↦ (hencard hS).trans (hencard hT).symm

/-- For every finite simple graph `G`, `G.coronaK1` is very well-covered. -/
theorem isVeryWellCovered_coronaK1 [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.IsVeryWellCovered :=
  isVeryWellCovered_of_isPerfectMatching_pendantEdgeSubgraph
    G.isPerfectMatching_pendantEdgeSubgraph_coronaK1

@[simp] theorem minMaximalIndepCard_coronaK1 [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.minMaximalIndepCard = Fintype.card V := by
  have h := G.isVeryWellCovered_coronaK1.2.2; rw [Fintype.card_sum] at h; omega

@[simp] theorem indepNum_coronaK1 [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.indepNum = Fintype.card V := by
  rw [← isWellCovered_iff_minMaximalIndepCard_eq_indepNum.mp G.isWellCovered_coronaK1,
    G.minMaximalIndepCard_coronaK1]

/-- **Maximum-slice transversality of `G.coronaK1`**: `S ∈ G.coronaK1.indepSetsOfCard (card V)`
iff `S` is independent and contains exactly one of `.inl u` and `.inr u` for each `u : V`. -/
theorem mem_indepSetsOfCard_card_coronaK1_iff [Fintype V] {G : SimpleGraph V}
    {S : Finset (V ⊕ V)} :
    S ∈ G.coronaK1.indepSetsOfCard (Fintype.card V) ↔
      G.coronaK1.IsIndepSet (S : Set (V ⊕ V)) ∧
        ∀ u : V, (.inl u ∈ S ∧ .inr u ∉ S) ∨ (.inl u ∉ S ∧ .inr u ∈ S) := by
  classical
  rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]; refine and_congr_right fun hSind ↦ ?_
  have hinj : Set.InjOn (Sum.elim (id : V → V) id) (S : Set (V ⊕ V)) := by
    rintro (u | u) hx (v | v) hy hxy
    exacts [congrArg Sum.inl hxy,
      (hSind hx hy Sum.inl_ne_inr ((G.coronaK1_adj_inl_inr u v).mpr hxy)).elim,
      (hSind hx hy Sum.inr_ne_inl ((G.coronaK1_adj_inr_inl u v).mpr hxy)).elim,
      congrArg Sum.inr hxy]
  refine ⟨fun hcard u ↦ ?_, fun hxor ↦ ?_⟩
  · have himg_eq : S.image (Sum.elim (id : V → V) id) = Finset.univ :=
      Finset.eq_univ_of_card _ ((Finset.card_image_of_injOn hinj).trans hcard)
    obtain ⟨v | v, hxS, hxu⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_univ u)
    · exact Or.inl ⟨hxu ▸ hxS, fun hr ↦
        hSind (hxu ▸ hxS) hr Sum.inl_ne_inr ((G.coronaK1_adj_inl_inr u u).mpr rfl)⟩
    · exact Or.inr ⟨fun hl ↦
        hSind hl (hxu ▸ hxS) Sum.inl_ne_inr ((G.coronaK1_adj_inl_inr u u).mpr rfl), hxu ▸ hxS⟩
  · rw [← Finset.card_univ (α := V), ← Finset.card_image_of_injOn hinj]
    refine congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun u ↦ Finset.mem_image.mpr ?_)
    rcases hxor u with ⟨hl, _⟩ | ⟨_, hr⟩; exacts [⟨.inl u, hl, rfl⟩, ⟨.inr u, hr, rfl⟩]

/-- Canonical graph isomorphism between `G.coronaK1.induce (Set.range Sum.inl)` and `G`. -/
noncomputable def coronaK1InduceInlIso (G : SimpleGraph V) :
    G.coronaK1.induce (Set.range Sum.inl) ≃g G :=
  { (Equiv.ofInjective (Sum.inl : V → V ⊕ V) Sum.inl_injective).symm with
    map_rel_iff' := fun {x y} ↦ by
      obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2
      have hx : x = ⟨.inl u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
      have hy : y = ⟨.inl v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
      subst hx hy; simp [Equiv.ofInjective_symm_apply] }

/-- Canonical graph isomorphism between `G.coronaK1.induce (Set.range Sum.inr)` and `⊥`. -/
noncomputable def coronaK1InduceInrIsoBot (G : SimpleGraph V) :
    G.coronaK1.induce (Set.range Sum.inr) ≃g (⊥ : SimpleGraph V) :=
  { (Equiv.ofInjective (Sum.inr : V → V ⊕ V) Sum.inr_injective).symm with
    map_rel_iff' := fun {x y} ↦ by
      obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2
      have hx : x = ⟨.inr u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
      have hy : y = ⟨.inr v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
      subst hx hy; simp [Equiv.ofInjective_symm_apply] }

/-- The single-edge walk from `.inl u` to `.inr u` in `G.coronaK1` is an escape path. -/
theorem isEscapePath_coronaK1_inl_inr (G : SimpleGraph V) (u : V) :
    (Walk.cons ((G.coronaK1_adj_inl_inr u u).mpr rfl) Walk.nil).IsEscapePath :=
  Walk.IsEscapePath.cons_nil ((G.coronaK1_adj_inl_inr u u).mpr rfl)
    (existsUnique_coronaK1_adj_inr G u)

/-- **Corona pendant star dominance**: on a finite simple graph `G`,
`(G.coronaK1.indepStar r (.inl u)).card ≤ (G.coronaK1.indepStar r (.inr u)).card`. -/
theorem card_indepStar_coronaK1_inl_le_inr [Fintype V] (G : SimpleGraph V) (r : ℕ) (u : V) :
    (G.coronaK1.indepStar r (.inl u)).card ≤ (G.coronaK1.indepStar r (.inr u)).card :=
  (G.isEscapePath_coronaK1_inl_inr u).card_indepStar_le r

/-- Every independent `r`-star of `G.coronaK1` on `[Fintype V]` is dominated in cardinality by
some leaf `.inr u`. -/
theorem exists_inr_card_indepStar_coronaK1_le [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (x : V ⊕ V) :
    ∃ u : V, (G.coronaK1.indepStar r x).card ≤ (G.coronaK1.indepStar r (.inr u)).card := by
  cases x with
  | inl u => exact ⟨u, G.card_indepStar_coronaK1_inl_le_inr r u⟩
  | inr u => exact ⟨u, le_rfl⟩

end CoronaK1

/-! ### 5. The Holroyd–Talbot Conjecture, Unconditional Regimes, and Concrete Witnesses -/

section HolroydTalbotAndWitnesses
variable {V W : Type*}

/-- **Holroyd–Talbot property** for a finite simple graph `G`: `G` is `r`-EKR whenever `1 ≤ r` and
`2 * r ≤ G.minMaximalIndepCard`, and strictly `r`-EKR whenever `1 ≤ r` and
`2 * r < G.minMaximalIndepCard`. -/
def HolroydTalbotConjectureFor [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ r : ℕ, 1 ≤ r → 2 * r ≤ G.minMaximalIndepCard → G.IsEKR r) ∧
    (∀ r : ℕ, 1 ≤ r → 2 * r < G.minMaximalIndepCard → G.IsStrictlyEKR r)

theorem holroydTalbotConjectureFor_def [Fintype V] (G : SimpleGraph V) :
    G.HolroydTalbotConjectureFor =
      ((∀ r : ℕ, 1 ≤ r → 2 * r ≤ G.minMaximalIndepCard → G.IsEKR r) ∧
        (∀ r : ℕ, 1 ≤ r → 2 * r < G.minMaximalIndepCard → G.IsStrictlyEKR r)) := rfl

/-- Because `r = 1` and `r = 2` with `2 * r < G.minMaximalIndepCard` hold unconditionally on all
finite graphs, the strict clause in `HolroydTalbotConjectureFor` is equivalent to `2 < r`. -/
theorem holroydTalbotConjectureFor_iff_two_lt [Fintype V] {G : SimpleGraph V} :
    G.HolroydTalbotConjectureFor ↔
      (∀ r : ℕ, 1 ≤ r → 2 * r ≤ G.minMaximalIndepCard → G.IsEKR r) ∧
        (∀ r : ℕ, 2 < r → 2 * r < G.minMaximalIndepCard → G.IsStrictlyEKR r) := by
  rw [holroydTalbotConjectureFor_def]
  refine and_congr_right fun _ ↦ ⟨fun h r hr h2r ↦ h r (by omega) h2r, fun h r hr h2r ↦ ?_⟩
  have hle_indep := G.minMaximalIndepCard_le_indepNum
  obtain ⟨S, _, hScard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  have hle_card : G.minMaximalIndepCard ≤ Fintype.card V := hScard ▸ S.card_le_univ
  rcases lt_trichotomy r 2 with hr1 | rfl | hr2
  · obtain rfl : r = 1 := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega); exact G.isStrictlyEKR_one
  · exact isStrictlyEKR_two_of_five_le_indepNum (by omega)
  · exact h r hr2 h2r

/-- **Holroyd–Talbot Conjecture** (Holroyd–Talbot, 2005): every finite simple graph satisfies
`SimpleGraph.HolroydTalbotConjectureFor`, formulated canonically on `Fin n`. -/
def HolroydTalbotConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HolroydTalbotConjectureFor

theorem holroydTalbotConjecture_def :
    HolroydTalbotConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HolroydTalbotConjectureFor) := rfl

theorem Iso.holroydTalbotConjectureFor_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.HolroydTalbotConjectureFor ↔ H.HolroydTalbotConjectureFor := by
  simp only [holroydTalbotConjectureFor_def, e.minMaximalIndepCard_eq, e.isEKR_iff,
    e.isStrictlyEKR_iff]

/-- Universe-polymorphic elimination of `SimpleGraph.HolroydTalbotConjecture`. -/
theorem HolroydTalbotConjecture.apply.{u} (h : HolroydTalbotConjecture) {V : Type u} [Fintype V]
    (G : SimpleGraph V) : G.HolroydTalbotConjectureFor := by
  let iso : G.comap (Fintype.equivFin V).symm ≃g G := Iso.comap (Fintype.equivFin V).symm G
  exact iso.holroydTalbotConjectureFor_iff.mp (h (Fintype.card V) _)

theorem holroydTalbotConjecture_iff_forall_fintype.{u} :
    HolroydTalbotConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.HolroydTalbotConjectureFor := by
  refine ⟨fun h V _ G ↦ h.apply G, fun h n G ↦ ?_⟩
  let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
  exact iso.holroydTalbotConjectureFor_iff.mp (h (ULift.{u} (Fin n)) _)

theorem holroydTalbotConjectureFor_iff_div_two [Fintype V] {G : SimpleGraph V} :
    G.HolroydTalbotConjectureFor ↔
      (∀ r : ℕ, 1 ≤ r → (r : ℚ) ≤ (G.minMaximalIndepCard : ℚ) / 2 → G.IsEKR r) ∧
        (∀ r : ℕ, 1 ≤ r → (r : ℚ) < (G.minMaximalIndepCard : ℚ) / 2 → G.IsStrictlyEKR r) := by
  rw [holroydTalbotConjectureFor_def]
  have hle : ∀ r : ℕ,
      2 * r ≤ G.minMaximalIndepCard ↔ (r : ℚ) ≤ (G.minMaximalIndepCard : ℚ) / 2 := fun r ↦ by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]; exact_mod_cast Iff.rfl
  have hlt : ∀ r : ℕ,
      2 * r < G.minMaximalIndepCard ↔ (r : ℚ) < (G.minMaximalIndepCard : ℚ) / 2 := fun r ↦ by
    rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]; exact_mod_cast Iff.rfl
  simp only [hle, hlt]

/-- Every edgeless graph `(⊥ : SimpleGraph V)` satisfies `HolroydTalbotConjectureFor`. -/
theorem holroydTalbotConjectureFor_bot [Fintype V] :
    (⊥ : SimpleGraph V).HolroydTalbotConjectureFor := by
  rw [holroydTalbotConjectureFor_def, minMaximalIndepCard_bot]
  refine ⟨fun r hr h2r ↦ ?_, fun r _ h2r ↦ isStrictlyEKR_bot h2r⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); exact isEKR_bot h2r

/-- Every finite graph `G` with `G.minMaximalIndepCard ≤ 3` satisfies
`HolroydTalbotConjectureFor`. -/
theorem holroydTalbotConjectureFor_of_minMaximalIndepCard_le_three [Fintype V] {G : SimpleGraph V}
    (h : G.minMaximalIndepCard ≤ 3) : G.HolroydTalbotConjectureFor := by
  obtain ⟨S, _, hScard⟩ := G.exists_mem_maximalIndepFinsets_card_eq_minMaximalIndepCard
  have hcard : G.minMaximalIndepCard ≤ Fintype.card V := hScard ▸ S.card_le_univ
  refine ⟨fun r hr h2r ↦ ?_, fun r hr h2r ↦ ?_⟩
  · obtain rfl : r = 1 := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega); exact G.isEKR_one
  · obtain rfl : r = 1 := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega); exact G.isStrictlyEKR_one

private lemma cycleGraph_maximalIndep_bounds {n : ℕ} {S : Finset (Fin (n + 3))}
    (hS : S ∈ (cycleGraph (n + 3)).maximalIndepFinsets) :
    n + 3 ≤ 3 * S.card ∧ 2 * S.card ≤ n + 3 := by
  rcases maximal_isIndepSet_iff_isDominatingSet.mp
    (((cycleGraph (n + 3)).mem_maximalIndepFinsets_iff S).mp hS) with ⟨hSind, hSdom⟩
  have huniv := ((cycleGraph (n + 3)).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ
    S).mp hSdom
  have hle3 : n + 3 ≤ 3 * S.card := by
    have hc : Fintype.card (Fin (n + 3)) ≤
        ((cycleGraph (n + 3)).finsetClosedNeighborFinset S).card := by rw [huniv, Finset.card_univ]
    rw [Fintype.card_fin, finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset] at hc
    refine hc.trans (Finset.card_biUnion_le.trans ?_)
    have hdeg : ∀ v ∈ S, ((cycleGraph (n + 3)).closedNeighborFinset v).card = 3 := fun v _ ↦ by
      rw [card_closedNeighborFinset, cycleGraph_degree_three_le]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2le : 2 * S.card ≤ n + 3 := by
    have hsub : S.image (· + 1) ⊆ Sᶜ := fun x hx ↦ by
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hx; refine Finset.mem_compl.mpr fun hv1 ↦ ?_
      have hadj : (cycleGraph (n + 3)).Adj v (v + 1) :=
        cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1))
      exact hSind hvS hv1 hadj.ne hadj
    have himg : (S.image (· + 1)).card = S.card :=
      Finset.card_image_of_injective S (add_left_injective 1)
    have hle_compl := himg ▸ Finset.card_le_card hsub
    have hsum := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hsum; omega
  exact ⟨hle3, h2le⟩

/-- The `4`-cycle `cycleGraph 4` is well-covered. -/
theorem isWellCovered_cycleGraph_four : (cycleGraph 4).IsWellCovered := by
  rw [isWellCovered_iff_maximalIndepFinsets]; intro S hS T hT
  have := cycleGraph_maximalIndep_bounds hS; have := cycleGraph_maximalIndep_bounds hT; omega

/-- The `5`-cycle `cycleGraph 5` is well-covered. -/
theorem isWellCovered_cycleGraph_five : (cycleGraph 5).IsWellCovered := by
  rw [isWellCovered_iff_maximalIndepFinsets]; intro S hS T hT
  have := cycleGraph_maximalIndep_bounds hS; have := cycleGraph_maximalIndep_bounds hT; omega

/-- The `6`-cycle `cycleGraph 6` is not well-covered (`{0, 2, 4}` vs `{0, 3}`). -/
theorem not_isWellCovered_cycleGraph_six : ¬ (cycleGraph 6).IsWellCovered := fun hwc ↦ by
  have hS : ({0, 2, 4} : Finset (Fin 6)) ∈ (cycleGraph 6).maximalIndepFinsets := by
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_iff_isDominatingSet]; decide
  have hT : ({0, 3} : Finset (Fin 6)) ∈ (cycleGraph 6).maximalIndepFinsets := by
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_iff_isDominatingSet]; decide
  exact absurd ((isWellCovered_iff_maximalIndepFinsets.mp hwc) _ hS _ hT) (by decide)

/-- The `7`-cycle `cycleGraph 7` is well-covered. -/
theorem isWellCovered_cycleGraph_seven : (cycleGraph 7).IsWellCovered := by
  rw [isWellCovered_iff_maximalIndepFinsets]; intro S hS T hT
  have := cycleGraph_maximalIndep_bounds hS; have := cycleGraph_maximalIndep_bounds hT; omega

/-- The `4`-vertex path `pathGraph 4` is very well-covered (`P₄ ≅ K₂ ∘ K₁`). -/
theorem isVeryWellCovered_pathGraph_four : (pathGraph 4).IsVeryWellCovered := by
  let e : (⊤ : SimpleGraph (Fin 2)).coronaK1 ≃g pathGraph 4 :=
    { toFun := Sum.elim ![1, 2] ![0, 3]
      invFun := ![.inr 0, .inl 0, .inl 1, .inr 1]
      left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := @fun x y ↦ by
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide }
  exact e.isVeryWellCovered_iff.mp (⊤ : SimpleGraph (Fin 2)).isVeryWellCovered_coronaK1

/-- The `3`-vertex path `pathGraph 3` is not well-covered (`0` and `2` are twin pendants of `1`). -/
theorem not_isWellCovered_pathGraph_three : ¬ (pathGraph 3).IsWellCovered := fun hwc ↦ by
  have heq : (0 : Fin 3) = 2 := hwc.eq_of_adj_unique_adj (v := 1) (by decide) (by decide)
    ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
    ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  exact absurd heq (by decide)

/-- The `5`-vertex path `pathGraph 5` is not well-covered (`{0, 2, 4}` vs `{1, 3}`). -/
theorem not_isWellCovered_pathGraph_five : ¬ (pathGraph 5).IsWellCovered := fun hwc ↦ by
  have hS : ({0, 2, 4} : Finset (Fin 5)) ∈ (pathGraph 5).maximalIndepFinsets := by
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_iff_isDominatingSet]; decide
  have hT : ({1, 3} : Finset (Fin 5)) ∈ (pathGraph 5).maximalIndepFinsets := by
    rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_iff_isDominatingSet]; decide
  exact absurd ((isWellCovered_iff_maximalIndepFinsets.mp hwc) _ hS _ hT) (by decide)

end HolroydTalbotAndWitnesses

end SimpleGraph

end
