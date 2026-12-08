module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# Forest Numbers, Star-Tree Characterizations, and Bipartite Matching-Cover Duality

Reusable simple-graph infrastructure developing:
1. **Cycle-transversal characterization of feedback vertex sets**: a vertex subset `S` of `G` is a
   feedback vertex set if and only if every simple cycle in `G` intersects `S`.
2. **Extended forest number on arbitrary vertex types**: `enatForestNum` in `ℕ∞` defined over all
   vertex subsets `F` inducing an acyclic subgraph `(G.induce F).IsAcyclic`, together with
   cardinality upper bounds, isomorphism invariance, and spanning-subgraph antitone monotonicity.
3. **Finite decycling number and forest number**: `decyclingNum` and `forestNum` on `[Fintype V]`,
   casts to `feedbackVertexNum` and `enatForestNum`, extremal attainment, upper and lower bound
   characterizations, the exact complement identity `G.decyclingNum + G.forestNum = Fintype.card V`,
   acyclicity characterizations, and monotonicity under containment, embeddings, and spanning
   inclusion.
4. **Star-tree characterizations**: `isTree_of_isStar`, center-swap isomorphism
   `starGraphSwapIso`, isomorphism invariance and finite classification of `IsStar`, and the
   equivalences on trees between `IsStar`, pairwise distance at most `2`, and absence of induced
   `pathGraph 4` embeddings, together with the `Fintype.card V ≤ 3` threshold.
5. **Kőnig–Egerváry matching-cover duality and Cartesian product layer isomorphisms**: weak
   duality `(G.maxMatchingSize : ℕ∞) ≤ G.vertexCoverNum`, Kőnig–Egerváry equality
   `G.vertexCoverNum = (G.maxMatchingSize : ℕ∞)` and minimum vertex cover attainment on finite
   bipartite simple graphs, and canonical fiber isomorphisms `boxProdLeftLayerIso` and
   `boxProdRightLayerIso` for `G □ H`.
6. **Concrete non-vacuity and sharpness witnesses** on `cycleGraph 4`, `pathGraph 2`, `pathGraph 3`,
   `pathGraph 4`, and `completeGraph (Fin 3)`.

## Main declarations

- **Cycle-hitting characterization**: `SimpleGraph.isFeedbackVertexSet_iff_forall_isCycle`,
  `SimpleGraph.IsFeedbackVertexSet.exists_mem_of_isCycle`.
- **Extended forest number**: `SimpleGraph.enatForestNum`, `SimpleGraph.enatForestNum_def`,
  `SimpleGraph.encard_le_enatForestNum_of_isAcyclic_induce`, `SimpleGraph.enatForestNum_le_card`,
  `SimpleGraph.enatForestNum_ne_top_of_finite`, `SimpleGraph.enatForestNum_congr`,
  `SimpleGraph.enatForestNum_anti`.
- **Finite decycling number & forest number**: `SimpleGraph.decyclingNum`,
  `SimpleGraph.forestNum`, `SimpleGraph.coe_decyclingNum`, `SimpleGraph.coe_forestNum`,
  `SimpleGraph.exists_isFeedbackVertexSet_card_eq_decyclingNum`,
  `SimpleGraph.exists_finset_isAcyclic_induce_card_eq_forestNum`,
  `SimpleGraph.decyclingNum_le_iff`, `SimpleGraph.le_decyclingNum_iff`,
  `SimpleGraph.le_forestNum_iff`, `SimpleGraph.forestNum_le_iff`,
  `SimpleGraph.decyclingNum_add_forestNum`, `SimpleGraph.decyclingNum_eq_zero_iff`,
  `SimpleGraph.forestNum_eq_card_iff`, `SimpleGraph.decyclingNum_congr`,
  `SimpleGraph.forestNum_congr`, `SimpleGraph.IsContained.decyclingNum_le`,
  `SimpleGraph.Embedding.decyclingNum_le`, `SimpleGraph.decyclingNum_mono`,
  `SimpleGraph.forestNum_anti`.
- **Star-tree characterizations**: `SimpleGraph.isTree_of_isStar`,
  `SimpleGraph.starGraphSwapIso`, `SimpleGraph.Iso.isStar_iff`,
  `SimpleGraph.IsStar.nonempty_iso_starGraph`, `SimpleGraph.isStar_iff_nonempty_iso_starGraph`,
  `SimpleGraph.IsTree.isStar_iff_forall_dist_le_two`,
  `SimpleGraph.IsTree.isStar_iff_isEmpty_pathGraph_four_embedding`,
  `SimpleGraph.IsTree.nonempty_pathGraph_four_embedding_of_not_isStar`,
  `SimpleGraph.IsTree.four_le_card_of_not_isStar`, `SimpleGraph.IsTree.isStar_of_card_le_three`.
- **Kőnig–Egerváry theorem & Cartesian product layers**:
  `SimpleGraph.coe_maxMatchingSize_le_vertexCoverNum`,
  `SimpleGraph.IsBipartite.vertexCoverNum_eq_maxMatchingSize`,
  `SimpleGraph.IsBipartite.exists_isVertexCover_card_eq_maxMatchingSize`,
  `SimpleGraph.boxProdLeftLayerIso`, `SimpleGraph.boxProdRightLayerIso`.
- **Concrete witnesses & sharpness**: `SimpleGraph.decyclingNum_cycleGraph_four`,
  `SimpleGraph.forestNum_cycleGraph_four`, `SimpleGraph.isStar_pathGraph_two`,
  `SimpleGraph.isStar_pathGraph_three`, `SimpleGraph.not_isStar_pathGraph_four`,
  `SimpleGraph.maxMatchingSize_lt_vertexCoverNum_completeGraph_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Cycle-Hitting Characterization of Feedback Vertex Sets -/

section CycleHitting

variable {V : Type*} {G : SimpleGraph V}

private lemma isCycle_induce_of_forall_mem {S : Set V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (hmem : ∀ u ∈ c.support, u ∈ S) : (c.induce S hmem).IsCycle := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have hmap : (c.induce S hmem).map f = c := c.map_induce hmem
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hedges : (c.induce S hmem).edges.map (Sym2.map f) = c.edges := by
      rw [← Walk.edges_map, hmap]; rfl
    exact List.Nodup.of_map _ (hedges ▸ hc.edges_nodup)
  · intro hnil
    have hcnil : c = .nil := by rw [← hmap, hnil]; rfl
    exact hc.ne_nil hcnil
  · have hsupp : (c.induce S hmem).support.tail.map f = c.support.tail := by
      rw [List.map_tail, ← Walk.support_map, hmap]; rfl
    exact List.Nodup.of_map _ (hsupp ▸ hc.support_nodup)

/-- A vertex subset `S` of `G` is a feedback vertex set if and only if every simple cycle in `G`
contains at least one vertex of `S`. -/
theorem isFeedbackVertexSet_iff_forall_isCycle {S : Set V} :
    G.IsFeedbackVertexSet S ↔
      ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → ∃ u ∈ c.support, u ∈ S := by
  rw [isFeedbackVertexSet_iff, isAcyclic_iff_forall_not_isCycle]
  constructor
  · intro hacyc v c hc
    by_contra hno
    push Not at hno
    exact hacyc (c.induce Sᶜ hno) (isCycle_induce_of_forall_mem hc hno)
  · intro hhit v c hc
    let e : G.induce Sᶜ ↪g G := Embedding.induce Sᶜ
    obtain ⟨u, hu_supp, huS⟩ := hhit (c.map e.toHom) (hc.map e.injective)
    rw [Walk.support_map, List.mem_map] at hu_supp
    obtain ⟨w, -, rfl⟩ := hu_supp
    exact w.2 huS

/-- Every simple cycle in `G` intersects any feedback vertex set `S` of `G`. -/
theorem IsFeedbackVertexSet.exists_mem_of_isCycle {S : Set V} (hS : G.IsFeedbackVertexSet S)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ u ∈ c.support, u ∈ S :=
  isFeedbackVertexSet_iff_forall_isCycle.mp hS c hc

end CycleHitting

/-! ### 2. Extended Forest Number -/

section ExtendedForestNum

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

private lemma isAcyclic_induce_empty : (G.induce (∅ : Set V)).IsAcyclic :=
  IsAcyclic.of_subsingleton

private lemma isAcyclic_induce_anti {F : Set V} (hle : G ≤ G') (hF : (G'.induce F).IsAcyclic) :
    (G.induce F).IsAcyclic :=
  IsAcyclic.anti (fun _ _ hadj ↦ hle hadj) hF

private lemma isAcyclic_induce_preimage {F : Type*} [FunLike F V W] [HomClass F G H]
    (f : F) (hf : Function.Injective f) {U : Set W} (hU : (H.induce U).IsAcyclic) :
    (G.induce (f ⁻¹' U)).IsAcyclic :=
  hU.comap ⟨fun u ↦ ⟨f u.1, u.2⟩, fun hadj ↦ map_rel f hadj⟩
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

private lemma isAcyclic_induce_preimage_iso (e : G ≃g H) {U : Set W} :
    (G.induce (e ⁻¹' U)).IsAcyclic ↔ (H.induce U).IsAcyclic where
  mp h := by
    have hpre : (e.symm ⁻¹' (e ⁻¹' U)) = U := by
      ext x
      simp
    exact hpre ▸ isAcyclic_induce_preimage e.symm e.symm.injective h
  mpr := isAcyclic_induce_preimage e e.injective

private lemma isAcyclic_induce_image_iso (e : G ≃g H) {F : Set V} :
    (H.induce (e '' F)).IsAcyclic ↔ (G.induce F).IsAcyclic := by
  rw [RelIso.image_eq_preimage_symm, isAcyclic_induce_preimage_iso]

/-- The **extended forest number** of `G` is the supremum in `ℕ∞` of `F.encard` over all vertex
subsets `F` inducing an acyclic subgraph of `G`. -/
noncomputable def enatForestNum (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (F : Set V) (_ : (G.induce F).IsAcyclic), F.encard

/-- Definitional expansion of `SimpleGraph.enatForestNum`. -/
lemma enatForestNum_def (G : SimpleGraph V) :
    G.enatForestNum = ⨆ (F : Set V) (_ : (G.induce F).IsAcyclic), F.encard := by
  unfold enatForestNum
  rfl

/-- The extended cardinality of any acyclic induced vertex subset is at most `G.enatForestNum`. -/
theorem encard_le_enatForestNum_of_isAcyclic_induce {F : Set V} (hF : (G.induce F).IsAcyclic) :
    F.encard ≤ G.enatForestNum :=
  le_iSup₂ (f := fun (F : Set V) (_ : (G.induce F).IsAcyclic) ↦ F.encard) F hF

/-- The extended forest number of `G` never exceeds `ENat.card V`. -/
theorem enatForestNum_le_card (G : SimpleGraph V) : G.enatForestNum ≤ ENat.card V :=
  iSup₂_le fun F _ ↦ (Set.encard_le_encard (Set.subset_univ F)).trans_eq (Set.encard_univ V)

/-- On a finite vertex type, `G.enatForestNum` is finite. -/
@[simp]
theorem enatForestNum_ne_top_of_finite [Finite V] : G.enatForestNum ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_univ V ▸ Set.encard_ne_top_iff.mpr Set.finite_univ)
    G.enatForestNum_le_card

/-- Isomorphic graphs have equal extended forest numbers. -/
theorem enatForestNum_congr (e : G ≃g H) : G.enatForestNum = H.enatForestNum := by
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup₂_le fun U hU ↦ ?_)
  · rw [← e.injective.encard_image F]
    exact encard_le_enatForestNum_of_isAcyclic_induce ((isAcyclic_induce_image_iso e).mpr hF)
  · rw [← e.symm.injective.encard_image U]
    exact encard_le_enatForestNum_of_isAcyclic_induce ((isAcyclic_induce_image_iso e.symm).mpr hU)

/-- Adding edges can only decrease or preserve the extended forest number. -/
@[gcongr]
theorem enatForestNum_anti (hle : G ≤ G') : G'.enatForestNum ≤ G.enatForestNum :=
  iSup₂_le fun _ hF ↦ encard_le_enatForestNum_of_isAcyclic_induce (isAcyclic_induce_anti hle hF)

end ExtendedForestNum

/-! ### 3. Finite Decycling Number and Forest Number -/

section FiniteInvariants

variable {V W : Type*}

section SingleCarrier

/-- The **decycling number** (finite feedback vertex number) of a finite simple graph `G`, equal to
the minimum cardinality of a feedback vertex finset of `G`. -/
noncomputable def decyclingNum [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V ↦ G.IsFeedbackVertexSet (S : Set V)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ Finset.card

/-- The **forest number** of a finite simple graph `G`, equal to the maximum cardinality of a
vertex finset inducing an acyclic subgraph of `G`. -/
noncomputable def forestNum [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun F : Finset V ↦ (G.induce (F : Set V)).IsAcyclic).sup Finset.card

variable [Fintype V] {G G' : SimpleGraph V}

/-- Definitional expansion of `SimpleGraph.decyclingNum` on finite vertex sets. -/
lemma decyclingNum_def (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ G.IsFeedbackVertexSet (S : Set V)] :
    G.decyclingNum =
      (Finset.univ.filter fun S : Finset V ↦ G.IsFeedbackVertexSet (S : Set V)).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ Finset.card := by
  classical
  rw [decyclingNum]
  congr 1
  ext S
  simp

/-- Definitional expansion of `SimpleGraph.forestNum` on finite vertex sets. -/
lemma forestNum_def (G : SimpleGraph V)
    [DecidablePred fun F : Finset V ↦ (G.induce (F : Set V)).IsAcyclic] :
    G.forestNum =
      (Finset.univ.filter fun F : Finset V ↦ (G.induce (F : Set V)).IsAcyclic).sup Finset.card := by
  classical
  rw [forestNum]
  congr 1
  ext F
  simp

/-- Every finite simple graph admits a feedback vertex set of cardinality `G.decyclingNum`. -/
theorem exists_isFeedbackVertexSet_card_eq_decyclingNum (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsFeedbackVertexSet (S : Set V) ∧ S.card = G.decyclingNum := by
  classical
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun S : Finset V ↦ G.IsFeedbackVertexSet (S : Set V))
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hScard.symm.trans (G.decyclingNum_def).symm⟩

/-- Every finite simple graph admits a vertex finset of cardinality `G.forestNum` inducing an
acyclic subgraph. -/
theorem exists_finset_isAcyclic_induce_card_eq_forestNum (G : SimpleGraph V) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧ F.card = G.forestNum := by
  classical
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup
    (s := Finset.univ.filter fun F : Finset V ↦ (G.induce (F : Set V)).IsAcyclic)
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Finset.coe_empty]; exact isAcyclic_induce_empty⟩⟩
    Finset.card
  exact ⟨F, (Finset.mem_filter.mp hFmem).2, hFcard.symm.trans (G.forestNum_def).symm⟩

/-- Casting `G.decyclingNum` to `ℕ∞` recovers `G.feedbackVertexNum`. -/
@[simp, norm_cast] theorem coe_decyclingNum (G : SimpleGraph V) :
    (G.decyclingNum : ℕ∞) = G.feedbackVertexNum := by
  classical
  obtain ⟨S₀, hS₀, hS₀card⟩ := G.exists_isFeedbackVertexSet_card_eq_decyclingNum
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := G.feedbackVertexNum_exists
    have hmem : S.toFinset ∈
        Finset.univ.filter fun T : Finset V ↦ G.IsFeedbackVertexSet (T : Set V) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS⟩
    have hle : G.decyclingNum ≤ S.toFinset.card :=
      G.decyclingNum_def ▸ Finset.inf'_le Finset.card hmem
    calc (G.decyclingNum : ℕ∞) ≤ (S.toFinset.card : ℕ∞) := Nat.cast_le.mpr hle
      _ = (S.toFinset : Set V).encard := (Set.encard_coe_eq_coe_finsetCard S.toFinset).symm
      _ = S.encard := by rw [Set.coe_toFinset]
      _ = G.feedbackVertexNum := hScard
  · calc G.feedbackVertexNum ≤ (S₀ : Set V).encard := hS₀.feedbackVertexNum_le
      _ = (S₀.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S₀
      _ = (G.decyclingNum : ℕ∞) := by rw [hS₀card]

/-- Casting `G.forestNum` to `ℕ∞` recovers `G.enatForestNum`. -/
@[simp, norm_cast] theorem coe_forestNum (G : SimpleGraph V) :
    (G.forestNum : ℕ∞) = G.enatForestNum := by
  classical
  obtain ⟨F₀, hF₀, hF₀card⟩ := G.exists_finset_isAcyclic_induce_card_eq_forestNum
  refine le_antisymm ?_ ?_
  · calc (G.forestNum : ℕ∞) = (F₀.card : ℕ∞) := by rw [← hF₀card]
      _ = (F₀ : Set V).encard := (Set.encard_coe_eq_coe_finsetCard F₀).symm
      _ ≤ G.enatForestNum := encard_le_enatForestNum_of_isAcyclic_induce hF₀
  · refine iSup₂_le fun F hF ↦ ?_
    have hmem : F.toFinset ∈
        Finset.univ.filter fun T : Finset V ↦ (G.induce (T : Set V)).IsAcyclic :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Set.coe_toFinset]; exact hF⟩
    have hle : F.toFinset.card ≤ G.forestNum :=
      G.forestNum_def ▸ Finset.le_sup (f := Finset.card) hmem
    calc F.encard = (F.toFinset : Set V).encard := by rw [Set.coe_toFinset]
      _ = (F.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F.toFinset
      _ ≤ (G.forestNum : ℕ∞) := Nat.cast_le.mpr hle

/-- Every feedback vertex finset of `G` has cardinality at least `G.decyclingNum`. -/
theorem IsFeedbackVertexSet.decyclingNum_le_card {S : Finset V}
    (hS : G.IsFeedbackVertexSet (S : Set V)) : G.decyclingNum ≤ S.card :=
  Nat.cast_le.mp <| by
    rw [coe_decyclingNum, ← Set.encard_coe_eq_coe_finsetCard]; exact hS.feedbackVertexNum_le

/-- Every feedback vertex set of `G` has `Set.ncard` at least `G.decyclingNum`. -/
theorem IsFeedbackVertexSet.decyclingNum_le_ncard {S : Set V}
    (hS : G.IsFeedbackVertexSet S) : G.decyclingNum ≤ S.ncard :=
  Nat.cast_le.mp <| by
    rw [coe_decyclingNum, (Set.toFinite S).cast_ncard_eq]; exact hS.feedbackVertexNum_le

/-- Every vertex finset inducing an acyclic subgraph of `G` has cardinality at most
`G.forestNum`. -/
theorem card_le_forestNum_of_isAcyclic_induce {F : Finset V}
    (hF : (G.induce (F : Set V)).IsAcyclic) : F.card ≤ G.forestNum :=
  Nat.cast_le.mp <| by
    rw [coe_forestNum, ← Set.encard_coe_eq_coe_finsetCard]
    exact encard_le_enatForestNum_of_isAcyclic_induce hF

/-- Every vertex subset inducing an acyclic subgraph of `G` has `Set.ncard` at most `G.forestNum`.
-/
theorem ncard_le_forestNum_of_isAcyclic_induce {F : Set V} (hF : (G.induce F).IsAcyclic) :
    F.ncard ≤ G.forestNum :=
  Nat.cast_le.mp <| by
    rw [coe_forestNum, (Set.toFinite F).cast_ncard_eq]
    exact encard_le_enatForestNum_of_isAcyclic_induce hF

/-- Upper bound criterion for `G.decyclingNum`: `G.decyclingNum ≤ k` iff `G` has a feedback vertex
set of cardinality at most `k`. -/
theorem decyclingNum_le_iff {k : ℕ} :
    G.decyclingNum ≤ k ↔ ∃ S : Finset V, G.IsFeedbackVertexSet (S : Set V) ∧ S.card ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hS, hle⟩ ↦ hS.decyclingNum_le_card.trans hle⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isFeedbackVertexSet_card_eq_decyclingNum
  exact ⟨S, hS, hcard ▸ h⟩

/-- Lower bound criterion for `G.decyclingNum`: `k ≤ G.decyclingNum` iff every feedback vertex set
of `G` has cardinality at least `k`. -/
theorem le_decyclingNum_iff {k : ℕ} :
    k ≤ G.decyclingNum ↔ ∀ S : Finset V, G.IsFeedbackVertexSet (S : Set V) → k ≤ S.card := by
  refine ⟨fun h _ hS ↦ h.trans hS.decyclingNum_le_card, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isFeedbackVertexSet_card_eq_decyclingNum
  exact hcard ▸ h S hS

/-- Lower bound criterion for `G.forestNum`: `k ≤ G.forestNum` iff `G` has a vertex finset of
cardinality at least `k` inducing an acyclic subgraph. -/
theorem le_forestNum_iff {k : ℕ} :
    k ≤ G.forestNum ↔ ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧ k ≤ F.card := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hF, hle⟩ ↦ hle.trans (card_le_forestNum_of_isAcyclic_induce hF)⟩
  obtain ⟨F, hF, hcard⟩ := G.exists_finset_isAcyclic_induce_card_eq_forestNum
  exact ⟨F, hF, hcard ▸ h⟩

/-- Upper bound criterion for `G.forestNum`: `G.forestNum ≤ k` iff every vertex finset inducing an
acyclic subgraph of `G` has cardinality at most `k`. -/
theorem forestNum_le_iff {k : ℕ} :
    G.forestNum ≤ k ↔ ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k := by
  refine ⟨fun h _ hF ↦ (card_le_forestNum_of_isAcyclic_induce hF).trans h, fun h ↦ ?_⟩
  obtain ⟨F, hF, hcard⟩ := G.exists_finset_isAcyclic_induce_card_eq_forestNum
  exact hcard ▸ h F hF

/-- **Complement Duality Identity**: on any finite simple graph `G`, the decycling number and
forest number sum to `Fintype.card V`. -/
theorem decyclingNum_add_forestNum (G : SimpleGraph V) :
    G.decyclingNum + G.forestNum = Fintype.card V := by
  classical
  obtain ⟨S, hS, hScard⟩ := G.exists_isFeedbackVertexSet_card_eq_decyclingNum
  obtain ⟨F, hF, hFcard⟩ := G.exists_finset_isAcyclic_induce_card_eq_forestNum
  have hSc_forest : (G.induce ((Sᶜ : Finset V) : Set V)).IsAcyclic := by
    rw [Finset.coe_compl]
    exact isFeedbackVertexSet_iff.mp hS
  have hFc_fvs : G.IsFeedbackVertexSet ((Fᶜ : Finset V) : Set V) := by
    rw [Finset.coe_compl, isFeedbackVertexSet_iff, compl_compl]
    exact hF
  have hle₁ := card_le_forestNum_of_isAcyclic_induce hSc_forest
  have hle₂ := hFc_fvs.decyclingNum_le_card
  have hsumS : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hsumF : F.card + Fᶜ.card = Fintype.card V := Finset.card_add_card_compl F
  omega

/-- `G.decyclingNum` equals `Fintype.card V - G.forestNum`. -/
theorem decyclingNum_eq_card_sub_forestNum (G : SimpleGraph V) :
    G.decyclingNum = Fintype.card V - G.forestNum := by
  have := G.decyclingNum_add_forestNum; omega

/-- `G.forestNum` equals `Fintype.card V - G.decyclingNum`. -/
theorem forestNum_eq_card_sub_decyclingNum (G : SimpleGraph V) :
    G.forestNum = Fintype.card V - G.decyclingNum := by
  have := G.decyclingNum_add_forestNum; omega

/-- The decycling number is at most `Fintype.card V`. -/
theorem decyclingNum_le_card (G : SimpleGraph V) : G.decyclingNum ≤ Fintype.card V := by
  have := G.decyclingNum_add_forestNum; omega

/-- The forest number is at most `Fintype.card V`. -/
theorem forestNum_le_card (G : SimpleGraph V) : G.forestNum ≤ Fintype.card V := by
  have := G.decyclingNum_add_forestNum; omega

/-- The edgeless graph `⊥` has decycling number `0`. -/
@[simp] theorem decyclingNum_bot : (⊥ : SimpleGraph V).decyclingNum = 0 :=
  Nat.cast_injective (R := ℕ∞) (by simp)

/-- The edgeless graph `⊥` has forest number `Fintype.card V`. -/
@[simp] theorem forestNum_bot : (⊥ : SimpleGraph V).forestNum = Fintype.card V := by
  simpa using (⊥ : SimpleGraph V).decyclingNum_add_forestNum

/-- Any graph on a subsingleton vertex type has decycling number `0`. -/
@[simp] theorem decyclingNum_of_subsingleton [Subsingleton V] : G.decyclingNum = 0 :=
  Nat.cast_injective (R := ℕ∞) (by simp)

/-- Any graph on a subsingleton vertex type has forest number `Fintype.card V`. -/
@[simp] theorem forestNum_of_subsingleton [Subsingleton V] : G.forestNum = Fintype.card V := by
  simpa using G.decyclingNum_add_forestNum

/-- A finite simple graph has decycling number `0` iff it is acyclic. -/
@[simp] theorem decyclingNum_eq_zero_iff : G.decyclingNum = 0 ↔ G.IsAcyclic := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), coe_decyclingNum, feedbackVertexNum_eq_zero]

/-- A finite simple graph has forest number `Fintype.card V` iff it is acyclic. -/
@[simp] theorem forestNum_eq_card_iff : G.forestNum = Fintype.card V ↔ G.IsAcyclic := by
  have hsum := G.decyclingNum_add_forestNum
  rw [← decyclingNum_eq_zero_iff]; omega

/-- Adding edges on a finite vertex set can only increase or preserve `decyclingNum`. -/
@[gcongr] theorem decyclingNum_mono (hle : G ≤ G') : G.decyclingNum ≤ G'.decyclingNum :=
  (Nat.cast_le (α := ℕ∞)).mp (by simpa using feedbackVertexNum_mono hle)

/-- Adding edges on a finite vertex set can only decrease or preserve `forestNum`. -/
@[gcongr] theorem forestNum_anti (hle : G ≤ G') : G'.forestNum ≤ G.forestNum :=
  (Nat.cast_le (α := ℕ∞)).mp (by simpa using enatForestNum_anti hle)

end SingleCarrier

section TwoCarriers

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Isomorphic finite graphs have equal decycling numbers. -/
theorem decyclingNum_congr (e : G ≃g H) : G.decyclingNum = H.decyclingNum :=
  Nat.cast_injective (R := ℕ∞) (by simp [feedbackVertexNum_congr e])

/-- Isomorphic finite graphs have equal forest numbers. -/
theorem forestNum_congr (e : G ≃g H) : G.forestNum = H.forestNum :=
  Nat.cast_injective (R := ℕ∞) (by simp [enatForestNum_congr e])

/-- Subgraph containment `G ⊑ H` between finite graphs preserves `decyclingNum ≤`. -/
theorem IsContained.decyclingNum_le (h : G ⊑ H) : G.decyclingNum ≤ H.decyclingNum :=
  (Nat.cast_le (α := ℕ∞)).mp (by simpa using h.feedbackVertexNum_le)

/-- Any induced graph embedding `G ↪g H` between finite graphs satisfies
`G.decyclingNum ≤ H.decyclingNum`. -/
theorem Embedding.decyclingNum_le (f : G ↪g H) : G.decyclingNum ≤ H.decyclingNum :=
  f.isContained.decyclingNum_le

end TwoCarriers

end FiniteInvariants

/-! ### 4. Star-Tree Characterizations -/

section StarTrees

section GeneralStar

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {T : SimpleGraph V}

/-- Every star graph is a tree. -/
theorem isTree_of_isStar (hG : G.IsStar) : G.IsTree := hG.isTree

/-- Center-swapping isomorphism between `starGraph r₁` and `starGraph r₂` given by the
transposition swapping `r₁` and `r₂`. -/
noncomputable def starGraphSwapIso (r₁ r₂ : V) : starGraph r₁ ≃g starGraph r₂ := by
  classical
  refine
    { toEquiv := Equiv.swap r₁ r₂
      map_rel_iff' := fun {u v} ↦ ?_ }
  have hswap : ∀ x : V, Equiv.swap r₁ r₂ x = r₂ ↔ x = r₁ := fun x ↦
    ⟨fun h ↦ by simpa using congrArg (Equiv.swap r₁ r₂) h, fun h ↦ by simp [h]⟩
  simp only [starGraph_adj, ne_eq, (Equiv.swap r₁ r₂).injective.eq_iff, hswap]

/-- `starGraphSwapIso r₁ r₂` sends `r₁` to `r₂`. -/
@[simp] theorem starGraphSwapIso_apply_left (r₁ r₂ : V) : starGraphSwapIso r₁ r₂ r₁ = r₂ := by
  classical
  change Equiv.swap r₁ r₂ r₁ = r₂; exact Equiv.swap_apply_left r₁ r₂

/-- `starGraphSwapIso r₁ r₂` sends `r₂` to `r₁`. -/
@[simp] theorem starGraphSwapIso_apply_right (r₁ r₂ : V) : starGraphSwapIso r₁ r₂ r₂ = r₁ := by
  classical
  change Equiv.swap r₁ r₂ r₂ = r₁; exact Equiv.swap_apply_right r₁ r₂

/-- `starGraphSwapIso r₁ r₂` fixes every vertex distinct from `r₁` and `r₂`. -/
theorem starGraphSwapIso_apply_of_ne {r₁ r₂ x : V} (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    starGraphSwapIso r₁ r₂ x = x := by
  classical
  change Equiv.swap r₁ r₂ x = x; exact Equiv.swap_apply_of_ne_of_ne hx₁ hx₂

/-- The inverse of `starGraphSwapIso r₁ r₂` is `starGraphSwapIso r₂ r₁`. -/
@[simp] theorem starGraphSwapIso_symm (r₁ r₂ : V) :
    (starGraphSwapIso r₁ r₂).symm = starGraphSwapIso r₂ r₁ := by
  classical
  ext x; change (Equiv.swap r₁ r₂).symm x = Equiv.swap r₂ r₁ x
  rw [Equiv.symm_swap, Equiv.swap_comm]

/-- Being a star graph is preserved under graph isomorphism. -/
theorem Iso.isStar_iff (e : G ≃g H) : G.IsStar ↔ H.IsStar :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

private lemma dist_eq_length_of_isPath (hG : G.IsAcyclic) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq_path, hq_len⟩ := p.reachable.exists_path_of_dist
  have hpq : p = q := Subtype.ext_iff.mp ((hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq_path⟩)
  exact hpq ▸ hq_len.symm

private lemma isPath_four_steps {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))).IsPath := by
  rw [Walk.isPath_def]
  simp [hab.ne, hbc.ne, hcd.ne, hac, had, hbd]

private lemma exists_mid_of_dist_le_two (hconn : G.Connected) (hdist : ∀ u v : V, G.dist u v ≤ 2)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ m : V, G.Adj u m ∧ G.Adj m v := by
  have hpos : 0 < G.dist u v := (hconn u v).pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj
  have hle2 : G.dist u v ≤ 2 := hdist u v
  have hd2 : G.dist u v = 2 := by omega
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [hd2] at hp
  rcases p with _ | ⟨hum, _ | ⟨hmv, _ | _⟩⟩
  · simp at hp
  · simp at hp
  · exact ⟨_, hum, hmv⟩
  · simp at hp

/-- **Metric Star-Tree Characterization**: a tree `T` is a star if and only if every pair of
vertices lies at distance at most `2`. -/
theorem IsTree.isStar_iff_forall_dist_le_two (hT : T.IsTree) :
    T.IsStar ↔ ∀ u v : V, T.dist u v ≤ 2 := by
  constructor
  · intro hS u v
    obtain ⟨c, rfl⟩ := isStar_iff_exists_starGraph.mp hS
    by_cases huv : u = v
    · simp [huv]
    · by_cases huc : u = c
      · subst huc
        have h1 : (starGraph u).dist u v = 1 :=
          dist_eq_one_iff_adj.mpr (starGraph_center_adj huv)
        omega
      · by_cases hvc : v = c
        · subst hvc
          have h1 : (starGraph v).dist u v = 1 :=
            dist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm huv))
          omega
        · let p : (starGraph c).Walk u v :=
            Walk.cons (starGraph_center_adj' (Ne.symm huc))
              (Walk.cons (starGraph_center_adj fun h ↦ hvc h.symm) Walk.nil)
          exact ((starGraph c).dist_le p).trans (by simp [p])
  · intro hdist
    obtain ⟨x⟩ := hT.connected.nonempty
    by_cases hx : ∀ v : V, v ≠ x → T.Adj x v
    · exact ⟨hT, x, hx⟩
    · push Not at hx
      obtain ⟨w, hwx, hnadj_xw⟩ := hx
      obtain ⟨y, hxy, hyw⟩ := exists_mid_of_dist_le_two hT.connected hdist hwx.symm hnadj_xw
      refine ⟨hT, y, fun z hzy ↦ ?_⟩
      by_contra hnadj_yz
      have hzx : z ≠ x := fun h ↦ hnadj_yz (h ▸ hxy.symm)
      obtain ⟨u, hyu, huz⟩ := exists_mid_of_dist_le_two hT.connected hdist hzy.symm hnadj_yz
      by_cases hux : u = x
      · subst hux
        have hwz : w ≠ z := fun h ↦ hnadj_xw (h ▸ huz)
        have hpath := isPath_four_steps hyw.symm hxy.symm huz hwx hwz hzy.symm
        have hd3 := dist_eq_length_of_isPath hT.isAcyclic hpath
        have hle := hdist w z
        simp only [Walk.length_cons, Walk.length_nil] at hd3
        omega
      · have hpath := isPath_four_steps hxy hyu huz (Ne.symm hux) hzx.symm hzy.symm
        have hd3 := dist_eq_length_of_isPath hT.isAcyclic hpath
        have hle := hdist x z
        simp only [Walk.length_cons, Walk.length_nil] at hd3
        omega

/-- **Forbidden Induced `P₄` Characterization**: a tree `T` is a star if and only if `pathGraph 4`
does not embed into `T` as an induced subgraph. -/
theorem IsTree.isStar_iff_isEmpty_pathGraph_four_embedding (hT : T.IsTree) :
    T.IsStar ↔ IsEmpty (pathGraph 4 ↪g T) := by
  rw [hT.isStar_iff_forall_dist_le_two]
  constructor
  · intro hdist
    refine ⟨fun f ↦ ?_⟩
    have h01 : T.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have h12 : T.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have h23 : T.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
    have hpath := isPath_four_steps h01 h12 h23
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    have hd3 := dist_eq_length_of_isPath hT.isAcyclic hpath
    have hle := hdist (f 0) (f 3)
    simp only [Walk.length_cons, Walk.length_nil] at hd3
    omega
  · intro hemp u v
    by_contra hgt
    have hle : 3 ≤ T.dist u v := by omega
    obtain ⟨f⟩ := hT.exists_embedding_pathGraph_of_le_dist hle
    exact hemp.false f

/-- Every tree that is not a star contains an induced copy of `pathGraph 4`. -/
theorem IsTree.nonempty_pathGraph_four_embedding_of_not_isStar (hT : T.IsTree)
    (hns : ¬ T.IsStar) : Nonempty (pathGraph 4 ↪g T) :=
  not_isEmpty_iff.mp (mt hT.isStar_iff_isEmpty_pathGraph_four_embedding.mpr hns)

end GeneralStar

section FiniteStar

variable {V : Type*} [Fintype V] {G T : SimpleGraph V}

/-- Every finite star graph of order `n` is isomorphic to `starGraph r` for any chosen `r : Fin n`.
-/
theorem IsStar.nonempty_iso_starGraph {n : ℕ} (hG : G.IsStar) (hn : Fintype.card V = n)
    (r : Fin n) : Nonempty (G ≃g starGraph r) := by
  obtain ⟨c, rfl⟩ := isStar_iff_exists_starGraph.mp hG
  let e₀ : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let e₁ : starGraph c ≃g starGraph (e₀ c) :=
    { toEquiv := e₀
      map_rel_iff' := fun {u v} ↦ by
        simp only [starGraph_adj, ne_eq, e₀.injective.eq_iff] }
  exact ⟨e₁.trans (starGraphSwapIso (e₀ c) r)⟩

/-- A finite simple graph `G` on `n` vertices is a star iff it is isomorphic to `starGraph r` for a
given `r : Fin n`. -/
theorem isStar_iff_nonempty_iso_starGraph {n : ℕ} (hn : Fintype.card V = n) (r : Fin n) :
    G.IsStar ↔ Nonempty (G ≃g starGraph r) :=
  ⟨fun hG ↦ hG.nonempty_iso_starGraph hn r, fun ⟨e⟩ ↦ e.isStar_iff.mpr (isStar_starGraph r)⟩

/-- Every finite tree that is not a star has at least `4` vertices. -/
theorem IsTree.four_le_card_of_not_isStar (hT : T.IsTree) (hns : ¬ T.IsStar) :
    4 ≤ Fintype.card V := by
  obtain ⟨f⟩ := hT.nonempty_pathGraph_four_embedding_of_not_isStar hns
  simpa using Fintype.card_le_of_injective f f.injective

/-- Every finite tree on at most `3` vertices is a star. -/
theorem IsTree.isStar_of_card_le_three (hT : T.IsTree) (hcard : Fintype.card V ≤ 3) :
    T.IsStar := by
  by_contra hns
  have := hT.four_le_card_of_not_isStar hns
  omega

end FiniteStar

end StarTrees

/-! ### 5. Kőnig–Egerváry Theorem and Cartesian Product Layer Isomorphisms -/

section KonigAndLayers

section KonigEgervary

variable {V : Type*} [Fintype V]

/-- **Weak Matching-Cover Duality**: for every finite simple graph `G`, the maximum matching size
`G.maxMatchingSize` is at most `G.vertexCoverNum`. -/
theorem coe_maxMatchingSize_le_vertexCoverNum (G : SimpleGraph V) :
    (G.maxMatchingSize : ℕ∞) ≤ G.vertexCoverNum := by
  classical
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨C, hCcard, hC⟩ := G.vertexCoverNum_exists
  let C₀ : Finset V := C.toFinset
  let f : Sym2 V → Finset V := fun e ↦ e.toFinset ∩ C₀
  have hsub : M.biUnion f ⊆ C₀ := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 V)) f := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
      (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₁).1)
      (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₂).1)
  have hone : ∀ e ∈ M, 1 ≤ (f e).card := by
    intro e he
    have hedge : e ∈ G.edgeSet := hM.1 he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hC (G.mem_edgeSet.mp hedge) with hu | hv
      · exact Finset.one_le_card.mpr ⟨u, Finset.mem_inter.mpr
          ⟨Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v), Set.mem_toFinset.mpr hu⟩⟩
      · exact Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr
          ⟨Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v), Set.mem_toFinset.mpr hv⟩⟩
  have hle_nat : G.maxMatchingSize ≤ C₀.card := by
    calc G.maxMatchingSize = M.card := hMcard.symm
      _ = ∑ _e ∈ M, 1 := by simp
      _ ≤ ∑ e ∈ M, (f e).card := Finset.sum_le_sum hone
      _ = (M.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ C₀.card := Finset.card_le_card hsub
  calc (G.maxMatchingSize : ℕ∞) ≤ (C₀.card : ℕ∞) := Nat.cast_le.mpr hle_nat
    _ = (C₀ : Set V).encard := (Set.encard_coe_eq_coe_finsetCard C₀).symm
    _ = C.encard := by simp [C₀]
    _ = G.vertexCoverNum := hCcard

/-- **Kőnig–Egerváry Theorem on `SimpleGraph`**: for every finite bipartite simple graph `G`, the
vertex cover number equals the maximum matching size. -/
theorem IsBipartite.vertexCoverNum_eq_maxMatchingSize {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.vertexCoverNum = (G.maxMatchingSize : ℕ∞) := by
  classical
  refine le_antisymm ?_ G.coe_maxMatchingSize_le_vertexCoverNum
  obtain ⟨col⟩ := hG
  let MG := Graph.ofSimpleGraph G
  let L : Finset MG.vertexSet := Finset.univ.filter fun v ↦ col v.1 = 0
  let R : Finset MG.vertexSet := Finset.univ.filter fun v ↦ col v.1 = 1
  have hLR : MG.IsBipartition L R := by
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1, fun v ↦ ?_,
      fun {e x y} he ↦ ?_⟩
    · match hcv : col v.1 with
      | 0 => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
      | 1 => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
    · have hne : col x.1 ≠ col y.1 := col.valid ((Graph.ofSimpleGraph_adj_iff x.1 y.1).mp ⟨e, he⟩)
      match hcx : col x.1, hcy : col y.1 with
      | 0, 0 | 1, 1 => exact absurd (hcx.trans hcy.symm) hne
      | 0, 1 => exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩
      | 1, 0 => exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩
  have : Fintype MG.edgeSet := Fintype.ofFinite MG.edgeSet
  have : MG.Loopless := hLR.loopless
  obtain ⟨x, hx, hx_sum⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  have hmatch : MG.IsMatching {e : MG.edgeSet | x e = 1} := hx.isMatching_setOf_eq_one
  let M₀ : Finset MG.edgeSet := Finset.univ.filter fun e : MG.edgeSet ↦ x e = 1
  let M : Finset (Sym2 V) := M₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsum_eq : ∑ e : MG.edgeSet, x e = M.card := by
    have hx_val : ∀ e : MG.edgeSet, x e = if e ∈ M₀ then 1 else 0 := fun e ↦ by
      have hle1 : x e ≤ 1 := hx.apply_le_one e
      by_cases h1 : x e = 1
      · simp [M₀, h1]
      · have h0 : x e = 0 := by omega
        simp [M₀, h0]
    calc ∑ e : MG.edgeSet, x e
        = ∑ e : MG.edgeSet, (if e ∈ M₀ then 1 else 0) := Finset.sum_congr rfl fun e _ ↦ hx_val e
      _ = M₀.card := by simp
      _ = M.card := (Finset.card_map _).symm
  have hM_set : G.IsMatchingSet (M : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp he with ⟨f, -, rfl⟩
      exact f.2
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_map.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨f₂, hf₂, rfl⟩
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      have hinc : ∀ (f : MG.edgeSet), v ∈ f.1 → MG.Inc f.1 v := by
        intro f hvf
        have hfG : f.1 ∈ G.edgeSet := f.2
        rcases f with ⟨e, heG⟩
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hvf with rfl | rfl
          · exact ⟨b, rfl, heG⟩
          · exact ⟨a, Sym2.eq_swap, heG⟩
      have hf_eq : f₁ = f₂ := hmatch.eq_of_inc
        (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2 (hinc f₁ hv₁) (hinc f₂ hv₂)
      exact hne (congrArg Subtype.val hf_eq)
  have hvc_eq : MG.toSimpleGraph.vertexCoverNum = G.vertexCoverNum :=
    vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G)
  calc G.vertexCoverNum = MG.toSimpleGraph.vertexCoverNum := hvc_eq.symm
    _ = ((∑ e : MG.edgeSet, x e : ℕ) : ℕ∞) := hx_sum.symm
    _ = (M.card : ℕ∞) := by rw [hsum_eq]
    _ ≤ (G.maxMatchingSize : ℕ∞) := Nat.cast_le.mpr hM_set.card_le_maxMatchingSize

/-- Every finite bipartite simple graph admits a vertex cover of cardinality equal to
`G.maxMatchingSize`. -/
theorem IsBipartite.exists_isVertexCover_card_eq_maxMatchingSize {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.maxMatchingSize := by
  classical
  obtain ⟨C, hCcard, hC⟩ := G.vertexCoverNum_exists
  refine ⟨C.toFinset, by simpa using hC, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hCcard,
    hG.vertexCoverNum_eq_maxMatchingSize]

end KonigEgervary

section BoxProdLayers

variable {V W : Type*}

/-- Canonical graph isomorphism between the horizontal fiber `{p : V × W | p.2 = h}` of the
Cartesian product `G □ H` and `G`. -/
def boxProdLeftLayerIso (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    (G □ H).induce {p : V × W | p.2 = h} ≃g G where
  toEquiv :=
    { toFun := fun p ↦ p.1.1
      invFun := fun v ↦ ⟨(v, h), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Prod.ext rfl hp.symm)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨⟨v₁, w₁⟩, hw₁⟩
    rcases q with ⟨⟨v₂, w₂⟩, hw₂⟩
    dsimp at hw₁ hw₂
    subst hw₁ hw₂
    exact boxProd_adj_left.symm

/-- Evaluating `boxProdLeftLayerIso G H h` projects to the first coordinate. -/
@[simp, grind =] theorem boxProdLeftLayerIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (p : {p : V × W | p.2 = h}) : boxProdLeftLayerIso G H h p = p.1.1 := by
  unfold boxProdLeftLayerIso
  rfl

/-- Evaluating `(boxProdLeftLayerIso G H h).symm` pairs a vertex of `G` with `h`. -/
@[simp, grind =] theorem boxProdLeftLayerIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (h : W) (v : V) : (boxProdLeftLayerIso G H h).symm v = ⟨(v, h), rfl⟩ := by
  unfold boxProdLeftLayerIso
  rfl

/-- Canonical graph isomorphism between the vertical fiber `{p : V × W | p.1 = g}` of the
Cartesian product `G □ H` and `H`. -/
def boxProdRightLayerIso (G : SimpleGraph V) (H : SimpleGraph W) (g : V) :
    (G □ H).induce {p : V × W | p.1 = g} ≃g H where
  toEquiv :=
    { toFun := fun p ↦ p.1.2
      invFun := fun w ↦ ⟨(g, w), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Prod.ext hp.symm rfl)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨⟨v₁, w₁⟩, hv₁⟩
    rcases q with ⟨⟨v₂, w₂⟩, hv₂⟩
    dsimp at hv₁ hv₂; subst hv₁ hv₂; exact boxProd_adj_right.symm

/-- Evaluating `boxProdRightLayerIso G H g` projects to the second coordinate. -/
@[simp, grind =] theorem boxProdRightLayerIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (p : {p : V × W | p.1 = g}) : boxProdRightLayerIso G H g p = p.1.2 := by
  unfold boxProdRightLayerIso
  rfl

/-- Evaluating `(boxProdRightLayerIso G H g).symm` pairs `g` with a vertex of `H`. -/
@[simp, grind =] theorem boxProdRightLayerIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V) (w : W) : (boxProdRightLayerIso G H g).symm w = ⟨(g, w), rfl⟩ := by
  unfold boxProdRightLayerIso
  rfl

end BoxProdLayers

end KonigAndLayers

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The 4-cycle `cycleGraph 4` has decycling number `1`. -/
theorem decyclingNum_cycleGraph_four : (cycleGraph 4).decyclingNum = 1 :=
  Nat.cast_injective (R := ℕ∞) (by rw [coe_decyclingNum, feedbackVertexNum_cycleGraph_four]; rfl)

/-- The 4-cycle `cycleGraph 4` has forest number `3`. -/
theorem forestNum_cycleGraph_four : (cycleGraph 4).forestNum = 3 := by
  have h := (cycleGraph 4).decyclingNum_add_forestNum
  rw [decyclingNum_cycleGraph_four, Fintype.card_fin] at h; omega

/-- The 2-vertex path `pathGraph 2` is a star. -/
theorem isStar_pathGraph_two : (pathGraph 2).IsStar :=
  IsTree.isStar_of_card_le_three ⟨connected_pathGraph_add_one 1, isAcyclic_pathGraph 2⟩ (by simp)

/-- The 3-vertex path `pathGraph 3` is a star. -/
theorem isStar_pathGraph_three : (pathGraph 3).IsStar :=
  IsTree.isStar_of_card_le_three ⟨connected_pathGraph_add_one 2, isAcyclic_pathGraph 3⟩ (by simp)

/-- The 4-vertex path `pathGraph 4` is a tree that is not a star (witnessing sharpness of
`Fintype.card V ≤ 3` in `IsTree.isStar_of_card_le_three`). -/
theorem not_isStar_pathGraph_four : ¬ (pathGraph 4).IsStar := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  exact fun hS ↦ (hT.isStar_iff_isEmpty_pathGraph_four_embedding.mp hS).false (.refl)

/-- The triangle `completeGraph (Fin 3)` has maximum matching size `1`. -/
theorem maxMatchingSize_completeGraph_fin_three :
    (completeGraph (Fin 3)).maxMatchingSize = 1 := by
  have h2 := two_mul_maxMatchingSize_le_card (completeGraph (Fin 3))
  rw [Fintype.card_fin] at h2
  have hM : (completeGraph (Fin 3)).IsMatchingSet
      (({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he; simp
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  have h1 : 1 ≤ (completeGraph (Fin 3)).maxMatchingSize := by
    simpa using hM.card_le_maxMatchingSize
  omega

/-- The triangle `completeGraph (Fin 3)` has vertex cover number `2`. -/
theorem vertexCoverNum_completeGraph_fin_three :
    (completeGraph (Fin 3)).vertexCoverNum = 2 := by
  rw [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl

/-- On `completeGraph (Fin 3)`, the maximum matching size (`1`) is strictly smaller than the vertex
cover number (`2`), demonstrating that `IsBipartite` cannot be dropped in Kőnig–Egerváry duality. -/
theorem maxMatchingSize_lt_vertexCoverNum_completeGraph_fin_three :
    ((completeGraph (Fin 3)).maxMatchingSize : ℕ∞) <
      (completeGraph (Fin 3)).vertexCoverNum := by
  rw [maxMatchingSize_completeGraph_fin_three, vertexCoverNum_completeGraph_fin_three]; decide

end Witnesses

end SimpleGraph
