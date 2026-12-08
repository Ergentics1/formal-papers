module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount

import Mathlib.Tactic.FinCases

/-!
# Maximum Independent Sets, Hitting Numbers, and the Bollobás–Erdős–Tuza Conjectures

This module develops the extremal and structural theory of maximum independent set families,
maximum-independent-set hitting sets (transversals), Hajnal's intersection theorem, quantitative
probabilistic/tuple-counting hitting bounds, and the sublinear hitting framework underlying the
Bollobás–Erdős–Tuza conjectures on canonical `SimpleGraph` carriers:

1. **Maximum independent set finsets and counts**: `SimpleGraph.maxIndepFinsets` and
   `SimpleGraph.maxIndepCount`, bridges to `G.IsNIndepSet G.indepNum`, `G.indepSetFinset`,
   `G.maximalIndepFinsets`, `G.misCount`, and `G.nIndepSetCount`, isomorphism invariance, and exact
   values on `⊥`, `⊤`, empty types, and `cycleGraph 4`.
2. **Maximum-independent-set hitting sets and hitting number**: `SimpleGraph.IsMaxIndepHittingSet`
   and `SimpleGraph.hittingNum`, upward monotonicity, isomorphism transport, full-vertex and
   closed-neighborhood hitting sets, degree and minimum-degree upper bounds, and exact values on
   `⊥`, `⊤`, empty types, and `cycleGraph 4`.
3. **Hajnal's intersection theorem (1965)**:
   `2 * G.indepNum ≤ (ℱ.sup id).card + (ℱ.inf' hℱ id).card` for every nonempty family `ℱ` of
   maximum independent sets, forcing a common vertex and `G.hittingNum = 1` whenever
   `Fintype.card V < 2 * G.indepNum`, with sharpness at equality witnessed by `cycleGraph 4`.
4. **Quantitative union-bound / tuple-counting hitting inequality**:
   `G.hittingNum ≤ ⌊|V| * log M(G) / α(G)⌋₊ + 1` and
   `(G.hittingNum : ℝ) ≤ |V| * log M(G) / α(G) + 1` on nonempty finite graphs.
5. **Sublinear hitting property and Bollobás–Erdős–Tuza conjectures**:
   `SimpleGraph.HasSublinearHittingProperty`, universe-polymorphic elimination, Landau sequence
   equivalence, subexponential count criterion, `SimpleGraph.BollobasErdosTuzaConjecture`
   (Erdős 1994; Chung–Graham 1999), and `SimpleGraph.InducedEvenCycleBETConjecture`
   (Cheng–Xu 2024).

## Main declarations

* `SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum`,
  `SimpleGraph.Iso.isMaximumIndepSet_map_iff`, `SimpleGraph.maxIndepFinsets`,
  `SimpleGraph.maxIndepFinsets_def`, `SimpleGraph.mem_maxIndepFinsets_iff`,
  `SimpleGraph.maxIndepFinsets_eq_indepSetFinset`, `SimpleGraph.maxIndepFinsets_nonempty`,
  `SimpleGraph.maxIndepFinsets_subset_maximalIndepFinsets`, `SimpleGraph.maxIndepFinsets_bot`,
  `SimpleGraph.maxIndepFinsets_top`, `SimpleGraph.maxIndepCount`, `SimpleGraph.maxIndepCount_def`,
  `SimpleGraph.maxIndepCount_pos`, `SimpleGraph.maxIndepCount_le_misCount`,
  `SimpleGraph.maxIndepCount_eq_indepSetCount_indepNum`, `SimpleGraph.maxIndepCount_congr`,
  `SimpleGraph.maxIndepCount_bot`, `SimpleGraph.maxIndepCount_of_isEmpty`,
  `SimpleGraph.maxIndepCount_top`, `SimpleGraph.maxIndepCount_top_of_isEmpty`,
  `SimpleGraph.cycleGraph_four_indepNum`, `SimpleGraph.maxIndepFinsets_cycleGraph_four`,
  `SimpleGraph.maxIndepCount_cycleGraph_four`.
* `SimpleGraph.IsMaxIndepHittingSet`, `SimpleGraph.isMaxIndepHittingSet_def`,
  `SimpleGraph.isMaxIndepHittingSet_iff`, `SimpleGraph.isMaxIndepHittingSet_iff_inter_nonempty`,
  `SimpleGraph.IsMaxIndepHittingSet.mono`, `SimpleGraph.not_isMaxIndepHittingSet_empty`,
  `SimpleGraph.Iso.isMaxIndepHittingSet_map_iff`, `SimpleGraph.isMaxIndepHittingSet_univ`,
  `SimpleGraph.isMaxIndepHittingSet_insert_neighborFinset`,
  `SimpleGraph.isMaxIndepHittingSet_closedNeighborFinset`, `SimpleGraph.hittingNum`,
  `SimpleGraph.hittingNum_def`, `SimpleGraph.IsMaxIndepHittingSet.hittingNum_le`,
  `SimpleGraph.hittingNum_of_isEmpty`, `SimpleGraph.exists_isMaxIndepHittingSet_card_eq_hittingNum`,
  `SimpleGraph.hittingNum_pos`, `SimpleGraph.hittingNum_le_card`,
  `SimpleGraph.hittingNum_le_degree_add_one`, `SimpleGraph.hittingNum_le_minDegree_add_one`,
  `SimpleGraph.hittingNum_congr`, `SimpleGraph.hittingNum_bot`, `SimpleGraph.hittingNum_top`,
  `SimpleGraph.hittingNum_cycleGraph_four`.
* `SimpleGraph.two_mul_indepNum_le_card_sup_add_card_inf`,
  `SimpleGraph.two_mul_indepNum_le_card_sup_add_card_inf_maxIndepFinsets`,
  `SimpleGraph.two_mul_indepNum_le_card_add_card_inf_maxIndepFinsets`,
  `SimpleGraph.exists_mem_forall_isMaximumIndepSet_of_card_lt_two_mul_indepNum`,
  `SimpleGraph.hittingNum_eq_one_of_card_lt_two_mul_indepNum`,
  `SimpleGraph.card_cycleGraph_four_eq_two_mul_indepNum_and_hittingNum_ne_one`.
* `SimpleGraph.hittingNum_le_floor_card_mul_log_maxIndepCount_div_indepNum_add_one`,
  `SimpleGraph.hittingNum_le_card_mul_log_maxIndepCount_div_indepNum_add_one`.
* `SimpleGraph.HasSublinearHittingProperty`, `SimpleGraph.hasSublinearHittingProperty_def`,
  `SimpleGraph.hasSublinearHittingProperty_iff`, `SimpleGraph.HasSublinearHittingProperty.mono`,
  `SimpleGraph.HasSublinearHittingProperty.eventually_lt`,
  `SimpleGraph.hasSublinearHittingProperty_iff_isLittleO`,
  `SimpleGraph.hasSublinearHittingProperty_of_log_maxIndepCount_le`,
  `SimpleGraph.BollobasErdosTuzaConjecture`, `SimpleGraph.bollobasErdosTuzaConjecture_def`,
  `SimpleGraph.bollobasErdosTuzaConjecture_iff`,
  `SimpleGraph.bollobasErdosTuzaConjecture_iff_isLittleO`,
  `SimpleGraph.BollobasErdosTuzaConjecture.hasSublinearHittingProperty`,
  `SimpleGraph.BollobasErdosTuzaConjecture.eventually_lt`,
  `SimpleGraph.InducedEvenCycleBETConjecture`, `SimpleGraph.inducedEvenCycleBETConjecture_def`,
  `SimpleGraph.inducedEvenCycleBETConjecture_iff`,
  `SimpleGraph.isInducedSubgraphFree_bot_cycleGraph_of_two_le`,
  `SimpleGraph.inducedEvenCycleBETConjecture_iff_isLittleO`,
  `SimpleGraph.BollobasErdosTuzaConjecture.inducedEvenCycleBETConjecture`,
  `SimpleGraph.InducedEvenCycleBETConjecture.eventually_lt`.
-/

public section

namespace SimpleGraph

/-! ### 1. Maximum Independent Set Finsets and Count -/

section MaxIndepCount

variable {V W : Type*}

/-- A vertex finset `I` in a finite graph `G` is a maximum independent set if and only if it is an
independent set of cardinality `G.indepNum`. -/
theorem isMaximumIndepSet_iff_isNIndepSet_indepNum [Finite V] {G : SimpleGraph V} {I : Finset V} :
    G.IsMaximumIndepSet I ↔ G.IsNIndepSet G.indepNum I :=
  ⟨fun h ↦ ⟨h.isIndepSet, G.maximumIndepSet_card_eq_indepNum I h⟩,
    fun h ↦ ⟨h.isIndepSet, fun J hJ ↦ (hJ.card_le_indepNum : J.card ≤ _).trans_eq h.card_eq.symm⟩⟩

/-- Graph isomorphisms preserve and reflect maximum independent sets. -/
theorem Iso.isMaximumIndepSet_map_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (I : Finset V) :
    H.IsMaximumIndepSet (I.map e.toEquiv.toEmbedding) ↔ G.IsMaximumIndepSet I := by
  rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, isMaximumIndepSet_iff_isNIndepSet_indepNum,
    isNIndepSet_iff, isNIndepSet_iff, Finset.card_map, ← indepNum_congr e]
  refine and_congr_left fun _ ↦ ⟨fun h a ha b hb hab hadj ↦ ?_, fun h a ha b hb hab hadj ↦ ?_⟩
  · exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ ha))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hb))
      (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
    exact h ha' hb' (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)

/-- The finset of all maximum independent vertex subsets of a finite simple graph `G`. -/
noncomputable def maxIndepFinsets [Finite V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun I : Finset V ↦ G.IsMaximumIndepSet I

/-- Definitional expansion of `SimpleGraph.maxIndepFinsets`. -/
theorem maxIndepFinsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun I : Finset V ↦ G.IsMaximumIndepSet I] :
    G.maxIndepFinsets = Finset.univ.filter fun I : Finset V ↦ G.IsMaximumIndepSet I := by
  classical ext I; simp [maxIndepFinsets]

@[simp, grind =]
theorem mem_maxIndepFinsets_iff [Finite V] (G : SimpleGraph V) (I : Finset V) :
    I ∈ G.maxIndepFinsets ↔ G.IsMaximumIndepSet I := by
  classical simp [maxIndepFinsets]

/-- On a finite decidable graph, `G.maxIndepFinsets` coincides with
`G.indepSetFinset G.indepNum`. -/
theorem maxIndepFinsets_eq_indepSetFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.maxIndepFinsets = G.indepSetFinset G.indepNum := by
  ext I
  rw [mem_maxIndepFinsets_iff, mem_indepSetFinset_iff, isMaximumIndepSet_iff_isNIndepSet_indepNum]

/-- Every finite simple graph has at least one maximum independent set. -/
theorem maxIndepFinsets_nonempty [Finite V] (G : SimpleGraph V) : G.maxIndepFinsets.Nonempty :=
  let ⟨I, hI⟩ := G.maximumIndepSet_exists
  ⟨I, (G.mem_maxIndepFinsets_iff I).mpr hI⟩

/-- Every maximum independent set is inclusion-maximal independent. -/
theorem maxIndepFinsets_subset_maximalIndepFinsets [Finite V] (G : SimpleGraph V) :
    G.maxIndepFinsets ⊆ G.maximalIndepFinsets := fun I hI ↦
  (G.mem_maximalIndepFinsets_iff I).mpr (((G.mem_maxIndepFinsets_iff I).mp hI).isMaximalIndepSet I)

/-- The unique maximum independent set of an edgeless finite graph is `Finset.univ`. -/
theorem maxIndepFinsets_bot [Fintype V] : (⊥ : SimpleGraph V).maxIndepFinsets = {Finset.univ} := by
  ext I
  rw [mem_maxIndepFinsets_iff, Finset.mem_singleton, isMaximumIndepSet_iff_isNIndepSet_indepNum,
    isNIndepSet_iff]
  have hind : (⊥ : SimpleGraph V).indepNum = Fintype.card V := by
    rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_eq_fintype_card]
  rw [hind]
  refine ⟨fun ⟨_, hcard⟩ ↦ Finset.eq_univ_of_card I hcard, ?_⟩
  rintro rfl
  exact ⟨fun _ _ _ _ _ hadj ↦ hadj, Finset.card_univ⟩

/-- On a nonempty finite complete graph, the maximum independent sets are the vertex singletons. -/
theorem maxIndepFinsets_top [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊤ : SimpleGraph V).maxIndepFinsets = Finset.univ.image fun v : V ↦ ({v} : Finset V) := by
  ext I
  rw [mem_maxIndepFinsets_iff, isMaximumIndepSet_iff_isNIndepSet_indepNum, isNIndepSet_iff]
  have hind : (⊤ : SimpleGraph V).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top, cliqueNum_bot]
  rw [hind, Finset.card_eq_one]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨hv ▸ by simp [IsIndepSet], v, hv.symm⟩⟩

/-- The number of maximum independent sets of a finite simple graph `G`. -/
@[expose]
noncomputable def maxIndepCount [Finite V] (G : SimpleGraph V) : ℕ := G.maxIndepFinsets.card

/-- Definitional expansion of `SimpleGraph.maxIndepCount`. -/
theorem maxIndepCount_def [Finite V] (G : SimpleGraph V) :
    G.maxIndepCount = G.maxIndepFinsets.card := rfl

/-- Every finite simple graph has `0 < G.maxIndepCount`. -/
theorem maxIndepCount_pos [Finite V] (G : SimpleGraph V) : 0 < G.maxIndepCount :=
  Finset.card_pos.mpr G.maxIndepFinsets_nonempty

/-- The number of maximum independent sets is at most the number of inclusion-maximal independent
sets `G.misCount`. -/
theorem maxIndepCount_le_misCount [Finite V] (G : SimpleGraph V) :
    G.maxIndepCount ≤ G.misCount := by
  rw [maxIndepCount_def, misCount_def]
  exact Finset.card_le_card G.maxIndepFinsets_subset_maximalIndepFinsets

/-- `G.maxIndepCount` agrees with `G.nIndepSetCount G.indepNum`. -/
theorem maxIndepCount_eq_indepSetCount_indepNum [Finite V] (G : SimpleGraph V) :
    G.maxIndepCount = G.nIndepSetCount G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [indepSetCount_eq_card_indepSetFinset, ← maxIndepFinsets_eq_indepSetFinset, maxIndepCount_def]

/-- Isomorphic finite graphs have the same number of maximum independent sets. -/
theorem maxIndepCount_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxIndepCount = H.maxIndepCount := by
  rw [maxIndepCount_eq_indepSetCount_indepNum, maxIndepCount_eq_indepSetCount_indepNum,
    indepNum_congr e]
  exact e.indepSetCount_eq H.indepNum

/-- An edgeless finite graph has a unique maximum independent set (`maxIndepCount = 1`). -/
theorem maxIndepCount_bot [Finite V] : (⊥ : SimpleGraph V).maxIndepCount = 1 :=
  le_antisymm ((maxIndepCount_le_misCount _).trans_eq misCount_bot) (maxIndepCount_pos _)

/-- Every simple graph on an empty vertex type has `maxIndepCount = 1` (witnessed by `∅`). -/
theorem maxIndepCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.maxIndepCount = 1 :=
  le_antisymm (G.maxIndepCount_le_misCount.trans_eq G.misCount_of_isEmpty) G.maxIndepCount_pos

/-- A nonempty finite complete graph has `Fintype.card V` maximum independent sets. -/
theorem maxIndepCount_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).maxIndepCount = Fintype.card V := by
  classical
  rw [maxIndepCount_def, maxIndepFinsets_top,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- The complete graph on an empty vertex type has `maxIndepCount = 1`. -/
theorem maxIndepCount_top_of_isEmpty [IsEmpty V] : (⊤ : SimpleGraph V).maxIndepCount = 1 :=
  maxIndepCount_of_isEmpty ⊤

/-- The `4`-cycle `cycleGraph 4` has independence number `2`. -/
theorem cycleGraph_four_indepNum : (cycleGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hind_le : ∀ J : Finset (Fin 4),
        (cycleGraph 4).IsIndepSet (J : Set (Fin 4)) → J.card ≤ 2 := by decide
    obtain ⟨I, hI⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    exact hI.card_eq ▸ hind_le I hI.isIndepSet
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    simpa using hind.card_le_indepNum

/-- The maximum independent sets of `cycleGraph 4` are the two antipodal pairs `{0, 2}` and
`{1, 3}`. -/
theorem maxIndepFinsets_cycleGraph_four : (cycleGraph 4).maxIndepFinsets = {{0, 2}, {1, 3}} := by
  rw [maxIndepFinsets_eq_indepSetFinset, cycleGraph_four_indepNum]; decide

/-- The `4`-cycle `cycleGraph 4` has `2` maximum independent sets. -/
theorem maxIndepCount_cycleGraph_four : (cycleGraph 4).maxIndepCount = 2 := by
  rw [maxIndepCount_def, maxIndepFinsets_cycleGraph_four]; decide

end MaxIndepCount

/-! ### 2. Maximum-Independent-Set Hitting Sets and Hitting Number -/

section IndepHitting

variable {V W : Type*}

/-- A vertex finset `T` is a **maximum-independent-set hitting set** of a finite graph `G` if `T`
intersects every maximum independent set `I` of `G`. -/
@[expose]
def IsMaxIndepHittingSet [Finite V] (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ T, v ∈ I

/-- Definitional expansion of `SimpleGraph.IsMaxIndepHittingSet`. -/
theorem isMaxIndepHittingSet_def [Finite V] (G : SimpleGraph V) (T : Finset V) :
    G.IsMaxIndepHittingSet T = (∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ T, v ∈ I) := rfl

/-- Logical characterization of `SimpleGraph.IsMaxIndepHittingSet`. -/
theorem isMaxIndepHittingSet_iff [Finite V] (G : SimpleGraph V) (T : Finset V) :
    G.IsMaxIndepHittingSet T ↔ ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ T, v ∈ I := Iff.rfl

/-- Characterization of `SimpleGraph.IsMaxIndepHittingSet` via nonemptiness of finset intersections
`(T ∩ I).Nonempty`. -/
theorem isMaxIndepHittingSet_iff_inter_nonempty [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) :
    G.IsMaxIndepHittingSet T ↔ ∀ I : Finset V, G.IsMaximumIndepSet I → (T ∩ I).Nonempty := by
  simp only [isMaxIndepHittingSet_iff, Finset.Nonempty, Finset.mem_inter]

/-- Supersets of maximum-independent-set hitting sets are maximum-independent-set hitting sets. -/
theorem IsMaxIndepHittingSet.mono [Finite V] {G : SimpleGraph V} {T T' : Finset V}
    (hT : G.IsMaxIndepHittingSet T) (hsub : T ⊆ T') : G.IsMaxIndepHittingSet T' :=
  fun I hI ↦ let ⟨v, hvT, hvI⟩ := hT I hI; ⟨v, hsub hvT, hvI⟩

/-- The empty finset is never a maximum-independent-set hitting set of a finite graph. -/
theorem not_isMaxIndepHittingSet_empty [Finite V] (G : SimpleGraph V) :
    ¬ G.IsMaxIndepHittingSet ∅ := fun h ↦ by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  obtain ⟨v, hv, -⟩ := h I hI
  exact Finset.notMem_empty v hv

/-- Graph isomorphisms preserve and reflect maximum-independent-set hitting sets. -/
theorem Iso.isMaxIndepHittingSet_map_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (T : Finset V) :
    H.IsMaxIndepHittingSet (T.map e.toEquiv.toEmbedding) ↔ G.IsMaxIndepHittingSet T := by
  constructor
  · intro h I hI
    obtain ⟨w, hwT, hwI⟩ := h (I.map e.toEquiv.toEmbedding) ((e.isMaximumIndepSet_map_iff I).mpr hI)
    rcases Finset.mem_map.mp hwT with ⟨v, hvT, rfl⟩
    rcases Finset.mem_map.mp hwI with ⟨v', hv'I, heq⟩
    exact ⟨v, hvT, e.injective heq ▸ hv'I⟩
  · intro h J hJ
    let I : Finset V := J.map e.symm.toEquiv.toEmbedding
    have hIJ : I.map e.toEquiv.toEmbedding = J := by
      ext w
      simp only [I, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hw⟩ ↦ (by simpa using hw : b = w) ▸ hb,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    obtain ⟨v, hvT, hvI⟩ := h I ((e.isMaximumIndepSet_map_iff I).mp (hIJ ▸ hJ))
    exact ⟨e v, Finset.mem_map_of_mem _ hvT, hIJ ▸ Finset.mem_map_of_mem _ hvI⟩

/-- In a nonempty finite graph, the full vertex finset `Finset.univ` is a maximum-independent-set
hitting set. -/
theorem isMaxIndepHittingSet_univ [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.IsMaxIndepHittingSet Finset.univ := fun I hI ↦ by
  have hpos : 0 < I.card := by
    rw [G.maximumIndepSet_card_eq_indepNum I hI, ← cliqueNum_compl]
    exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, Finset.mem_univ v, hv⟩

/-- For every vertex `v`, the closed neighborhood `insert v (G.neighborFinset v)` hits every
maximum independent set of `G`. -/
theorem isMaxIndepHittingSet_insert_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.IsMaxIndepHittingSet (insert v (G.neighborFinset v)) := fun I hI ↦ by
  by_contra hmiss
  push Not at hmiss
  have hvI : v ∉ I := hmiss v (Finset.mem_insert_self v _)
  have hins : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hmiss b (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hadj)) hb
    · exact hmiss a (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hadj.symm)) ha
    · exact hI.isIndepSet ha hb hab hadj
  have hle := hI.maximum (insert v I) hins
  rw [Finset.card_insert_of_notMem hvI] at hle
  omega

/-- For every vertex `v`, `G.closedNeighborFinset v` is a maximum-independent-set hitting set of
`G`. -/
theorem isMaxIndepHittingSet_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : G.IsMaxIndepHittingSet (G.closedNeighborFinset v) := by
  classical rw [G.closedNeighborFinset_def v]; exact G.isMaxIndepHittingSet_insert_neighborFinset v

/-- The **maximum-independent-set hitting number** $h(G)$ of a finite graph `G`: the minimum
cardinality of a vertex finset hitting every maximum independent set of `G` (taking the value `0`
on empty vertex types where no hitting set exists). -/
@[expose]
noncomputable def hittingNum [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, G.IsMaxIndepHittingSet T ∧ T.card = k}

/-- Definitional expansion of `SimpleGraph.hittingNum`. -/
theorem hittingNum_def [Finite V] (G : SimpleGraph V) :
    G.hittingNum = sInf {k : ℕ | ∃ T : Finset V, G.IsMaxIndepHittingSet T ∧ T.card = k} := rfl

/-- Every maximum-independent-set hitting set `T` of `G` satisfies `G.hittingNum ≤ T.card`. -/
theorem IsMaxIndepHittingSet.hittingNum_le [Finite V] {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsMaxIndepHittingSet T) : G.hittingNum ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- On an empty vertex type, no maximum-independent-set hitting set exists and
`G.hittingNum = 0`. -/
@[simp, grind =]
theorem hittingNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.hittingNum = 0 := by
  rw [hittingNum_def]
  have hemp : {k : ℕ | ∃ T : Finset V, G.IsMaxIndepHittingSet T ∧ T.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro T hT
    exact (G.not_isMaxIndepHittingSet_empty (Finset.eq_empty_of_isEmpty T ▸ hT)).elim
  rw [hemp, Nat.sInf_empty]

/-- Every nonempty finite graph admits a maximum-independent-set hitting set of cardinality
`G.hittingNum`. -/
theorem exists_isMaxIndepHittingSet_card_eq_hittingNum [Finite V] [Nonempty V]
    (G : SimpleGraph V) : ∃ T : Finset V, G.IsMaxIndepHittingSet T ∧ T.card = G.hittingNum := by
  have : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ T : Finset V, G.IsMaxIndepHittingSet T ∧ T.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, G.isMaxIndepHittingSet_univ, Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Every nonempty finite graph has positive hitting number `0 < G.hittingNum`. -/
theorem hittingNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < G.hittingNum := by
  obtain ⟨T, hT, hcard⟩ := G.exists_isMaxIndepHittingSet_card_eq_hittingNum
  rw [← hcard, Finset.card_pos]
  by_contra hne
  exact G.not_isMaxIndepHittingSet_empty (Finset.not_nonempty_iff_eq_empty.mp hne ▸ hT)

/-- The hitting number of a finite graph is at most `Fintype.card V`. -/
theorem hittingNum_le_card [Fintype V] (G : SimpleGraph V) : G.hittingNum ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V
  · simp
  · simpa using G.isMaxIndepHittingSet_univ.hittingNum_le

/-- For every vertex `v` of a finite graph `G`, `G.hittingNum ≤ G.degree v + 1`. -/
theorem hittingNum_le_degree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.hittingNum ≤ G.degree v + 1 := by
  have hdeg : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
  classical
  calc G.hittingNum
      ≤ (G.closedNeighborFinset v).card :=
        (G.isMaxIndepHittingSet_closedNeighborFinset v).hittingNum_le
    _ = (insert v (G.neighborFinset v)).card := by rw [G.closedNeighborFinset_def v]
    _ = (G.neighborFinset v).card + 1 :=
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
    _ = G.degree v + 1 := by rw [hdeg]

/-- In a nonempty finite graph `G`, `G.hittingNum ≤ G.minDegree + 1`. -/
theorem hittingNum_le_minDegree_add_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.hittingNum ≤ G.minDegree + 1 := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  exact hv ▸ G.hittingNum_le_degree_add_one v

/-- Isomorphic finite graphs have the same maximum-independent-set hitting number. -/
theorem hittingNum_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.hittingNum = H.hittingNum := by
  rw [hittingNum_def, hittingNum_def]; congr 1; ext k
  exact ⟨fun ⟨T, hT, hk⟩ ↦ ⟨T.map e.toEquiv.toEmbedding,
      (e.isMaxIndepHittingSet_map_iff T).mpr hT, (Finset.card_map _).trans hk⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding,
      (e.symm.isMaxIndepHittingSet_map_iff T).mpr hT, (Finset.card_map _).trans hk⟩⟩

/-- A nonempty finite edgeless graph has hitting number `1`. -/
@[simp]
theorem hittingNum_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).hittingNum = 1 := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (hittingNum_pos _)
  have hhit : (⊥ : SimpleGraph V).IsMaxIndepHittingSet {v} := fun I hI ↦ by
    have hmem : I ∈ (⊥ : SimpleGraph V).maxIndepFinsets := (mem_maxIndepFinsets_iff _ I).mpr hI
    rw [maxIndepFinsets_bot, Finset.mem_singleton] at hmem
    exact ⟨v, Finset.mem_singleton_self v, hmem ▸ Finset.mem_univ v⟩
  simpa using hhit.hittingNum_le

/-- A finite complete graph on `V` has hitting number `Fintype.card V`. -/
@[simp]
theorem hittingNum_top [Fintype V] : (⊤ : SimpleGraph V).hittingNum = Fintype.card V := by
  cases isEmpty_or_nonempty V
  · simp
  · refine le_antisymm (hittingNum_le_card _) ?_
    obtain ⟨T, hT, hcard⟩ := (⊤ : SimpleGraph V).exists_isMaxIndepHittingSet_card_eq_hittingNum
    have huniv : T = Finset.univ := by
      ext v
      refine ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ ?_⟩
      have hvmax : (⊤ : SimpleGraph V).IsMaximumIndepSet {v} := by
        rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, isNIndepSet_iff, ← cliqueNum_compl,
          compl_top, cliqueNum_bot]
        exact ⟨by simp [IsIndepSet], Finset.card_singleton v⟩
      obtain ⟨u, huT, huv⟩ := hT {v} hvmax
      rwa [Finset.mem_singleton.mp huv] at huT
    rw [← hcard, huniv, Finset.card_univ]

/-- The `4`-cycle `cycleGraph 4` has maximum-independent-set hitting number `2`. -/
theorem hittingNum_cycleGraph_four : (cycleGraph 4).hittingNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hhit : (cycleGraph 4).IsMaxIndepHittingSet ({0, 1} : Finset (Fin 4)) := fun I hI ↦ by
      have hmem : I ∈ (cycleGraph 4).maxIndepFinsets := (mem_maxIndepFinsets_iff _ I).mpr hI
      rw [maxIndepFinsets_cycleGraph_four, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    simpa using hhit.hittingNum_le
  · obtain ⟨T, hT, hcard⟩ := (cycleGraph 4).exists_isMaxIndepHittingSet_card_eq_hittingNum
    have h02 : (cycleGraph 4).IsMaximumIndepSet ({0, 2} : Finset (Fin 4)) :=
      ((cycleGraph 4).mem_maxIndepFinsets_iff _).mp
        (by rw [maxIndepFinsets_cycleGraph_four]; decide)
    have h13 : (cycleGraph 4).IsMaximumIndepSet ({1, 3} : Finset (Fin 4)) :=
      ((cycleGraph 4).mem_maxIndepFinsets_iff _).mp
        (by rw [maxIndepFinsets_cycleGraph_four]; decide)
    obtain ⟨a, haT, ha02⟩ := hT {0, 2} h02
    obtain ⟨b, hbT, hb13⟩ := hT {1, 3} h13
    have hab : a ≠ b := by rintro rfl; revert ha02 hb13; fin_cases a <;> decide
    have hsub : ({a, b} : Finset (Fin 4)) ⊆ T := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ haT) (fun h ↦ Finset.mem_singleton.mp h ▸ hbT)
    rw [← hcard]
    simpa [Finset.card_pair hab] using Finset.card_le_card hsub

end IndepHitting

/-! ### 3. Hajnal's Intersection Theorem (1965) -/

section Hajnal

variable {V : Type*}

/-- **Hajnal's intersection theorem (1965)**: for any nonempty family `ℱ` of maximum independent
sets of a finite graph `G`, the cardinalities of the union `ℱ.sup id` and intersection
`ℱ.inf' hℱ id` satisfy `2 * G.indepNum ≤ (ℱ.sup id).card + (ℱ.inf' hℱ id).card`. -/
theorem two_mul_indepNum_le_card_sup_add_card_inf [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {ℱ : Finset (Finset V)} (hℱ : ℱ.Nonempty) (hmax : ∀ I ∈ ℱ, G.IsMaximumIndepSet I) :
    2 * G.indepNum ≤ (ℱ.sup id).card + (ℱ.inf' hℱ id).card := by
  induction hℱ using Finset.Nonempty.cons_induction with
  | singleton I =>
    have hI := G.maximumIndepSet_card_eq_indepNum I (hmax I (Finset.mem_singleton_self I))
    simp only [Finset.sup_singleton, Finset.inf'_singleton, id_eq, hI]; omega
  | cons I ℱ hI hℱ ih =>
    have hI_max : G.IsMaximumIndepSet I := hmax I (Finset.mem_cons_self I ℱ)
    have hℱ_max : ∀ J ∈ ℱ, G.IsMaximumIndepSet J :=
      fun J hJ ↦ hmax J (Finset.mem_cons.mpr (Or.inr hJ))
    have hih : 2 * G.indepNum ≤ (ℱ.sup id).card + (ℱ.inf' hℱ id).card := ih hℱ_max
    let U : Finset V := ℱ.sup id
    let K : Finset V := ℱ.inf' hℱ id
    have ⟨J₀, hJ₀⟩ := hℱ
    have hKU : K ⊆ U := (Finset.inf'_le (f := id) hJ₀).trans (Finset.le_sup (f := id) hJ₀)
    have hind : G.IsIndepSet ((K ∪ (U ∩ I) : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_union, Finset.coe_inter, Set.mem_union, Set.mem_inter_iff,
        Finset.mem_coe] at hx hy
      rcases hx with hxK | ⟨hxU, hxI⟩ <;> rcases hy with hyK | ⟨hyU, hyI⟩
      · exact (hℱ_max J₀ hJ₀).isIndepSet (Finset.inf'_le (f := id) hJ₀ hxK)
          (Finset.inf'_le (f := id) hJ₀ hyK) hxy hadj
      · obtain ⟨J, hJ, hyJ⟩ := Finset.mem_sup.mp hyU
        exact (hℱ_max J hJ).isIndepSet (Finset.inf'_le (f := id) hJ hxK) hyJ hxy hadj
      · obtain ⟨J, hJ, hxJ⟩ := Finset.mem_sup.mp hxU
        exact (hℱ_max J hJ).isIndepSet hxJ (Finset.inf'_le (f := id) hJ hyK) hxy hadj
      · exact hI_max.isIndepSet hxI hyI hxy hadj
    have hcard_ind : (K ∪ (U ∩ I)).card ≤ G.indepNum := hind.card_le_indepNum
    have hK_inter : K ∩ (U ∩ I) = K ∩ I := by
      ext z; simp only [Finset.mem_inter]
      exact ⟨fun ⟨hzK, _, hzI⟩ ↦ ⟨hzK, hzI⟩, fun ⟨hzK, hzI⟩ ↦ ⟨hzK, hKU hzK, hzI⟩⟩
    have hmod1 : (K ∪ (U ∩ I)).card + (K ∩ I).card = K.card + (U ∩ I).card := by
      rw [← hK_inter, Finset.card_union_add_card_inter]
    have hmod2 : (U ∪ I).card + (U ∩ I).card = U.card + G.indepNum := by
      rw [Finset.card_union_add_card_inter, G.maximumIndepSet_card_eq_indepNum I hI_max]
    have hsup_eq : (Finset.cons I ℱ hI).sup id = U ∪ I := by
      rw [Finset.sup_cons, id_eq]; exact Finset.union_comm I U
    have hinf_eq : (Finset.cons I ℱ hI).inf' (Finset.cons_nonempty hI) id = K ∩ I := by
      refine le_antisymm ?_ ?_
      · exact Finset.subset_inter
          (Finset.le_inf' hℱ id fun J hJ ↦
            Finset.inf'_le (f := id) (Finset.mem_cons.mpr (Or.inr hJ)))
          (Finset.inf'_le (f := id) (Finset.mem_cons_self I ℱ))
      · refine Finset.le_inf' (Finset.cons_nonempty hI) id fun J hJ ↦ ?_
        rcases Finset.mem_cons.mp hJ with rfl | hJ
        · exact Finset.inter_subset_right
        · exact Finset.inter_subset_left.trans (Finset.inf'_le (f := id) hJ)
    rw [hsup_eq, hinf_eq]
    change 2 * G.indepNum ≤ U.card + K.card at hih
    omega

/-- Specialization of Hajnal's theorem to the family `G.maxIndepFinsets` of all maximum independent
sets of `G`. -/
theorem two_mul_indepNum_le_card_sup_add_card_inf_maxIndepFinsets [Finite V] [DecidableEq V]
    (G : SimpleGraph V) :
    2 * G.indepNum ≤ (G.maxIndepFinsets.sup id).card +
      (G.maxIndepFinsets.inf' G.maxIndepFinsets_nonempty id).card :=
  G.two_mul_indepNum_le_card_sup_add_card_inf G.maxIndepFinsets_nonempty
    fun I hI ↦ (G.mem_maxIndepFinsets_iff I).mp hI

/-- Global Hajnal cardinality bound: in every finite graph `G`,
`2 * G.indepNum ≤ Fintype.card V + (G.maxIndepFinsets.inf' _ id).card`. -/
theorem two_mul_indepNum_le_card_add_card_inf_maxIndepFinsets [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    2 * G.indepNum ≤ Fintype.card V +
      (G.maxIndepFinsets.inf' G.maxIndepFinsets_nonempty id).card :=
  G.two_mul_indepNum_le_card_sup_add_card_inf_maxIndepFinsets.trans
    (Nat.add_le_add_right ((Finset.card_le_univ _).trans_eq Finset.card_univ) _)

/-- Whenever `Fintype.card V < 2 * G.indepNum`, there exists a vertex belonging to every maximum
independent set of `G`. -/
theorem exists_mem_forall_isMaximumIndepSet_of_card_lt_two_mul_indepNum [Fintype V]
    {G : SimpleGraph V} (h : Fintype.card V < 2 * G.indepNum) :
    ∃ v : V, ∀ I : Finset V, G.IsMaximumIndepSet I → v ∈ I := by
  classical
  have hle := G.two_mul_indepNum_le_card_add_card_inf_maxIndepFinsets
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
    0 < (G.maxIndepFinsets.inf' G.maxIndepFinsets_nonempty id).card)
  exact ⟨v, fun I hI ↦ Finset.inf'_le (f := id) ((G.mem_maxIndepFinsets_iff I).mpr hI) hv⟩

/-- **Hajnal's hitting corollary**: whenever `Fintype.card V < 2 * G.indepNum`, the maximum
independent sets of `G` admit a singleton transversal, so `G.hittingNum = 1`. -/
theorem hittingNum_eq_one_of_card_lt_two_mul_indepNum [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V < 2 * G.indepNum) : G.hittingNum = 1 := by
  obtain ⟨v, hv⟩ := exists_mem_forall_isMaximumIndepSet_of_card_lt_two_mul_indepNum h
  have : Nonempty V := ⟨v⟩
  have hhit : G.IsMaxIndepHittingSet {v} := fun I hI ↦ ⟨v, Finset.mem_singleton_self v, hv I hI⟩
  exact le_antisymm (by simpa using hhit.hittingNum_le) G.hittingNum_pos

/-- Sharpness of the strict inequality `Fintype.card V < 2 * G.indepNum` in
`SimpleGraph.hittingNum_eq_one_of_card_lt_two_mul_indepNum`: `cycleGraph 4` satisfies
`Fintype.card (Fin 4) = 2 * (cycleGraph 4).indepNum` while `(cycleGraph 4).hittingNum = 2 ≠ 1`. -/
theorem card_cycleGraph_four_eq_two_mul_indepNum_and_hittingNum_ne_one :
    Fintype.card (Fin 4) = 2 * (cycleGraph 4).indepNum ∧ (cycleGraph 4).hittingNum ≠ 1 := by
  rw [Fintype.card_fin, cycleGraph_four_indepNum, hittingNum_cycleGraph_four]; decide

end Hajnal

/-! ### 4. Quantitative Union-Bound / Tuple-Counting Hitting Inequality -/

section UnionBound

variable {V : Type*}

/-- **Quantitative logarithmic hitting bound**: in every nonempty finite graph `G`,
`G.hittingNum ≤ ⌊|V| * log(G.maxIndepCount) / G.indepNum⌋₊ + 1`. -/
theorem hittingNum_le_floor_card_mul_log_maxIndepCount_div_indepNum_add_one [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    G.hittingNum ≤
      Nat.floor ((Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ)) + 1 := by
  classical
  let n : ℕ := Fintype.card V
  let α : ℕ := G.indepNum
  let M : ℕ := G.maxIndepCount
  let x : ℝ := (n : ℝ) * Real.log (M : ℝ) / (α : ℝ)
  let k : ℕ := Nat.floor x + 1
  have hn_pos : 0 < n := Fintype.card_pos
  have hα_pos : 0 < α := by
    dsimp [α]; rw [← cliqueNum_compl]; exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
  have hM_pos : 0 < M := G.maxIndepCount_pos
  have hα_le_n : α ≤ n := by
    dsimp [α, n]; rw [← cliqueNum_compl, ← Nat.card_eq_fintype_card]; exact Gᶜ.cliqueNum_le_natCard
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hα_r : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr hα_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hx_lt_k : x < (k : ℝ) := by dsimp [k]; exact_mod_cast Nat.lt_floor_add_one x
  have hlog_lt : Real.log (M : ℝ) < (α : ℝ) * (k : ℝ) / (n : ℝ) := by
    have hmul : x * (α : ℝ) < (k : ℝ) * (α : ℝ) := mul_lt_mul_of_pos_right hx_lt_k hα_r
    rw [div_mul_cancel₀ _ hα_r.ne'] at hmul
    rw [lt_div_iff₀ hn_r]; linarith
  have hbase_le_exp : ((n - α : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-((α : ℝ) / (n : ℝ))) := by
    have hdiv : ((n - α : ℕ) : ℝ) / (n : ℝ) = -((α : ℝ) / (n : ℝ)) + 1 := by
      rw [Nat.cast_sub hα_le_n, sub_div, div_self hn_r.ne']; ring
    rw [hdiv]; exact Real.add_one_le_exp _
  have hpow_le_exp :
      (((n - α : ℕ) : ℝ) / (n : ℝ)) ^ k ≤ Real.exp (-((α : ℝ) * (k : ℝ) / (n : ℝ))) := by
    calc (((n - α : ℕ) : ℝ) / (n : ℝ)) ^ k
        ≤ (Real.exp (-((α : ℝ) / (n : ℝ)))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase_le_exp k
      _ = Real.exp ((k : ℝ) * (-((α : ℝ) / (n : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-((α : ℝ) * (k : ℝ) / (n : ℝ))) := by congr 1; ring
  have hprod_lt_one : (M : ℝ) * (((n - α : ℕ) : ℝ) / (n : ℝ)) ^ k < 1 := by
    calc (M : ℝ) * (((n - α : ℕ) : ℝ) / (n : ℝ)) ^ k
        ≤ (M : ℝ) * Real.exp (-((α : ℝ) * (k : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le_exp hM_r.le
      _ < (M : ℝ) * Real.exp (-Real.log (M : ℝ)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hM_r
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hM_r, mul_inv_cancel₀ hM_r.ne']
  have hnat_lt : M * (n - α) ^ k < n ^ k := by
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_r k
    have hreal : (M : ℝ) * ((n - α : ℕ) : ℝ) ^ k < (n : ℝ) ^ k := by
      have hmul := mul_lt_mul_of_pos_right hprod_lt_one hnk_pos
      rwa [div_pow, mul_assoc, div_mul_cancel₀ _ hnk_pos.ne', one_mul] at hmul
    exact_mod_cast hreal
  let bad : Finset V → Finset (Fin k → V) :=
    fun I ↦ Fintype.piFinset fun _ : Fin k ↦ Finset.univ \ I
  have hbad_card : ∀ I ∈ G.maxIndepFinsets, (bad I).card = (n - α) ^ k := fun I hI ↦ by
    have hI_card : I.card = α :=
      G.maximumIndepSet_card_eq_indepNum I ((G.mem_maxIndepFinsets_iff I).mp hI)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, hI_card]
  have hunion_lt : (G.maxIndepFinsets.biUnion bad).card <
      (Finset.univ : Finset (Fin k → V)).card := by
    calc (G.maxIndepFinsets.biUnion bad).card
        ≤ ∑ I ∈ G.maxIndepFinsets, (bad I).card := Finset.card_biUnion_le
      _ = ∑ _I ∈ G.maxIndepFinsets, (n - α) ^ k := Finset.sum_congr rfl hbad_card
      _ = M * (n - α) ^ k := by simp [M, maxIndepCount_def]
      _ < n ^ k := hnat_lt
      _ = (Finset.univ : Finset (Fin k → V)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨f, -, hf_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hhit : G.IsMaxIndepHittingSet (Finset.univ.image f) := fun I hI ↦ by
    have hmem : I ∈ G.maxIndepFinsets := (G.mem_maxIndepFinsets_iff I).mpr hI
    have hfI : f ∉ bad I := fun hbad ↦ hf_good (Finset.mem_biUnion.mpr ⟨I, hmem, hbad⟩)
    simp only [bad, Fintype.mem_piFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_forall, not_not] at hfI
    obtain ⟨i, hi⟩ := hfI
    exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩
  calc G.hittingNum
      ≤ (Finset.univ.image f).card := hhit.hittingNum_le
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := Finset.card_fin k

/-- Real-valued form of the quantitative hitting bound:
`(G.hittingNum : ℝ) ≤ |V| * log(G.maxIndepCount) / G.indepNum + 1`. -/
theorem hittingNum_le_card_mul_log_maxIndepCount_div_indepNum_add_one [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.hittingNum : ℝ) ≤
      (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ) + 1 := by
  let x : ℝ := (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ)
  have hlog : 0 ≤ Real.log (G.maxIndepCount : ℝ) :=
    Real.log_nonneg (by exact_mod_cast G.maxIndepCount_pos)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog) (Nat.cast_nonneg _)
  have hnat : (G.hittingNum : ℝ) ≤ (Nat.floor x : ℝ) + 1 := by
    exact_mod_cast G.hittingNum_le_floor_card_mul_log_maxIndepCount_div_indepNum_add_one
  have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
  dsimp [x] at hnat hfl; linarith

end UnionBound

/-! ### 5. Sublinear Hitting Property and Bollobás–Erdős–Tuza Conjectures -/

section SublinearHitting

/-- A property `P` of finite simple graphs satisfies the **sublinear hitting property** if for
every `c > 0` and `δ > 0`, every sufficiently large graph `G` satisfying `P` with
`α(G) ≥ c |V(G)|` has maximum-independent-set hitting number `h(G) < δ |V(G)|`. -/
@[expose]
def HasSublinearHittingProperty (P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop) : Prop :=
  ∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∃ N : ℕ,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → P G → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
        (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_def (P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop) :
    HasSublinearHittingProperty P =
      (∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∃ N : ℕ,
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → P G → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
            (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ)) := rfl

/-- Logical characterization of `SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_iff (P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop) :
    HasSublinearHittingProperty P ↔
      ∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∃ N : ℕ,
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → P G → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
            (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := Iff.rfl

/-- Downward monotonicity of `SimpleGraph.HasSublinearHittingProperty` with respect to graph
classes. -/
theorem HasSublinearHittingProperty.mono
    {P Q : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop}
    (hQ : HasSublinearHittingProperty Q)
    (hPQ : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), P G → Q G) :
    HasSublinearHittingProperty P := fun _ _ hc hδ ↦
  let ⟨N, hN⟩ := hQ hc hδ
  ⟨N, fun G hcard hPG hind ↦ hN G hcard (hPQ G hPG) hind⟩

/-- Universe-polymorphic elimination of `SimpleGraph.HasSublinearHittingProperty` to arbitrary
finite vertex types `V : Type u` via isomorphism transport along `Fintype.equivFin V`. -/
theorem HasSublinearHittingProperty.eventually_lt.{u}
    {P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop}
    {P' : ∀ {V : Type u}, [Fintype V] → SimpleGraph V → Prop}
    (h : HasSublinearHittingProperty P)
    (hiso : ∀ {V : Type u} [Fintype V] {W : Type} [Fintype W]
      {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P' G → P H)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → P' G → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
        (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  obtain ⟨N, hN⟩ := h hc hδ
  refine ⟨N, fun {V} _ G hcard hPG hind ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H := (Iso.comap e.symm G).symm
  have hH_card : N ≤ Fintype.card (Fin (Fintype.card V)) := by rwa [Fintype.card_fin]
  have hH_ind : c * (Fintype.card (Fin (Fintype.card V)) : ℝ) ≤ (H.indepNum : ℝ) := by
    rwa [Fintype.card_fin, ← indepNum_congr iso]
  have hlt := hN H hH_card (hiso iso hPG) hH_ind
  rwa [Fintype.card_fin, ← hittingNum_congr iso] at hlt

/-- **Asymptotic Landau sequence characterization** of `SimpleGraph.HasSublinearHittingProperty`:
for any isomorphism-invariant graph property `P` containing `(⊥ : SimpleGraph (Fin n))` for every
`n`, `HasSublinearHittingProperty P` holds if and only if every sequence `G : ∀ n, SimpleGraph
(Fin n)` in `P` with `n = O(α(G n))` satisfies `h(G n) = o(n)` as `n → ∞`. -/
theorem hasSublinearHittingProperty_iff_isLittleO
    {P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop}
    (hiso : ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
      (G ≃g H) → P G → P H)
    (hbot : ∀ n : ℕ, P (⊥ : SimpleGraph (Fin n))) :
    HasSublinearHittingProperty P ↔
      ∀ G : ∀ n : ℕ, SimpleGraph (Fin n),
        (∀ n : ℕ, P (G n)) →
          ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ))) →
          ((fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  constructor
  · intro hP G hPG hO
    obtain ⟨c, hc, hc_ev⟩ := Asymptotics.isBigO_iff''.mp hO
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hc_ev
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    obtain ⟨N₂, hN₂⟩ := hP hc hδ
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hind : c * (Fintype.card (Fin n) : ℝ) ≤ ((G n).indepNum : ℝ) := by
      have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      simpa only [Fintype.card_fin, Real.norm_of_nonneg (Nat.cast_nonneg _)] using h1
    have hlt := hN₂ (G n) (by rw [Fintype.card_fin]; exact (le_max_right N₁ N₂).trans hn)
      (hPG n) hind
    rw [Fintype.card_fin] at hlt
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hlt.le
  · intro hseq
    by_contra hnot
    rw [hasSublinearHittingProperty_iff] at hnot
    push Not at hnot
    obtain ⟨c, δ, hc, hδ, hbad_all⟩ := hnot
    let Bad : ℕ → Prop := fun n ↦
      ∃ H : SimpleGraph (Fin n),
        P H ∧ c * (n : ℝ) ≤ (H.indepNum : ℝ) ∧ δ * (n : ℝ) ≤ (H.hittingNum : ℝ)
    have htrans : ∀ {N : ℕ} {V₀ : Type} [Fintype V₀] (H₀ : SimpleGraph V₀),
        max N 1 ≤ Fintype.card V₀ → P H₀ →
        c * (Fintype.card V₀ : ℝ) ≤ (H₀.indepNum : ℝ) →
        δ * (Fintype.card V₀ : ℝ) ≤ (H₀.hittingNum : ℝ) →
        ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ Bad n := fun {N} {V₀} _ H₀ hcard₀ hPH₀ hind₀ hhit₀ ↦ by
      let e : V₀ ≃ Fin (Fintype.card V₀) := Fintype.equivFin V₀
      let H' : SimpleGraph (Fin (Fintype.card V₀)) := H₀.comap e.symm
      let iso : H₀ ≃g H' := (Iso.comap e.symm H₀).symm
      exact ⟨Fintype.card V₀, (le_max_left N 1).trans hcard₀,
        (le_max_right N 1).trans hcard₀, H', hiso iso hPH₀,
        by rwa [← indepNum_congr iso], by rwa [← hittingNum_congr iso]⟩
    have hBad_unbdd : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ Bad n := fun N ↦ by
      obtain ⟨V₀, inst₀, H₀, hcard₀, hPH₀, hind₀, hhit₀⟩ := hbad_all (max N 1)
      exact @htrans N V₀ inst₀ H₀ hcard₀ hPH₀ hind₀ hhit₀
    have hc_le_one : c ≤ 1 := by
      obtain ⟨n₁, -, hn₁, H₁, -, hind₁, -⟩ := hBad_unbdd 1
      have hle_card : (H₁.indepNum : ℝ) ≤ (n₁ : ℝ) := by
        have hnat : H₁.indepNum ≤ n₁ := by
          rw [← cliqueNum_compl]
          exact H₁ᶜ.cliqueNum_le_natCard.trans_eq (Nat.card_fin n₁)
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
      nlinarith
    classical
    let G : ∀ n : ℕ, SimpleGraph (Fin n) :=
      fun n ↦ if h : Bad n then h.choose else (⊥ : SimpleGraph (Fin n))
    have hPG : ∀ n : ℕ, P (G n) := fun n ↦ by
      dsimp [G]; split_ifs with h
      · exact h.choose_spec.1
      · exact hbot n
    have hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ)) := by
      refine Asymptotics.isBigO_iff''.mpr ⟨c, hc, Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      dsimp [G]; split_ifs with h
      · exact h.choose_spec.2.1
      · have hbot_ind : (⊥ : SimpleGraph (Fin n)).indepNum = n := by
          rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fin]
        rw [hbot_ind]
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((hseq G hPG hO).def (half_pos hδ))
    obtain ⟨n, hn₀, hn₁, hBn⟩ := hBad_unbdd N₀
    have hupper := hN₀ n hn₀
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hupper
    have hlower : δ * (n : ℝ) ≤ ((G n).hittingNum : ℝ) := by
      dsimp [G]; split_ifs; exact hBn.choose_spec.2.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
    nlinarith

/-- **Subexponential maximum-independent-set count criterion**: if graphs in `P` with linear
independence number have `log M(G) ≤ η |V(G)|` for every `η > 0` on sufficiently large vertex
sets, then `P` satisfies `SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_of_log_maxIndepCount_le
    {P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop}
    (hlog : ∀ ⦃c η : ℝ⦄, 0 < c → 0 < η → ∃ N₀ : ℕ,
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        N₀ ≤ Fintype.card V → P G → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
          Real.log (G.maxIndepCount : ℝ) ≤ η * (Fintype.card V : ℝ)) :
    HasSublinearHittingProperty P := by
  intro c δ hc hδ
  let η : ℝ := c * δ / 2
  obtain ⟨N₀, hN₀⟩ := hlog hc (by positivity : 0 < η)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / δ)
  refine ⟨max (max N₀ N₁) 1, fun {V} _ G hcard hPG hind ↦ ?_⟩
  have hcard₀ : N₀ ≤ Fintype.card V :=
    ((le_max_left N₀ N₁).trans (le_max_left _ 1)).trans hcard
  have hcard₁ : N₁ ≤ Fintype.card V :=
    ((le_max_right N₀ N₁).trans (le_max_left _ 1)).trans hcard
  have hcard_pos : 1 ≤ Fintype.card V := (le_max_right _ 1).trans hcard
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := lt_of_lt_of_le (mul_pos hc hn_pos) hind
  have hM_bound := hN₀ G hcard₀ hPG hind
  have h1_lt : (1 : ℝ) < δ / 2 * (Fintype.card V : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (hN₁.trans_le (Nat.cast_le.mpr hcard₁)) (half_pos hδ)
    have hcancel : δ / 2 * (2 / δ) = 1 := by field_simp
    rwa [hcancel] at hmul
  have hfrac : (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ) ≤
      δ / 2 * (Fintype.card V : ℝ) := by
    rw [div_le_iff₀ hα_pos]
    calc (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ)
        ≤ (Fintype.card V : ℝ) * (η * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_bound hn_pos.le
      _ = δ / 2 * (Fintype.card V : ℝ) * (c * (Fintype.card V : ℝ)) := by dsimp [η]; ring
      _ ≤ δ / 2 * (Fintype.card V : ℝ) * (G.indepNum : ℝ) :=
          mul_le_mul_of_nonneg_left hind (by positivity)
  have hbase := G.hittingNum_le_card_mul_log_maxIndepCount_div_indepNum_add_one
  linarith

/-- The **Bollobás–Erdős–Tuza Conjecture** (posed by Bollobás, Erdős, and Tuza; see P. Erdős,
*Twenty-Fifth Southeastern International Conference on Combinatorics, Graph Theory and Computing*,
Congr. Numer. 102 (1994), p. 33, and F. Chung and R. Graham, *Erdős on Graphs: His Legacy of
Unsolved Problems*, A K Peters (1999), p. 43): for every `c > 0` and `δ > 0`, every sufficiently
large finite simple graph `G` with `α(G) ≥ c |V(G)|` admits a maximum-independent-set hitting set
of size `< δ |V(G)|`. -/
@[expose]
def BollobasErdosTuzaConjecture : Prop := HasSublinearHittingProperty (fun _ ↦ True)

/-- Definitional expansion of `SimpleGraph.BollobasErdosTuzaConjecture`. -/
theorem bollobasErdosTuzaConjecture_def :
    BollobasErdosTuzaConjecture = HasSublinearHittingProperty (fun _ ↦ True) := rfl

/-- Explicit quantifier characterization of `SimpleGraph.BollobasErdosTuzaConjecture`. -/
theorem bollobasErdosTuzaConjecture_iff :
    BollobasErdosTuzaConjecture ↔
      ∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∃ N : ℕ,
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
            (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  simp [bollobasErdosTuzaConjecture_def, hasSublinearHittingProperty_iff]

/-- Landau asymptotic sequence characterization of `SimpleGraph.BollobasErdosTuzaConjecture`:
every graph sequence `G n` on `Fin n` with `n = O(α(G n))` satisfies `h(G n) = o(n)`. -/
theorem bollobasErdosTuzaConjecture_iff_isLittleO :
    BollobasErdosTuzaConjecture ↔
      ∀ G : ∀ n : ℕ, SimpleGraph (Fin n),
        ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ))) →
          ((fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  rw [bollobasErdosTuzaConjecture_def,
    hasSublinearHittingProperty_iff_isLittleO (fun _ _ ↦ trivial) (fun _ ↦ trivial)]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ h fun _ ↦ trivial, fun h _ ↦ h⟩

/-- `SimpleGraph.BollobasErdosTuzaConjecture` implies `SimpleGraph.HasSublinearHittingProperty P`
for every graph property `P`. -/
theorem BollobasErdosTuzaConjecture.hasSublinearHittingProperty
    (h : BollobasErdosTuzaConjecture) (P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop) :
    HasSublinearHittingProperty P := h.mono fun _ _ ↦ trivial

/-- Universe-polymorphic elimination of `SimpleGraph.BollobasErdosTuzaConjecture` to arbitrary
finite vertex types `V : Type u`. -/
theorem BollobasErdosTuzaConjecture.eventually_lt.{u}
    (h : BollobasErdosTuzaConjecture) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
        (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  obtain ⟨N, hN⟩ := HasSublinearHittingProperty.eventually_lt.{u}
    (P' := fun _ ↦ True) h (fun _ _ ↦ trivial) hc hδ
  exact ⟨N, fun G hcard hind ↦ hN G hcard trivial hind⟩

/-- The **Induced Even-Cycle Bollobás–Erdős–Tuza Conjecture** (X. Cheng and Z. Xu,
*Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$*, 2024):
for every `k ≥ 3`, the class of induced-`cycleGraph (2 * k)`-free finite simple graphs satisfies
`SimpleGraph.HasSublinearHittingProperty`. -/
@[expose]
def InducedEvenCycleBETConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 3 ≤ k →
    HasSublinearHittingProperty (fun G ↦ G.IsInducedSubgraphFree (cycleGraph (2 * k)))

/-- Definitional expansion of `SimpleGraph.InducedEvenCycleBETConjecture`. -/
theorem inducedEvenCycleBETConjecture_def :
    InducedEvenCycleBETConjecture =
      (∀ ⦃k : ℕ⦄, 3 ≤ k →
        HasSublinearHittingProperty (fun G ↦ G.IsInducedSubgraphFree (cycleGraph (2 * k)))) := rfl

/-- Explicit quantifier characterization of `SimpleGraph.InducedEvenCycleBETConjecture`. -/
theorem inducedEvenCycleBETConjecture_iff :
    InducedEvenCycleBETConjecture ↔
      ∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∃ N : ℕ,
        ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
          N ≤ Fintype.card V → G.IsInducedSubgraphFree (cycleGraph (2 * k)) →
            c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
              (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  simp [inducedEvenCycleBETConjecture_def, hasSublinearHittingProperty_iff]

/-- Every edgeless graph is induced-`cycleGraph m`-free whenever `2 ≤ m`. -/
theorem isInducedSubgraphFree_bot_cycleGraph_of_two_le {V : Type*} {m : ℕ} (hm : 2 ≤ m) :
    (⊥ : SimpleGraph V).IsInducedSubgraphFree (cycleGraph m) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hadj : (cycleGraph (r + 2)).Adj 0 1 := by rw [cycleGraph_adj]; right; simp
  exact f.map_adj_iff.mpr hadj

/-- Landau sequence characterization of `SimpleGraph.InducedEvenCycleBETConjecture`. -/
theorem inducedEvenCycleBETConjecture_iff_isLittleO :
    InducedEvenCycleBETConjecture ↔
      ∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ G : ∀ n : ℕ, SimpleGraph (Fin n),
        (∀ n : ℕ, (G n).IsInducedSubgraphFree (cycleGraph (2 * k))) →
          ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ))) →
          ((fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  rw [inducedEvenCycleBETConjecture_def]
  refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  exact hasSublinearHittingProperty_iff_isLittleO
    (fun e hG ↦ (e.isInducedSubgraphFree_iff_left _).mp hG)
    (fun _ ↦ isInducedSubgraphFree_bot_cycleGraph_of_two_le (by omega))

/-- `SimpleGraph.BollobasErdosTuzaConjecture` implies
`SimpleGraph.InducedEvenCycleBETConjecture`. -/
theorem BollobasErdosTuzaConjecture.inducedEvenCycleBETConjecture
    (h : BollobasErdosTuzaConjecture) : InducedEvenCycleBETConjecture :=
  fun _ _ ↦ h.hasSublinearHittingProperty _

/-- Universe-polymorphic elimination of `SimpleGraph.InducedEvenCycleBETConjecture` to arbitrary
finite vertex types `V : Type u`. -/
theorem InducedEvenCycleBETConjecture.eventually_lt.{u}
    (h : InducedEvenCycleBETConjecture) {k : ℕ} (hk : 3 ≤ k) {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → G.IsInducedSubgraphFree (cycleGraph (2 * k)) →
        c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
          (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) :=
  HasSublinearHittingProperty.eventually_lt.{u} (h hk)
    (fun e hG ↦ (e.isInducedSubgraphFree_iff_left _).mp hG) hc hδ

end SublinearHitting

end SimpleGraph
