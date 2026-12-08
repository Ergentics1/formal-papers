module

public import PaperLib.Combinatorics.Domination.Basic

import PaperLib.Combinatorics.Domination.Product

/-!
# Independent Domination, Maximal Independent Sets, and Berge's Degree Bound

Reusable foundations for independent dominating sets, equivalence with inclusion-maximal
independent sets, the independent domination number $i_{\mathrm{dom}}(G)$, comparison with the
domination number $\gamma(G)$ and independence number $\alpha(G)$, disjoint-sum additivity, and
Berge's maximum-degree lower bound on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Independent dominating sets**: `SimpleGraph.IsIndepDominatingSet`,
  `SimpleGraph.isIndepDominatingSet_def`, `SimpleGraph.isIndepDominatingSet_iff`,
  `SimpleGraph.IsIndepDominatingSet.isIndepSet`,
  `SimpleGraph.IsIndepDominatingSet.isDominatingSet`,
  `SimpleGraph.isIndepDominatingSet_iff_maximal_isIndepSet`,
  `SimpleGraph.isIndepDominatingSet_empty_iff`,
  `SimpleGraph.isIndepDominatingSet_singleton_iff`,
  `SimpleGraph.isIndepDominatingSet_univ_iff`,
  `SimpleGraph.Iso.isIndepDominatingSet_image_iff`,
  `SimpleGraph.decidableIsIndepDominatingSetCoe`,
  `SimpleGraph.exists_isIndepDominatingSet_finite`,
  `SimpleGraph.exists_not_isIndepDominatingSet_nontrivial`.
- **Independent dominating finsets**: `SimpleGraph.indepDominatingFinsets`,
  `SimpleGraph.indepDominatingFinsets_def`, `SimpleGraph.mem_indepDominatingFinsets`,
  `SimpleGraph.indepDominatingFinsets_subset_indepFinsets`,
  `SimpleGraph.indepDominatingFinsets_subset_dominatingFinsets`,
  `SimpleGraph.indepDominatingFinsets_nonempty`,
  `SimpleGraph.Iso.indepDominatingFinsetsEquiv`.
- **Independent domination number**: `SimpleGraph.indepDominationNumber`,
  `SimpleGraph.indepDominationNumber_def`,
  `SimpleGraph.exists_isIndepDominatingSet_card_eq_indepDominationNumber`,
  `SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet`,
  `SimpleGraph.le_indepDominationNumber_iff`,
  `SimpleGraph.dominationNumber_le_indepDominationNumber`,
  `SimpleGraph.IsNIndepSet.isIndepDominatingSet_of_indepNum`,
  `SimpleGraph.indepDominationNumber_le_indepNum`,
  `SimpleGraph.indepDominationNumber_le_natCard`,
  `SimpleGraph.indepDominationNumber_le_card`,
  `SimpleGraph.one_le_indepDominationNumber_of_nonempty`,
  `SimpleGraph.indepDominationNumber_of_isEmpty`,
  `SimpleGraph.indepDominationNumber_eq_zero_iff`,
  `SimpleGraph.sSup_card_isIndepDominatingSet_eq_indepNum`,
  `SimpleGraph.inf_card_indepDominatingFinsets_eq_indepDominationNumber`,
  `SimpleGraph.sup_card_indepDominatingFinsets_eq_indepNum`,
  `SimpleGraph.Iso.indepDominationNumber_eq`,
  `SimpleGraph.isIndepDominatingSet_sum_iff`,
  `SimpleGraph.isIndepDominatingSet_sum_disjSum_iff`,
  `SimpleGraph.indepDominatingFinsetsSumEquiv`,
  `SimpleGraph.indepDominationNumber_sum`,
  `SimpleGraph.indepDominationNumber_of_unique`,
  `SimpleGraph.indepDominationNumber_bot`,
  `SimpleGraph.indepDominationNumber_top`.
- **Berge's degree bound**:
  `SimpleGraph.card_le_dominationNumber_mul_one_add_maxDegree`,
  `SimpleGraph.card_le_indepDominationNumber_mul_one_add_maxDegree`,
  `SimpleGraph.ceil_card_div_one_add_maxDegree_le_dominationNumber`,
  `SimpleGraph.ceil_card_div_one_add_maxDegree_le_indepDominationNumber`.
- **Concrete verifications**:
  `SimpleGraph.indepDominatingFinsets_pathGraph_four`,
  `SimpleGraph.dominationNumber_pathGraph_four`,
  `SimpleGraph.indepDominationNumber_pathGraph_four`,
  `SimpleGraph.indepNum_pathGraph_four`,
  `SimpleGraph.ceil_card_div_one_add_maxDegree_pathGraph_four`,
  `SimpleGraph.indepDominationNumber_lt_indepNum_pathGraph_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Independent Dominating Sets and Maximal Independent Sets -/

section IsIndepDominatingSet

variable {V W : Type*}

/-- A subset of vertices `S` is an **independent dominating set** of `G` if `S` is both an
independent set and a dominating set of `G`. -/
def IsIndepDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ G.IsDominatingSet S

lemma isIndepDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsIndepDominatingSet S = (G.IsIndepSet S ∧ G.IsDominatingSet S) := rfl

@[grind =]
lemma isIndepDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsIndepDominatingSet S ↔ G.IsIndepSet S ∧ G.IsDominatingSet S := Iff.rfl

/-- An independent dominating set is an independent set. -/
lemma IsIndepDominatingSet.isIndepSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsIndepDominatingSet S) : G.IsIndepSet S := h.1

/-- An independent dominating set is a dominating set. -/
lemma IsIndepDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsIndepDominatingSet S) : G.IsDominatingSet S := h.2

/-- A vertex subset `S` is an independent dominating set of `G` if and only if `S` is an
inclusion-maximal independent set of `G`. -/
theorem isIndepDominatingSet_iff_maximal_isIndepSet (G : SimpleGraph V) (S : Set V) :
    G.IsIndepDominatingSet S ↔ Maximal G.IsIndepSet S := by
  rw [isIndepDominatingSet_iff, isMaximalIndepSet_iff, isDominatingSet_iff]
  constructor
  · rintro ⟨hInd, hDom⟩
    refine ⟨hInd, fun T hT hST u huT ↦ ?_⟩
    by_contra huS
    obtain ⟨v, hvS, hadj⟩ := (hDom u).resolve_left huS
    exact hT huT (hST hvS) (G.ne_of_adj hadj) hadj
  · rintro ⟨hInd, hMax⟩
    refine ⟨hInd, fun u ↦ or_iff_not_imp_left.mpr fun huS ↦ ?_⟩
    by_contra! hno
    have hins : G.IsIndepSet (insert u S) := by
      rintro a (rfl | ha) b (rfl | hb) hab hadj
      · exact hab rfl
      · exact hno b hb hadj
      · exact hno a ha hadj.symm
      · exact hInd ha hb hab hadj
    exact huS (hMax (insert u S) hins (Set.subset_insert u S) (Set.mem_insert u S))

/-- The empty set is an independent dominating set of `G` if and only if `V` is empty. -/
@[simp]
lemma isIndepDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsIndepDominatingSet ∅ ↔ IsEmpty V := by
  rw [isIndepDominatingSet_iff, isDominatingSet_empty_iff, and_iff_right (Set.pairwise_empty _)]

/-- A singleton `{v}` is an independent dominating set of `G` if and only if the closed
neighborhood `G.closedNeighborSet v` equals `Set.univ`. -/
lemma isIndepDominatingSet_singleton_iff (G : SimpleGraph V) (v : V) :
    G.IsIndepDominatingSet {v} ↔ G.closedNeighborSet v = Set.univ := by
  rw [isIndepDominatingSet_iff, isDominatingSet_iff_setClosedNeighborSet_eq_univ,
    setClosedNeighborSet_singleton, and_iff_right (Set.pairwise_singleton v _)]

/-- The full vertex set `Set.univ` is an independent dominating set of `G` if and only if `G` is
edgeless (`G = ⊥`). -/
lemma isIndepDominatingSet_univ_iff (G : SimpleGraph V) :
    G.IsIndepDominatingSet Set.univ ↔ G = ⊥ := by
  rw [isIndepDominatingSet_iff, and_iff_left G.isDominatingSet_univ, ← isClique_compl,
    isClique_univ, compl_eq_top]

/-- Graph isomorphisms preserve and reflect independent dominating sets. -/
theorem Iso.isIndepDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsIndepDominatingSet (e '' S) ↔ G.IsIndepDominatingSet S := by
  rw [isIndepDominatingSet_iff, isIndepDominatingSet_iff, e.isDominatingSet_image_iff]
  refine and_congr_left fun _ ↦ ⟨fun h a ha b hb hab hadj ↦ ?_, fun h x hx y hy hxy hadj ↦ ?_⟩
  · exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
  · rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact h ha hb (fun hab ↦ hxy (congrArg e hab)) (e.map_adj_iff.mp hadj)

/-- Decidability of independent domination for a finset in a finite decidable graph. -/
instance decidableIsIndepDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsIndepDominatingSet (S : Set V)) :=
  decidable_of_iff' (G.IsIndepSet (S : Set V) ∧ G.IsDominatingSet (S : Set V))
    (G.isIndepDominatingSet_iff (S : Set V))

/-- Every finite simple graph admits at least one independent dominating finset. -/
theorem exists_isIndepDominatingSet_finite [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) := by
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  exact ⟨S, (G.isIndepDominatingSet_iff_maximal_isIndepSet (S : Set V)).mpr
    (hS.isMaximalIndepSet S)⟩

/-- Negative witness for `SimpleGraph.IsIndepDominatingSet`: `∅` is never an independent
dominating set on a nontrivial vertex type. -/
theorem exists_not_isIndepDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, ¬ G.IsIndepDominatingSet S :=
  ⟨∅, by rw [isIndepDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty V⟩

end IsIndepDominatingSet

/-! ### 2. Independent Dominating Finsets -/

section IndepDominatingFinsets

variable {V W : Type*}

/-- The finset $\mathcal{ID}(G)$ of all independent dominating subsets of a finite graph `G`. -/
noncomputable def indepDominatingFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ G.IsIndepDominatingSet (S : Set V)

/-- Definitional characterization of `SimpleGraph.indepDominatingFinsets` as a filtered `univ`. -/
lemma indepDominatingFinsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ G.IsIndepDominatingSet (S : Set V)] :
    G.indepDominatingFinsets =
      Finset.univ.filter fun S : Finset V ↦ G.IsIndepDominatingSet (S : Set V) := by
  classical
  ext S
  simp [indepDominatingFinsets]

@[simp, grind =]
lemma mem_indepDominatingFinsets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.indepDominatingFinsets ↔ G.IsIndepDominatingSet (S : Set V) := by
  classical simp [indepDominatingFinsets]

/-- Every independent dominating finset belongs to `G.indepFinsets`. -/
lemma indepDominatingFinsets_subset_indepFinsets [Fintype V] (G : SimpleGraph V) :
    G.indepDominatingFinsets ⊆ G.indepFinsets := fun S hS ↦
  (G.mem_indepFinsets S).mpr ((G.mem_indepDominatingFinsets S).mp hS).isIndepSet

/-- Every independent dominating finset belongs to `G.dominatingFinsets`. -/
lemma indepDominatingFinsets_subset_dominatingFinsets [Fintype V] (G : SimpleGraph V) :
    G.indepDominatingFinsets ⊆ G.dominatingFinsets := fun S hS ↦
  (G.mem_dominatingFinsets S).mpr ((G.mem_indepDominatingFinsets S).mp hS).isDominatingSet

/-- The family `G.indepDominatingFinsets` is nonempty for every finite graph `G`. -/
theorem indepDominatingFinsets_nonempty [Fintype V] (G : SimpleGraph V) :
    G.indepDominatingFinsets.Nonempty := by
  obtain ⟨S, hS⟩ := G.exists_isIndepDominatingSet_finite
  exact ⟨S, (G.mem_indepDominatingFinsets S).mpr hS⟩

/-- Graph isomorphism induces a cardinality-preserving equivalence of independent dominating
finsets. -/
@[simps!]
def Iso.indepDominatingFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.indepDominatingFinsets ≃ H.indepDominatingFinsets where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    rw [mem_indepDominatingFinsets]
    simpa [Finset.coe_map] using (e.isIndepDominatingSet_image_iff (S.1 : Set V)).mpr
      ((G.mem_indepDominatingFinsets S.1).mp S.2)⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    rw [mem_indepDominatingFinsets]
    simpa [Finset.coe_map] using (e.symm.isIndepDominatingSet_image_iff (T.1 : Set W)).mpr
      ((H.mem_indepDominatingFinsets T.1).mp T.2)⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

end IndepDominatingFinsets

/-! ### 3. Independent Domination Number, Extremal Inequalities, and Disjoint Sums -/

section IndepDominationNumber

variable {V W : Type*}

/-- The **independent domination number** $i_{\mathrm{dom}}(G)$ of a simple graph `G`: the infimum
of the cardinalities of finite independent dominating sets of `G`. On a finite vertex type `V`,
`exists_isIndepDominatingSet_finite` ensures the set of cardinalities is nonempty, so `sInf`
attains the minimum cardinality over `G.indepDominatingFinsets`. -/
noncomputable def indepDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = k}

lemma indepDominationNumber_def (G : SimpleGraph V) :
    G.indepDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = k} := rfl

/-- Every finite simple graph admits an independent dominating finset whose cardinality equals
`G.indepDominationNumber`. -/
theorem exists_isIndepDominatingSet_card_eq_indepDominationNumber [Finite V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = G.indepDominationNumber := by
  obtain ⟨S₀, hS₀⟩ := G.exists_isIndepDominatingSet_finite
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = k})
    ⟨S₀.card, S₀, hS₀, rfl⟩

/-- Any independent dominating finset has cardinality at least `G.indepDominationNumber`. -/
lemma indepDominationNumber_le_of_isIndepDominatingSet {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepDominatingSet (S : Set V)) : G.indepDominationNumber ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite graph, `k ≤ G.indepDominationNumber` holds if and only if `k ≤ S.card` for every
independent dominating finset `S`. -/
theorem le_indepDominationNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.indepDominationNumber ↔
      ∀ S : Finset V, G.IsIndepDominatingSet (S : Set V) → k ≤ S.card := by
  refine ⟨fun hk _ hS ↦ hk.trans (indepDominationNumber_le_of_isIndepDominatingSet hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact hcard ▸ h S hS

/-- The domination number never exceeds the independent domination number:
$\gamma(G) \le i_{\mathrm{dom}}(G)$. -/
theorem dominationNumber_le_indepDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.indepDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

/-- Every independent set of maximum cardinality `G.indepNum` in a finite graph is an independent
dominating set. -/
theorem IsNIndepSet.isIndepDominatingSet_of_indepNum [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsNIndepSet G.indepNum S) :
    G.IsIndepDominatingSet (S : Set V) := by
  have hmax : G.IsMaximumIndepSet S :=
    ⟨hS.isIndepSet, fun T hT ↦ hS.card_eq.symm ▸ hT.card_le_indepNum⟩
  exact (G.isIndepDominatingSet_iff_maximal_isIndepSet (S : Set V)).mpr (hmax.isMaximalIndepSet S)

/-- The independent domination number of a finite graph never exceeds its independence number:
$i_{\mathrm{dom}}(G) \le \alpha(G)$. -/
theorem indepDominationNumber_le_indepNum [Finite V] (G : SimpleGraph V) :
    G.indepDominationNumber ≤ G.indepNum := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact (indepDominationNumber_le_of_isIndepDominatingSet
    hS.isIndepDominatingSet_of_indepNum).trans_eq hS.card_eq

/-- The independent domination number of a finite graph is at most `Nat.card V`. -/
theorem indepDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.indepDominationNumber ≤ Nat.card V :=
  G.indepDominationNumber_le_indepNum.trans
    (by rw [← cliqueNum_compl]; exact Gᶜ.cliqueNum_le_natCard)

/-- The independent domination number of a `Fintype` graph is at most `Fintype.card V`. -/
theorem indepDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.indepDominationNumber ≤ Fintype.card V :=
  Nat.card_eq_fintype_card (α := V) ▸ G.indepDominationNumber_le_natCard

/-- Every nonempty finite graph has independent domination number at least `1`. -/
theorem one_le_indepDominationNumber_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.indepDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    rw [Finset.card_eq_zero.mp hc, Finset.coe_empty, isIndepDominatingSet_empty_iff] at hS
    exact not_isEmpty_of_nonempty V hS

@[simp]
lemma indepDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.indepDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero
    (indepDominationNumber_le_of_isIndepDominatingSet (G := G) (S := ∅)
      (by rw [Finset.coe_empty, isIndepDominatingSet_empty_iff]; infer_instance))

/-- On a finite graph, `G.indepDominationNumber = 0` holds if and only if `V` is empty. -/
@[grind =]
theorem indepDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.indepDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_indepDominationNumber_of_nonempty; omega,
    fun _ ↦ G.indepDominationNumber_of_isEmpty⟩

/-- On a finite graph, the supremum of cardinalities of independent dominating finsets equals the
independence number $\alpha(G)$. -/
theorem sSup_card_isIndepDominatingSet_eq_indepNum [Finite V] (G : SimpleGraph V) :
    sSup {k | ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = k} = G.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₀, hS₀⟩ := G.exists_isIndepDominatingSet_finite
    refine csSup_le ⟨S₀.card, S₀, hS₀, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact hS.isIndepSet.card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    refine le_csSup ⟨G.indepNum, ?_⟩ ⟨S, hS.isIndepDominatingSet_of_indepNum, hS.card_eq⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hT.isIndepSet.card_le_indepNum

/-- Expressing `G.indepDominationNumber` as the minimum cardinality over `G.indepDominatingFinsets`.
-/
theorem inf_card_indepDominatingFinsets_eq_indepDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    G.indepDominatingFinsets.inf' G.indepDominatingFinsets_nonempty Finset.card =
      G.indepDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    exact (Finset.inf'_le Finset.card ((G.mem_indepDominatingFinsets S).mpr hS)).trans_eq hcard
  · exact Finset.le_inf' G.indepDominatingFinsets_nonempty Finset.card fun S hS ↦
      indepDominationNumber_le_of_isIndepDominatingSet ((G.mem_indepDominatingFinsets S).mp hS)

/-- Expressing `G.indepNum` as the maximum cardinality over `G.indepDominatingFinsets`. -/
theorem sup_card_indepDominatingFinsets_eq_indepNum [Fintype V] (G : SimpleGraph V) :
    G.indepDominatingFinsets.sup' G.indepDominatingFinsets_nonempty Finset.card = G.indepNum := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le G.indepDominatingFinsets_nonempty Finset.card fun S hS ↦
      ((G.mem_indepDominatingFinsets S).mp hS).isIndepSet.card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    exact hS.card_eq ▸ Finset.le_sup' Finset.card
      ((G.mem_indepDominatingFinsets S).mpr hS.isIndepDominatingSet_of_indepNum)

/-- Graph isomorphisms preserve the independent domination number. -/
theorem Iso.indepDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepDominationNumber = H.indepDominationNumber := by
  rw [indepDominationNumber_def, indepDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isIndepDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isIndepDominatingSet_image_iff (T : Set W)).mpr hT

private lemma isIndepSet_sum_iff_preimage (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsIndepSet S ↔
      G.IsIndepSet (Sum.inl ⁻¹' S) ∧ H.IsIndepSet (Sum.inr ⁻¹' S) := by
  refine ⟨fun h ↦ ⟨fun a ha b hb hab hadj ↦
      h ha hb (Sum.inl_injective.ne hab) (sum_adj_inl.mpr hadj),
    fun a ha b hb hab hadj ↦
      h ha hb (Sum.inr_injective.ne hab) (sum_adj_inr.mpr hadj)⟩, ?_⟩
  rintro ⟨hG, hH⟩ (a | a) ha (b | b) hb hab hadj
  · exact hG ha hb (fun h ↦ hab (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
  · simp at hadj
  · simp at hadj
  · exact hH ha hb (fun h ↦ hab (congrArg Sum.inr h)) (sum_adj_inr.mp hadj)

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A subset `S` is an independent dominating set of `G ⊕g H` if and only if its left and right
preimages are independent dominating sets of `G` and `H`. -/
@[simp]
theorem isIndepDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsIndepDominatingSet S ↔
      G.IsIndepDominatingSet (Sum.inl ⁻¹' S) ∧ H.IsIndepDominatingSet (Sum.inr ⁻¹' S) := by
  rw [isIndepDominatingSet_iff, isIndepDominatingSet_iff, isIndepDominatingSet_iff,
    isIndepSet_sum_iff_preimage, isDominatingSet_sum_iff]
  tauto

/-- A disjoint-sum finset `s.disjSum t` is an independent dominating set of `G ⊕g H` if and only
if `s` and `t` are independent dominating sets of `G` and `H`. -/
lemma isIndepDominatingSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G ⊕g H).IsIndepDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      G.IsIndepDominatingSet (s : Set V) ∧ H.IsIndepDominatingSet (t : Set W) := by
  rw [isIndepDominatingSet_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]

/-- Independent dominating finsets of `G ⊕g H` correspond bijectively to pairs of independent
dominating finsets of `G` and `H`. -/
@[simps!]
def indepDominatingFinsetsSumEquiv [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepDominatingFinsets ≃
      G.indepDominatingFinsets × H.indepDominatingFinsets where
  toFun S :=
    (⟨S.1.toLeft, (G.mem_indepDominatingFinsets _).mpr <| by
        simpa [preimage_inl_coe_finset] using
          ((G.isIndepDominatingSet_sum_iff H (S.1 : Set (V ⊕ W))).mp
            (((G ⊕g H).mem_indepDominatingFinsets _).mp S.2)).1⟩,
     ⟨S.1.toRight, (H.mem_indepDominatingFinsets _).mpr <| by
        simpa [preimage_inr_coe_finset] using
          ((G.isIndepDominatingSet_sum_iff H (S.1 : Set (V ⊕ W))).mp
            (((G ⊕g H).mem_indepDominatingFinsets _).mp S.2)).2⟩)
  invFun p :=
    ⟨p.1.1.disjSum p.2.1, ((G ⊕g H).mem_indepDominatingFinsets _).mpr <|
      (G.isIndepDominatingSet_sum_disjSum_iff H p.1.1 p.2.1).mpr
        ⟨(G.mem_indepDominatingFinsets _).mp p.1.2,
          (H.mem_indepDominatingFinsets _).mp p.2.2⟩⟩
  left_inv S := Subtype.ext Finset.toLeft_disjSum_toRight
  right_inv p := Prod.ext (Subtype.ext Finset.toLeft_disjSum) (Subtype.ext Finset.toRight_disjSum)

/-- The independent domination number is additive across binary disjoint sums of finite graphs:
$i_{\mathrm{dom}}(G \oplus H) = i_{\mathrm{dom}}(G) + i_{\mathrm{dom}}(H)$. -/
theorem indepDominationNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepDominationNumber = G.indepDominationNumber + H.indepDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hdom :
        (G ⊕g H).IsIndepDominatingSet ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (G.isIndepDominatingSet_sum_disjSum_iff H S₁ S₂).mpr ⟨hS₁, hS₂⟩
    exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ := (G ⊕g H).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hLR := (G.isIndepDominatingSet_sum_iff H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add
      (indepDominationNumber_le_of_isIndepDominatingSet hLR.1)
      (indepDominationNumber_le_of_isIndepDominatingSet hLR.2)

@[simp]
lemma indepDominationNumber_of_unique [Unique V] (G : SimpleGraph V) :
    G.indepDominationNumber = 1 :=
  le_antisymm (G.indepDominationNumber_le_natCard.trans_eq Nat.card_unique)
    G.one_le_indepDominationNumber_of_nonempty

/-- The independent domination number of an edgeless finite graph is `Nat.card V`. -/
@[simp]
theorem indepDominationNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).indepDominationNumber = Nat.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).indepDominationNumber_le_natCard ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isIndepDominatingSet_card_eq_indepDominationNumber
  have : Fintype V := Fintype.ofFinite V
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    rcases isDominatingSet_iff.mp hS.isDominatingSet u with hu | ⟨v, _, hadj⟩
    · exact hu
    · exact False.elim ((bot_adj u v).mp hadj)
  rw [← hcard, huniv, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The independent domination number of a nonempty finite complete graph is `1`. -/
@[simp]
theorem indepDominationNumber_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).indepDominationNumber = 1 :=
  le_antisymm
    ((⊤ : SimpleGraph V).indepDominationNumber_le_indepNum.trans_eq
      (by rw [← cliqueNum_compl, compl_top]; exact cliqueNum_bot V))
    (⊤ : SimpleGraph V).one_le_indepDominationNumber_of_nonempty

end IndepDominationNumber

/-! ### 4. Berge's Maximum-Degree Lower Bound -/

section BergeBound

variable {V : Type*}

/-- **Berge's degree bound for the domination number** (Berge, *Graphs and Hypergraphs*, 1973):
for every finite simple graph `G`, $|V| \le \gamma(G)(1 + \Delta(G))$. -/
theorem card_le_dominationNumber_mul_one_add_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V ≤ G.dominationNumber * (1 + G.maxDegree) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hclosed : ∀ v : V, (G.closedNeighborFinset v).card ≤ 1 + G.maxDegree := fun v ↦ by
    rw [G.closedNeighborFinset_def v,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree v, Nat.add_comm]
    exact Nat.add_le_add_left (G.degree_le_maxDegree v) 1
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (S.biUnion G.closedNeighborFinset).card := by
        rw [← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
          (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS]
    _ ≤ ∑ v ∈ S, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, (1 + G.maxDegree) := Finset.sum_le_sum fun v _ ↦ hclosed v
    _ = S.card * (1 + G.maxDegree) := by rw [Finset.sum_const, smul_eq_mul]
    _ = G.dominationNumber * (1 + G.maxDegree) := by rw [hcard]

/-- **Berge's degree bound for the independent domination number**: for every finite simple graph
`G`, $|V| \le i_{\mathrm{dom}}(G)(1 + \Delta(G))$. -/
theorem card_le_indepDominationNumber_mul_one_add_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V ≤ G.indepDominationNumber * (1 + G.maxDegree) :=
  G.card_le_dominationNumber_mul_one_add_maxDegree.trans
    (Nat.mul_le_mul_right (1 + G.maxDegree) G.dominationNumber_le_indepDominationNumber)

/-- Ceiling form of Berge's maximum-degree lower bound on the domination number:
$\lceil |V| / (1 + \Delta(G)) \rceil \le \gamma(G)$. Note that $1 + \Delta(G) \ge 1 > 0$ holds on
every finite vertex type (including when `V` is empty). -/
theorem ceil_card_div_one_add_maxDegree_le_dominationNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ⌈(Fintype.card V : ℚ) / (1 + G.maxDegree : ℚ)⌉₊ ≤ G.dominationNumber := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0 : ℚ) < 1 + G.maxDegree)]
  exact_mod_cast G.card_le_dominationNumber_mul_one_add_maxDegree

/-- Ceiling form of Berge's maximum-degree lower bound on the independent domination number:
$\lceil |V| / (1 + \Delta(G)) \rceil \le i_{\mathrm{dom}}(G)$. -/
theorem ceil_card_div_one_add_maxDegree_le_indepDominationNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ⌈(Fintype.card V : ℚ) / (1 + G.maxDegree : ℚ)⌉₊ ≤ G.indepDominationNumber :=
  G.ceil_card_div_one_add_maxDegree_le_dominationNumber.trans
    G.dominationNumber_le_indepDominationNumber

end BergeBound

/-! ### 5. Concrete Verifications on Path Graphs -/

section Witnesses

/-- On the $4$-vertex path $P_4$, the independent dominating finsets are precisely
$\{\{0, 2\}, \{0, 3\}, \{1, 3\}\}$. -/
theorem indepDominatingFinsets_pathGraph_four :
    (pathGraph 4).indepDominatingFinsets = {{0, 2}, {0, 3}, {1, 3}} := by
  ext S
  rw [mem_indepDominatingFinsets]
  revert S
  decide

/-- The $4$-vertex path $P_4$ has domination number $\gamma(P_4) = 2$, while `{1, 2}` is a
minimum dominating set that is not independent. -/
theorem dominationNumber_pathGraph_four :
    (pathGraph 4).dominationNumber = 2 ∧
      (pathGraph 4).IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ (pathGraph 4).IsIndepDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  have hdom12 : (pathGraph 4).IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    decide
  have hnot12 :
      ¬ (pathGraph 4).IsIndepDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    decide
  have hmax : (pathGraph 4).maxDegree = 2 := by decide
  refine ⟨le_antisymm ?_ ?_, hdom12, hnot12⟩
  · exact ((pathGraph 4).dominationNumber_le_of_isDominatingSet hdom12).trans_eq (by decide)
  · have hberge := (pathGraph 4).ceil_card_div_one_add_maxDegree_le_dominationNumber
    rw [Fintype.card_fin, hmax] at hberge
    exact (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))).trans hberge

/-- The $4$-vertex path $P_4$ has independent domination number $i_{\mathrm{dom}}(P_4) = 2$. -/
theorem indepDominationNumber_pathGraph_four :
    (pathGraph 4).indepDominationNumber = 2 := by
  rw [← inf_card_indepDominatingFinsets_eq_indepDominationNumber]
  have hmem02 : ({0, 2} : Finset (Fin 4)) ∈ (pathGraph 4).indepDominatingFinsets := by
    rw [indepDominatingFinsets_pathGraph_four]; decide
  refine le_antisymm ((Finset.inf'_le Finset.card hmem02).trans_eq (by decide)) ?_
  refine Finset.le_inf' (pathGraph 4).indepDominatingFinsets_nonempty Finset.card fun S hS ↦ ?_
  rw [indepDominatingFinsets_pathGraph_four] at hS
  rcases Finset.mem_insert.mp hS with rfl | hS
  · decide
  · rcases Finset.mem_insert.mp hS with rfl | hS
    · decide
    · rw [Finset.mem_singleton.mp hS]; decide

/-- The $4$-vertex path $P_4$ has independence number $\alpha(P_4) = 2$. -/
theorem indepNum_pathGraph_four : (pathGraph 4).indepNum = 2 := by
  rw [← sup_card_indepDominatingFinsets_eq_indepNum]
  have hmem02 : ({0, 2} : Finset (Fin 4)) ∈ (pathGraph 4).indepDominatingFinsets := by
    rw [indepDominatingFinsets_pathGraph_four]; decide
  refine le_antisymm ?_ ((by decide : 2 = ({0, 2} : Finset (Fin 4)).card).trans_le
    (Finset.le_sup' Finset.card hmem02))
  refine Finset.sup'_le (pathGraph 4).indepDominatingFinsets_nonempty Finset.card fun S hS ↦ ?_
  rw [indepDominatingFinsets_pathGraph_four] at hS
  rcases Finset.mem_insert.mp hS with rfl | hS
  · decide
  · rcases Finset.mem_insert.mp hS with rfl | hS
    · decide
    · rw [Finset.mem_singleton.mp hS]; decide

/-- Berge's maximum-degree lower bound is attained with equality on $P_4$:
$\lceil 4 / (1 + 2) \rceil = 2 = \gamma(P_4) = i_{\mathrm{dom}}(P_4)$. -/
theorem ceil_card_div_one_add_maxDegree_pathGraph_four :
    ⌈(Fintype.card (Fin 4) : ℚ) / (1 + (pathGraph 4).maxDegree : ℚ)⌉₊ =
      (pathGraph 4).indepDominationNumber := by
  have hmax : (pathGraph 4).maxDegree = 2 := by decide
  rw [Fintype.card_fin, hmax, indepDominationNumber_pathGraph_four]
  exact le_antisymm (Nat.ceil_le.mpr (by norm_num))
    (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num)))

/-- On the $3$-vertex path $P_3$, the independent dominating finsets `{1}` and `{0, 2}` witness
strict inequality $i_{\mathrm{dom}}(P_3) = 1 < 2 = \alpha(P_3)$. -/
theorem indepDominationNumber_lt_indepNum_pathGraph_three :
    (pathGraph 3).indepDominationNumber = 1 ∧ (pathGraph 3).indepNum = 2 := by
  have hset : (pathGraph 3).indepDominatingFinsets = {{1}, {0, 2}} := by
    ext S
    rw [mem_indepDominatingFinsets]
    revert S
    decide
  have h1 : ({1} : Finset (Fin 3)) ∈ (pathGraph 3).indepDominatingFinsets := by
    rw [hset]; decide
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ (pathGraph 3).indepDominatingFinsets := by
    rw [hset]; decide
  refine ⟨le_antisymm ?_ (pathGraph 3).one_le_indepDominationNumber_of_nonempty, le_antisymm ?_ ?_⟩
  · rw [← inf_card_indepDominatingFinsets_eq_indepDominationNumber]
    exact (Finset.inf'_le Finset.card h1).trans_eq (by decide)
  · rw [← sup_card_indepDominatingFinsets_eq_indepNum]
    refine Finset.sup'_le (pathGraph 3).indepDominatingFinsets_nonempty Finset.card fun S hS ↦ ?_
    rw [hset] at hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · decide
    · rw [Finset.mem_singleton.mp hS]; decide
  · rw [← sup_card_indepDominatingFinsets_eq_indepNum]
    exact (by decide : 2 = ({0, 2} : Finset (Fin 3)).card).trans_le (Finset.le_sup' Finset.card h02)

end Witnesses

end SimpleGraph
