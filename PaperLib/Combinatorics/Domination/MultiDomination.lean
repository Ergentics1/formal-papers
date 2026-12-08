module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multiple Domination, Relative Degrees, and Sorted Degree Sequences

Combinatorial foundations for multiple ($k$-)domination and the $k$-domination number $\gamma_k(G)$,
relative vertex degrees $d_G(v, S)$ into finite subsets and complement degree duality, and
nondecreasing sorted degree sequences $d_0(G) \le \dots \le d_{n-1}(G)$ together with the upper
median degree $m(G) = d_{\lfloor n / 2 \rfloor}(G)$ on canonical Mathlib `SimpleGraph` carriers.

All core invariants (`SimpleGraph.IsMultiDominatingSet`, `SimpleGraph.relDegree`,
`SimpleGraph.multiDominationNumber`, `SimpleGraph.sortedDegreeSeq`, and
`SimpleGraph.upperMedianDegree`) are formulated without `[DecidableRel G.Adj]` or `[DecidableEq V]`
hypotheses on their definitions, accompanied by decidable-adjacency evaluation lemmas connecting
directly to `SimpleGraph.degree`, `SimpleGraph.minDegree`, and `SimpleGraph.maxDegree`.

## Main declarations

- **Multiple ($k$-)dominating sets**: `SimpleGraph.IsMultiDominatingSet`,
  `SimpleGraph.isMultiDominatingSet_def`, `SimpleGraph.isMultiDominatingSet_iff`,
  `SimpleGraph.isMultiDominatingSet_iff_exists_finset`, `SimpleGraph.isMultiDominatingSet_zero`,
  `SimpleGraph.isMultiDominatingSet_univ`, `SimpleGraph.isMultiDominatingSet_empty_iff`,
  `SimpleGraph.isMultiDominatingSet_one_iff`, `SimpleGraph.isMultiDominatingSet_two_iff`,
  `SimpleGraph.IsMultiDominatingSet.mono`, `SimpleGraph.IsMultiDominatingSet.anti_left`,
  `SimpleGraph.IsMultiDominatingSet.isDominatingSet`, `SimpleGraph.IsMultiDominatingSet.of_le`,
  `SimpleGraph.Iso.isMultiDominatingSet_image_iff`, `SimpleGraph.isMultiDominatingSet_sum_iff`,
  `SimpleGraph.isMultiDominatingSet_bot_iff`, `SimpleGraph.exists_isMultiDominatingSet_nontrivial`,
  `SimpleGraph.exists_not_isMultiDominatingSet_nontrivial`.
- **Relative degrees and complement duality**: `SimpleGraph.relDegree`,
  `SimpleGraph.relDegree_eq_card_filter`, `SimpleGraph.relDegree_eq_ncard_inter`,
  `SimpleGraph.coe_relDegree_eq_encard_inter`, `SimpleGraph.relDegree_empty`,
  `SimpleGraph.relDegree_singleton_self`, `SimpleGraph.relDegree_bot`,
  `SimpleGraph.relDegree_top_of_notMem`, `SimpleGraph.relDegree_univ`,
  `SimpleGraph.relDegree_univ_eq_ncard_neighborSet`, `SimpleGraph.relDegree_mono`,
  `SimpleGraph.relDegree_mono_graph`, `SimpleGraph.relDegree_le_card`,
  `SimpleGraph.relDegree_lt_card_of_mem`, `SimpleGraph.relDegree_le_degree`,
  `SimpleGraph.relDegree_disjUnion`, `SimpleGraph.relDegree_union_of_disjoint`,
  `SimpleGraph.Iso.relDegree_map`, `SimpleGraph.relDegree_add_relDegree_compl_of_notMem`,
  `SimpleGraph.isMultiDominatingSet_coe_iff_relDegree`,
  `SimpleGraph.decidableIsMultiDominatingSetCoe`.
- **Multiple domination number**: `SimpleGraph.multiDominationNumber`,
  `SimpleGraph.multiDominationNumber_def`,
  `SimpleGraph.exists_isMultiDominatingSet_card_eq_multiDominationNumber`,
  `SimpleGraph.multiDominationNumber_le_of_isMultiDominatingSet`,
  `SimpleGraph.multiDominationNumber_le_card`, `SimpleGraph.multiDominationNumber_zero`,
  `SimpleGraph.multiDominationNumber_one`, `SimpleGraph.multiDominationNumber_of_isEmpty`,
  `SimpleGraph.min_card_le_multiDominationNumber`,
  `SimpleGraph.le_multiDominationNumber_of_le_card`,
  `SimpleGraph.one_le_multiDominationNumber_of_nonempty`,
  `SimpleGraph.multiDominationNumber_mono_right`, `SimpleGraph.multiDominationNumber_anti_graph`,
  `SimpleGraph.Iso.multiDominationNumber_eq`, `SimpleGraph.multiDominationNumber_sum`,
  `SimpleGraph.multiDominationNumber_top`,
  `SimpleGraph.multiDominationNumber_top_two_of_nontrivial`,
  `SimpleGraph.multiDominationNumber_bot`.
- **Sorted degree sequences and upper median degree**: `SimpleGraph.sortedDegreeSeq`,
  `SimpleGraph.sortedDegreeSeq_def`, `SimpleGraph.sortedDegreeSeq_eq_comp_sort_relDegree`,
  `SimpleGraph.sortedDegreeSeq_eq_comp_sort`, `SimpleGraph.monotone_sortedDegreeSeq`,
  `SimpleGraph.sortedDegreeSeq_lt_iff_card_relDegree_lt`,
  `SimpleGraph.le_sortedDegreeSeq_iff_card_relDegree_lt`, `SimpleGraph.sortedDegreeSeq_lt_iff`,
  `SimpleGraph.le_sortedDegreeSeq_iff`, `SimpleGraph.sortedDegreeSeq_lt_card`,
  `SimpleGraph.sortedDegreeSeq_zero_eq_minDegree`, `SimpleGraph.sortedDegreeSeq_last_eq_maxDegree`,
  `SimpleGraph.Iso.sortedDegreeSeq_eq`, `SimpleGraph.IsRegularOfDegree.sortedDegreeSeq_eq`,
  `SimpleGraph.sortedDegreeSeq_bot`, `SimpleGraph.sortedDegreeSeq_top`,
  `SimpleGraph.upperMedianDegree`, `SimpleGraph.upperMedianDegree_def`,
  `SimpleGraph.upperMedianDegree_eq_sortedDegreeSeq`, `SimpleGraph.upperMedianDegree_of_isEmpty`,
  `SimpleGraph.Iso.upperMedianDegree_eq`, `SimpleGraph.minDegree_le_upperMedianDegree`,
  `SimpleGraph.upperMedianDegree_le_maxDegree`, `SimpleGraph.upperMedianDegree_lt_card`,
  `SimpleGraph.upperMedianDegree_le_card_sub_one`,
  `SimpleGraph.IsRegularOfDegree.upperMedianDegree_eq`, `SimpleGraph.upperMedianDegree_bot`,
  `SimpleGraph.upperMedianDegree_top`, `SimpleGraph.card_relDegree_lt_upperMedianDegree_le`,
  `SimpleGraph.sub_div_two_le_card_upperMedianDegree_le_relDegree`,
  `SimpleGraph.card_degree_lt_upperMedianDegree_le`,
  `SimpleGraph.sub_div_two_le_card_upperMedianDegree_le_degree`,
  `SimpleGraph.card_degree_lt_le_card_upperMedianDegree_le_degree`.
- **Concrete witnesses**: `SimpleGraph.isMultiDominatingSet_cycleGraph_four_zero_two`,
  `SimpleGraph.not_isMultiDominatingSet_cycleGraph_four_zero_one`,
  `SimpleGraph.multiDominationNumber_cycleGraph_four_two`,
  `SimpleGraph.upperMedianDegree_cycleGraph_four`, `SimpleGraph.isRegularOfDegree_sum_top_fin_two`,
  `SimpleGraph.multiDominationNumber_sum_top_fin_two_two`,
  `SimpleGraph.upperMedianDegree_sum_top_fin_two`,
  `SimpleGraph.multiDominationNumber_top_fin_two_two`,
  `SimpleGraph.multiDominationNumber_top_fin_one_two`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Multiple ($k$-)Dominating Sets -/

section MultiDomination

variable {V W : Type*}

/-- A vertex subset `D` is a **`k`-dominating set** (or **multiple dominating set** of multiplicity
`k`) of `G` if every vertex `u ∉ D` has at least `k` neighbors in `D`, expressed via extended
cardinality `(k : ℕ∞) ≤ (G.neighborSet u ∩ D).encard`. -/
def IsMultiDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ u, u ∉ D → (k : ℕ∞) ≤ (G.neighborSet u ∩ D).encard

lemma isMultiDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsMultiDominatingSet k D = (∀ u, u ∉ D → (k : ℕ∞) ≤ (G.neighborSet u ∩ D).encard) := rfl

lemma isMultiDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsMultiDominatingSet k D ↔ ∀ u, u ∉ D → (k : ℕ∞) ≤ (G.neighborSet u ∩ D).encard := Iff.rfl

/-- `D` is `k`-dominating in `G` if and only if every vertex outside `D` is adjacent to every
vertex of some `k`-element `Finset` contained in `D`. -/
theorem isMultiDominatingSet_iff_exists_finset (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsMultiDominatingSet k D ↔
      ∀ u, u ∉ D → ∃ T : Finset V, (T : Set V) ⊆ D ∧ (∀ v ∈ T, G.Adj u v) ∧ T.card = k := by
  refine forall₂_congr fun u _ ↦ ⟨fun h ↦ ?_, fun ⟨T, hTD, hadj, hc⟩ ↦ ?_⟩
  · obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    have hfin : t.Finite := Set.finite_of_encard_eq_coe hte
    refine ⟨hfin.toFinset, fun v hv ↦ (hts (hfin.mem_toFinset.mp hv)).2,
      fun v hv ↦ (hts (hfin.mem_toFinset.mp hv)).1, ?_⟩
    have hc : (hfin.toFinset.card : ℕ∞) = (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, hte]
    exact Nat.cast_injective hc
  · have hsub : (T : Set V) ⊆ G.neighborSet u ∩ D := fun v hv ↦ ⟨hadj v hv, hTD hv⟩
    simpa [Set.encard_coe_eq_coe_finsetCard, hc] using Set.encard_le_encard hsub

/-- Every vertex subset is `0`-dominating. -/
@[simp]
theorem isMultiDominatingSet_zero (G : SimpleGraph V) (D : Set V) :
    G.IsMultiDominatingSet 0 D := fun _ _ ↦ zero_le

/-- The full vertex set `Set.univ` is `k`-dominating for every `k : ℕ`. -/
@[simp]
theorem isMultiDominatingSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsMultiDominatingSet k Set.univ := fun _ hu ↦ absurd (Set.mem_univ _) hu

/-- The empty set is `k`-dominating in `G` if and only if `k = 0` or `V` is empty. -/
@[simp, grind =]
theorem isMultiDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsMultiDominatingSet k ∅ ↔ k = 0 ∨ IsEmpty V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr ⟨fun u ↦ ?_⟩
      have hu := h u (Set.notMem_empty u)
      simp only [Set.inter_empty, Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hu
      exact hk hu
  · rintro (rfl | hE)
    · exact G.isMultiDominatingSet_zero ∅
    · exact fun u ↦ isEmptyElim u

/-- `1`-domination coincides with ordinary domination `SimpleGraph.IsDominatingSet`. -/
@[simp, grind =]
theorem isMultiDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    G.IsMultiDominatingSet 1 D ↔ G.IsDominatingSet D := by
  simp only [isMultiDominatingSet_iff, isDominatingSet_iff, Nat.cast_one,
    Set.one_le_encard_iff_nonempty]
  refine forall_congr' fun u ↦ ?_
  rw [or_iff_not_imp_left]
  exact imp_congr_right fun _ ↦ ⟨fun ⟨v, hadj, hv⟩ ↦ ⟨v, hv, hadj⟩,
    fun ⟨v, hv, hadj⟩ ↦ ⟨v, hadj, hv⟩⟩

/-- `D` is `2`-dominating in `G` if and only if every vertex outside `D` has at least two distinct
neighbors in `D`. -/
theorem isMultiDominatingSet_two_iff (G : SimpleGraph V) (D : Set V) :
    G.IsMultiDominatingSet 2 D ↔
      ∀ u, u ∉ D → ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ G.Adj u x ∧ G.Adj u y := by
  classical
  rw [isMultiDominatingSet_iff_exists_finset]
  refine forall₂_congr fun u _ ↦ ⟨fun ⟨T, hTD, hadj, hc⟩ ↦ ?_, fun ⟨x, hx, y, hy, hxy, hux, huy⟩ ↦
    ⟨{x, y}, ?_, ?_, Finset.card_pair hxy⟩⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨x, hTD (by simp), y, hTD (by simp), hxy, hadj x (by simp), hadj y (by simp)⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hx
    · exact Finset.mem_singleton.mp hv ▸ hy
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hux
    · exact Finset.mem_singleton.mp hv ▸ huy

/-- `k`-dominating sets are upward closed under subset inclusion. -/
theorem IsMultiDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {D D' : Set V}
    (hD : G.IsMultiDominatingSet k D) (hDD' : D ⊆ D') : G.IsMultiDominatingSet k D' :=
  fun u hu ↦ (hD u fun h ↦ hu (hDD' h)).trans <|
    Set.encard_le_encard (Set.inter_subset_inter_right _ hDD')

/-- Every `ℓ`-dominating set is `k`-dominating whenever `k ≤ ℓ`. -/
theorem IsMultiDominatingSet.anti_left {G : SimpleGraph V} {k ℓ : ℕ} {D : Set V}
    (hD : G.IsMultiDominatingSet ℓ D) (hkℓ : k ≤ ℓ) : G.IsMultiDominatingSet k D :=
  fun u hu ↦ (Nat.cast_le.mpr hkℓ).trans (hD u hu)

/-- Every `k`-dominating set with `1 ≤ k` is a dominating set. -/
theorem IsMultiDominatingSet.isDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsMultiDominatingSet k D) (hk : 1 ≤ k) : G.IsDominatingSet D :=
  (G.isMultiDominatingSet_one_iff D).mp (hD.anti_left hk)

/-- Adding edges preserves `k`-dominating sets (`G ≤ H`). -/
theorem IsMultiDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsMultiDominatingSet k D) (hGH : G ≤ H) : H.IsMultiDominatingSet k D :=
  fun u hu ↦ (hD u hu).trans <|
    Set.encard_le_encard (Set.inter_subset_inter_left D (neighborSet_mono hGH u))

private lemma isMultiDominatingSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {D : Set V} (hD : G.IsMultiDominatingSet k D) :
    H.IsMultiDominatingSet k (e '' D) := by
  intro w hw
  have hu : e.symm w ∉ D := fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
  have himg : e '' (G.neighborSet (e.symm w) ∩ D) ⊆ H.neighborSet w ∩ (e '' D) := by
    rintro _ ⟨v, ⟨hadj, hv⟩, rfl⟩
    exact ⟨by simpa using e.map_adj_iff.mpr hadj, v, hv, rfl⟩
  exact (hD (e.symm w) hu).trans <|
    (e.injective.encard_image _).symm.le.trans (Set.encard_le_encard himg)

/-- Graph isomorphisms preserve and reflect `k`-dominating sets. -/
theorem Iso.isMultiDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) : H.IsMultiDominatingSet k (e '' D) ↔ G.IsMultiDominatingSet k D := by
  refine ⟨fun h ↦ ?_, isMultiDominatingSet_image_imp e⟩
  have heq : e.symm '' (e '' D) = D := by ext x; simp
  simpa [heq] using isMultiDominatingSet_image_imp e.symm h

/-- A subset `S` of `V ⊕ W` is `k`-dominating in `G ⊕g H` iff its left and right preimages are
`k`-dominating in `G` and `H`. -/
@[simp]
theorem isMultiDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsMultiDominatingSet k S ↔
      G.IsMultiDominatingSet k (Sum.inl ⁻¹' S) ∧ H.IsMultiDominatingSet k (Sum.inr ⁻¹' S) := by
  have hinl : ∀ u : V, (G ⊕g H).neighborSet (.inl u) ∩ S =
      Sum.inl '' (G.neighborSet u ∩ (Sum.inl ⁻¹' S)) := fun u ↦ by
    ext (v | w) <;> simp
  have hinr : ∀ w : W, (G ⊕g H).neighborSet (.inr w) ∩ S =
      Sum.inr '' (H.neighborSet w ∩ (Sum.inr ⁻¹' S)) := fun w ↦ by
    ext (v | u) <;> simp
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨hG, hH⟩ x hx ↦ ?_⟩
  · have h1 := h (.inl u) hu
    rwa [hinl, Sum.inl_injective.encard_image] at h1
  · have h1 := h (.inr w) hw
    rwa [hinr, Sum.inr_injective.encard_image] at h1
  · rcases x with u | w
    · rw [hinl, Sum.inl_injective.encard_image]
      exact hG u hx
    · rw [hinr, Sum.inr_injective.encard_image]
      exact hH w hx

/-- On an edgeless graph `⊥`, for `1 ≤ k`, only `Set.univ` is `k`-dominating. -/
theorem isMultiDominatingSet_bot_iff {k : ℕ} (hk : 1 ≤ k) (D : Set V) :
    (⊥ : SimpleGraph V).IsMultiDominatingSet k D ↔ D = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun u ↦ ?_,
    fun h ↦ h ▸ isMultiDominatingSet_univ ⊥ k⟩
  by_contra hu
  have hle := h u hu
  simp only [neighborSet_bot, Set.empty_inter, Set.encard_empty, nonpos_iff_eq_zero,
    Nat.cast_eq_zero] at hle
  omega

/-- Positive witness for `SimpleGraph.IsMultiDominatingSet`: `Set.univ` is `k`-dominating and
nontrivial on any nontrivial vertex type. -/
theorem exists_isMultiDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Set V, D.Nontrivial ∧ G.IsMultiDominatingSet k D :=
  ⟨Set.univ, Set.nontrivial_univ, G.isMultiDominatingSet_univ k⟩

/-- Negative witness for `SimpleGraph.IsMultiDominatingSet`: for `1 ≤ k`, `∅` is never
`k`-dominating on a nonempty graph. -/
theorem exists_not_isMultiDominatingSet_nontrivial [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ D : Set V, ¬ G.IsMultiDominatingSet k D :=
  ⟨∅, by simp [not_isEmpty_of_nonempty, Nat.ne_of_gt hk]⟩

end MultiDomination

/-! ### 2. Relative Degrees and Complement Duality -/

section RelDegree

variable {V W : Type*}

/-- The **relative degree** $d_G(v, S) = |N_G(v) \cap S|$ of a vertex `v` into a finite subset
`S : Finset V`. Defined via classical filtering so no `[DecidableRel G.Adj]` assumption is
required. -/
noncomputable def relDegree (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ := by
  classical exact #(S.filter (G.Adj v))

/-- When adjacency in `G` is decidable, `G.relDegree v S` is `#(S.filter (G.Adj v))`. -/
theorem relDegree_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    G.relDegree v S = #(S.filter (G.Adj v)) := by
  unfold relDegree
  congr 2

/-- `G.relDegree v S` equals the `Set.ncard` of `G.neighborSet v ∩ S`. -/
theorem relDegree_eq_ncard_inter (G : SimpleGraph V) (v : V) (S : Finset V) :
    G.relDegree v S = (G.neighborSet v ∩ (S : Set V)).ncard := by
  classical
  rw [G.relDegree_eq_card_filter v S, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [and_comm]

/-- Coercing `G.relDegree v S` to `ℕ∞` yields `(G.neighborSet v ∩ S).encard`. -/
theorem coe_relDegree_eq_encard_inter (G : SimpleGraph V) (v : V) (S : Finset V) :
    (G.relDegree v S : ℕ∞) = (G.neighborSet v ∩ (S : Set V)).encard := by
  have hfin : (G.neighborSet v ∩ (S : Set V)).Finite := S.finite_toSet.subset Set.inter_subset_right
  rw [G.relDegree_eq_ncard_inter v S, hfin.cast_ncard_eq]

@[simp, grind =]
theorem relDegree_empty (G : SimpleGraph V) (v : V) : G.relDegree v ∅ = 0 := by
  classical simp [relDegree_eq_card_filter]

@[simp, grind =]
theorem relDegree_singleton_self (G : SimpleGraph V) (v : V) : G.relDegree v {v} = 0 := by
  classical simp [relDegree_eq_card_filter]

@[simp, grind =]
theorem relDegree_bot (v : V) (S : Finset V) : (⊥ : SimpleGraph V).relDegree v S = 0 := by
  rw [relDegree_eq_card_filter]; simp

/-- On the complete graph `⊤`, for `v ∉ S`, every vertex of `S` is adjacent to `v`. -/
theorem relDegree_top_of_notMem {v : V} {S : Finset V} (hv : v ∉ S) :
    (⊤ : SimpleGraph V).relDegree v S = S.card := by
  classical
  rw [relDegree_eq_card_filter, Finset.filter_eq_self.mpr]
  intro w hw
  exact (top_adj v w).mpr fun hvw ↦ hv (hvw ▸ hw)

/-- On a finite graph, `G.relDegree v Finset.univ` equals `(G.neighborSet v).ncard` without any
decidability assumptions. -/
theorem relDegree_univ_eq_ncard_neighborSet [Fintype V] (G : SimpleGraph V) (v : V) :
    G.relDegree v Finset.univ = (G.neighborSet v).ncard := by
  simp [relDegree_eq_ncard_inter]

/-- On a finite graph, the relative degree into `Finset.univ` equals `G.degree v`. -/
@[simp, grind =]
theorem relDegree_univ [Fintype V] (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.relDegree v Finset.univ = G.degree v := by
  rw [G.relDegree_univ_eq_ncard_neighborSet v, ← G.coe_neighborFinset v, Set.ncard_coe_finset]
  rfl

/-- `G.relDegree v` is monotone in the target vertex finset. -/
@[gcongr]
theorem relDegree_mono (G : SimpleGraph V) (v : V) {S T : Finset V} (hST : S ⊆ T) :
    G.relDegree v S ≤ G.relDegree v T := by
  classical
  rw [relDegree_eq_card_filter, relDegree_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- `relDegree` is monotone with respect to spanning subgraphs `G ≤ H`. -/
theorem relDegree_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (v : V) (S : Finset V) :
    G.relDegree v S ≤ H.relDegree v S := by
  classical
  rw [relDegree_eq_card_filter, relDegree_eq_card_filter]
  exact Finset.card_le_card fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hGH hw.2⟩

/-- The relative degree into `S` never exceeds `S.card`. -/
theorem relDegree_le_card (G : SimpleGraph V) (v : V) (S : Finset V) :
    G.relDegree v S ≤ S.card := by
  classical
  rw [relDegree_eq_card_filter]
  exact Finset.card_filter_le S _

/-- If `v ∈ S`, irreflexivity forces `G.relDegree v S < S.card`. -/
theorem relDegree_lt_card_of_mem (G : SimpleGraph V) {v : V} {S : Finset V} (hv : v ∈ S) :
    G.relDegree v S < S.card := by
  classical
  rw [relDegree_eq_card_filter]
  exact Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset (Finset.filter_subset (G.Adj v) S)).mpr ⟨v, hv, by simp⟩

/-- For any vertex `v` with finite neighborhood, `G.relDegree v S ≤ G.degree v`. -/
theorem relDegree_le_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)]
    (S : Finset V) : G.relDegree v S ≤ G.degree v := by
  have hfin : (G.neighborSet v).Finite := by
    rw [← G.coe_neighborFinset v]; exact (G.neighborFinset v).finite_toSet
  rw [G.relDegree_eq_ncard_inter v S]
  refine (Set.ncard_le_ncard Set.inter_subset_left hfin).trans_eq ?_
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]
  rfl

/-- Relative degree is additive across `Finset.disjUnion` (requiring no `DecidableEq V`). -/
theorem relDegree_disjUnion (G : SimpleGraph V) (v : V) (S T : Finset V) (hST : Disjoint S T) :
    G.relDegree v (S.disjUnion T hST) = G.relDegree v S + G.relDegree v T := by
  classical
  rw [relDegree_eq_card_filter, relDegree_eq_card_filter, relDegree_eq_card_filter,
    Finset.disjUnion_eq_union, Finset.filter_union,
    Finset.card_union_of_disjoint (hST.mono (Finset.filter_subset _ S) (Finset.filter_subset _ T))]

/-- Relative degree is additive across disjoint finset unions. -/
theorem relDegree_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) (v : V) {S T : Finset V}
    (hST : Disjoint S T) : G.relDegree v (S ∪ T) = G.relDegree v S + G.relDegree v T := by
  rw [← Finset.disjUnion_eq_union S T hST]
  exact G.relDegree_disjUnion v S T hST

/-- Graph isomorphisms preserve relative degrees. -/
theorem Iso.relDegree_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    (S : Finset V) : H.relDegree (e v) (S.map e.toEquiv.toEmbedding) = G.relDegree v S := by
  classical
  rw [relDegree_eq_card_filter, relDegree_eq_card_filter]
  refine (Finset.card_equiv e.toEquiv fun u ↦ ?_).symm
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨Finset.mem_map_of_mem _ hu, e.map_adj_iff.mpr hadj⟩,
    fun ⟨hu, hadj⟩ ↦ ⟨(Finset.mem_map' e.toEquiv.toEmbedding).mp hu, e.map_adj_iff.mp hadj⟩⟩

/-- **Complement duality for relative degrees**: for `v ∉ S`, the relative degrees of `v` into `S`
in `G` and in its complement `Gᶜ` sum to `S.card`. -/
theorem relDegree_add_relDegree_compl_of_notMem (G : SimpleGraph V) {v : V} {S : Finset V}
    (hv : v ∉ S) : G.relDegree v S + Gᶜ.relDegree v S = S.card := by
  classical
  rw [relDegree_eq_card_filter, relDegree_eq_card_filter]
  have hcompl : S.filter (Gᶜ.Adj v) = S.filter fun w ↦ ¬ G.Adj v w :=
    Finset.filter_congr fun w hw ↦ by
      rw [compl_adj]
      exact and_iff_right fun hvw ↦ hv (hvw ▸ hw)
  rw [hcompl]
  exact Finset.card_filter_add_card_filter_not _

/-- Finite `k`-domination criterion via `SimpleGraph.relDegree`: a finset `D` is `k`-dominating in
`G` if and only if `k ≤ G.relDegree v D` for every `v ∉ D`. -/
theorem isMultiDominatingSet_coe_iff_relDegree (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    G.IsMultiDominatingSet k (D : Set V) ↔ ∀ v, v ∉ D → k ≤ G.relDegree v D := by
  refine forall₂_congr fun v _ ↦ ?_
  rw [← G.coe_relDegree_eq_encard_inter v D, Nat.cast_le]

/-- Decidability of `k`-domination for a finset in a finite decidable graph. -/
instance decidableIsMultiDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    Decidable (G.IsMultiDominatingSet k (D : Set V)) :=
  decidable_of_iff' (∀ v : V, v ∉ D → k ≤ #(D.filter (G.Adj v))) <| by
    simpa [G.relDegree_eq_card_filter] using G.isMultiDominatingSet_coe_iff_relDegree k D

end RelDegree

/-! ### 3. Multiple Domination Number -/

section MultiDominationNumber

variable {V W : Type*} [Fintype V]

/-- The **`k`-domination number** $\gamma_k(G)$ of a finite graph `G`: the minimum cardinality of a
`k`-dominating finset in `G`. Because `Finset.univ` is always `k`-dominating, the infimum is taken
over a nonempty set of natural numbers. -/
noncomputable def multiDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧ ∃ D : Finset V, G.IsMultiDominatingSet k (D : Set V) ∧ D.card = m}

lemma multiDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.multiDominationNumber k =
      sInf {m | ∃ D : Finset V, G.IsMultiDominatingSet k (D : Set V) ∧ D.card = m} := by
  rw [multiDominationNumber]
  congr 1
  ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Every finite graph admits a `k`-dominating finset achieving `G.multiDominationNumber k`. -/
theorem exists_isMultiDominatingSet_card_eq_multiDominationNumber (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Finset V, G.IsMultiDominatingSet k (D : Set V) ∧ D.card = G.multiDominationNumber k := by
  rw [multiDominationNumber_def]
  exact Nat.sInf_mem (s := {m | ∃ D : Finset V, G.IsMultiDominatingSet k (D : Set V) ∧ D.card = m})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma multiDominationNumber_le_of_isMultiDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : G.IsMultiDominatingSet k (D : Set V)) : G.multiDominationNumber k ≤ D.card := by
  rw [multiDominationNumber_def]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

lemma multiDominationNumber_le_card (G : SimpleGraph V) (k : ℕ) :
    G.multiDominationNumber k ≤ Fintype.card V :=
  (G.multiDominationNumber_le_of_isMultiDominatingSet (D := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

/-- The `0`-domination number of every finite graph is `0`. -/
@[simp, grind =]
theorem multiDominationNumber_zero (G : SimpleGraph V) : G.multiDominationNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (G.multiDominationNumber_le_of_isMultiDominatingSet (D := ∅) (by simp)).trans_eq
      Finset.card_empty

/-- The `1`-domination number coincides with the ordinary domination number `G.dominationNumber`. -/
@[simp, grind =]
theorem multiDominationNumber_one (G : SimpleGraph V) :
    G.multiDominationNumber 1 = G.dominationNumber := by
  rw [multiDominationNumber_def, dominationNumber_def]
  simp_rw [isMultiDominatingSet_one_iff]

@[simp]
theorem multiDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.multiDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.multiDominationNumber_le_card k).trans_eq Fintype.card_eq_zero)

/-- Universal lower bound $\min(|V|, k) \le \gamma_k(G)$ for every finite graph `G` and `k : ℕ`. -/
theorem min_card_le_multiDominationNumber (G : SimpleGraph V) (k : ℕ) :
    min (Fintype.card V) k ≤ G.multiDominationNumber k := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber k
  rw [← hcard]
  by_cases hfull : ∀ u : V, u ∈ D
  · have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr hfull
    rw [huniv, Finset.card_univ]
    exact min_le_left _ _
  · push Not at hfull
    obtain ⟨u, hu⟩ := hfull
    have hrel : k ≤ G.relDegree u D := (G.isMultiDominatingSet_coe_iff_relDegree k D).mp hD u hu
    exact (min_le_right _ _).trans (hrel.trans (G.relDegree_le_card u D))

/-- When `k ≤ |V|`, the `k`-domination number is at least `k`. -/
theorem le_multiDominationNumber_of_le_card (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) : k ≤ G.multiDominationNumber k := by
  simpa [Nat.min_eq_right hk] using G.min_card_le_multiDominationNumber k

/-- On a nonempty finite graph, `1 ≤ G.multiDominationNumber k` whenever `1 ≤ k`. -/
theorem one_le_multiDominationNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ G.multiDominationNumber k :=
  (le_min Fintype.card_pos hk).trans (G.min_card_le_multiDominationNumber k)

/-- The `k`-domination number is nondecreasing in `k`. -/
theorem multiDominationNumber_mono_right (G : SimpleGraph V) {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    G.multiDominationNumber k ≤ G.multiDominationNumber ℓ := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber ℓ
  exact hcard ▸ G.multiDominationNumber_le_of_isMultiDominatingSet (hD.anti_left hkℓ)

/-- Adding edges (`G ≤ H`) can only decrease or preserve the `k`-domination number. -/
theorem multiDominationNumber_anti_graph {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.multiDominationNumber k ≤ G.multiDominationNumber k := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber k
  exact hcard ▸ H.multiDominationNumber_le_of_isMultiDominatingSet (hD.of_le hGH)

/-- Graph isomorphisms preserve the `k`-domination number. -/
theorem Iso.multiDominationNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.multiDominationNumber k = H.multiDominationNumber k := by
  rw [multiDominationNumber_def, multiDominationNumber_def]
  congr 1
  ext m
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isMultiDominatingSet_image_iff k (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (e.symm.isMultiDominatingSet_image_iff k (T : Set W)).mpr hT

/-- Additivity of the `k`-domination number across binary disjoint sums `G ⊕g H`. -/
theorem multiDominationNumber_sum [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G ⊕g H).multiDominationNumber k = G.multiDominationNumber k + H.multiDominationNumber k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨D₁, hD₁, hc₁⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber k
    obtain ⟨D₂, hD₂, hc₂⟩ := H.exists_isMultiDominatingSet_card_eq_multiDominationNumber k
    have hdom : (G ⊕g H).IsMultiDominatingSet k
        ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isMultiDominatingSet_sum_iff]
      have h1 : Sum.inl ⁻¹' ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (D₁ : Set V) := by
        ext; simp
      have h2 : Sum.inr ⁻¹' ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (D₂ : Set W) := by
        ext; simp
      exact ⟨h1 ▸ hD₁, h2 ▸ hD₂⟩
    exact ((G ⊕g H).multiDominationNumber_le_of_isMultiDominatingSet hdom).trans_eq <| by
      rw [Finset.card_disjSum, hc₁, hc₂]
  · obtain ⟨S, hS, hc⟩ := (G ⊕g H).exists_isMultiDominatingSet_card_eq_multiDominationNumber k
    rw [isMultiDominatingSet_sum_iff] at hS
    have h1 : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp
    have h2 : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp
    have hle₁ := G.multiDominationNumber_le_of_isMultiDominatingSet (h1 ▸ hS.1)
    have hle₂ := H.multiDominationNumber_le_of_isMultiDominatingSet (h2 ▸ hS.2)
    have hcard : S.toLeft.card + S.toRight.card = S.card := by
      rw [← Finset.card_disjSum, Finset.toLeft_disjSum_toRight]
    omega

/-- Exact evaluation on complete graphs: $\gamma_k(K_V) = \min(|V|, k)$ for all `k : ℕ`. -/
theorem multiDominationNumber_top (k : ℕ) :
    (⊤ : SimpleGraph V).multiDominationNumber k = min (Fintype.card V) k := by
  refine le_antisymm ?_ ((⊤ : SimpleGraph V).min_card_le_multiDominationNumber k)
  rcases le_total (Fintype.card V) k with hvk | hkv
  · rw [Nat.min_eq_left hvk]
    exact (⊤ : SimpleGraph V).multiDominationNumber_le_card k
  · rw [Nat.min_eq_right hkv]
    obtain ⟨D, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hkv
    refine ((⊤ : SimpleGraph V).multiDominationNumber_le_of_isMultiDominatingSet ?_).trans_eq hcard
    rw [isMultiDominatingSet_coe_iff_relDegree]
    intro v hv
    rw [relDegree_top_of_notMem hv, hcard]

/-- For every nontrivial finite vertex type (`2 ≤ |V|`), $\gamma_2(K_V) = 2$. -/
theorem multiDominationNumber_top_two_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).multiDominationNumber 2 = 2 := by
  rw [multiDominationNumber_top]
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  exact Nat.min_eq_right h2

/-- Exact evaluation on edgeless graphs: $\gamma_k(\overline{K_V}) = |V|$ for every `1 ≤ k`. -/
theorem multiDominationNumber_bot {k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).multiDominationNumber k = Fintype.card V := by
  refine le_antisymm ((⊥ : SimpleGraph V).multiDominationNumber_le_card k) ?_
  obtain ⟨D, hD, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isMultiDominatingSet_card_eq_multiDominationNumber k
  have huniv : D = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_univ]
    exact (isMultiDominatingSet_bot_iff hk (D : Set V)).mp hD
  rw [← hcard, huniv, Finset.card_univ]

end MultiDominationNumber

/-! ### 4. Sorted Degree Sequences and the Upper Median Degree -/

section SortedDegreeSequence

variable {V W : Type*} [Fintype V]

/-- The nondecreasing degree sequence $d_0(G) \le d_1(G) \le \dots \le d_{n-1}(G)$ of a finite
simple graph `G`, indexed by `Fin (Fintype.card V)`. Defined via `G.relDegree · Finset.univ` and
`Tuple.sort` so no `[DecidableRel G.Adj]` assumption is required. -/
noncomputable def sortedDegreeSeq (G : SimpleGraph V) : Fin (Fintype.card V) → ℕ :=
  ((fun v ↦ G.relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) ∘
    Tuple.sort ((fun v ↦ G.relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm)

lemma sortedDegreeSeq_def (G : SimpleGraph V) :
    G.sortedDegreeSeq =
      ((fun v ↦ G.relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) ∘
        Tuple.sort ((fun v ↦ G.relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) := rfl

/-- `G.sortedDegreeSeq` is independent of the enumeration `e : V ≃ Fin (Fintype.card V)`
(`DecidableRel`-free formulation). -/
theorem sortedDegreeSeq_eq_comp_sort_relDegree (G : SimpleGraph V)
    (e : V ≃ Fin (Fintype.card V)) :
    G.sortedDegreeSeq =
      ((fun v ↦ G.relDegree v Finset.univ) ∘ e.symm) ∘
        Tuple.sort ((fun v ↦ G.relDegree v Finset.univ) ∘ e.symm) := by
  let f : V → ℕ := fun v ↦ G.relDegree v Finset.univ
  have heq : f ∘ e.symm =
      (f ∘ (Fintype.equivFin V).symm) ∘ (e.symm.trans (Fintype.equivFin V)) := by
    ext i; simp [f]
  rw [sortedDegreeSeq_def, show (fun v ↦ G.relDegree v Finset.univ) = f from rfl, heq,
    Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- When `G` is locally finite (in particular when `[DecidableRel G.Adj]`), `G.sortedDegreeSeq`
equals `(fun v ↦ G.degree v) ∘ e.symm` sorted by `Tuple.sort` for any enumeration
`e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedDegreeSeq_eq_comp_sort (G : SimpleGraph V) [LocallyFinite G]
    (e : V ≃ Fin (Fintype.card V)) :
    G.sortedDegreeSeq =
      ((fun v ↦ G.degree v) ∘ e.symm) ∘ Tuple.sort ((fun v ↦ G.degree v) ∘ e.symm) := by
  rw [sortedDegreeSeq_eq_comp_sort_relDegree G e]
  have hdeg : (fun v ↦ G.relDegree v Finset.univ) = fun v ↦ G.degree v :=
    funext fun v ↦ G.relDegree_univ v
  rw [hdeg]

/-- The sorted degree sequence of a finite graph is nondecreasing. -/
theorem monotone_sortedDegreeSeq (G : SimpleGraph V) : Monotone G.sortedDegreeSeq := by
  rw [sortedDegreeSeq_def]
  exact Tuple.monotone_sort _

/-- Strict upper-bound characterization of `G.sortedDegreeSeq` via sublevel vertex counts, without
requiring `[DecidableRel G.Adj]`. -/
theorem sortedDegreeSeq_lt_iff_card_relDegree_lt {G : SimpleGraph V} {i : Fin (Fintype.card V)}
    {k : ℕ} :
    G.sortedDegreeSeq i < k ↔ i.val < #{v : V | G.relDegree v Finset.univ < k} := by
  rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone G.monotone_sortedDegreeSeq]
  suffices #{j : Fin (Fintype.card V) | G.sortedDegreeSeq j < k} =
      #{v : V | G.relDegree v Finset.univ < k} by rw [this]
  let e := Fintype.equivFin V
  let σ := Tuple.sort ((fun v ↦ G.relDegree v Finset.univ) ∘ e.symm)
  refine Finset.card_equiv (σ.trans e.symm) fun j ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [sortedDegreeSeq_def, e, σ]

/-- Lower-bound characterization of `G.sortedDegreeSeq` via sublevel vertex counts, without
requiring `[DecidableRel G.Adj]`. -/
theorem le_sortedDegreeSeq_iff_card_relDegree_lt {G : SimpleGraph V} {i : Fin (Fintype.card V)}
    {k : ℕ} :
    k ≤ G.sortedDegreeSeq i ↔ #{v : V | G.relDegree v Finset.univ < k} ≤ i.val := by
  rw [← not_lt, sortedDegreeSeq_lt_iff_card_relDegree_lt, not_lt]

/-- Strict upper-bound characterization of `G.sortedDegreeSeq` via `G.degree` sublevel counts. -/
theorem sortedDegreeSeq_lt_iff {G : SimpleGraph V} [LocallyFinite G] {i : Fin (Fintype.card V)}
    {k : ℕ} : G.sortedDegreeSeq i < k ↔ i.val < #{v : V | G.degree v < k} := by
  simpa only [relDegree_univ] using sortedDegreeSeq_lt_iff_card_relDegree_lt (G := G) (i := i)

/-- Lower-bound characterization of `G.sortedDegreeSeq` via `G.degree` sublevel counts. -/
theorem le_sortedDegreeSeq_iff {G : SimpleGraph V} [LocallyFinite G] {i : Fin (Fintype.card V)}
    {k : ℕ} : k ≤ G.sortedDegreeSeq i ↔ #{v : V | G.degree v < k} ≤ i.val := by
  rw [← not_lt, sortedDegreeSeq_lt_iff, not_lt]

/-- Every entry of `G.sortedDegreeSeq` is strictly less than `Fintype.card V`. -/
theorem sortedDegreeSeq_lt_card (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    G.sortedDegreeSeq i < Fintype.card V := by
  rw [sortedDegreeSeq_def]
  set v := (Fintype.equivFin V).symm
    (Tuple.sort ((fun u ↦ G.relDegree u Finset.univ) ∘ (Fintype.equivFin V).symm) i)
  exact (G.relDegree_lt_card_of_mem (Finset.mem_univ v)).trans_eq Finset.card_univ

/-- The `0`-th entry of `G.sortedDegreeSeq` equals `G.minDegree` on nonempty vertex types. -/
theorem sortedDegreeSeq_zero_eq_minDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sortedDegreeSeq ⟨0, Fintype.card_pos⟩ = G.minDegree := by
  refine le_antisymm (Nat.le_of_not_lt fun h ↦ ?_) ?_
  · have h0 : #{v : V | G.degree v < G.sortedDegreeSeq ⟨0, Fintype.card_pos⟩} ≤ 0 :=
      le_sortedDegreeSeq_iff.mp le_rfl
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hpos : 0 < #{w : V | G.degree w < G.sortedDegreeSeq ⟨0, Fintype.card_pos⟩} :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv ▸ h⟩⟩
    omega
  · rw [G.sortedDegreeSeq_eq_comp_sort (Fintype.equivFin V)]
    exact G.minDegree_le_degree _

/-- The last entry of `G.sortedDegreeSeq` equals `G.maxDegree` on nonempty vertex types. -/
theorem sortedDegreeSeq_last_eq_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sortedDegreeSeq ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      G.maxDegree := by
  refine le_antisymm ?_ ?_
  · rw [G.sortedDegreeSeq_eq_comp_sort (Fintype.equivFin V)]
    exact G.degree_le_maxDegree _
  · rw [le_sortedDegreeSeq_iff]
    dsimp only
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hpart := Finset.card_filter_add_card_filter_not
      (fun w : V ↦ G.degree w < G.maxDegree) (s := (Finset.univ : Finset V))
    have hpos : 0 < #{w : V | ¬ G.degree w < G.maxDegree} :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩
    have hposV : 0 < Fintype.card V := Fintype.card_pos
    rw [Finset.card_univ] at hpart
    omega

/-- Graph isomorphisms preserve the sorted degree sequence (without decidability assumptions). -/
theorem Iso.sortedDegreeSeq_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (i : Fin (Fintype.card V)) :
    G.sortedDegreeSeq i = H.sortedDegreeSeq (i.cast e.card_eq) := by
  have hrel : ∀ v : V, G.relDegree v Finset.univ = H.relDegree (e v) Finset.univ := fun v ↦ by
    have hm := (e.relDegree_map v Finset.univ).symm
    have huniv : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by ext; simp
    rwa [huniv] at hm
  have hcard : ∀ k, #(Finset.univ.filter fun v : V ↦ G.relDegree v Finset.univ < k) =
      #(Finset.univ.filter fun w : W ↦ H.relDegree w Finset.univ < k) := fun k ↦
    Finset.card_equiv e.toEquiv fun v ↦ by simp [hrel v]
  exact le_antisymm
    (le_sortedDegreeSeq_iff_card_relDegree_lt.mpr <| by
      rw [Fin.val_cast, ← hcard]
      exact le_sortedDegreeSeq_iff_card_relDegree_lt.mp le_rfl)
    (le_sortedDegreeSeq_iff_card_relDegree_lt.mpr <| by
      rw [hcard]
      exact le_sortedDegreeSeq_iff_card_relDegree_lt.mp
        (le_refl (H.sortedDegreeSeq (i.cast e.card_eq))))

/-- On a `d`-regular finite graph, every entry of `G.sortedDegreeSeq` equals `d`. -/
theorem IsRegularOfDegree.sortedDegreeSeq_eq {G : SimpleGraph V} [LocallyFinite G] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (i : Fin (Fintype.card V)) : G.sortedDegreeSeq i = d := by
  rw [G.sortedDegreeSeq_eq_comp_sort (Fintype.equivFin V)]
  simp [Function.comp_def, hG.degree_eq]

@[simp]
theorem sortedDegreeSeq_bot (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).sortedDegreeSeq i = 0 :=
  IsRegularOfDegree.bot.sortedDegreeSeq_eq i

@[simp]
theorem sortedDegreeSeq_top (i : Fin (Fintype.card V)) :
    (⊤ : SimpleGraph V).sortedDegreeSeq i = Fintype.card V - 1 := by
  classical exact IsRegularOfDegree.top.sortedDegreeSeq_eq i

/-- The **upper median degree** $m(G)$ of a finite simple graph `G`: equal to
$d_{\lfloor |V| / 2 \rfloor}(G)$ when `0 < Fintype.card V`, and `0` when `V` is empty. -/
noncomputable def upperMedianDegree (G : SimpleGraph V) : ℕ :=
  if h : 0 < Fintype.card V then
    G.sortedDegreeSeq ⟨Fintype.card V / 2, Nat.div_lt_self h (by decide)⟩
  else 0

lemma upperMedianDegree_def (G : SimpleGraph V) :
    G.upperMedianDegree =
      if h : 0 < Fintype.card V then
        G.sortedDegreeSeq ⟨Fintype.card V / 2, Nat.div_lt_self h (by decide)⟩
      else 0 := rfl

/-- On a nonempty finite graph, `G.upperMedianDegree` is `G.sortedDegreeSeq` at index
`⌊|V| / 2⌋`. -/
theorem upperMedianDegree_eq_sortedDegreeSeq [Nonempty V] (G : SimpleGraph V) :
    G.upperMedianDegree =
      G.sortedDegreeSeq ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide)⟩ := by
  simp [upperMedianDegree_def, Fintype.card_pos]

@[simp]
theorem upperMedianDegree_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.upperMedianDegree = 0 := by
  simp [upperMedianDegree_def, Fintype.card_eq_zero]

/-- Graph isomorphisms preserve `upperMedianDegree`. -/
theorem Iso.upperMedianDegree_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.upperMedianDegree = H.upperMedianDegree := by
  cases isEmpty_or_nonempty V with
  | inl hV => have : IsEmpty W := e.toEquiv.symm.isEmpty; simp
  | inr hV =>
    have : Nonempty W := hV.map e.toEquiv
    rw [G.upperMedianDegree_eq_sortedDegreeSeq, H.upperMedianDegree_eq_sortedDegreeSeq,
      e.sortedDegreeSeq_eq]
    congr 1; ext; simp [e.card_eq]

/-- `G.minDegree ≤ G.upperMedianDegree` for every finite decidable graph `G`. -/
theorem minDegree_le_upperMedianDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.upperMedianDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    rw [G.upperMedianDegree_eq_sortedDegreeSeq, ← G.sortedDegreeSeq_zero_eq_minDegree]
    exact G.monotone_sortedDegreeSeq (Fin.zero_le _)

/-- `G.upperMedianDegree ≤ G.maxDegree` for every finite decidable graph `G`. -/
theorem upperMedianDegree_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.upperMedianDegree ≤ G.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    rw [G.upperMedianDegree_eq_sortedDegreeSeq, ← G.sortedDegreeSeq_last_eq_maxDegree]
    refine G.monotone_sortedDegreeSeq (Fin.mk_le_mk.mpr ?_)
    have hpos : 0 < Fintype.card V := Fintype.card_pos; omega

/-- On a nonempty finite graph, `G.upperMedianDegree < Fintype.card V`. -/
theorem upperMedianDegree_lt_card [Nonempty V] (G : SimpleGraph V) :
    G.upperMedianDegree < Fintype.card V := by
  rw [G.upperMedianDegree_eq_sortedDegreeSeq]; exact G.sortedDegreeSeq_lt_card _

/-- For every finite graph, `G.upperMedianDegree ≤ Fintype.card V - 1`. -/
theorem upperMedianDegree_le_card_sub_one (G : SimpleGraph V) :
    G.upperMedianDegree ≤ Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr => have hlt := G.upperMedianDegree_lt_card; omega

/-- On a nonempty `d`-regular finite graph, `G.upperMedianDegree = d`. -/
theorem IsRegularOfDegree.upperMedianDegree_eq [Nonempty V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hG : G.IsRegularOfDegree d) : G.upperMedianDegree = d := by
  rw [G.upperMedianDegree_eq_sortedDegreeSeq, hG.sortedDegreeSeq_eq]

@[simp]
theorem upperMedianDegree_bot : (⊥ : SimpleGraph V).upperMedianDegree = 0 := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr => exact IsRegularOfDegree.bot.upperMedianDegree_eq

@[simp]
theorem upperMedianDegree_top :
    (⊤ : SimpleGraph V).upperMedianDegree = Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V with
  | inl => simp [Fintype.card_eq_zero]
  | inr => classical exact IsRegularOfDegree.top.upperMedianDegree_eq

/-- At most `⌊|V| / 2⌋` vertices have degree strictly less than `G.upperMedianDegree`
(`DecidableRel`-free formulation). -/
theorem card_relDegree_lt_upperMedianDegree_le (G : SimpleGraph V) :
    #{v : V | G.relDegree v Finset.univ < G.upperMedianDegree} ≤ Fintype.card V / 2 := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    rw [G.upperMedianDegree_eq_sortedDegreeSeq]
    exact le_sortedDegreeSeq_iff_card_relDegree_lt.mp le_rfl

/-- At least `|V| - ⌊|V| / 2⌋ = ⌈|V| / 2⌉` vertices have degree at least `G.upperMedianDegree`
(`DecidableRel`-free formulation). -/
theorem sub_div_two_le_card_upperMedianDegree_le_relDegree (G : SimpleGraph V) :
    Fintype.card V - Fintype.card V / 2 ≤
      #{v : V | G.upperMedianDegree ≤ G.relDegree v Finset.univ} := by
  have hlt := G.card_relDegree_lt_upperMedianDegree_le
  have hpart := Finset.card_filter_add_card_filter_not
    (fun v : V ↦ G.relDegree v Finset.univ < G.upperMedianDegree) (s := (Finset.univ : Finset V))
  simp only [not_lt, Finset.card_univ] at hpart; omega

/-- At most `⌊|V| / 2⌋` vertices of a finite graph have degree strictly less than
`G.upperMedianDegree`. -/
theorem card_degree_lt_upperMedianDegree_le (G : SimpleGraph V) [LocallyFinite G] :
    #{v : V | G.degree v < G.upperMedianDegree} ≤ Fintype.card V / 2 := by
  simpa only [relDegree_univ] using G.card_relDegree_lt_upperMedianDegree_le

/-- Majority bound for `G.upperMedianDegree`: at least `|V| - ⌊|V| / 2⌋` (`= ⌈|V| / 2⌉`) vertices
have degree at least `G.upperMedianDegree`. -/
theorem sub_div_two_le_card_upperMedianDegree_le_degree (G : SimpleGraph V) [LocallyFinite G] :
    Fintype.card V - Fintype.card V / 2 ≤ #{v : V | G.upperMedianDegree ≤ G.degree v} := by
  simpa only [relDegree_univ] using G.sub_div_two_le_card_upperMedianDegree_le_relDegree

/-- At least as many vertices have degree `≥ G.upperMedianDegree` as have degree
`< G.upperMedianDegree`. -/
theorem card_degree_lt_le_card_upperMedianDegree_le_degree (G : SimpleGraph V) [LocallyFinite G] :
    #{v : V | G.degree v < G.upperMedianDegree} ≤ #{v : V | G.upperMedianDegree ≤ G.degree v} := by
  have h1 := G.card_degree_lt_upperMedianDegree_le
  have h2 := G.sub_div_two_le_card_upperMedianDegree_le_degree; omega

end SortedDegreeSequence

/-! ### 5. Concrete Benchmarks and Witnesses -/

section Witnesses

/-- On $C_4$, the antipodal vertex pair $\{0, 2\}$ is a `2`-dominating set. -/
theorem isMultiDominatingSet_cycleGraph_four_zero_two :
    (cycleGraph 4).IsMultiDominatingSet 2 (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isMultiDominatingSet_coe_iff_relDegree]; intro v hv; rw [relDegree_eq_card_filter]
  fin_cases v
  · exact absurd (by decide) hv
  · decide
  · exact absurd (by decide) hv
  · decide

/-- On $C_4$, the adjacent vertex pair $\{0, 1\}$ is `1`-dominating but NOT `2`-dominating
(since vertex `2` has only neighbor `1` in `{0, 1}`). -/
theorem not_isMultiDominatingSet_cycleGraph_four_zero_one :
    ¬ (cycleGraph 4).IsMultiDominatingSet 2 (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isMultiDominatingSet_coe_iff_relDegree]; push Not
  refine ⟨2, by decide, ?_⟩; rw [relDegree_eq_card_filter]; decide

/-- The `2`-domination number of $C_4$ is `2`. -/
theorem multiDominationNumber_cycleGraph_four_two :
    (cycleGraph 4).multiDominationNumber 2 = 2 := by
  refine le_antisymm ?_ ((cycleGraph 4).le_multiDominationNumber_of_le_card (by simp))
  exact ((cycleGraph 4).multiDominationNumber_le_of_isMultiDominatingSet
    isMultiDominatingSet_cycleGraph_four_zero_two).trans_eq (by decide)

/-- The upper median degree of $C_4$ is `2`. -/
theorem upperMedianDegree_cycleGraph_four : (cycleGraph 4).upperMedianDegree = 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  exact hreg.upperMedianDegree_eq

/-- The disconnected graph $K_2 \oplus K_2$ on `Fin 2 ⊕ Fin 2` is `1`-regular. -/
theorem isRegularOfDegree_sum_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree 1 := by
  rintro (u | w)
  · rw [← relDegree_univ, relDegree_univ_eq_ncard_neighborSet, neighborSet_sum_inl,
      Set.ncard_image_of_injective _ Sum.inl_injective, ← relDegree_univ_eq_ncard_neighborSet,
      relDegree_univ]; simp
  · rw [← relDegree_univ, relDegree_univ_eq_ncard_neighborSet, neighborSet_sum_inr,
      Set.ncard_image_of_injective _ Sum.inr_injective, ← relDegree_univ_eq_ncard_neighborSet,
      relDegree_univ]; simp

/-- The `2`-domination number of the disconnected graph $K_2 \oplus K_2$ on `4` vertices is `4`. -/
theorem multiDominationNumber_sum_top_fin_two_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).multiDominationNumber 2 = 4 := by
  rw [multiDominationNumber_sum, multiDominationNumber_top_two_of_nontrivial]

/-- The upper median degree of $K_2 \oplus K_2$ is `1`. -/
theorem upperMedianDegree_sum_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).upperMedianDegree = 1 :=
  isRegularOfDegree_sum_top_fin_two.upperMedianDegree_eq

/-- Concrete evaluation $\gamma_2(K_2) = 2$. -/
theorem multiDominationNumber_top_fin_two_two :
    (⊤ : SimpleGraph (Fin 2)).multiDominationNumber 2 = 2 :=
  multiDominationNumber_top_two_of_nontrivial

/-- Concrete evaluation $\gamma_2(K_1) = 1$. -/
theorem multiDominationNumber_top_fin_one_two :
    (⊤ : SimpleGraph (Fin 1)).multiDominationNumber 2 = 1 := by
  rw [multiDominationNumber_top]; simp

end Witnesses

end SimpleGraph
