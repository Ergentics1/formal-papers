module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weak and Strong Independence Numbers and Katona–Nemetz–Simonovits Covering Bounds

This module extends `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.Uniform`)
with finite families and cardinality invariants for both weak independent sets (`weakIndepNum`,
for subsets containing no hyperedge) and strong independent sets (`strongIndepNum`, for subsets
meeting every hyperedge in at most one vertex), the 1964 Katona–Nemetz–Simonovits covering lower
bound on hyperedge counts in terms of `weakIndepNum`, the binomial power-ratio comparison, and
concrete equality and hypothesis-sharpness witnesses:

1. **Decidability and finite independent-set families**:
   `instDecidableIsWeakIndep`, `weakIndepFinset`, `weakIndepFinset_def`, `mem_weakIndepFinset`,
   `empty_mem_weakIndepFinset_iff`, `empty_mem_weakIndepFinset`,
   `weakIndepFinset_nonempty_of_empty_notMem`, `weakIndepFinset_nonempty`,
   `instDecidableIsStrongIndep`, `strongIndepFinset`, `strongIndepFinset_def`,
   `mem_strongIndepFinset`, `empty_mem_strongIndepFinset`, and `strongIndepFinset_nonempty`.
2. **Weak and strong independence numbers (`weakIndepNum`, `strongIndepNum`)**:
   basic bounds, attainment, antitonicity, isomorphism invariance, extremal values on `empty` and
   `complete`, comparison `strongIndepNum_le_weakIndepNum` (for `2 ≤ r`), and coincidence
   `strongIndepNum_eq_weakIndepNum` (for `r = 2`).
3. **Katona–Nemetz–Simonovits (1964) covering bounds**:
   `le_succ_and_choose_pos_of_weakIndepNum_le`,
   `choose_le_card_edges_mul_choose_of_weakIndepNum_le`,
   `choose_div_choose_le_card_edges_of_weakIndepNum_le`,
   `choose_div_choose_le_card_edges_rat_of_weakIndepNum_le`, `div_pow_le_choose_div_choose`,
   and `pow_div_le_card_edges_of_weakIndepNum_le`.
4. **Equality and hypothesis-sharpness witnesses**:
   the `2`-edge matching `disjointPairsFin4` on `Fin 4`, attaining exact equality in the
   Katona–Nemetz–Simonovits covering bound while refuting the unshifted denominator
   `α.choose r`, together with `not_choose_le_card_edges_empty_fin3_at_card`,
   `not_exists_isWeakIndep_complete_zero_fin1`, and `exists_kns_equality_and_sharpness_witnesses`.

## Main declarations

- `TauCeti.UniformHypergraph.instDecidableIsWeakIndep`, `weakIndepFinset`, `weakIndepNum`,
  `instDecidableIsStrongIndep`, `strongIndepFinset`, `strongIndepNum`
- `TauCeti.UniformHypergraph.IsWeakIndep.card_le_weakIndepNum`, `weakIndepNum_le_card`,
  `exists_isWeakIndep_card_eq_weakIndepNum`, `weakIndepNum_le_iff`, `pred_le_weakIndepNum`,
  `weakIndepNum_anti_edges`, `Iso.weakIndepNum_eq`, `weakIndepNum_mapEquiv`,
  `weakIndepNum_empty`, `weakIndepNum_complete`
- `TauCeti.UniformHypergraph.IsStrongIndep.card_le_strongIndepNum`, `strongIndepNum_le_card`,
  `exists_isStrongIndep_card_eq_strongIndepNum`, `strongIndepNum_le_iff`,
  `strongIndepNum_anti_edges`, `Iso.strongIndepNum_eq`, `strongIndepNum_mapEquiv`,
  `strongIndepNum_empty`, `strongIndepNum_complete`, `strongIndepNum_le_weakIndepNum`,
  `strongIndepNum_eq_weakIndepNum`
- `TauCeti.UniformHypergraph.le_succ_and_choose_pos_of_weakIndepNum_le`,
  `choose_le_card_edges_mul_choose_of_weakIndepNum_le`,
  `choose_div_choose_le_card_edges_of_weakIndepNum_le`,
  `choose_div_choose_le_card_edges_rat_of_weakIndepNum_le`, `div_pow_le_choose_div_choose`,
  `pow_div_le_card_edges_of_weakIndepNum_le`
- `TauCeti.UniformHypergraph.disjointPairsFin4`, `edges_disjointPairsFin4`,
  `weakIndepNum_disjointPairsFin4`, `strongIndepNum_disjointPairsFin4`,
  `card_edges_disjointPairsFin4`, `card_edges_disjointPairsFin4_eq_choose_div_choose`,
  `card_edges_disjointPairsFin4_lt_choose_div_choose_unshifted`,
  `not_choose_le_card_edges_empty_fin3_at_card`,
  `not_exists_isWeakIndep_complete_zero_fin1`, `exists_kns_equality_and_sharpness_witnesses`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Decidability and finite families of weak and strong independent sets -/

section IndepFamily

variable {r : ℕ} {V : Type*}

/-- Decidability of `H.IsWeakIndep I` when the vertex type has decidable equality. -/
instance instDecidableIsWeakIndep [DecidableEq V] (H : UniformHypergraph r V)
    (I : Finset V) : Decidable (H.IsWeakIndep I) :=
  decidable_of_iff' _ isWeakIndep_iff

/-- The finite family of all weak independent subsets of `V` in `H`. -/
@[expose] def weakIndepFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    Finset (Finset V) :=
  Finset.univ.filter H.IsWeakIndep

/-- Definitional unfolding of `H.weakIndepFinset`. -/
lemma weakIndepFinset_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.weakIndepFinset = Finset.univ.filter H.IsWeakIndep := by rfl

/-- Membership characterization of `H.weakIndepFinset`. -/
@[simp, grind =] lemma mem_weakIndepFinset [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {I : Finset V} :
    I ∈ H.weakIndepFinset ↔ H.IsWeakIndep I := by
  simp [weakIndepFinset_def]

/-- `∅` belongs to `H.weakIndepFinset` if and only if `∅ ∉ H.edges`. -/
lemma empty_mem_weakIndepFinset_iff [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∅ ∈ H.weakIndepFinset ↔ ∅ ∉ H.edges := by
  rw [mem_weakIndepFinset, isWeakIndep_iff]
  refine ⟨fun h he ↦ h ∅ he Subset.rfl, fun h e he hsub ↦ h ?_⟩
  rwa [← subset_empty.mp hsub]

/-- When `1 ≤ r`, `∅` belongs to `H.weakIndepFinset`. -/
lemma empty_mem_weakIndepFinset [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    ∅ ∈ H.weakIndepFinset :=
  mem_weakIndepFinset.mpr (isWeakIndep_empty H hr)

/-- If `∅ ∉ H.edges`, then `H.weakIndepFinset` is nonempty. -/
lemma weakIndepFinset_nonempty_of_empty_notMem [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (h0 : ∅ ∉ H.edges) :
    H.weakIndepFinset.Nonempty :=
  ⟨∅, (H.empty_mem_weakIndepFinset_iff).mpr h0⟩

/-- When `1 ≤ r`, `H.weakIndepFinset` is nonempty. -/
lemma weakIndepFinset_nonempty [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    H.weakIndepFinset.Nonempty :=
  ⟨∅, H.empty_mem_weakIndepFinset hr⟩

/-- Decidability of `H.IsStrongIndep I` when the vertex type has decidable equality. -/
instance instDecidableIsStrongIndep [DecidableEq V] (H : UniformHypergraph r V)
    (I : Finset V) : Decidable (H.IsStrongIndep I) :=
  decidable_of_iff' _ isStrongIndep_iff_card_inter_le_one

/-- The finite family of all strong independent subsets of `V` in `H`. -/
@[expose] def strongIndepFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    Finset (Finset V) :=
  Finset.univ.filter H.IsStrongIndep

/-- Definitional unfolding of `H.strongIndepFinset`. -/
lemma strongIndepFinset_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.strongIndepFinset = Finset.univ.filter H.IsStrongIndep := by rfl

/-- Membership characterization of `H.strongIndepFinset`. -/
@[simp, grind =] lemma mem_strongIndepFinset [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {I : Finset V} :
    I ∈ H.strongIndepFinset ↔ H.IsStrongIndep I := by
  simp [strongIndepFinset_def]

/-- `∅` always belongs to `H.strongIndepFinset`. -/
lemma empty_mem_strongIndepFinset [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∅ ∈ H.strongIndepFinset :=
  mem_strongIndepFinset.mpr (isStrongIndep_empty H)

/-- `H.strongIndepFinset` is always nonempty. -/
lemma strongIndepFinset_nonempty [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    H.strongIndepFinset.Nonempty :=
  ⟨∅, H.empty_mem_strongIndepFinset⟩

end IndepFamily

/-! ### Weak independence number `weakIndepNum` -/

section WeakIndepNum

variable {r : ℕ} {U V : Type*}

/-- The **weak independence number** `α(H)` of an `r`-uniform hypergraph `H` on a finite
vertex type `V`, defined as the supremum of `#I` over `I ∈ H.weakIndepFinset` (equal to `0`
when no weak independent set exists). -/
@[expose] def weakIndepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  H.weakIndepFinset.sup Finset.card

/-- Definitional unfolding of `H.weakIndepNum`. -/
lemma weakIndepNum_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.weakIndepNum = H.weakIndepFinset.sup Finset.card := by rfl

/-- Every weak independent set `I` of `H` has cardinality at most `H.weakIndepNum`. -/
theorem IsWeakIndep.card_le_weakIndepNum [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {I : Finset V} (hI : H.IsWeakIndep I) :
    #I ≤ H.weakIndepNum :=
  weakIndepNum_def H ▸ Finset.le_sup (f := Finset.card) (mem_weakIndepFinset.mpr hI)

/-- The weak independence number of `H` is at most `Fintype.card V`. -/
theorem weakIndepNum_le_card [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.weakIndepNum ≤ Fintype.card V := by
  rw [weakIndepNum_def]
  exact Finset.sup_le fun I _ ↦ I.card_le_univ

/-- If `∅ ∉ H.edges`, there exists a weak independent set of `H` attaining cardinality
`H.weakIndepNum`. -/
theorem exists_isWeakIndep_card_eq_weakIndepNum_of_empty_notMem [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (h0 : ∅ ∉ H.edges) :
    ∃ I : Finset V, H.IsWeakIndep I ∧ #I = H.weakIndepNum := by
  obtain ⟨I, hI_mem, hI_eq⟩ :=
    Finset.exists_mem_eq_sup H.weakIndepFinset (weakIndepFinset_nonempty_of_empty_notMem h0)
      Finset.card
  exact ⟨I, mem_weakIndepFinset.mp hI_mem, by rw [weakIndepNum_def, hI_eq]⟩

/-- When `1 ≤ r`, there exists a weak independent set of `H` attaining cardinality
`H.weakIndepNum`. -/
theorem exists_isWeakIndep_card_eq_weakIndepNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    ∃ I : Finset V, H.IsWeakIndep I ∧ #I = H.weakIndepNum :=
  exists_isWeakIndep_card_eq_weakIndepNum_of_empty_notMem fun h0 ↦ by
    have hcard := H.edge_card ∅ h0
    rw [card_empty] at hcard
    omega

/-- When `1 ≤ r`, `H.weakIndepNum ≤ k` if and only if every weak independent set of `H` has
cardinality at most `k`. -/
theorem weakIndepNum_le_iff [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) {k : ℕ} :
    H.weakIndepNum ≤ k ↔ ∀ I : Finset V, H.IsWeakIndep I → #I ≤ k := by
  refine ⟨fun h _ hI ↦ hI.card_le_weakIndepNum.trans h, fun h ↦ ?_⟩
  obtain ⟨I, hI, hcard⟩ := H.exists_isWeakIndep_card_eq_weakIndepNum hr
  exact hcard ▸ h I hI

private lemma isWeakIndep_of_card_lt {H : UniformHypergraph r V} {I : Finset V}
    (hI : #I < r) : H.IsWeakIndep I := by
  rw [isWeakIndep_iff]
  intro e he hsub
  have hle : r ≤ #I := by
    rw [← H.edge_card e he]
    exact card_le_card hsub
  omega

/-- When `1 ≤ r` and `r - 1 ≤ Fintype.card V`, every `(r - 1)`-element vertex subset is
weakly independent, so `r - 1 ≤ H.weakIndepNum`. -/
theorem pred_le_weakIndepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) (hcard : r - 1 ≤ Fintype.card V) :
    r - 1 ≤ H.weakIndepNum := by
  have huniv : r - 1 ≤ #(univ : Finset V) := by
    rw [card_univ]
    exact hcard
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq huniv
  have hI : H.IsWeakIndep I := isWeakIndep_of_card_lt (by omega)
  exact hIcard ▸ hI.card_le_weakIndepNum

/-- Adding hyperedges cannot increase the weak independence number: if
`H₁.edges ⊆ H₂.edges`, then `H₂.weakIndepNum ≤ H₁.weakIndepNum`. -/
theorem weakIndepNum_anti_edges [Fintype V] [DecidableEq V]
    {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges) :
    H₂.weakIndepNum ≤ H₁.weakIndepNum := by
  rw [weakIndepNum_def, weakIndepNum_def]
  refine Finset.sup_mono fun I hI ↦ ?_
  rw [mem_weakIndepFinset, isWeakIndep_iff] at hI ⊢
  exact fun e he ↦ hI e (h he)

private lemma Iso.isWeakIndep_map_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (I : Finset U) :
    H.IsWeakIndep (I.map φ.toEquiv.toEmbedding) ↔ F.IsWeakIndep I := by
  rw [isWeakIndep_iff, isWeakIndep_iff]
  refine ⟨fun hH e he hsub ↦ hH (e.map φ.toEquiv.toEmbedding) (φ.map_mem_edges_iff.mpr he)
    (Finset.map_subset_map.mpr hsub), fun hF e he hsub ↦ ?_⟩
  have heF : e.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
    rw [← φ.symm.map_mem_edges_iff, Iso.symm_toEquiv] at he
    exact he
  have hsubI : e.map φ.toEquiv.symm.toEmbedding ⊆ I := by
    intro u hu
    rcases mem_map.mp hu with ⟨v, hv, rfl⟩
    rcases mem_map.mp (hsub hv) with ⟨u', hu', hEq⟩
    have hinv : φ.toEquiv.symm (φ.toEquiv u') = u' := φ.toEquiv.symm_apply_apply u'
    rw [Equiv.coe_toEmbedding] at hEq
    rw [← hEq, Equiv.coe_toEmbedding, hinv]
    exact hu'
  exact hF _ heF hsubI

/-- Isomorphic `r`-uniform hypergraphs on finite vertex types have equal weak independence
numbers. -/
theorem Iso.weakIndepNum_eq [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.weakIndepNum = H.weakIndepNum := by
  refine le_antisymm ?_ ?_
  · rw [weakIndepNum_def]
    refine Finset.sup_le fun I hI ↦ ?_
    have hImap : H.IsWeakIndep (I.map φ.toEquiv.toEmbedding) :=
      (φ.isWeakIndep_map_iff I).mpr (mem_weakIndepFinset.mp hI)
    exact (card_map _).symm.le.trans hImap.card_le_weakIndepNum
  · rw [weakIndepNum_def]
    refine Finset.sup_le fun J hJ ↦ ?_
    have hJmap : F.IsWeakIndep (J.map φ.symm.toEquiv.toEmbedding) :=
      (φ.symm.isWeakIndep_map_iff J).mpr (mem_weakIndepFinset.mp hJ)
    exact (card_map _).symm.le.trans hJmap.card_le_weakIndepNum

/-- Pushing an `r`-uniform hypergraph forward along a bijection preserves `weakIndepNum`. -/
@[simp, grind =] theorem weakIndepNum_mapEquiv [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U ≃ V) (F : UniformHypergraph r U) :
    (F.mapEquiv φ).weakIndepNum = F.weakIndepNum :=
  (F.isoMapEquiv φ).weakIndepNum_eq.symm

/-- For `1 ≤ r`, the empty `r`-uniform hypergraph on `V` has `weakIndepNum = Fintype.card V`. -/
theorem weakIndepNum_empty [Fintype V] [DecidableEq V] (hr : 1 ≤ r) :
    (empty r V).weakIndepNum = Fintype.card V := by
  refine le_antisymm (((empty r V).weakIndepNum_le_iff hr).mpr fun I _ ↦ I.card_le_univ) ?_
  have huniv : (empty r V).IsWeakIndep (univ : Finset V) := by
    rw [isWeakIndep_iff, edges_empty]
    intro e he
    exact absurd he (notMem_empty _)
  exact (card_univ (α := V)).symm.le.trans huniv.card_le_weakIndepNum

/-- For `1 ≤ r` and `r ≤ Fintype.card V`, the complete `r`-uniform hypergraph on `V` has
`weakIndepNum = r - 1`. -/
theorem weakIndepNum_complete [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hrV : r ≤ Fintype.card V) :
    (complete r V).weakIndepNum = r - 1 := by
  refine le_antisymm ?_ ((complete r V).pred_le_weakIndepNum hr (by omega))
  rw [(complete r V).weakIndepNum_le_iff hr]
  intro I hI
  by_contra! hlt
  have hrI : r ≤ #I := by omega
  obtain ⟨e, heI, hecard⟩ := Finset.exists_subset_card_eq hrI
  have heComp : e ∈ (complete r V).edges := mem_edges_complete.mpr hecard
  exact (isWeakIndep_iff.mp hI) e heComp heI

end WeakIndepNum

/-! ### Strong independence number `strongIndepNum` -/

section StrongIndepNum

variable {r : ℕ} {U V : Type*}

/-- The **strong independence number** `α_s(H)` of an `r`-uniform hypergraph `H` on a finite
vertex type `V`, defined as the supremum of `#I` over `I ∈ H.strongIndepFinset`. -/
@[expose] def strongIndepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  H.strongIndepFinset.sup Finset.card

/-- Definitional unfolding of `H.strongIndepNum`. -/
lemma strongIndepNum_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.strongIndepNum = H.strongIndepFinset.sup Finset.card := by rfl

/-- Every strong independent set `I` of `H` has cardinality at most `H.strongIndepNum`. -/
theorem IsStrongIndep.card_le_strongIndepNum [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {I : Finset V} (hI : H.IsStrongIndep I) :
    #I ≤ H.strongIndepNum :=
  strongIndepNum_def H ▸ Finset.le_sup (f := Finset.card) (mem_strongIndepFinset.mpr hI)

/-- The strong independence number of `H` is at most `Fintype.card V`. -/
theorem strongIndepNum_le_card [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.strongIndepNum ≤ Fintype.card V := by
  rw [strongIndepNum_def]
  exact Finset.sup_le fun I _ ↦ I.card_le_univ

/-- There always exists a strong independent set of `H` attaining cardinality
`H.strongIndepNum`. -/
theorem exists_isStrongIndep_card_eq_strongIndepNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∃ I : Finset V, H.IsStrongIndep I ∧ #I = H.strongIndepNum := by
  obtain ⟨I, hI_mem, hI_eq⟩ :=
    Finset.exists_mem_eq_sup H.strongIndepFinset H.strongIndepFinset_nonempty Finset.card
  exact ⟨I, mem_strongIndepFinset.mp hI_mem, by rw [strongIndepNum_def, hI_eq]⟩

/-- `H.strongIndepNum ≤ k` if and only if every strong independent set of `H` has cardinality
at most `k`. -/
theorem strongIndepNum_le_iff [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {k : ℕ} :
    H.strongIndepNum ≤ k ↔ ∀ I : Finset V, H.IsStrongIndep I → #I ≤ k := by
  refine ⟨fun h _ hI ↦ hI.card_le_strongIndepNum.trans h, fun h ↦ ?_⟩
  obtain ⟨I, hI, hcard⟩ := H.exists_isStrongIndep_card_eq_strongIndepNum
  exact hcard ▸ h I hI

/-- Adding hyperedges cannot increase the strong independence number: if
`H₁.edges ⊆ H₂.edges`, then `H₂.strongIndepNum ≤ H₁.strongIndepNum`. -/
theorem strongIndepNum_anti_edges [Fintype V] [DecidableEq V]
    {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges) :
    H₂.strongIndepNum ≤ H₁.strongIndepNum := by
  rw [strongIndepNum_def, strongIndepNum_def]
  refine Finset.sup_mono fun I hI ↦ ?_
  rw [mem_strongIndepFinset, isStrongIndep_iff] at hI ⊢
  exact fun e he ↦ hI e (h he)

private lemma Iso.isStrongIndep_map_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (I : Finset U) :
    H.IsStrongIndep (I.map φ.toEquiv.toEmbedding) ↔ F.IsStrongIndep I := by
  rw [isStrongIndep_iff, isStrongIndep_iff]
  refine ⟨fun hH e he u hu v hv ↦ ?_, fun hF e he u hu v hv ↦ ?_⟩
  · have hEq := hH (e.map φ.toEquiv.toEmbedding) (φ.map_mem_edges_iff.mpr he)
      ⟨mem_map_of_mem _ hu.1, mem_map_of_mem _ hu.2⟩
      ⟨mem_map_of_mem _ hv.1, mem_map_of_mem _ hv.2⟩
    exact φ.toEquiv.injective hEq
  · have heF : e.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
      rw [← φ.symm.map_mem_edges_iff, Iso.symm_toEquiv] at he
      exact he
    rcases mem_map.mp hu.2 with ⟨u', hu'I, rfl⟩
    rcases mem_map.mp hv.2 with ⟨v', hv'I, rfl⟩
    have hu'e : u' ∈ e.map φ.toEquiv.symm.toEmbedding := by
      refine mem_map.mpr ⟨φ.toEquiv u', hu.1, ?_⟩
      exact φ.toEquiv.symm_apply_apply u'
    have hv'e : v' ∈ e.map φ.toEquiv.symm.toEmbedding := by
      refine mem_map.mpr ⟨φ.toEquiv v', hv.1, ?_⟩
      exact φ.toEquiv.symm_apply_apply v'
    exact congrArg φ.toEquiv (hF _ heF ⟨hu'e, hu'I⟩ ⟨hv'e, hv'I⟩)

/-- Isomorphic `r`-uniform hypergraphs on finite vertex types have equal strong independence
numbers. -/
theorem Iso.strongIndepNum_eq [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.strongIndepNum = H.strongIndepNum := by
  refine le_antisymm ?_ ?_
  · rw [strongIndepNum_def]
    refine Finset.sup_le fun I hI ↦ ?_
    have hImap : H.IsStrongIndep (I.map φ.toEquiv.toEmbedding) :=
      (φ.isStrongIndep_map_iff I).mpr (mem_strongIndepFinset.mp hI)
    exact (card_map _).symm.le.trans hImap.card_le_strongIndepNum
  · rw [strongIndepNum_def]
    refine Finset.sup_le fun J hJ ↦ ?_
    have hJmap : F.IsStrongIndep (J.map φ.symm.toEquiv.toEmbedding) :=
      (φ.symm.isStrongIndep_map_iff J).mpr (mem_strongIndepFinset.mp hJ)
    exact (card_map _).symm.le.trans hJmap.card_le_strongIndepNum

/-- Pushing an `r`-uniform hypergraph forward along a bijection preserves `strongIndepNum`. -/
@[simp, grind =] theorem strongIndepNum_mapEquiv [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U ≃ V) (F : UniformHypergraph r U) :
    (F.mapEquiv φ).strongIndepNum = F.strongIndepNum :=
  (F.isoMapEquiv φ).strongIndepNum_eq.symm

/-- The empty `r`-uniform hypergraph on `V` has `strongIndepNum = Fintype.card V`. -/
theorem strongIndepNum_empty [Fintype V] [DecidableEq V] :
    (empty r V).strongIndepNum = Fintype.card V := by
  refine le_antisymm (empty r V).strongIndepNum_le_card ?_
  have huniv : (empty r V).IsStrongIndep (univ : Finset V) := by
    rw [isStrongIndep_iff, edges_empty]
    intro e he
    exact absurd he (notMem_empty _)
  exact (card_univ (α := V)).symm.le.trans huniv.card_le_strongIndepNum

/-- For `2 ≤ r ≤ Fintype.card V`, the complete `r`-uniform hypergraph on `V` has
`strongIndepNum = 1`. -/
theorem strongIndepNum_complete [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hrV : r ≤ Fintype.card V) :
    (complete r V).strongIndepNum = 1 := by
  refine le_antisymm ?_ ?_
  · rw [(complete r V).strongIndepNum_le_iff]
    intro I hI
    by_contra! hgt
    have h2I : 2 ≤ #I := by omega
    obtain ⟨P, hPI, hPcard⟩ := Finset.exists_subset_card_eq h2I
    have hrest : r - 2 ≤ #(univ \ P) := by
      rw [card_sdiff_of_subset (subset_univ P), card_univ, hPcard]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest
    have hdisj : Disjoint P R := Disjoint.mono_right hRsub disjoint_sdiff_self_right
    have hecard : #(P ∪ R) = r := by
      rw [card_union_of_disjoint hdisj, hPcard, hRcard]; omega
    have heComp : P ∪ R ∈ (complete r V).edges := mem_edges_complete.mpr hecard
    have hle := (isStrongIndep_iff_card_inter_le_one.mp hI) (P ∪ R) heComp
    have hPsub : P ⊆ (P ∪ R) ∩ I := subset_inter subset_union_left hPI
    have h2le : 2 ≤ #((P ∪ R) ∩ I) := hPcard ▸ card_le_card hPsub
    omega
  · have hne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    rcases hne with ⟨v, _⟩
    have hv : (complete r V).IsStrongIndep {v} := isStrongIndep_singleton _ v
    exact (card_singleton v).symm.le.trans hv.card_le_strongIndepNum

/-- When `2 ≤ r`, `H.strongIndepNum ≤ H.weakIndepNum`. -/
theorem strongIndepNum_le_weakIndepNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.strongIndepNum ≤ H.weakIndepNum := by
  rw [strongIndepNum_def, weakIndepNum_def]
  refine Finset.sup_mono fun I hI ↦ ?_
  exact mem_weakIndepFinset.mpr ((mem_strongIndepFinset.mp hI).isWeakIndep hr)

/-- For `2`-uniform hypergraphs, `strongIndepNum` and `weakIndepNum` coincide. -/
theorem strongIndepNum_eq_weakIndepNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) :
    H.strongIndepNum = H.weakIndepNum := by
  rw [strongIndepNum_def, weakIndepNum_def]
  congr 1
  ext I
  simp only [mem_strongIndepFinset, mem_weakIndepFinset, isStrongIndep_iff_isWeakIndep]

end StrongIndepNum

/-! ### Katona–Nemetz–Simonovits (1964) covering bounds -/

section KatonaNemetzSimonovits

variable {r : ℕ} {V : Type*}

/-- If `1 ≤ r` and `H.weakIndepNum ≤ α < Fintype.card V`, then `r ≤ α + 1` and
`0 < (α + 1).choose r`. -/
theorem le_succ_and_choose_pos_of_weakIndepNum_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α : ℕ} (hr : 1 ≤ r) (hα : H.weakIndepNum ≤ α)
    (hαV : α < Fintype.card V) :
    r ≤ α + 1 ∧ 0 < (α + 1).choose r := by
  have hrV : r ≤ Fintype.card V := by
    by_contra! hlt
    have huniv : H.IsWeakIndep (univ : Finset V) :=
      isWeakIndep_of_card_lt (by rw [card_univ]; exact hlt)
    have hcard : Fintype.card V ≤ H.weakIndepNum :=
      (card_univ (α := V)).symm.le.trans huniv.card_le_weakIndepNum
    omega
  have hpred : r - 1 ≤ H.weakIndepNum := H.pred_le_weakIndepNum hr (by omega)
  have hr_succ : r ≤ α + 1 := by omega
  exact ⟨hr_succ, Nat.choose_pos hr_succ⟩

/-- **Katona–Nemetz–Simonovits (1964) covering bound** (integer product form): if `1 ≤ r` and
`H.weakIndepNum ≤ α < Fintype.card V`, then
`(Fintype.card V).choose r ≤ #H.edges * (α + 1).choose r`. -/
theorem choose_le_card_edges_mul_choose_of_weakIndepNum_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α : ℕ} (hr : 1 ≤ r) (hα : H.weakIndepNum ≤ α)
    (hαV : α < Fintype.card V) :
    (Fintype.card V).choose r ≤ #H.edges * (α + 1).choose r := by
  have hle_succ : r ≤ α + 1 :=
    (le_succ_and_choose_pos_of_weakIndepNum_le hr hα hαV).1
  have hαV_le : α + 1 ≤ #(univ : Finset V) := by
    rw [card_univ]
    omega
  have hcov : ∀ U ∈ (univ : Finset V).powersetCard (α + 1), 1 ≤ #(H.induce U).edges := by
    intro U hU
    have hUcard : #U = α + 1 := (mem_powersetCard.mp hU).2
    by_contra! hzero
    have hempty : (H.induce U).edges = ∅ := by
      rw [← card_eq_zero]
      omega
    have hU_indep : H.IsWeakIndep U := isWeakIndep_induce_edges_eq_empty_iff.mp hempty
    have hle := hU_indep.card_le_weakIndepNum
    omega
  have havg := H.choose_mul_le_card_edges_induce_mul_choose univ hle_succ hαV_le hcov
  rw [card_univ, mul_one, induce_univ] at havg
  have hmul : (Fintype.card V).choose (α + 1) * (α + 1).choose r ≤
      #H.edges * (Fintype.card V - r).choose (α + 1 - r) * (α + 1).choose r :=
    Nat.mul_le_mul_right ((α + 1).choose r) havg
  have hident : (Fintype.card V).choose (α + 1) * (α + 1).choose r =
      (Fintype.card V).choose r * (Fintype.card V - r).choose (α + 1 - r) :=
    Nat.choose_mul hle_succ
  have hrhs : #H.edges * (Fintype.card V - r).choose (α + 1 - r) * (α + 1).choose r =
      (#H.edges * (α + 1).choose r) * (Fintype.card V - r).choose (α + 1 - r) :=
    mul_right_comm _ _ _
  rw [hident, hrhs] at hmul
  have hpos : 0 < (Fintype.card V - r).choose (α + 1 - r) :=
    Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Katona–Nemetz–Simonovits covering bound** (`ℕ` division form): if `1 ≤ r` and
`H.weakIndepNum ≤ α < Fintype.card V`, then
`(Fintype.card V).choose r / (α + 1).choose r ≤ #H.edges`. -/
theorem choose_div_choose_le_card_edges_of_weakIndepNum_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α : ℕ} (hr : 1 ≤ r) (hα : H.weakIndepNum ≤ α)
    (hαV : α < Fintype.card V) :
    (Fintype.card V).choose r / (α + 1).choose r ≤ #H.edges :=
  Nat.div_le_of_le_mul
    (by rw [mul_comm]; exact choose_le_card_edges_mul_choose_of_weakIndepNum_le hr hα hαV)

/-- **Katona–Nemetz–Simonovits covering bound** (rational form): if `1 ≤ r` and
`H.weakIndepNum ≤ α < Fintype.card V`, then
`((Fintype.card V).choose r : ℚ) / ((α + 1).choose r : ℚ) ≤ (#H.edges : ℚ)`. -/
theorem choose_div_choose_le_card_edges_rat_of_weakIndepNum_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α : ℕ} (hr : 1 ≤ r) (hα : H.weakIndepNum ≤ α)
    (hαV : α < Fintype.card V) :
    ((Fintype.card V).choose r : ℚ) / ((α + 1).choose r : ℚ) ≤ (#H.edges : ℚ) := by
  have hpos_nat : 0 < (α + 1).choose r :=
    (le_succ_and_choose_pos_of_weakIndepNum_le hr hα hαV).2
  have hpos : (0 : ℚ) < ((α + 1).choose r : ℚ) := by exact_mod_cast hpos_nat
  rw [div_le_iff₀ hpos]
  exact_mod_cast choose_le_card_edges_mul_choose_of_weakIndepNum_le hr hα hαV

private lemma cast_descFactorial_eq_prod_sub (k m : ℕ) (h : k ≤ m) :
    (m.descFactorial k : ℝ) = ∏ i ∈ range k, ((m - i : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih (by omega), mul_comm]

/-- **Binomial power-ratio lower bound**: for `1 ≤ r ≤ M ≤ n`,
`(((n - r : ℕ) : ℝ) / (M : ℝ)) ^ r ≤ (n.choose r : ℝ) / (M.choose r : ℝ)`. -/
theorem div_pow_le_choose_div_choose {n M r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (hMn : M ≤ n) :
    (((n - r : ℕ) : ℝ) / (M : ℝ)) ^ r ≤ (n.choose r : ℝ) / (M.choose r : ℝ) := by
  have hM1 : 1 ≤ M := hr.trans hrM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hrfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hchoM_pos : (0 : ℝ) < (M.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrM
  have hrhs : (n.choose r : ℝ) / (M.choose r : ℝ) =
      ∏ i ∈ range r, (((n - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) := by
    have hdiv : (n.choose r : ℝ) / (M.choose r : ℝ) =
        ((r.factorial : ℝ) * (n.choose r : ℝ)) / ((r.factorial : ℝ) * (M.choose r : ℝ)) := by
      rw [mul_div_mul_left _ _ hrfac.ne']
    rw [hdiv, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      cast_descFactorial_eq_prod_sub r n (hrM.trans hMn),
      cast_descFactorial_eq_prod_sub r M hrM, ← prod_div_distrib]
  have hlhs : (((n - r : ℕ) : ℝ) / (M : ℝ)) ^ r =
      ∏ _i ∈ range r, (((n - r : ℕ) : ℝ) / (M : ℝ)) := by
    rw [prod_const, card_range]
  rw [hlhs, hrhs]
  refine prod_le_prod₀ (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) hMpos.le) fun i hi ↦ ?_
  have hir : i < r := mem_range.mp hi
  have hMi_pos : (0 : ℝ) < ((M - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - i)
  rw [div_le_div_iff₀ hMpos hMi_pos]
  have hnum : ((n - r : ℕ) : ℝ) ≤ ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : n - r ≤ n - i)
  have hden : ((M - i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - i ≤ M)
  exact mul_le_mul hnum hden (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Katona–Nemetz–Simonovits power-ratio lower bound** on hyperedge counts: if `1 ≤ r` and
`H.weakIndepNum ≤ α < Fintype.card V`, then
`(((Fintype.card V - r : ℕ) : ℝ) / ((α + 1 : ℕ) : ℝ)) ^ r ≤ (#H.edges : ℝ)`. -/
theorem pow_div_le_card_edges_of_weakIndepNum_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {α : ℕ} (hr : 1 ≤ r) (hα : H.weakIndepNum ≤ α)
    (hαV : α < Fintype.card V) :
    (((Fintype.card V - r : ℕ) : ℝ) / ((α + 1 : ℕ) : ℝ)) ^ r ≤ (#H.edges : ℝ) := by
  have hsucc := le_succ_and_choose_pos_of_weakIndepNum_le hr hα hαV
  have hpow := div_pow_le_choose_div_choose hr hsucc.1 (by omega : α + 1 ≤ Fintype.card V)
  have hrat : ((Fintype.card V).choose r : ℝ) / ((α + 1).choose r : ℝ) ≤ (#H.edges : ℝ) := by
    have hpos : (0 : ℝ) < ((α + 1).choose r : ℝ) := by exact_mod_cast hsucc.2
    rw [div_le_iff₀ hpos]
    exact_mod_cast choose_le_card_edges_mul_choose_of_weakIndepNum_le hr hα hαV
  exact hpow.trans hrat

end KatonaNemetzSimonovits

/-! ### Equality and hypothesis-sharpness witnesses -/

section Witnesses

/-- The `2`-uniform matching `M₂` on `Fin 4` with hyperedges `{{0, 1}, {2, 3}}`. -/
@[expose] def disjointPairsFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}, {2, 3}}, fun e he ↦ by
    rcases mem_insert.mp he with rfl | he'
    · decide
    · rw [mem_singleton.mp he']; decide⟩

/-- The hyperedge finset of `disjointPairsFin4` is `{{0, 1}, {2, 3}}`. -/
lemma edges_disjointPairsFin4 : disjointPairsFin4.edges = {{0, 1}, {2, 3}} := by rfl

private lemma card_inter_pair_le_one_of_not_subset {I P : Finset (Fin 4)}
    (hPcard : #P = 2) (hnot : ¬ P ⊆ I) : #(I ∩ P) ≤ 1 := by
  by_contra! hlt
  have hle : #P ≤ #(I ∩ P) := by omega
  have heq : I ∩ P = P := eq_of_subset_of_card_le inter_subset_right hle
  exact hnot (heq ▸ inter_subset_left)

/-- The weak independence number of `disjointPairsFin4` equals `2`. -/
theorem weakIndepNum_disjointPairsFin4 : disjointPairsFin4.weakIndepNum = 2 := by
  refine le_antisymm ((disjointPairsFin4.weakIndepNum_le_iff (by decide)).mpr fun I hI ↦ ?_) ?_
  · rw [isWeakIndep_iff, edges_disjointPairsFin4] at hI
    have h01 : #(I ∩ ({0, 1} : Finset (Fin 4))) ≤ 1 :=
      card_inter_pair_le_one_of_not_subset (by decide) (hI {0, 1} (mem_insert_self _ _))
    have h23 : #(I ∩ ({2, 3} : Finset (Fin 4))) ≤ 1 :=
      card_inter_pair_le_one_of_not_subset (by decide)
        (hI {2, 3} (mem_insert_of_mem (mem_singleton_self _)))
    have hcover : ∀ x : Fin 4, x ∈ ({0, 1} : Finset (Fin 4)) ∪ {2, 3} := by decide
    have huniv : I ⊆ (I ∩ ({0, 1} : Finset (Fin 4))) ∪ (I ∩ ({2, 3} : Finset (Fin 4))) := by
      intro x hx
      rcases mem_union.mp (hcover x) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩)
    calc #I ≤ #((I ∩ ({0, 1} : Finset (Fin 4))) ∪ (I ∩ ({2, 3} : Finset (Fin 4)))) :=
          card_le_card huniv
      _ ≤ #(I ∩ ({0, 1} : Finset (Fin 4))) + #(I ∩ ({2, 3} : Finset (Fin 4))) :=
          card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add h01 h23
      _ = 2 := rfl
  · have h02 : disjointPairsFin4.IsWeakIndep ({0, 2} : Finset (Fin 4)) := by
      rw [isWeakIndep_iff, edges_disjointPairsFin4]
      intro e he hsub
      rcases mem_insert.mp he with rfl | he'
      · exact (by decide : ¬ ({0, 1} : Finset (Fin 4)) ⊆ {0, 2}) hsub
      · rw [mem_singleton.mp he'] at hsub
        exact (by decide : ¬ ({2, 3} : Finset (Fin 4)) ⊆ {0, 2}) hsub
    have hcard : #({0, 2} : Finset (Fin 4)) = 2 := by decide
    exact hcard.le.trans h02.card_le_weakIndepNum

/-- The strong independence number of `disjointPairsFin4` equals `2`. -/
theorem strongIndepNum_disjointPairsFin4 : disjointPairsFin4.strongIndepNum = 2 := by
  rw [strongIndepNum_eq_weakIndepNum]
  exact weakIndepNum_disjointPairsFin4

/-- `disjointPairsFin4` has exactly `2` hyperedges. -/
theorem card_edges_disjointPairsFin4 : #disjointPairsFin4.edges = 2 := by
  rw [edges_disjointPairsFin4]
  decide

/-- Equality witness in the Katona–Nemetz–Simonovits covering bound:
`#disjointPairsFin4.edges = (4 : ℕ).choose 2 / (2 + 1).choose 2`. -/
theorem card_edges_disjointPairsFin4_eq_choose_div_choose :
    #disjointPairsFin4.edges = (4 : ℕ).choose 2 / (2 + 1).choose 2 := by
  rw [card_edges_disjointPairsFin4]
  decide

/-- Strict violation of the unshifted denominator `α.choose r` on `disjointPairsFin4`:
`(#disjointPairsFin4.edges : ℚ) < ((4 : ℕ).choose 2 : ℚ) / ((2 : ℕ).choose 2 : ℚ)`. -/
theorem card_edges_disjointPairsFin4_lt_choose_div_choose_unshifted :
    (#disjointPairsFin4.edges : ℚ) < ((4 : ℕ).choose 2 : ℚ) / ((2 : ℕ).choose 2 : ℚ) := by
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  have h2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [card_edges_disjointPairsFin4, h4, h2, Nat.cast_one, div_one]
  exact Nat.cast_lt.mpr (by decide)

/-- Sharpness of `α < Fintype.card V` in the Katona–Nemetz–Simonovits covering bound: at
`α = 3 = Fintype.card (Fin 3)` on `empty 2 (Fin 3)`, the inequality
`(Fintype.card (Fin 3)).choose 2 ≤ #(empty 2 (Fin 3)).edges * (3 + 1).choose 2` fails. -/
theorem not_choose_le_card_edges_empty_fin3_at_card :
    ¬ (Fintype.card (Fin 3)).choose 2 ≤ #(empty 2 (Fin 3)).edges * (3 + 1).choose 2 := by
  simp [edges_empty]

/-- Sharpness of `1 ≤ r` for existence of weak independent sets: at `r = 0` on `Fin 1`,
`complete 0 (Fin 1)` has no weak independent set at all. -/
theorem not_exists_isWeakIndep_complete_zero_fin1 :
    ¬ ∃ I : Finset (Fin 1), (complete 0 (Fin 1)).IsWeakIndep I := by
  rintro ⟨I, hI⟩
  have he : (∅ : Finset (Fin 1)) ∈ (complete 0 (Fin 1)).edges :=
    mem_edges_complete.mpr card_empty
  exact (isWeakIndep_iff.mp hI) ∅ he (empty_subset I)

/-- Combined equality and hypothesis-sharpness witnesses for `weakIndepNum`, `strongIndepNum`,
and the Katona–Nemetz–Simonovits covering bound. -/
theorem exists_kns_equality_and_sharpness_witnesses :
    disjointPairsFin4.weakIndepNum = 2 ∧
      disjointPairsFin4.strongIndepNum = 2 ∧
      #disjointPairsFin4.edges = 2 ∧
      #disjointPairsFin4.edges = (4 : ℕ).choose 2 / (2 + 1).choose 2 ∧
      (#disjointPairsFin4.edges : ℚ) < ((4 : ℕ).choose 2 : ℚ) / ((2 : ℕ).choose 2 : ℚ) ∧
      (empty 2 (Fin 3)).weakIndepNum = 3 ∧
      ¬ (Fintype.card (Fin 3)).choose 2 ≤ #(empty 2 (Fin 3)).edges * (3 + 1).choose 2 ∧
      ¬ ∃ I : Finset (Fin 1), (complete 0 (Fin 1)).IsWeakIndep I :=
  ⟨weakIndepNum_disjointPairsFin4, strongIndepNum_disjointPairsFin4,
    card_edges_disjointPairsFin4, card_edges_disjointPairsFin4_eq_choose_div_choose,
    card_edges_disjointPairsFin4_lt_choose_div_choose_unshifted,
    by rw [weakIndepNum_empty (r := 2) (V := Fin 3) (by decide), Fintype.card_fin],
    not_choose_le_card_edges_empty_fin3_at_card,
    not_exists_isWeakIndep_complete_zero_fin1⟩

end Witnesses

end TauCeti.UniformHypergraph
