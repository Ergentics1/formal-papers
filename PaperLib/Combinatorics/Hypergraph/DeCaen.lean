module

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.HypergraphRegularity.BoxEnergy

import PaperLib.Combinatorics.Hypergraph.ListColoring
import Mathlib.Algebra.Order.Chebyshev

/-!
# Hypergraph Independence Number, Clique-Complement Duality, and de Caen's Bound

This module develops the weak independence number across both set-based hypergraphs
(`Hypergraph.indepNum`) and finite `r`-uniform set-system hypergraphs
(`TauCeti.UniformHypergraph.indepNum`), establishes Gallai's transversal identity, connected
component additivity, and uniform component lower bounds on `Hypergraph V`, proves the carrier
agreement bridge and clique-complement duality on `TauCeti.UniformHypergraph r V`, and proves
de Caen's (1983) Cauchy–Schwarz clique-extension recurrence and upper bounds on `#H.edges`,
`singleTuranNumber (complete r (Fin k)) n`, and `singleTuranDensity (complete r (Fin k))`,
together with the exact benchmark `singleTuranNumber (complete 3 (Fin 4)) 6 = 14`.

## Main declarations

- `Hypergraph.indepNum`, `Hypergraph.indepNum_add_vertexCoverNum_eq_order`,
  `Hypergraph.indepNum_eq_sum_components_induce`: weak independence number on `Hypergraph V`,
  attainment on finite vertex sets with nonempty hyperedges, Gallai's identity
  `α(H) + τ(H) = |V(H)|`, connected-component additivity, and `r`-uniform component lower bounds.
- `TauCeti.UniformHypergraph.indepNum`, `TauCeti.UniformHypergraph.toHypergraph_indepNum`,
  `TauCeti.UniformHypergraph.not_embeds_complete_iff_forall_card_eq_exists_subset_compl`,
  `TauCeti.UniformHypergraph.not_embeds_complete_iff_compl_indepNum_lt`: finite independence
  number on `TauCeti.UniformHypergraph r V`, agreement with `H.toHypergraph.indepNum`, and
  clique-complement duality characterizing `K_k^{(r)}`-freeness via `H.compl.indepNum < k`.
- `TauCeti.UniformHypergraph.cliqueFinset`,
  `TauCeti.UniformHypergraph.sq_mul_sq_card_cliqueFinset_le`,
  `TauCeti.UniformHypergraph.card_edges_le_deCaen`,
  `TauCeti.UniformHypergraph.singleTuranNumber_complete_le_deCaen`,
  `TauCeti.UniformHypergraph.singleTuranDensity_complete_le_one_sub_inv_choose`,
  `TauCeti.UniformHypergraph.singleTuranNumber_complete_three_four_six`: `s`-clique finsets,
  de Caen's double-counting Cauchy–Schwarz recurrence, exact finite and asymptotic Turán bounds for
  complete `r`-uniform hypergraphs, and the sharp evaluation `ex(6, K_4^{(3)}) = 14`.

## References

- D. de Caen, *Extension of a theorem of Moon and Moser on complete subgraphs*, Ars Combinatoria
  **16** (1983), 5–10.
-/

@[expose] public section

open Finset Filter

namespace Hypergraph

/-! ### Independence Number, Gallai Identity, and Component Additivity on `Hypergraph` -/

section IndepNum

variable {V : Type*}

/-- The *weak independence number* (or *independence number*) `α(H) : ℕ` of a set-based hypergraph
`H`: the supremum of `I.ncard` over all weak independent subsets `I ⊆ V(H)` (defaulting to `0`
when the set of cardinalities is empty or unbounded). -/
noncomputable def indepNum (H : Hypergraph V) : ℕ :=
  sSup {c : ℕ | ∃ I : Set V, I ⊆ V(H) ∧ H.IsWeakIndep I ∧ I.ncard = c}

/-- Definitional unfolding of `Hypergraph.indepNum`. -/
lemma indepNum_def (H : Hypergraph V) :
    H.indepNum = sSup {c : ℕ | ∃ I : Set V, I ⊆ V(H) ∧ H.IsWeakIndep I ∧ I.ncard = c} := rfl

/-- The empty set `∅` is a weak independent set of `H` if and only if `H` has nonempty
hyperedges. -/
@[simp, grind =]
theorem isWeakIndep_empty_iff_hasNonemptyEdges (H : Hypergraph V) :
    H.IsWeakIndep ∅ ↔ H.HasNonemptyEdges := by
  rw [isWeakIndep_iff, hasNonemptyEdges_def]
  refine forall₂_congr fun e _ ↦ ?_
  rw [Set.subset_empty_iff, Set.nonempty_iff_ne_empty]

/-- When `H` has nonempty hyperedges, `∅` is a weak independent set of `H`. -/
theorem HasNonemptyEdges.isWeakIndep_empty {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.IsWeakIndep ∅ :=
  H.isWeakIndep_empty_iff_hasNonemptyEdges.mpr hne

/-- The empty hypergraph `⊥` has independence number `0`. -/
@[simp]
theorem bot_indepNum : (⊥ : Hypergraph V).indepNum = 0 := by
  rw [indepNum_def]
  refine le_antisymm
    (csSup_le ⟨0, ∅, Set.empty_subset _, bot_isWeakIndep ∅, Set.ncard_empty V⟩ ?_)
    (Nat.zero_le _)
  rintro _ ⟨I, hI, _, rfl⟩
  rw [Set.subset_empty_iff.mp hI, Set.ncard_empty]

/-- For any finite vertex set `s : Set V`, the edgeless hypergraph `trivialOn s` has independence
number `s.ncard`. -/
@[simp]
theorem trivialOn_indepNum {s : Set V} (hs : s.Finite) :
    (trivialOn s).indepNum = s.ncard := by
  rw [indepNum_def]
  have hbdd : BddAbove {c : ℕ | ∃ I : Set V,
      I ⊆ V(trivialOn s) ∧ (trivialOn s).IsWeakIndep I ∧ I.ncard = c} :=
    ⟨s.ncard, fun _ ⟨I, hI, _, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hI hs⟩
  refine le_antisymm ?_ (le_csSup hbdd ⟨s, Set.Subset.rfl, trivialOn_isWeakIndep s s, rfl⟩)
  exact csSup_le ⟨s.ncard, s, Set.Subset.rfl, trivialOn_isWeakIndep s s, rfl⟩
    fun _ ⟨I, hI, _, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hI hs

/-- When `V(H)` is finite, `H.indepNum ≤ H.order`. -/
theorem indepNum_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.indepNum ≤ H.order := by
  rw [indepNum_def, order_def]
  set S : Set ℕ := {c : ℕ | ∃ I : Set V, I ⊆ V(H) ∧ H.IsWeakIndep I ∧ I.ncard = c}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · exact csSup_le hS fun _ ⟨I, hIV, _, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hIV hV

/-- When `V(H)` is finite, every weak independent subset `I ⊆ V(H)` satisfies
`I.ncard ≤ H.indepNum`. -/
theorem ncard_le_indepNum_of_isWeakIndep {H : Hypergraph V} {I : Set V} (hV : V(H).Finite)
    (hIV : I ⊆ V(H)) (hI : H.IsWeakIndep I) :
    I.ncard ≤ H.indepNum := by
  rw [indepNum_def]
  exact le_csSup ⟨V(H).ncard, fun _ ⟨J, hJV, _, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hJV hV⟩
    ⟨I, hIV, hI, rfl⟩

/-- When `V(H)` is finite, every weak independent set `I : Set V` satisfies
`(I ∩ V(H)).ncard ≤ H.indepNum`. -/
theorem ncard_inter_vertexSet_le_indepNum_of_isWeakIndep {H : Hypergraph V} {I : Set V}
    (hV : V(H).Finite) (hI : H.IsWeakIndep I) :
    (I ∩ V(H)).ncard ≤ H.indepNum :=
  H.ncard_le_indepNum_of_isWeakIndep hV Set.inter_subset_right
    (hI.anti Set.inter_subset_left)

/-- When `V(H)` is finite and `H` has nonempty hyperedges, there exists a weak independent subset
`I ⊆ V(H)` attaining `I.ncard = H.indepNum`. -/
theorem exists_isWeakIndep_ncard_eq_indepNum {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    ∃ I : Set V, I ⊆ V(H) ∧ H.IsWeakIndep I ∧ I.ncard = H.indepNum :=
  Nat.sSup_mem (s := {c : ℕ | ∃ I : Set V, I ⊆ V(H) ∧ H.IsWeakIndep I ∧ I.ncard = c})
    ⟨0, ∅, Set.empty_subset _, hne.isWeakIndep_empty, Set.ncard_empty V⟩
    ⟨V(H).ncard, fun _ ⟨_, hJV, _, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hJV hV⟩

/-- For every `T : Set V`, `V(H) \ T` is a weak independent set of `H` if and only if `T` is a
vertex cover of `H`. -/
theorem isWeakIndep_sdiff_iff_isVertexCover (H : Hypergraph V) (T : Set V) :
    H.IsWeakIndep (V(H) \ T) ↔ H.IsVertexCover T := by
  rw [← H.isVertexCover_compl_iff_isWeakIndep, isVertexCover_iff, isVertexCover_iff]
  refine forall₂_congr fun e he ↦ ?_
  have heq : e ∩ (V(H) \ T)ᶜ = e ∩ T := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, not_and, Classical.not_not]
    exact ⟨fun ⟨hxe, h⟩ ↦ ⟨hxe, h (H.mem_vertexSet_of_mem_edgeSet he hxe)⟩,
      fun ⟨hxe, hxT⟩ ↦ ⟨hxe, fun _ ↦ hxT⟩⟩
  rw [heq]

/-- For `I ⊆ V(H)`, `V(H) \ I` is a vertex cover of `H` if and only if `I` is a weak independent
set of `H`. -/
theorem isVertexCover_sdiff_iff_isWeakIndep {H : Hypergraph V} {I : Set V} (hIV : I ⊆ V(H)) :
    H.IsVertexCover (V(H) \ I) ↔ H.IsWeakIndep I := by
  rw [← H.isWeakIndep_sdiff_iff_isVertexCover, Set.sdiff_sdiff_right_self,
    Set.inter_eq_self_of_subset_right hIV]

/-- When `V(H)` is finite and `H` has nonempty hyperedges, the extended vertex-cover number equals
`((H.order - H.indepNum : ℕ) : ℕ∞)`. -/
theorem vertexCoverNum_eq_sub_indepNum {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    H.vertexCoverNum = ((H.order - H.indepNum : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hIV, hI, hIcard⟩ := H.exists_isWeakIndep_ncard_eq_indepNum hV hne
    have hcov : H.IsVertexCover (V(H) \ I) := (H.isVertexCover_sdiff_iff_isWeakIndep hIV).mpr hI
    have hfin : (V(H) \ I).Finite := hV.sdiff
    have hadd : (V(H) \ I).ncard + I.ncard = H.order := by
      rw [order_def]
      exact Set.ncard_sdiff_add_ncard_of_subset hIV hV
    calc
      H.vertexCoverNum ≤ (V(H) \ I).encard := hcov.vertexCoverNum_le_encard
      _ = ((V(H) \ I).ncard : ℕ∞) := hfin.cast_ncard_eq.symm
      _ = ((H.order - H.indepNum : ℕ) : ℕ∞) := by congr 1; omega
  · rw [vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    let T' : Set V := T ∩ V(H)
    have hT'fin : T'.Finite := hV.subset Set.inter_subset_right
    have hI' : H.IsWeakIndep (V(H) \ T') :=
      (H.isWeakIndep_sdiff_iff_isVertexCover T').mpr hT.inter_vertexSet
    have hle : (V(H) \ T').ncard ≤ H.indepNum :=
      H.ncard_le_indepNum_of_isWeakIndep hV Set.sdiff_subset hI'
    have hadd : (V(H) \ T').ncard + T'.ncard = H.order := by
      rw [order_def]
      exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right hV
    have hsub : H.order - H.indepNum ≤ T'.ncard := by omega
    calc
      ((H.order - H.indepNum : ℕ) : ℕ∞) ≤ (T'.ncard : ℕ∞) := Nat.cast_le.mpr hsub
      _ = T'.encard := hT'fin.cast_ncard_eq
      _ ≤ T.encard := Set.encard_le_encard Set.inter_subset_left

/-- **Gallai identity (`ℕ∞` form).** When `V(H)` is finite and `H` has nonempty hyperedges,
`(H.indepNum : ℕ∞) + H.vertexCoverNum = (H.order : ℕ∞)`. -/
theorem indepNum_add_vertexCoverNum_eq_order {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    (H.indepNum : ℕ∞) + H.vertexCoverNum = (H.order : ℕ∞) := by
  have hle : H.indepNum ≤ H.order := H.indepNum_le_order hV
  rw [H.vertexCoverNum_eq_sub_indepNum hV hne, ← Nat.cast_add, Nat.add_sub_of_le hle]

/-- **Gallai identity (`ℕ` form).** When `V(H)` is finite and `H` has nonempty hyperedges,
`H.indepNum + H.vertexCoverNum.toNat = H.order`. -/
theorem indepNum_add_toNat_vertexCoverNum_eq_order {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    H.indepNum + H.vertexCoverNum.toNat = H.order := by
  rw [H.vertexCoverNum_eq_sub_indepNum hV hne, ENat.toNat_natCast,
    Nat.add_sub_of_le (H.indepNum_le_order hV)]

end IndepNum

section ComponentAdditivity

variable {V : Type*}

private lemma isWeakIndep_iff_forall_components {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {I : Set V} :
    H.IsWeakIndep I ↔ ∀ C ∈ H.components, (H.induce C).IsWeakIndep (I ∩ C) := by
  simp only [isWeakIndep_iff, mem_induce_edgeSet_iff]
  refine ⟨fun hI C _ e ⟨he, _⟩ heIC ↦ hI e he (heIC.trans Set.inter_subset_left),
    fun hall e he heI ↦ ?_⟩
  obtain ⟨C, ⟨hC, heC⟩, -⟩ := H.existsUnique_mem_components_of_mem_edgeSet hne he
  exact hall C hC e ⟨he, heC⟩ (Set.subset_inter heI heC)

private lemma ncard_eq_sum_inter_components {H : Hypergraph V} (hV : V(H).Finite)
    {I : Set V} (hIV : I ⊆ V(H)) :
    I.ncard = ∑ C ∈ (H.finite_components hV).toFinset, (I ∩ C).ncard := by
  classical
  have hIfin : I.Finite := hV.subset hIV
  let K := (H.finite_components hV).toFinset
  have hIeq : hIfin.toFinset = K.biUnion (fun C ↦ (hIfin.inter_of_left C).toFinset) := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, K, Set.mem_inter_iff]
    exact ⟨fun hv ↦ ⟨H.componentOf v, H.componentOf_mem_components (hIV hv), hv,
        H.mem_componentOf_self (hIV hv)⟩,
      fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint (fun C ↦ (hIfin.inter_of_left C).toFinset) := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    have h₁ : C₁ ∈ H.components := (H.finite_components hV).mem_toFinset.mp hC₁
    have h₂ : C₂ ∈ H.components := (H.finite_components hV).mem_toFinset.mp hC₂
    have hvC₁ : v ∈ C₁ := ((hIfin.inter_of_left C₁).mem_toFinset.mp hv₁).2
    have hvC₂ : v ∈ C₂ := ((hIfin.inter_of_left C₂).mem_toFinset.mp hv₂).2
    exact (H.componentOf_eq_of_mem_components h₁ hvC₁).symm.trans
      (H.componentOf_eq_of_mem_components h₂ hvC₂)
  rw [Set.ncard_eq_toFinset_card _ hIfin, hIeq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun C _ ↦ (Set.ncard_eq_toFinset_card _ (hIfin.inter_of_left C)).symm

/-- **Component additivity of the hypergraph independence number.** When `V(H)` is finite and `H`
has nonempty hyperedges, `H.indepNum` equals the sum of `(H.induce C).indepNum` over all connected
components `C ∈ H.components`. -/
theorem indepNum_eq_sum_components_induce {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    H.indepNum = ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).indepNum := by
  classical
  let K := (H.finite_components hV).toFinset
  have hC_fin : ∀ C ∈ H.components, V(H.induce C).Finite := fun C hC ↦ by
    rw [H.induce_vertexSet_of_mem_components hC]
    exact hV.subset (H.subset_vertexSet_of_mem_components hC)
  have hC_ne : ∀ C : Set V, (H.induce C).HasNonemptyEdges := fun C ↦ by
    rw [hasNonemptyEdges_def] at hne ⊢
    exact fun e he ↦ hne e (mem_induce_edgeSet_iff.mp he).1
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hIV, hI, hIcard⟩ := H.exists_isWeakIndep_ncard_eq_indepNum hV hne
    rw [← hIcard, H.ncard_eq_sum_inter_components hV hIV]
    refine Finset.sum_le_sum fun C hCK ↦ ?_
    have hC : C ∈ H.components := (H.finite_components hV).mem_toFinset.mp hCK
    refine (H.induce C).ncard_le_indepNum_of_isWeakIndep (hC_fin C hC) ?_
      ((H.isWeakIndep_iff_forall_components hne).mp hI C hC)
    rw [H.induce_vertexSet_of_mem_components hC]
    exact Set.inter_subset_right
  · have hex : ∀ C : ↥K, ∃ J : Set V, J ⊆ C.1 ∧ (H.induce C.1).IsWeakIndep J ∧
        J.ncard = (H.induce C.1).indepNum := fun C ↦ by
      have hC : C.1 ∈ H.components := (H.finite_components hV).mem_toFinset.mp C.2
      obtain ⟨J, hJV, hJind, hJcard⟩ :=
        (H.induce C.1).exists_isWeakIndep_ncard_eq_indepNum (hC_fin C.1 hC) (hC_ne C.1)
      rw [H.induce_vertexSet_of_mem_components hC] at hJV
      exact ⟨J, hJV, hJind, hJcard⟩
    choose J hJC hJind hJcard using hex
    let I : Set V := ⋃ C : ↥K, J C
    have hIV : I ⊆ V(H) := Set.iUnion_subset fun C ↦
      (hJC C).trans (H.subset_vertexSet_of_mem_components
        ((H.finite_components hV).mem_toFinset.mp C.2))
    have hI_inter : ∀ C : ↥K, I ∩ C.1 = J C := fun C ↦ by
      ext x
      simp only [I, Set.mem_inter_iff, Set.mem_iUnion]
      refine ⟨?_, fun hx ↦ ⟨⟨C, hx⟩, hJC C hx⟩⟩
      rintro ⟨⟨D, hxD⟩, hxC⟩
      have hD_mem : D.1 ∈ H.components := (H.finite_components hV).mem_toFinset.mp D.2
      have hC_mem : C.1 ∈ H.components := (H.finite_components hV).mem_toFinset.mp C.2
      have hDC_val : D.1 = C.1 :=
        (H.componentOf_eq_of_mem_components hD_mem (hJC D hxD)).symm.trans
          (H.componentOf_eq_of_mem_components hC_mem hxC)
      obtain rfl : D = C := Subtype.ext hDC_val
      exact hxD
    have hI : H.IsWeakIndep I := by
      rw [H.isWeakIndep_iff_forall_components hne]
      intro C hC
      let C' : ↥K := ⟨C, (H.finite_components hV).mem_toFinset.mpr hC⟩
      have heq : I ∩ C = J C' := hI_inter C'
      rw [heq]
      exact hJind C'
    calc
      ∑ C ∈ K, (H.induce C).indepNum
        = ∑ C : ↥K, (H.induce C.1).indepNum :=
            (Finset.sum_coe_sort K (fun C ↦ (H.induce C).indepNum)).symm
      _ = ∑ C : ↥K, (I ∩ C.1).ncard :=
            Finset.sum_congr rfl fun C _ ↦ by rw [hI_inter C, hJcard C]
      _ = ∑ C ∈ K, (I ∩ C).ncard := Finset.sum_coe_sort K (fun C ↦ (I ∩ C).ncard)
      _ = I.ncard := (H.ncard_eq_sum_inter_components hV hIV).symm
      _ ≤ H.indepNum := H.ncard_le_indepNum_of_isWeakIndep hV hIV hI

private lemma componentOf_eq_singleton_of_isIsolated {H : Hypergraph V} {v : V} (hv : v ∈ V(H))
    (hiso : H.IsIsolated v) : H.componentOf v = {v} := by
  ext w
  rw [mem_componentOf_iff, vertReachable_def, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, -, hrel⟩
    induction hrel with
    | refl => rfl
    | tail _ hadj ih =>
      obtain rfl := ih
      obtain ⟨e, he, hve, -⟩ := hadj
      exact (hiso e he hve).elim
  · rintro rfl
    exact ⟨hv, hv, .refl⟩

/-- In an `r`-uniform hypergraph with `2 ≤ r`, a singleton `{v}` (`v ∈ V(H)`) is a connected
component of `H` if and only if `v` is isolated in `H`. -/
theorem singleton_mem_components_iff_isIsolated {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hU : H.IsUniform r) {v : V} (hv : v ∈ V(H)) :
    ({v} : Set V) ∈ H.components ↔ H.IsIsolated v := by
  refine ⟨fun hC e he hve ↦ ?_,
    fun hiso ↦ componentOf_eq_singleton_of_isIsolated hv hiso ▸ H.componentOf_mem_components hv⟩
  have hcomp : H.componentOf v = {v} := H.componentOf_eq_of_mem_components hC (Set.mem_singleton v)
  have he_sub : e ⊆ {v} := hcomp ▸ H.subset_componentOf_of_mem_edgeSet he hve
  have hle : e.ncard ≤ ({v} : Set V).ncard := Set.ncard_le_ncard he_sub (Set.finite_singleton v)
  rw [hU.ncard_eq he, Set.ncard_singleton] at hle
  omega

/-- In an `r`-uniform hypergraph with `2 ≤ r`, every connected component `C ∈ H.components` of
cardinality `1` satisfies `(H.induce C).indepNum = 1`. -/
theorem induce_indepNum_eq_one_of_mem_components_of_ncard_eq_one {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hU : H.IsUniform r) {C : Set V} (hC : C ∈ H.components) (hC1 : C.ncard = 1) :
    (H.induce C).indepNum = 1 := by
  obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hC1
  have hv : v ∈ V(H) := H.subset_vertexSet_of_mem_components hC (Set.mem_singleton v)
  have hiso : H.IsIsolated v := (H.singleton_mem_components_iff_isIsolated hr hU hv).mp hC
  have htriv : H.induce {v} = trivialOn {v} := by
    ext x
    · simp [hv]
    · simp only [mem_induce_edgeSet_iff, trivialOn_edgeSet, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro he hx
      have hx' : x = {v} := Set.Subset.antisymm hx
        (Set.singleton_subset_iff.mpr (by
          obtain ⟨u, hu⟩ := (hU.hasNonemptyEdges (by omega)) x he
          exact (hx hu) ▸ hu))
      exact hiso x he (hx' ▸ Set.mem_singleton v)
  rw [htriv, trivialOn_indepNum (Set.finite_singleton v), Set.ncard_singleton]

/-- Every connected component `C ∈ H.components` with `2 ≤ C.ncard` contains at least one hyperedge
`e ∈ E(H)`. -/
theorem exists_mem_edgeSet_subset_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) (hC2 : 2 ≤ C.ncard) :
    ∃ e ∈ E(H), e ⊆ C := by
  obtain ⟨u, hu⟩ := H.nonempty_of_mem_components hC
  have huV : u ∈ V(H) := H.subset_vertexSet_of_mem_components hC hu
  have hCu : H.componentOf u = C := H.componentOf_eq_of_mem_components hC hu
  have hniso : ¬ H.IsIsolated u := fun hiso ↦ by
    have hsing : C = {u} := hCu.symm.trans (componentOf_eq_singleton_of_isIsolated huV hiso)
    rw [hsing, Set.ncard_singleton] at hC2
    omega
  simp only [IsIsolated, not_forall, Classical.not_not] at hniso
  obtain ⟨e, he, hue⟩ := hniso
  exact ⟨e, he, hCu ▸ H.subset_componentOf_of_mem_edgeSet he hue⟩

/-- In an `r`-uniform hypergraph with `V(H)` finite, every connected component `C ∈ H.components`
with `2 ≤ C.ncard` satisfies `r ≤ C.ncard`. -/
theorem le_ncard_of_mem_components_of_two_le_ncard {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform r) (hV : V(H).Finite) {C : Set V} (hC : C ∈ H.components)
    (hC2 : 2 ≤ C.ncard) :
    r ≤ C.ncard := by
  obtain ⟨e, he, heC⟩ := H.exists_mem_edgeSet_subset_of_mem_components hC hC2
  have hCfin : C.Finite := hV.subset (H.subset_vertexSet_of_mem_components hC)
  rw [← hU.ncard_eq he]
  exact Set.ncard_le_ncard heC hCfin

/-- In an `r`-uniform hypergraph with `2 ≤ r` and `V(H)` finite, every connected component
`C ∈ H.components` with `2 ≤ C.ncard` satisfies `r - 1 ≤ (H.induce C).indepNum`. -/
theorem sub_one_le_induce_indepNum_of_mem_components {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hU : H.IsUniform r) (hV : V(H).Finite) {C : Set V} (hC : C ∈ H.components)
    (hC2 : 2 ≤ C.ncard) :
    r - 1 ≤ (H.induce C).indepNum := by
  have hCfin : C.Finite := hV.subset (H.subset_vertexSet_of_mem_components hC)
  have hrC : r ≤ C.ncard := H.le_ncard_of_mem_components_of_two_le_ncard hU hV hC hC2
  have hle : r - 1 ≤ hCfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hCfin]
    omega
  obtain ⟨s, hsC, hscard⟩ := Finset.exists_subset_card_eq hle
  let I : Set V := (s : Set V)
  have hIC : I ⊆ C := fun x hx ↦ hCfin.mem_toFinset.mp (hsC hx)
  have hIV : I ⊆ V(H.induce C) := by
    rwa [H.induce_vertexSet_of_mem_components hC]
  have hI_ind : (H.induce C).IsWeakIndep I := by
    rw [isWeakIndep_iff]
    intro e he heI
    have heH : e ∈ E(H) := (mem_induce_edgeSet_iff.mp he).1
    have hcard : e.ncard ≤ I.ncard := Set.ncard_le_ncard heI s.finite_toSet
    rw [hU.ncard_eq heH, Set.ncard_coe_finset, hscard] at hcard
    omega
  have hV_ind : V(H.induce C).Finite := by
    rwa [H.induce_vertexSet_of_mem_components hC]
  calc
    r - 1 = I.ncard := by rw [Set.ncard_coe_finset, hscard]
    _ ≤ (H.induce C).indepNum := (H.induce C).ncard_le_indepNum_of_isWeakIndep hV_ind hIV hI_ind

end ComponentAdditivity

end Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### Finite Independence Number and Clique-Complement Duality on `UniformHypergraph` -/

section UniformIndepNum

variable {r : ℕ} {U V : Type*}

/-- The **weak independence number** `α(H) : ℕ` of a finite `r`-uniform hypergraph `H` on `V`:
the maximum cardinality `#I` over all weak independent subsets `I : Finset V` (equal to `0` when
no weak independent subset exists). -/
def indepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  (univ.powerset.filter H.IsWeakIndep).sup Finset.card

/-- Definitional unfolding of `TauCeti.UniformHypergraph.indepNum`. -/
lemma indepNum_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.indepNum = (univ.powerset.filter H.IsWeakIndep).sup Finset.card := rfl

/-- The independence number `H.indepNum` never exceeds `Fintype.card V`. -/
theorem indepNum_le_card [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.indepNum ≤ Fintype.card V := by
  rw [indepNum_def]
  exact Finset.sup_le fun s _ ↦ s.card_le_univ

/-- Every weak independent set `I : Finset V` of `H` satisfies `#I ≤ H.indepNum`. -/
theorem card_le_indepNum_of_isWeakIndep [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {I : Finset V} (hI : H.IsWeakIndep I) :
    #I ≤ H.indepNum := by
  rw [indepNum_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hI⟩)

/-- When `1 ≤ r`, there exists a weak independent set `I : Finset V` attaining `#I = H.indepNum`.
-/
theorem exists_isWeakIndep_card_eq_indepNum [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    ∃ I : Finset V, H.IsWeakIndep I ∧ #I = H.indepNum := by
  have hmem : (∅ : Finset V) ∈ univ.powerset.filter H.IsWeakIndep :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), H.isWeakIndep_empty hr⟩
  obtain ⟨I, hI, hEq⟩ := Finset.exists_mem_eq_sup _ ⟨∅, hmem⟩ Finset.card
  exact ⟨I, (mem_filter.mp hI).2, hEq.symm.trans H.indepNum_def.symm⟩

/-- When `1 ≤ r`, `H.indepNum < k` holds if and only if every `k`-element subset `s : Finset V`
contains at least one hyperedge of `H` (including vacuously when `Fintype.card V < k`). -/
theorem indepNum_lt_iff [Fintype V] [DecidableEq V] {k : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph r V) :
    H.indepNum < k ↔ ∀ s : Finset V, #s = k → ∃ e ∈ H.edges, e ⊆ s := by
  constructor
  · intro hlt s hs
    by_contra hno
    push Not at hno
    have hI : H.IsWeakIndep s := isWeakIndep_iff.mpr hno
    exact (not_le_of_gt hlt) (hs ▸ H.card_le_indepNum_of_isWeakIndep hI)
  · intro hall
    by_contra hge
    have hk : k ≤ H.indepNum := not_lt.mp hge
    obtain ⟨I, hI, hIcard⟩ := H.exists_isWeakIndep_card_eq_indepNum hr
    obtain ⟨s, hsI, hscard⟩ := Finset.exists_subset_card_eq (hIcard ▸ hk)
    obtain ⟨e, he, hes⟩ := hall s hscard
    exact isWeakIndep_iff.mp hI e he (hes.trans hsI)

/-- A finset `s : Finset V` is weakly independent in `H` if and only if `(s : Set V)` is weakly
independent in `H.toHypergraph`. -/
@[simp, grind =]
theorem toHypergraph_isWeakIndep_coe_iff (H : UniformHypergraph r V) (s : Finset V) :
    H.toHypergraph.IsWeakIndep (s : Set V) ↔ H.IsWeakIndep s := by
  rw [Hypergraph.isWeakIndep_iff, isWeakIndep_iff, toHypergraph_edgeSet]
  constructor
  · intro h e he hes
    exact h (e : Set V) ⟨e, he, rfl⟩ (Finset.coe_subset.mpr hes)
  · rintro h _ ⟨e, he, rfl⟩ hes
    exact h e he (Finset.coe_subset.mp hes)

/-- When `1 ≤ r`, the set-based hypergraph bridge `H.toHypergraph` has independence number equal to
`H.indepNum`. -/
@[simp]
theorem toHypergraph_indepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) :
    H.toHypergraph.indepNum = H.indepNum := by
  have hV : H.toHypergraph.vertexSet.Finite := Set.toFinite _
  refine le_antisymm ?_ ?_
  · obtain ⟨I, _, hI, hIcard⟩ := H.toHypergraph.exists_isWeakIndep_ncard_eq_indepNum hV
      (H.isUniform_toHypergraph.hasNonemptyEdges hr)
    have hIfin : I.Finite := Set.toFinite I
    let s : Finset V := hIfin.toFinset
    have hs : H.IsWeakIndep s := by
      rw [← H.toHypergraph_isWeakIndep_coe_iff]
      rwa [Set.Finite.coe_toFinset]
    rw [← hIcard, Set.ncard_eq_toFinset_card I hIfin]
    exact H.card_le_indepNum_of_isWeakIndep hs
  · obtain ⟨s, hs, hscard⟩ := H.exists_isWeakIndep_card_eq_indepNum hr
    rw [← hscard, ← Set.ncard_coe_finset]
    exact H.toHypergraph.ncard_le_indepNum_of_isWeakIndep hV
      (by simp) ((H.toHypergraph_isWeakIndep_coe_iff s).mpr hs)

private lemma iso_indepNum_le [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.indepNum ≤ H.indepNum := by
  rw [indepNum_def]
  refine Finset.sup_le fun I hI ↦ ?_
  have hI_ind : F.IsWeakIndep I := (mem_filter.mp hI).2
  let J : Finset V := I.map φ.toEquiv.toEmbedding
  have hJ_ind : H.IsWeakIndep J := by
    rw [isWeakIndep_iff]
    intro e he heJ
    have heF : e.map φ.symm.toEquiv.toEmbedding ∈ F.edges := φ.symm.map_mem_edges_iff.mpr he
    refine isWeakIndep_iff.mp hI_ind _ heF fun u hu ↦ ?_
    rcases mem_map.mp hu with ⟨v, hve, rfl⟩
    rcases mem_map.mp (heJ hve) with ⟨u', hu'I, hu'eq⟩
    have hv : φ.symm.toEquiv.toEmbedding v = u' := by
      rw [Iso.symm_toEquiv, ← hu'eq]
      exact φ.toEquiv.symm_apply_apply u'
    exact hv ▸ hu'I
  calc
    #I = #J := (card_map _).symm
    _ ≤ H.indepNum := H.card_le_indepNum_of_isWeakIndep hJ_ind

/-- Isomorphic `r`-uniform hypergraphs on finite vertex types have equal independence numbers. -/
theorem Iso.indepNum_eq [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.indepNum = H.indepNum :=
  le_antisymm (iso_indepNum_le φ) (iso_indepNum_le φ.symm)

/-- The empty `r`-uniform hypergraph on `V` has independence number `Fintype.card V`. -/
@[simp]
theorem indepNum_empty [Fintype V] [DecidableEq V] :
    (empty r V).indepNum = Fintype.card V := by
  refine le_antisymm (empty r V).indepNum_le_card ?_
  have huniv : (empty r V).IsWeakIndep univ := by simp [isWeakIndep_iff]
  simpa using (empty r V).card_le_indepNum_of_isWeakIndep huniv

/-- When `1 ≤ r`, the complete `r`-uniform hypergraph on `V` has independence number
`min (Fintype.card V) (r - 1)`. -/
@[simp]
theorem indepNum_complete [Fintype V] [DecidableEq V] (hr : 1 ≤ r) :
    (complete r V).indepNum = min (Fintype.card V) (r - 1) := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    refine ⟨(complete r V).indepNum_le_card, ?_⟩
    rw [indepNum_def]
    refine Finset.sup_le fun I hI ↦ ?_
    have hI_ind : (complete r V).IsWeakIndep I := (mem_filter.mp hI).2
    by_contra hgt
    have hrI : r ≤ #I := by omega
    obtain ⟨e, heI, hecard⟩ := Finset.exists_subset_card_eq hrI
    exact isWeakIndep_iff.mp hI_ind e (mem_edges_complete.mpr hecard) heI
  · obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq
      (show min (Fintype.card V) (r - 1) ≤ #(univ : Finset V) by simp)
    have hI_ind : (complete r V).IsWeakIndep I := by
      rw [isWeakIndep_iff]
      intro e he heI
      have hle : #e ≤ #I := card_le_card heI
      rw [mem_edges_complete.mp he, hIcard] at hle
      omega
    exact hIcard ▸ (complete r V).card_le_indepNum_of_isWeakIndep hI_ind

/-- When `1 ≤ r` and `r - 1 ≤ Fintype.card V`, every `r`-uniform hypergraph `H` on `V` satisfies
`r - 1 ≤ H.indepNum`. -/
theorem sub_one_le_indepNum [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hr : 1 ≤ r)
    (hcard : r - 1 ≤ Fintype.card V) :
    r - 1 ≤ H.indepNum := by
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq
    (show r - 1 ≤ #(univ : Finset V) by rw [card_univ]; exact hcard)
  have hI_ind : H.IsWeakIndep I := by
    rw [isWeakIndep_iff]
    intro e he heI
    have hle : #e ≤ #I := card_le_card heI
    rw [H.edge_card e he, hIcard] at hle
    omega
  exact hIcard ▸ H.card_le_indepNum_of_isWeakIndep hI_ind

private lemma embeds_complete_iff_exists_card_eq [DecidableEq V] {k : ℕ}
    (H : UniformHypergraph r V) :
    (complete r (Fin k)).Embeds H ↔
      ∃ s : Finset V, #s = k ∧ ∀ e ∈ s.powersetCard r, e ∈ H.edges := by
  constructor
  · rintro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨univ.image f, by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin], ?_⟩
    intro e he
    rcases mem_powersetCard.mp he with ⟨hes, hecard⟩
    let e₀ : Finset (Fin k) := univ.filter (fun i ↦ f i ∈ e)
    have himg : e₀.image f = e := by
      ext v
      simp only [e₀, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hfv⟩ ↦ hfv ▸ hi, fun hve ↦ ?_⟩
      rcases mem_image.mp (hes hve) with ⟨i, _, rfl⟩
      exact ⟨i, hve, rfl⟩
    have he₀ : #e₀ = r := by
      rw [← card_image_of_injective e₀ hfinj, himg, hecard]
    rw [← himg]
    exact (isHom_iff.mp hfhom) e₀ (mem_edges_complete.mpr he₀)
  · rintro ⟨s, hscard, hclq⟩
    let φ : Fin k ≃ ↥s := (s.equivFinOfCardEq hscard).symm
    let f : Fin k → V := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
    refine hclq (e₀.image f) (mem_powersetCard.mpr ⟨?_, ?_⟩)
    · intro v hv
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact (φ i).2
    · rw [card_image_of_injective _ hfinj, mem_edges_complete.mp he₀]

/-- **Clique-complement subset duality.** The complete `r`-uniform hypergraph `complete r (Fin k)`
does not embed into `H` if and only if every `k`-element subset `s : Finset V` contains at least one
hyperedge of `H.compl`. -/
theorem not_embeds_complete_iff_forall_card_eq_exists_subset_compl [Fintype V] [DecidableEq V]
    {k : ℕ} (H : UniformHypergraph r V) :
    ¬ (complete r (Fin k)).Embeds H ↔
      ∀ s : Finset V, #s = k → ∃ e ∈ H.compl.edges, e ⊆ s := by
  rw [H.embeds_complete_iff_exists_card_eq]
  push Not
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, hes, henot⟩
    rcases mem_powersetCard.mp hes with ⟨hesub, hecard⟩
    exact ⟨e, mem_compl_edges_iff.mpr ⟨hecard, henot⟩, hesub⟩
  · rintro ⟨e, hec, hesub⟩
    rcases mem_compl_edges_iff.mp hec with ⟨hecard, henot⟩
    exact ⟨e, mem_powersetCard.mpr ⟨hesub, hecard⟩, henot⟩

/-- **Clique-complement independence duality.** When `1 ≤ r`, `complete r (Fin k)` fails to embed
into `H` if and only if `H.compl.indepNum < k`. -/
theorem not_embeds_complete_iff_compl_indepNum_lt [Fintype V] [DecidableEq V] {k : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph r V) :
    ¬ (complete r (Fin k)).Embeds H ↔ H.compl.indepNum < k := by
  rw [H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl, H.compl.indepNum_lt_iff hr]

/-- When `1 ≤ r` and `1 ≤ k`, `complete r (Fin k)` fails to embed into `H` if and only if
`H.compl.indepNum ≤ k - 1`. -/
theorem not_embeds_complete_iff_compl_indepNum_le_sub_one [Fintype V] [DecidableEq V] {k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (H : UniformHypergraph r V) :
    ¬ (complete r (Fin k)).Embeds H ↔ H.compl.indepNum ≤ k - 1 := by
  rw [H.not_embeds_complete_iff_compl_indepNum_lt hr]
  omega

end UniformIndepNum

/-! ### Cliques and De Caen's (1983) Hypergraph Turán Theorem -/

section DeCaen

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset `𝒞_s(H)` of **`s`-cliques** of an `r`-uniform hypergraph `H` on `V`: all `s`-element
subsets `C : Finset V` whose `r`-element subsets all belong to `H.edges`. -/
def cliqueFinset (s : ℕ) (H : UniformHypergraph r V) : Finset (Finset V) :=
  (univ.powersetCard s).filter (fun C ↦ ∀ e ∈ C.powersetCard r, e ∈ H.edges)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.cliqueFinset`. -/
lemma cliqueFinset_def (s : ℕ) (H : UniformHypergraph r V) :
    H.cliqueFinset s =
      (univ.powersetCard s).filter (fun C ↦ ∀ e ∈ C.powersetCard r, e ∈ H.edges) := rfl

/-- Membership characterization for `H.cliqueFinset s`. -/
@[simp, grind =]
theorem mem_cliqueFinset_iff {s : ℕ} {H : UniformHypergraph r V} {C : Finset V} :
    C ∈ H.cliqueFinset s ↔ #C = s ∧ ∀ e ∈ C.powersetCard r, e ∈ H.edges := by
  simp [cliqueFinset_def, mem_powersetCard]

/-- When `1 ≤ r`, every `(r - 1)`-subset of `V` is vacuously an `(r - 1)`-clique of `H`, so
`#(H.cliqueFinset (r - 1)) = (Fintype.card V).choose (r - 1)`. -/
@[simp]
theorem card_cliqueFinset_sub_one (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    #(H.cliqueFinset (r - 1)) = (Fintype.card V).choose (r - 1) := by
  have heq : H.cliqueFinset (r - 1) = univ.powersetCard (r - 1) := by
    ext C
    simp only [mem_cliqueFinset_iff, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, fun e ⟨heC, her⟩ ↦ ?_⟩⟩
    have hle : #e ≤ #C := card_le_card heC
    rw [her, hC] at hle
    omega
  rw [heq, card_powersetCard, card_univ]

/-- The `r`-cliques of an `r`-uniform hypergraph `H` coincide with `H.edges`. -/
@[simp]
theorem cliqueFinset_self (H : UniformHypergraph r V) :
    H.cliqueFinset r = H.edges := by
  ext C
  simp only [mem_cliqueFinset_iff]
  refine ⟨fun ⟨hC, hall⟩ ↦ hall C (mem_powersetCard.mpr ⟨Subset.rfl, hC⟩), fun hC ↦ ?_⟩
  have hcard : #C = r := H.edge_card C hC
  refine ⟨hcard, fun e he ↦ ?_⟩
  rcases mem_powersetCard.mp he with ⟨heC, hecard⟩
  have hEq : e = C := eq_of_subset_of_card_le heC (by omega)
  exact hEq ▸ hC

/-- The number of `r`-cliques of `H` equals `#H.edges`. -/
theorem card_cliqueFinset_self (H : UniformHypergraph r V) :
    #(H.cliqueFinset r) = #H.edges := by
  rw [H.cliqueFinset_self]

/-- The finset `H.cliqueFinset k` is empty if and only if `complete r (Fin k)` does not embed into
`H`. -/
theorem cliqueFinset_eq_empty_iff_not_embeds_complete {k : ℕ} (H : UniformHypergraph r V) :
    H.cliqueFinset k = ∅ ↔ ¬ (complete r (Fin k)).Embeds H := by
  rw [Finset.eq_empty_iff_forall_notMem, H.embeds_complete_iff_exists_card_eq]
  simp [mem_cliqueFinset_iff]

private lemma choose_sub_one_self {s : ℕ} (hs1 : 1 ≤ s) : s.choose (s - 1) = s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  exact Nat.choose_succ_self_right k

private lemma filter_cliqueFinset_sub_one_subset_eq {s : ℕ} (H : UniformHypergraph r V)
    {C : Finset V} (hC : C ∈ H.cliqueFinset s) :
    (H.cliqueFinset (s - 1)).filter (· ⊆ C) = C.powersetCard (s - 1) := by
  rcases mem_cliqueFinset_iff.mp hC with ⟨_, hCedges⟩
  ext B
  simp only [mem_filter, mem_cliqueFinset_iff, mem_powersetCard]
  refine ⟨fun ⟨⟨hB, _⟩, hBC⟩ ↦ ⟨hBC, hB⟩, fun ⟨hBC, hB⟩ ↦ ⟨⟨hB, fun e ⟨heB, her⟩ ↦ ?_⟩, hBC⟩⟩
  exact hCedges e (mem_powersetCard.mpr ⟨heB.trans hBC, her⟩)

private lemma sum_extDeg_cliqueFinset {s : ℕ} (hs1 : 1 ≤ s) (H : UniformHypergraph r V) :
    ∑ B ∈ H.cliqueFinset (s - 1), #((H.cliqueFinset s).filter (B ⊆ ·)) =
      s * #(H.cliqueFinset s) := by
  have h1 : ∀ B ∈ H.cliqueFinset (s - 1),
      #((H.cliqueFinset s).filter (B ⊆ ·)) =
        ∑ C ∈ H.cliqueFinset s, if B ⊆ C then 1 else 0 := fun B _ ↦ by
    rw [card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ C ∈ H.cliqueFinset s,
      (∑ B ∈ H.cliqueFinset (s - 1), if B ⊆ C then 1 else 0) = s := fun C hC ↦ by
    rw [← sum_filter, ← card_eq_sum_ones, H.filter_cliqueFinset_sub_one_subset_eq hC,
      card_powersetCard, (mem_cliqueFinset_iff.mp hC).1, choose_sub_one_self hs1]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma card_valid_vertex_extensions_eq {s : ℕ} (H : UniformHypergraph r V) {B C : Finset V}
    (hB : B ∈ H.cliqueFinset (s - 1)) (hC : C ∈ (H.cliqueFinset s).filter (B ⊆ ·)) :
    #((univ \ C).filter (fun v ↦ insert v B ∈ H.cliqueFinset s)) =
      #((H.cliqueFinset s).filter (B ⊆ ·)) - 1 := by
  have hC_mem : C ∈ H.cliqueFinset s := (mem_filter.mp hC).1
  have hBC : B ⊆ C := (mem_filter.mp hC).2
  have hBcard : #B = s - 1 := (mem_cliqueFinset_iff.mp hB).1
  have hCcard : #C = s := (mem_cliqueFinset_iff.mp hC_mem).1
  rw [← card_erase_of_mem hC]
  refine card_bij (fun v _ ↦ insert v B) ?_ ?_ ?_
  · intro v hv
    rcases mem_filter.mp hv with ⟨hvC, hins⟩
    have hvnotC : v ∉ C := (mem_sdiff.mp hvC).2
    refine mem_erase.mpr ⟨fun hEq ↦ hvnotC (hEq ▸ mem_insert_self v B),
      mem_filter.mpr ⟨hins, subset_insert v B⟩⟩
  · intro v₁ hv₁ v₂ _ hEq
    have hv₁notB : v₁ ∉ B := fun h ↦ (mem_sdiff.mp (mem_filter.mp hv₁).1).2 (hBC h)
    rcases mem_insert.mp (hEq ▸ mem_insert_self v₁ B) with h | h
    · exact h
    · exact (hv₁notB h).elim
  · intro C₂ hC₂
    rcases mem_erase.mp hC₂ with ⟨hC₂ne, hC₂f⟩
    rcases mem_filter.mp hC₂f with ⟨hC₂clq, hBC₂⟩
    have hC₂card : #C₂ = s := (mem_cliqueFinset_iff.mp hC₂clq).1
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hBCeq : B = C := eq_of_subset_of_card_le hBC (by omega)
      have hC₂eq : B = C₂ := eq_of_subset_of_card_le hBC₂ (by omega)
      exact hC₂ne (hC₂eq.symm.trans hBCeq)
    have hdiff1 : #(C₂ \ B) = 1 := by
      rw [card_sdiff_of_subset hBC₂, hC₂card, hBcard]
      omega
    obtain ⟨v, hvEq⟩ := card_eq_one.mp hdiff1
    have hv_mem : v ∈ C₂ \ B := hvEq ▸ mem_singleton_self v
    rcases mem_sdiff.mp hv_mem with ⟨_, hvnotB⟩
    have hins : insert v B = C₂ := by
      calc
        insert v B = {v} ∪ B := by ext x; simp
        _ = (C₂ \ B) ∪ B := by rw [hvEq]
        _ = C₂ := sdiff_union_of_subset hBC₂
    have hvnotC : v ∉ C := fun hvC ↦
      hC₂ne (eq_of_subset_of_card_le (hins ▸ insert_subset hvC hBC) (by omega))
    exact ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotC⟩, hins ▸ hC₂clq⟩, hins⟩

private lemma sum_extDeg_mul_pred_eq {s : ℕ} (H : UniformHypergraph r V) :
    ∑ B ∈ H.cliqueFinset (s - 1),
        #((H.cliqueFinset s).filter (B ⊆ ·)) * (#((H.cliqueFinset s).filter (B ⊆ ·)) - 1) =
      ∑ C ∈ H.cliqueFinset s, ∑ v ∈ univ \ C,
        #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s)) := by
  have hB_term : ∀ B ∈ H.cliqueFinset (s - 1),
      #((H.cliqueFinset s).filter (B ⊆ ·)) * (#((H.cliqueFinset s).filter (B ⊆ ·)) - 1) =
        ∑ C ∈ H.cliqueFinset s, ∑ v ∈ univ \ C,
          if B ⊆ C ∧ insert v B ∈ H.cliqueFinset s then 1 else 0 := fun B hB ↦ by
    calc
      #((H.cliqueFinset s).filter (B ⊆ ·)) * (#((H.cliqueFinset s).filter (B ⊆ ·)) - 1)
        = ∑ C ∈ (H.cliqueFinset s).filter (B ⊆ ·),
            (#((H.cliqueFinset s).filter (B ⊆ ·)) - 1) := by rw [sum_const, smul_eq_mul]
      _ = ∑ C ∈ (H.cliqueFinset s).filter (B ⊆ ·),
            #((univ \ C).filter (fun v ↦ insert v B ∈ H.cliqueFinset s)) :=
            sum_congr rfl fun C hC ↦ (H.card_valid_vertex_extensions_eq hB hC).symm
      _ = ∑ C ∈ H.cliqueFinset s,
            if B ⊆ C then #((univ \ C).filter (fun v ↦ insert v B ∈ H.cliqueFinset s)) else 0 :=
            sum_filter _ _
      _ = ∑ C ∈ H.cliqueFinset s, ∑ v ∈ univ \ C,
            if B ⊆ C ∧ insert v B ∈ H.cliqueFinset s then 1 else 0 := by
            refine sum_congr rfl fun C _ ↦ ?_
            split_ifs with hBC
            · rw [card_eq_sum_ones, sum_filter]
              exact sum_congr rfl fun v _ ↦ by simp [hBC]
            · simp [hBC]
  rw [sum_congr rfl hB_term, sum_comm]
  refine sum_congr rfl fun C hC ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  congr 1
  ext B
  simp only [mem_filter, ← H.filter_cliqueFinset_sub_one_subset_eq hC, and_assoc]

private lemma card_valid_subsets_le_of_notMem {s : ℕ} (H : UniformHypergraph r V)
    {C : Finset V} (hC : C ∈ H.cliqueFinset s) {v : V} (hv : v ∈ univ \ C)
    (hnot : insert v C ∉ H.cliqueFinset (s + 1)) :
    #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s)) ≤ r - 1 := by
  have hvnotC : v ∉ C := (mem_sdiff.mp hv).2
  rcases mem_cliqueFinset_iff.mp hC with ⟨hCcard, hCedges⟩
  have hins_card : #(insert v C) = s + 1 := by rw [card_insert_of_notMem hvnotC, hCcard]
  have hex : ∃ e ∈ (insert v C).powersetCard r, e ∉ H.edges := by
    by_contra hall
    push Not at hall
    exact hnot (mem_cliqueFinset_iff.mpr ⟨hins_card, hall⟩)
  obtain ⟨e, he_pow, he_not⟩ := hex
  rcases mem_powersetCard.mp he_pow with ⟨he_sub, he_card⟩
  have hve : v ∈ e := by
    by_contra hvne
    have heC : e ⊆ C := fun x hxe ↦ by
      rcases mem_insert.mp (he_sub hxe) with rfl | hxC
      · exact (hvne hxe).elim
      · exact hxC
    exact he_not (hCedges e (mem_powersetCard.mpr ⟨heC, he_card⟩))
  let f : Finset V := e.erase v
  have hfC : f ⊆ C := fun x hx ↦ by
    rcases mem_erase.mp hx with ⟨hxv, hxe⟩
    rcases mem_insert.mp (he_sub hxe) with rfl | hxC
    · exact (hxv rfl).elim
    · exact hxC
  have hfcard : #f = r - 1 := by rw [card_erase_of_mem hve, he_card]
  have hsub_img :
      (C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s) ⊆
        f.image (fun w ↦ C.erase w) := by
    intro B hB
    rcases mem_filter.mp hB with ⟨hB_pow, hBins⟩
    rcases mem_powersetCard.mp hB_pow with ⟨hBC, hBcard⟩
    have hnot_fB : ¬ f ⊆ B := fun hfB ↦ by
      have he_sub' : e ⊆ insert v B := by
        rw [← insert_erase hve]
        exact insert_subset_insert v hfB
      exact he_not ((mem_cliqueFinset_iff.mp hBins).2 e
        (mem_powersetCard.mpr ⟨he_sub', he_card⟩))
    obtain ⟨w, hwf, hwnotB⟩ := not_subset.mp hnot_fB
    have hwC : w ∈ C := hfC hwf
    have hB_sub_erase : B ⊆ C.erase w := subset_erase.mpr ⟨hBC, hwnotB⟩
    have hEq : B = C.erase w := by
      refine eq_of_subset_of_card_le hB_sub_erase ?_
      rw [card_erase_of_mem hwC, hCcard, hBcard]
    exact mem_image.mpr ⟨w, hwf, hEq.symm⟩
  calc
    #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s))
      ≤ #(f.image (fun w ↦ C.erase w)) := card_le_card hsub_img
    _ ≤ #f := card_image_le
    _ = r - 1 := hfcard

private lemma sum_valid_clique_extensions_eq {s : ℕ} (H : UniformHypergraph r V) :
    ∑ C ∈ H.cliqueFinset s, #((univ \ C).filter (fun v ↦ insert v C ∈ H.cliqueFinset (s + 1))) =
      (s + 1) * #(H.cliqueFinset (s + 1)) := by
  have h1 : ∀ C ∈ H.cliqueFinset s,
      #((univ \ C).filter (fun v ↦ insert v C ∈ H.cliqueFinset (s + 1))) =
        ∑ K ∈ H.cliqueFinset (s + 1), if C ⊆ K then 1 else 0 := fun C hC ↦ by
    have hCcard : #C = s := (mem_cliqueFinset_iff.mp hC).1
    rw [← sum_filter, ← card_eq_sum_ones]
    refine card_bij (fun v _ ↦ insert v C) ?_ ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2, subset_insert v C⟩
    · intro v₁ hv₁ v₂ _ hEq
      have hv₁notC : v₁ ∉ C := (mem_sdiff.mp (mem_filter.mp hv₁).1).2
      rcases mem_insert.mp (hEq ▸ mem_insert_self v₁ C) with h | h
      · exact h
      · exact (hv₁notC h).elim
    · intro K hK
      rcases mem_filter.mp hK with ⟨hKclq, hCK⟩
      have hKcard : #K = s + 1 := (mem_cliqueFinset_iff.mp hKclq).1
      have hdiff1 : #(K \ C) = 1 := by
        rw [card_sdiff_of_subset hCK, hKcard, hCcard]
        omega
      obtain ⟨v, hvEq⟩ := card_eq_one.mp hdiff1
      have hv_mem : v ∈ K \ C := hvEq ▸ mem_singleton_self v
      rcases mem_sdiff.mp hv_mem with ⟨_, hvnotC⟩
      have hins : insert v C = K := by
        calc
          insert v C = {v} ∪ C := by ext x; simp
          _ = (K \ C) ∪ C := by rw [hvEq]
          _ = K := sdiff_union_of_subset hCK
      exact ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotC⟩, hins ▸ hKclq⟩, hins⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ K ∈ H.cliqueFinset (s + 1),
      (∑ C ∈ H.cliqueFinset s, if C ⊆ K then 1 else 0) = s + 1 := fun K hK ↦ by
    have heq := H.filter_cliqueFinset_sub_one_subset_eq (s := s + 1) hK
    simp only [Nat.add_sub_cancel] at heq
    rw [← sum_filter, ← card_eq_sum_ones, heq, card_powersetCard,
      (mem_cliqueFinset_iff.mp hK).1, Nat.choose_succ_self_right]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma sq_mul_sq_card_cliqueFinset_le_nat {s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (H : UniformHypergraph r V) :
    s ^ 2 * #(H.cliqueFinset s) ^ 2 ≤
      #(H.cliqueFinset (s - 1)) *
        ((s + (r - 1) * (Fintype.card V - s)) * #(H.cliqueFinset s) +
          (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1))) := by
  let d : Finset V → ℕ := fun B ↦ #((H.cliqueFinset s).filter (B ⊆ ·))
  have hs1 : 1 ≤ s := by omega
  have hsum_d : ∑ B ∈ H.cliqueFinset (s - 1), d B = s * #(H.cliqueFinset s) :=
    H.sum_extDeg_cliqueFinset hs1
  have hsq_split : ∀ m : ℕ, m ^ 2 = m + m * (m - 1) := fun m ↦ by
    rcases m with _ | m
    · simp
    · simp [sq, Nat.succ_mul, Nat.mul_succ]
      omega
  have hsum_sq : ∑ B ∈ H.cliqueFinset (s - 1), d B ^ 2 =
      s * #(H.cliqueFinset s) + ∑ B ∈ H.cliqueFinset (s - 1), d B * (d B - 1) := by
    simp_rw [hsq_split]
    rw [sum_add_distrib, hsum_d]
  have hpair_bound : ∀ C ∈ H.cliqueFinset s, ∀ v ∈ univ \ C,
      #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s)) ≤
        (r - 1) + if insert v C ∈ H.cliqueFinset (s + 1) then s + 1 - r else 0 := by
    intro C hC v hv
    split_ifs with hins
    · calc
        #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s))
          ≤ #(C.powersetCard (s - 1)) := card_filter_le _ _
        _ = s := by rw [card_powersetCard, (mem_cliqueFinset_iff.mp hC).1, choose_sub_one_self hs1]
        _ = (r - 1) + (s + 1 - r) := by omega
    · rw [add_zero]
      exact H.card_valid_subsets_le_of_notMem hC hv hins
  have hsum_pred_le : ∑ B ∈ H.cliqueFinset (s - 1), d B * (d B - 1) ≤
      (r - 1) * (Fintype.card V - s) * #(H.cliqueFinset s) +
        (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1)) := by
    rw [H.sum_extDeg_mul_pred_eq]
    calc
      ∑ C ∈ H.cliqueFinset s, ∑ v ∈ univ \ C,
          #((C.powersetCard (s - 1)).filter (fun B ↦ insert v B ∈ H.cliqueFinset s))
        ≤ ∑ C ∈ H.cliqueFinset s, ∑ v ∈ univ \ C,
            ((r - 1) + if insert v C ∈ H.cliqueFinset (s + 1) then s + 1 - r else 0) :=
          sum_le_sum fun C hC ↦ sum_le_sum fun v hv ↦ hpair_bound C hC v hv
      _ = (∑ C ∈ H.cliqueFinset s, ∑ _v ∈ univ \ C, (r - 1)) +
            ∑ C ∈ H.cliqueFinset s,
              ∑ v ∈ univ \ C,
                (if insert v C ∈ H.cliqueFinset (s + 1) then s + 1 - r else 0) := by
          simp_rw [sum_add_distrib]
      _ = (r - 1) * (Fintype.card V - s) * #(H.cliqueFinset s) +
            (s + 1 - r) *
              ∑ C ∈ H.cliqueFinset s,
                #((univ \ C).filter (fun v ↦ insert v C ∈ H.cliqueFinset (s + 1))) := by
          congr 1
          · have hconst : ∀ C ∈ H.cliqueFinset s,
                (∑ _v ∈ univ \ C, (r - 1)) = (Fintype.card V - s) * (r - 1) := fun C hC ↦ by
              rw [sum_const, card_sdiff_of_subset (subset_univ C), card_univ,
                (mem_cliqueFinset_iff.mp hC).1, smul_eq_mul]
            rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
            ring
          · rw [mul_sum]
            refine sum_congr rfl fun C _ ↦ ?_
            rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      _ = (r - 1) * (Fintype.card V - s) * #(H.cliqueFinset s) +
            (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1)) := by
          rw [H.sum_valid_clique_extensions_eq]
          ring
  calc
    s ^ 2 * #(H.cliqueFinset s) ^ 2
      = (s * #(H.cliqueFinset s)) ^ 2 := by ring
    _ = (∑ B ∈ H.cliqueFinset (s - 1), d B) ^ 2 := by rw [hsum_d]
    _ ≤ #(H.cliqueFinset (s - 1)) * ∑ B ∈ H.cliqueFinset (s - 1), d B ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ #(H.cliqueFinset (s - 1)) *
          (s * #(H.cliqueFinset s) +
            ((r - 1) * (Fintype.card V - s) * #(H.cliqueFinset s) +
              (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1)))) := by
        rw [hsum_sq]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum_pred_le _)
    _ = #(H.cliqueFinset (s - 1)) *
          ((s + (r - 1) * (Fintype.card V - s)) * #(H.cliqueFinset s) +
            (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1))) := by
        ring

/-- **De Caen's double-counting Cauchy–Schwarz clique recurrence.** For `2 ≤ r`, `r ≤ s`, and
`s ≤ Fintype.card V`, writing `N_m := (#(H.cliqueFinset m) : ℝ)`, one has
`s ^ 2 * N_s ^ 2 ≤ N_{s - 1} * ((s + (r - 1) * (n - s)) * N_s + (s - r + 1) * (s + 1) * N_{s + 1})`.
-/
theorem sq_mul_sq_card_cliqueFinset_le {s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hsn : s ≤ Fintype.card V) (H : UniformHypergraph r V) :
    (s : ℝ) ^ 2 * (#(H.cliqueFinset s) : ℝ) ^ 2 ≤
      (#(H.cliqueFinset (s - 1)) : ℝ) *
        (((s : ℝ) + ((r : ℝ) - 1) * ((Fintype.card V : ℝ) - s)) * (#(H.cliqueFinset s) : ℝ) +
          ((s : ℝ) - r + 1) * ((s : ℝ) + 1) * (#(H.cliqueFinset (s + 1)) : ℝ)) := by
  have hnat : ((s ^ 2 * #(H.cliqueFinset s) ^ 2 : ℕ) : ℝ) ≤
      ((#(H.cliqueFinset (s - 1)) *
        ((s + (r - 1) * (Fintype.card V - s)) * #(H.cliqueFinset s) +
          (s + 1 - r) * (s + 1) * #(H.cliqueFinset (s + 1))) : ℕ) : ℝ) :=
    by exact_mod_cast H.sq_mul_sq_card_cliqueFinset_le_nat hr hrs
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  have hns : ((Fintype.card V - s : ℕ) : ℝ) = (Fintype.card V : ℝ) - s := Nat.cast_sub hsn
  have hsr : ((s + 1 - r : ℕ) : ℝ) = (s : ℝ) - r + 1 := by
    rw [Nat.cast_sub (show r ≤ s + 1 by omega), Nat.cast_add, Nat.cast_one]
    ring
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hr1, hns, hsr] using hnat

private noncomputable def deCaenStepBound (n r k m : ℕ) : ℝ :=
  ((n : ℝ) - m + 1) -
    ((n : ℝ) - k + 1) * (((m - 1).choose (r - 1) : ℝ) / ((k - 1).choose (r - 1) : ℝ))

private lemma deCaenStepBound_nonneg {n r k m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hmk : m ≤ k)
    (hkn : k ≤ n) : 0 ≤ deCaenStepBound n r k m := by
  unfold deCaenStepBound
  have hdiv_le : ((m - 1).choose (r - 1) : ℝ) / ((k - 1).choose (r - 1) : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Nat.choose_mono (r - 1) (show m - 1 ≤ k - 1 by omega)
  have hnk : 0 ≤ (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hmul : ((n : ℝ) - k + 1) * (((m - 1).choose (r - 1) : ℝ) / ((k - 1).choose (r - 1) : ℝ)) ≤
      ((n : ℝ) - k + 1) * 1 := mul_le_mul_of_nonneg_left hdiv_le hnk
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  linarith

private lemma sub_mul_choose_eq_mul_choose_pred {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (s - r + 1) * s.choose (r - 1) = s * (s - 1).choose (r - 1) := by
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < (r - 1).factorial * (s - r).factorial by positivity) ?_
  calc
    (s - r + 1) * s.choose (r - 1) * ((r - 1).factorial * (s - r).factorial)
      = s.choose (r - 1) * (r - 1).factorial * ((s - r + 1) * (s - r).factorial) := by ring
    _ = s.choose (r - 1) * (r - 1).factorial * (s - (r - 1)).factorial := by
          rw [show s - r + 1 = (s - r) + 1 by omega, ← Nat.factorial_succ,
            show (s - r) + 1 = s - (r - 1) by omega]
    _ = s.factorial := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ s by omega)
    _ = s * (s - 1).factorial := (Nat.mul_factorial_pred (show s ≠ 0 by omega)).symm
    _ = s * ((s - 1).choose (r - 1) * (r - 1).factorial * ((s - 1) - (r - 1)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ s - 1 by omega)]
    _ = s * (s - 1).choose (r - 1) * ((r - 1).factorial * (s - r).factorial) := by
          rw [show (s - 1) - (r - 1) = s - r by omega]; ring

private lemma deCaenStepBound_recurrence (n : ℕ) {r k s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (s : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - s) +
        ((s : ℝ) - r + 1) * deCaenStepBound n r k (s + 1) =
      (s : ℝ) * deCaenStepBound n r k s := by
  unfold deCaenStepBound
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hchoose : (((s : ℝ) - r + 1) * (s.choose (r - 1) : ℝ)) =
      (s : ℝ) * ((s - 1).choose (r - 1) : ℝ) := by
    have hnat : (((s - r + 1) * s.choose (r - 1) : ℕ) : ℝ) =
        ((s * (s - 1).choose (r - 1) : ℕ) : ℝ) :=
      by exact_mod_cast sub_mul_choose_eq_mul_choose_pred hr hrs
    have hsr : ((s - r + 1 : ℕ) : ℝ) = (s : ℝ) - r + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_one]
    simpa only [Nat.cast_mul, hsr] using hnat
  calc
    (s : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - s) +
        ((s : ℝ) - r + 1) *
          (((n : ℝ) - ((s : ℝ) + 1) + 1) -
            ((n : ℝ) - k + 1) * ((s.choose (r - 1) : ℝ) / ((k - 1).choose (r - 1) : ℝ)))
      = (s : ℝ) * ((n : ℝ) - s + 1) -
          ((n : ℝ) - k + 1) *
            ((((s : ℝ) - r + 1) * (s.choose (r - 1) : ℝ)) / ((k - 1).choose (r - 1) : ℝ)) := by
          ring
    _ = (s : ℝ) * ((n : ℝ) - s + 1) -
          ((n : ℝ) - k + 1) *
            (((s : ℝ) * ((s - 1).choose (r - 1) : ℝ)) / ((k - 1).choose (r - 1) : ℝ)) := by
          rw [hchoose]
    _ = (s : ℝ) *
          (((n : ℝ) - s + 1) -
            ((n : ℝ) - k + 1) * (((s - 1).choose (r - 1) : ℝ) / ((k - 1).choose (r - 1) : ℝ))) := by
          ring

private lemma mul_card_cliqueFinset_le_deCaenStepBound {k : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hkn : k ≤ Fintype.card V) (H : UniformHypergraph r V)
    (hfree : ¬ (complete r (Fin k)).Embeds H) :
    ∀ t : ℕ, t ≤ k - r →
      ((k - t : ℕ) : ℝ) * (#(H.cliqueFinset (k - t)) : ℝ) ≤
        deCaenStepBound (Fintype.card V) r k (k - t) *
          (#(H.cliqueFinset (k - t - 1)) : ℝ) := by
  intro t ht
  induction t with
  | zero =>
    have hk0 : #(H.cliqueFinset k) = 0 :=
      Finset.card_eq_zero.mpr ((H.cliqueFinset_eq_empty_iff_not_embeds_complete).mpr hfree)
    have hQ0 : deCaenStepBound (Fintype.card V) r k k = 0 := by
      unfold deCaenStepBound
      have hpos : ((k - 1).choose (r - 1) : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.choose_pos (show r - 1 ≤ k - 1 by omega)).ne'
      rw [div_self hpos, mul_one, sub_self]
    simp [hk0, hQ0]
  | succ t ih =>
    let s := k - (t + 1)
    have hrs : r ≤ s := by omega
    have hsk : s + 1 = k - t := by omega
    have hsn : s ≤ Fintype.card V := by omega
    have hih := ih (by omega)
    rw [← hsk] at hih
    change (s : ℝ) * (#(H.cliqueFinset s) : ℝ) ≤
      deCaenStepBound (Fintype.card V) r k s * (#(H.cliqueFinset (s - 1)) : ℝ)
    rcases Nat.eq_zero_or_pos #(H.cliqueFinset s) with hNs0 | hNs_pos
    · rw [hNs0, Nat.cast_zero, mul_zero]
      exact mul_nonneg (deCaenStepBound_nonneg (by omega) hrs (by omega) hkn) (by positivity)
    · have hrec := H.sq_mul_sq_card_cliqueFinset_le hr hrs hsn
      have hsr_nonneg : 0 ≤ (s : ℝ) - r + 1 := by
        have : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
        linarith
      have hstep1 : ((s : ℝ) - r + 1) * ((s : ℝ) + 1) * (#(H.cliqueFinset (s + 1)) : ℝ) ≤
          ((s : ℝ) - r + 1) *
            (deCaenStepBound (Fintype.card V) r k (s + 1) * (#(H.cliqueFinset s) : ℝ)) := by
        have hih' : ((s : ℝ) + 1) * (#(H.cliqueFinset (s + 1)) : ℝ) ≤
            deCaenStepBound (Fintype.card V) r k (s + 1) * (#(H.cliqueFinset s) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hih
        calc
          ((s : ℝ) - r + 1) * ((s : ℝ) + 1) * (#(H.cliqueFinset (s + 1)) : ℝ)
            = ((s : ℝ) - r + 1) * (((s : ℝ) + 1) * (#(H.cliqueFinset (s + 1)) : ℝ)) := by ring
          _ ≤ ((s : ℝ) - r + 1) *
                (deCaenStepBound (Fintype.card V) r k (s + 1) * (#(H.cliqueFinset s) : ℝ)) :=
              mul_le_mul_of_nonneg_left hih' hsr_nonneg
      have hcomb :
          (s : ℝ) ^ 2 * (#(H.cliqueFinset s) : ℝ) ^ 2 ≤
            ((s : ℝ) * (#(H.cliqueFinset s) : ℝ)) *
              (deCaenStepBound (Fintype.card V) r k s * (#(H.cliqueFinset (s - 1)) : ℝ)) := by
        calc
          (s : ℝ) ^ 2 * (#(H.cliqueFinset s) : ℝ) ^ 2
            ≤ (#(H.cliqueFinset (s - 1)) : ℝ) *
                (((s : ℝ) + ((r : ℝ) - 1) * ((Fintype.card V : ℝ) - s)) *
                    (#(H.cliqueFinset s) : ℝ) +
                  ((s : ℝ) - r + 1) *
                    (deCaenStepBound (Fintype.card V) r k (s + 1) *
                      (#(H.cliqueFinset s) : ℝ))) :=
              hrec.trans (mul_le_mul_of_nonneg_left (add_le_add_right hstep1 _) (by positivity))
          _ = (#(H.cliqueFinset (s - 1)) : ℝ) *
                (((s : ℝ) + ((r : ℝ) - 1) * ((Fintype.card V : ℝ) - s) +
                    ((s : ℝ) - r + 1) * deCaenStepBound (Fintype.card V) r k (s + 1)) *
                  (#(H.cliqueFinset s) : ℝ)) := by ring
          _ = (#(H.cliqueFinset (s - 1)) : ℝ) *
                (((s : ℝ) * deCaenStepBound (Fintype.card V) r k s) *
                  (#(H.cliqueFinset s) : ℝ)) := by
              rw [deCaenStepBound_recurrence (Fintype.card V) (by omega) hrs]
          _ = ((s : ℝ) * (#(H.cliqueFinset s) : ℝ)) *
                (deCaenStepBound (Fintype.card V) r k s * (#(H.cliqueFinset (s - 1)) : ℝ)) := by
              ring
      have hsNs_pos : 0 < (s : ℝ) * (#(H.cliqueFinset s) : ℝ) := by
        have hs_pos : 0 < s := by omega
        positivity
      refine le_of_mul_le_mul_left ?_ hsNs_pos
      calc
        ((s : ℝ) * (#(H.cliqueFinset s) : ℝ)) * ((s : ℝ) * (#(H.cliqueFinset s) : ℝ))
          = (s : ℝ) ^ 2 * (#(H.cliqueFinset s) : ℝ) ^ 2 := by ring
        _ ≤ ((s : ℝ) * (#(H.cliqueFinset s) : ℝ)) *
              (deCaenStepBound (Fintype.card V) r k s * (#(H.cliqueFinset (s - 1)) : ℝ)) := hcomb

private lemma mul_choose_eq_sub_add_one_mul_choose_pred {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    r * n.choose r = (n - r + 1) * n.choose (r - 1) := by
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < (r - 1).factorial * (n - r).factorial by positivity) ?_
  calc
    r * n.choose r * ((r - 1).factorial * (n - r).factorial)
      = n.choose r * (r * (r - 1).factorial) * (n - r).factorial := by ring
    _ = n.choose r * r.factorial * (n - r).factorial := by
          rw [Nat.mul_factorial_pred (show r ≠ 0 by omega)]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hrn
    _ = n.choose (r - 1) * (r - 1).factorial * (n - (r - 1)).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ n by omega)).symm
    _ = n.choose (r - 1) * (r - 1).factorial * ((n - r + 1) * (n - r).factorial) := by
          rw [show n - (r - 1) = (n - r) + 1 by omega, Nat.factorial_succ]
    _ = (n - r + 1) * n.choose (r - 1) * ((r - 1).factorial * (n - r).factorial) := by ring

/-- **De Caen's (1983) hypergraph edge-count bound.** For `2 ≤ r < k ≤ Fintype.card V`, if
`complete r (Fin k)` does not embed into `H : UniformHypergraph r V`, then
`(#H.edges : ℝ) ≤
  (1 - ((|V| - k + 1) / (|V| - r + 1)) * (1 / (k - 1).choose (r - 1))) * |V|.choose r`. -/
theorem card_edges_le_deCaen {k : ℕ} (hr : 2 ≤ r) (hrk : r < k) (hkn : k ≤ Fintype.card V)
    (H : UniformHypergraph r V) (hfree : ¬ (complete r (Fin k)).Embeds H) :
    (#H.edges : ℝ) ≤
      (1 - ((Fintype.card V - k + 1 : ℝ) / (Fintype.card V - r + 1 : ℝ)) *
        (1 / ((k - 1).choose (r - 1) : ℝ))) * ((Fintype.card V).choose r : ℝ) := by
  let n := Fintype.card V
  have hstep := H.mul_card_cliqueFinset_le_deCaenStepBound hr hrk hkn hfree (k - r) le_rfl
  have hkr : k - (k - r) = r := by omega
  rw [hkr, H.card_cliqueFinset_self, H.card_cliqueFinset_sub_one (by omega)] at hstep
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hnr_pos : (0 : ℝ) < (n - r + 1 : ℝ) := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrk.le.trans hkn
    linarith
  have hchoose_id : (r : ℝ) * (n.choose r : ℝ) = (n - r + 1 : ℝ) * (n.choose (r - 1) : ℝ) := by
    have hnat : ((r * n.choose r : ℕ) : ℝ) = (((n - r + 1) * n.choose (r - 1) : ℕ) : ℝ) :=
      by exact_mod_cast mul_choose_eq_sub_add_one_mul_choose_pred (by omega) (hrk.le.trans hkn)
    have hsub : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - r + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (hrk.le.trans hkn), Nat.cast_one]
    simpa only [Nat.cast_mul, hsub] using hnat
  refine le_of_mul_le_mul_left ?_ hr_pos
  calc
    (r : ℝ) * (#H.edges : ℝ)
      ≤ deCaenStepBound n r k r * (n.choose (r - 1) : ℝ) := hstep
    _ = (1 - ((n - k + 1 : ℝ) / (n - r + 1 : ℝ)) * (1 / ((k - 1).choose (r - 1) : ℝ))) *
          ((n - r + 1 : ℝ) * (n.choose (r - 1) : ℝ)) := by
        unfold deCaenStepBound
        rw [Nat.choose_self, Nat.cast_one]
        field_simp [hnr_pos.ne']
    _ = (r : ℝ) *
          ((1 - ((n - k + 1 : ℝ) / (n - r + 1 : ℝ)) * (1 / ((k - 1).choose (r - 1) : ℝ))) *
            (n.choose r : ℝ)) := by
        rw [← hchoose_id]
        ring

/-- **De Caen's (1983) Turán-number upper bound.** For `2 ≤ r < k ≤ n`,
`singleTuranNumber (complete r (Fin k)) n ≤
  (1 - ((n - k + 1) / (n - r + 1)) * (1 / (k - 1).choose (r - 1))) * n.choose r`. -/
theorem singleTuranNumber_complete_le_deCaen {r k n : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    (hkn : k ≤ n) :
    (singleTuranNumber (complete r (Fin k)) n : ℝ) ≤
      (1 - ((n - k + 1 : ℝ) / (n - r + 1 : ℝ)) *
        (1 / ((k - 1).choose (r - 1) : ℝ))) * (n.choose r : ℝ) := by
  have hnot_empty : ¬ (complete r (Fin k)).Embeds (empty r (Fin n)) := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hpos : 0 < #(complete r (Fin k)).edges := by
      rw [card_edges_complete, Fintype.card_fin]
      exact Nat.choose_pos hrk.le
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    have hmem := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
    simp at hmem
  obtain ⟨H, hHfree, hHcard⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  have hbound := H.card_edges_le_deCaen hr hrk (by simpa using hkn) hHfree
  simpa [hHcard, Fintype.card_fin] using hbound

/-- **De Caen's (1983) Turán-density upper bound.** For `2 ≤ r < k`,
`singleTuranDensity (complete r (Fin k)) ≤ 1 - 1 / ((k - 1).choose (r - 1) : ℝ)`. -/
theorem singleTuranDensity_complete_le_one_sub_inv_choose {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) :
    singleTuranDensity (complete r (Fin k)) ≤ 1 - 1 / ((k - 1).choose (r - 1) : ℝ) := by
  have hlim_ratio :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) - k + 1) / ((n : ℝ) - r + 1)) atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) - r + 1) atTop atTop := by
      simpa [sub_eq_add_neg, add_assoc] using
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(r : ℝ) + 1))
    have hsub0 : Tendsto (fun n : ℕ ↦ 1 - ((k : ℝ) - r) / ((n : ℝ) - r + 1))
        atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    rw [sub_zero] at hsub0
    refine hsub0.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) - r + 1 := by
      have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hpos.ne']
    ring
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦
          1 - (((n : ℝ) - k + 1) / ((n : ℝ) - r + 1)) * (1 / ((k - 1).choose (r - 1) : ℝ)))
        atTop (nhds (1 - 1 / ((k - 1).choose (r - 1) : ℝ))) := by
    simpa only [one_mul] using
      tendsto_const_nhds.sub (hlim_ratio.mul (tendsto_const_nhds (x := 1 / _)))
  refine le_of_tendsto_of_tendsto (tendsto_singleTuranNumber_div_choose (complete r (Fin k)))
    hlim_rhs ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hrn : r ≤ n := hrk.le.trans hn
  have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  rw [div_le_iff₀ hchoose_pos]
  exact singleTuranNumber_complete_le_deCaen hr hrk hn

end DeCaen

/-! ### Sharp Six-Vertex Tetrahedral Benchmark `ex(6, K_4^{(3)}) = 14` -/

section SixFourThreeBenchmark

private def pairCoverSix : UniformHypergraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 4, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}
  edge_card := by decide

private lemma card_edges_pairCoverSix : #pairCoverSix.edges = 6 := by decide

private lemma forall_powersetCard_four_exists_subset_pairCoverSix :
    ∀ s ∈ (univ : Finset (Fin 6)).powersetCard 4, ∃ e ∈ pairCoverSix.edges, e ⊆ s := by
  decide

private lemma fourteen_le_singleTuranNumber_three_four_six :
    14 ≤ singleTuranNumber (complete 3 (Fin 4)) 6 := by
  have hfree : ¬ (complete 3 (Fin 4)).Embeds pairCoverSix.compl := by
    rw [pairCoverSix.compl.not_embeds_complete_iff_forall_card_eq_exists_subset_compl, compl_compl]
    intro s hs
    exact forall_powersetCard_four_exists_subset_pairCoverSix s
      (mem_powersetCard.mpr ⟨subset_univ s, hs⟩)
  have hcard : #pairCoverSix.compl.edges = 14 := by
    rw [pairCoverSix.card_edges_compl, card_edges_pairCoverSix]
    decide
  exact hcard ▸ card_edges_le_singleTuranNumber hfree

private lemma singleTuranNumber_three_four_six_le_fourteen :
    singleTuranNumber (complete 3 (Fin 4)) 6 ≤ 14 := by
  have hnot_empty : ¬ (complete 3 (Fin 4)).Embeds (empty 3 (Fin 6)) := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hmem := (isHom_iff.mp (isEmbed_iff.mp hf).2) {0, 1, 2}
      (mem_edges_complete.mpr (by decide))
    simp at hmem
  obtain ⟨H, hHfree, hHcard⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  rw [← hHcard]
  by_contra hgt
  have h15 : 15 ≤ #H.edges := by omega
  have hcompl_le : #H.compl.edges ≤ 5 := by
    have hadd := H.card_edges_add_card_edges_compl
    have h20 : (Fintype.card (Fin 6)).choose 3 = 20 := by decide
    omega
  let F : Finset (Finset (Fin 6)) := H.compl.edges.image (univ \ ·)
  have hF_le : #F ≤ 5 := card_image_le.trans hcompl_le
  have hF_card3 : ∀ t ∈ F, #t = 3 := by
    intro t ht
    rcases mem_image.mp ht with ⟨e, he, rfl⟩
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin,
      (mem_compl_edges_iff.mp he).1]
  have hsum_deg : ∑ v : Fin 6, #(F.filter (v ∈ ·)) = 3 * #F := by
    have h1 : ∀ v : Fin 6, #(F.filter (v ∈ ·)) = ∑ t ∈ F, if v ∈ t then 1 else 0 := fun _ ↦ by
      rw [card_eq_sum_ones, sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    have h2 : ∀ t ∈ F, (∑ v : Fin 6, if v ∈ t then 1 else 0) = 3 := fun t ht ↦ by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hF_card3 t ht]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hex_v : ∃ v : Fin 6, #(F.filter (v ∈ ·)) ≤ 2 := by
    by_contra hall
    push Not at hall
    have h18 : 18 ≤ ∑ v : Fin 6, #(F.filter (v ∈ ·)) := by
      calc
        18 = ∑ _v : Fin 6, 3 := by decide
        _ ≤ ∑ v : Fin 6, #(F.filter (v ∈ ·)) := sum_le_sum fun v _ ↦ hall v
    omega
  obtain ⟨v, hv_deg⟩ := hex_v
  let Fv : Finset (Finset (Fin 6)) := F.filter (v ∈ ·)
  have hFv_le : #Fv ≤ 2 := hv_deg
  let U : Finset (Fin 6) := Fv.biUnion (·.erase v)
  have hU_sub : U ⊆ univ.erase v :=
    biUnion_subset.mpr fun t _ ↦ erase_subset_erase v (subset_univ t)
  have hU_le : #U ≤ 4 := by
    calc
      #U ≤ ∑ t ∈ Fv, #(t.erase v) := card_biUnion_le
      _ = ∑ _t ∈ Fv, 2 := by
          refine sum_congr rfl fun t ht ↦ ?_
          rcases mem_filter.mp ht with ⟨htF, hvt⟩
          rw [card_erase_of_mem hvt, hF_card3 t htF]
      _ = 2 * #Fv := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 := by omega
  have herase_card : #(univ.erase v) = 5 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hdiff_pos : 0 < #(univ.erase v \ U) := by
    rw [card_sdiff_of_subset hU_sub]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
  rcases mem_sdiff.mp hw with ⟨hw_er, hwnotU⟩
  have hwv : w ≠ v := (mem_erase.mp hw_er).1
  let s : Finset (Fin 6) := univ \ {v, w}
  have hs4 : #s = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hwv.symm]
  obtain ⟨e, he_compl, he_sub⟩ :=
    (H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl.mp hHfree) s hs4
  have hvw_sub : ({v, w} : Finset (Fin 6)) ⊆ univ \ e := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ x, fun hxe ↦ ?_⟩
    exact (mem_sdiff.mp (he_sub hxe)).2 hx
  have htF : univ \ e ∈ F := mem_image_of_mem _ he_compl
  have hvt : v ∈ univ \ e := hvw_sub (by simp)
  have hwt : w ∈ (univ \ e).erase v := mem_erase.mpr ⟨hwv, hvw_sub (by simp)⟩
  exact hwnotU (mem_biUnion.mpr ⟨univ \ e, mem_filter.mpr ⟨htF, hvt⟩, hwt⟩)

/-- **Turán's `(6, 4, 3)` benchmark.** The `3`-uniform Turán number of `complete 3 (Fin 4)` on `6`
vertices is `14` (one less than de Caen's general bound `15`). -/
theorem singleTuranNumber_complete_three_four_six :
    singleTuranNumber (complete 3 (Fin 4)) 6 = 14 :=
  le_antisymm singleTuranNumber_three_four_six_le_fourteen
    fourteen_le_singleTuranNumber_three_four_six

end SixFourThreeBenchmark

end TauCeti.UniformHypergraph
