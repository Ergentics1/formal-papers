module

public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Graph Domination, Domination Polynomials, and Topological Indices

Reusable Layer-3 foundations for graph domination, domination counts and polynomials, and the
Hosoya and Merrifield–Simmons indices on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Neighborhoods**: `SimpleGraph.closedNeighborSet`, `SimpleGraph.closedNeighborFinset`,
  `SimpleGraph.setNeighborSet`, `SimpleGraph.setClosedNeighborSet`,
  `SimpleGraph.finsetNeighborFinset`, `SimpleGraph.finsetClosedNeighborFinset`,
  `SimpleGraph.setClosedNeighborSet_eq_biUnion_closedNeighborSet`,
  `SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset`.
- **Domination** (building on `SimpleGraph.IsDominatingSet`, `SimpleGraph.isDominatingSet_iff`,
  `SimpleGraph.isDominatingSet_univ`, and `SimpleGraph.IsDominatingSet.mono` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`):
  `SimpleGraph.isDominatingSet_empty_iff`,
  `SimpleGraph.isDominatingSet_iff_setClosedNeighborSet_eq_univ`,
  `SimpleGraph.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ`,
  `SimpleGraph.IsDominatingSet.of_le`, `SimpleGraph.Iso.isDominatingSet_image_iff`,
  `SimpleGraph.exists_isDominatingSet_nontrivial`,
  `SimpleGraph.exists_not_isDominatingSet_nontrivial`, `SimpleGraph.dominationNumber`,
  `SimpleGraph.exists_isDominatingSet_card_eq_dominationNumber`,
  `SimpleGraph.dominationNumber_le_of_isDominatingSet`, `SimpleGraph.dominationNumber_le_card`,
  `SimpleGraph.one_le_dominationNumber_of_nonempty`, `SimpleGraph.dominationNumber_eq_zero_iff`,
  `SimpleGraph.Iso.dominationNumber_eq`.
- **Domination polynomial**: `SimpleGraph.dominatingFinsets`, `SimpleGraph.dominatingSetsOfCard`,
  `SimpleGraph.dominationCount`, `SimpleGraph.dominationPolynomial`,
  `SimpleGraph.dominationPolynomial_eq_sum_range`,
  `SimpleGraph.dominationPolynomial_eq_sum_dominatingFinsets`,
  `SimpleGraph.coeff_dominationPolynomial`, `SimpleGraph.eval_one_dominationPolynomial`,
  `SimpleGraph.dominationPolynomial_of_isEmpty`, `SimpleGraph.dominationPolynomial_of_unique`,
  `SimpleGraph.dominationPolynomial_bot_unit`, `SimpleGraph.Iso.dominatingFinsetsEquiv`,
  `SimpleGraph.Iso.dominatingSetsOfCardEquiv`, `SimpleGraph.Iso.dominationCount_eq`,
  `SimpleGraph.Iso.dominationPolynomial_eq`.
- **Topological indices**: `SimpleGraph.IsMatchingSet`,
  `SimpleGraph.exists_isMatchingSet_nontrivial`, `SimpleGraph.exists_not_isMatchingSet_nontrivial`,
  `SimpleGraph.matchingFinsets`, `SimpleGraph.hosoyaIndex`,
  `SimpleGraph.matchingGeneratingPolynomial`, `SimpleGraph.eval_one_matchingGeneratingPolynomial`,
  `SimpleGraph.Iso.hosoyaIndex_eq`, `SimpleGraph.indepFinsets`,
  `SimpleGraph.merrifieldSimmonsIndex`, `SimpleGraph.independencePolynomial`,
  `SimpleGraph.merrifieldSimmonsIndex_eq_sum_indepSetCount`,
  `SimpleGraph.independencePolynomial_eq_sum_indepSetCount`,
  `SimpleGraph.eval_one_independencePolynomial`, `SimpleGraph.Iso.merrifieldSimmonsIndex_eq`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Open and Closed Neighborhoods -/

section Neighborhoods

variable {V W : Type*}

/-- The closed neighborhood $N[v] = N(v) \cup \{v\}$ of a vertex `v` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V := insert v (G.neighborSet v)

lemma closedNeighborSet_def (G : SimpleGraph V) (v : V) :
    G.closedNeighborSet v = insert v (G.neighborSet v) := rfl

@[simp, grind =]
lemma mem_closedNeighborSet (G : SimpleGraph V) (v w : V) :
    w ∈ G.closedNeighborSet v ↔ w = v ∨ G.Adj v w := Iff.rfl

lemma self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) : v ∈ G.closedNeighborSet v := by simp

lemma neighborSet_subset_closedNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ G.closedNeighborSet v := fun _ h ↦ Or.inr h

lemma closedNeighborSet_eq_neighborSet_union_singleton (G : SimpleGraph V) (v : V) :
    G.closedNeighborSet v = G.neighborSet v ∪ {v} := by ext; simp

@[simp]
lemma closedNeighborSet_bot (v : V) : (⊥ : SimpleGraph V).closedNeighborSet v = {v} := by ext; simp

@[simp]
lemma closedNeighborSet_top (v : V) : (⊤ : SimpleGraph V).closedNeighborSet v = Set.univ := by
  ext w; by_cases h : w = v <;> simp [h, Ne.symm]

@[gcongr]
lemma closedNeighborSet_mono {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    G.closedNeighborSet v ⊆ H.closedNeighborSet v := fun _ hw ↦ hw.imp id fun hadj ↦ h hadj

lemma Iso.image_closedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e '' G.closedNeighborSet v = H.closedNeighborSet (e v) := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl | hadj, rfl⟩
    · simp
    · exact Or.inr (e.map_adj_iff.mpr hadj)
  · rintro (rfl | hadj)
    · exact ⟨v, Or.inl rfl, rfl⟩
    · exact ⟨e.symm w, Or.inr (e.map_adj_iff.mp (by simpa using hadj)), e.apply_symm_apply w⟩

/-- The closed neighborhood $N[v]$ of a vertex `v` as a `Finset V`. -/
noncomputable def closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    Finset V := by classical exact insert v (G.neighborFinset v)

lemma closedNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.closedNeighborFinset v = insert v (G.neighborFinset v) := by
  ext w; simp [closedNeighborFinset]

@[simp, norm_cast]
lemma coe_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (G.closedNeighborFinset v : Set V) = G.closedNeighborSet v := by
  ext w; simp [closedNeighborFinset]

@[simp, grind =]
lemma mem_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v w : V) :
    w ∈ G.closedNeighborFinset v ↔ w = v ∨ G.Adj v w := by simp [closedNeighborFinset]

lemma self_mem_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    v ∈ G.closedNeighborFinset v := by simp

@[simp]
lemma closedNeighborFinset_bot [Fintype V] [DecidableEq V] (v : V) :
    (⊥ : SimpleGraph V).closedNeighborFinset v = {v} := by ext; simp

@[simp]
lemma closedNeighborFinset_top [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).closedNeighborFinset v = Finset.univ := by
  ext w; by_cases h : w = v <;> simp [h, Ne.symm]

/-- The open neighborhood $N(S) = \bigcup_{v \in S} N(v)$ of a vertex set `S`. -/
def setNeighborSet (G : SimpleGraph V) (S : Set V) : Set V := ⋃ v ∈ S, G.neighborSet v

lemma setNeighborSet_def (G : SimpleGraph V) (S : Set V) :
    G.setNeighborSet S = ⋃ v ∈ S, G.neighborSet v := rfl

@[simp, grind =]
lemma mem_setNeighborSet (G : SimpleGraph V) (S : Set V) (u : V) :
    u ∈ G.setNeighborSet S ↔ ∃ v ∈ S, G.Adj v u := by simp [setNeighborSet]

@[simp]
lemma setNeighborSet_empty (G : SimpleGraph V) : G.setNeighborSet ∅ = ∅ := by ext; simp

@[simp]
lemma setNeighborSet_singleton (G : SimpleGraph V) (v : V) :
    G.setNeighborSet {v} = G.neighborSet v := by ext; simp

/-- The closed neighborhood $N[S] = N(S) \cup S$ of a vertex set `S`. -/
def setClosedNeighborSet (G : SimpleGraph V) (S : Set V) : Set V := G.setNeighborSet S ∪ S

lemma setClosedNeighborSet_def (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborSet S = G.setNeighborSet S ∪ S := rfl

@[simp, grind =]
lemma mem_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) (u : V) :
    u ∈ G.setClosedNeighborSet S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp [setClosedNeighborSet, or_comm]

@[simp]
lemma setClosedNeighborSet_empty (G : SimpleGraph V) : G.setClosedNeighborSet ∅ = ∅ := by ext; simp

@[simp]
lemma setClosedNeighborSet_singleton (G : SimpleGraph V) (v : V) :
    G.setClosedNeighborSet {v} = G.closedNeighborSet v := by ext; simp

/-- The closed neighborhood of `S` equals the union of vertex closed neighborhoods. -/
theorem setClosedNeighborSet_eq_biUnion_closedNeighborSet (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborSet S = ⋃ v ∈ S, G.closedNeighborSet v := by
  ext u; simp only [mem_setClosedNeighborSet, Set.mem_iUnion, mem_closedNeighborSet, exists_prop]
  exact ⟨fun h ↦ h.elim (fun hu ↦ ⟨u, hu, Or.inl rfl⟩) fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, Or.inr hadj⟩,
    fun ⟨v, hv, h⟩ ↦ h.elim (fun h ↦ Or.inl (h ▸ hv)) fun hadj ↦ Or.inr ⟨v, hv, hadj⟩⟩

/-- The open neighborhood $N(S)$ of a vertex finset `S` as a `Finset V`. -/
noncomputable def finsetNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : Finset V := by classical exact S.biUnion fun v ↦ G.neighborFinset v

lemma finsetNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    [∀ v, Fintype (G.neighborSet v)] :
    G.finsetNeighborFinset S = S.biUnion fun v ↦ G.neighborFinset v := by
  ext u; simp [finsetNeighborFinset]

@[simp, norm_cast]
lemma coe_finsetNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    (G.finsetNeighborFinset S : Set V) = G.setNeighborSet S := by ext u; simp [finsetNeighborFinset]

@[simp, grind =]
lemma mem_finsetNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u : V) : u ∈ G.finsetNeighborFinset S ↔ ∃ v ∈ S, G.Adj v u := by simp [finsetNeighborFinset]

@[simp]
lemma finsetNeighborFinset_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.finsetNeighborFinset ∅ = ∅ := by ext; simp

@[simp]
lemma finsetNeighborFinset_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.finsetNeighborFinset {v} = G.neighborFinset v := by ext; simp

/-- The closed neighborhood $N[S] = N(S) \cup S$ of a vertex finset `S` as a `Finset V`. -/
noncomputable def finsetClosedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : Finset V := G.finsetNeighborFinset S ∪ S

lemma finsetClosedNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : G.finsetClosedNeighborFinset S = G.finsetNeighborFinset S ∪ S := rfl

@[simp, norm_cast]
lemma coe_finsetClosedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : (G.finsetClosedNeighborFinset S : Set V) = G.setClosedNeighborSet S := by
  ext u; simp [finsetClosedNeighborFinset_def, or_comm]

@[simp, grind =]
lemma mem_finsetClosedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u : V) :
    u ∈ G.finsetClosedNeighborFinset S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp [finsetClosedNeighborFinset_def, or_comm]

@[simp]
lemma finsetClosedNeighborFinset_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.finsetClosedNeighborFinset ∅ = ∅ := by ext; simp

@[simp]
lemma finsetClosedNeighborFinset_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : G.finsetClosedNeighborFinset {v} = G.closedNeighborFinset v := by ext; simp

/-- The closed neighborhood finset of `S` equals the biUnion of vertex closed neighborhoods. -/
theorem finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.finsetClosedNeighborFinset S = S.biUnion G.closedNeighborFinset := by
  rw [← Finset.coe_inj, coe_finsetClosedNeighborFinset,
    setClosedNeighborSet_eq_biUnion_closedNeighborSet]; simp

end Neighborhoods

/-! ### 2. Dominating Sets and Domination Number -/

section Domination

variable {V W : Type*}

attribute [simp] isDominatingSet_univ

@[simp]
lemma isDominatingSet_empty_iff (G : SimpleGraph V) : G.IsDominatingSet ∅ ↔ IsEmpty V := by
  rw [isDominatingSet_iff]
  exact ⟨fun h ↦ ⟨fun u ↦ (h u).elim id fun ⟨_, hv, _⟩ ↦ hv⟩, fun _ u ↦ isEmptyElim u⟩

/-- `S` dominates `G` iff its closed neighborhood equals the full vertex set. -/
theorem isDominatingSet_iff_setClosedNeighborSet_eq_univ (G : SimpleGraph V) (S : Set V) :
    G.IsDominatingSet S ↔ G.setClosedNeighborSet S = Set.univ := by
  simp only [isDominatingSet_iff, Set.eq_univ_iff_forall, mem_setClosedNeighborSet]
  exact forall_congr' fun u ↦ by simp only [adj_comm]

/-- A finset `S` dominates `G` iff its closed neighborhood finset equals `Finset.univ`. -/
theorem isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.IsDominatingSet (S : Set V) ↔ G.finsetClosedNeighborFinset S = Finset.univ := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, ← coe_finsetClosedNeighborFinset,
    ← Finset.coe_univ, Finset.coe_inj]

lemma IsDominatingSet.of_le {G H : SimpleGraph V} {S : Set V} (hS : G.IsDominatingSet S)
    (hGH : G ≤ H) : H.IsDominatingSet S :=
  isDominatingSet_iff.mpr fun u ↦
    (isDominatingSet_iff.mp hS u).imp id fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, hGH hadj⟩

lemma Iso.isDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsDominatingSet (e '' S) ↔ G.IsDominatingSet S := by
  simp only [isDominatingSet_iff]
  refine ⟨fun h u ↦ ?_, fun h w ↦ ?_⟩
  · rcases h (e u) with ⟨v, hv, hvu⟩ | ⟨_, ⟨v, hv, rfl⟩, hadj⟩
    · exact Or.inl (e.injective hvu ▸ hv)
    · exact Or.inr ⟨v, hv, e.map_adj_iff.mp hadj⟩
  · rcases h (e.symm w) with hmem | ⟨v, hv, hadj⟩
    · exact Or.inl ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    · exact Or.inr ⟨e v, ⟨v, hv, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩

/-- Positive witness for `SimpleGraph.IsDominatingSet`: `Set.univ` dominates and is nontrivial. -/
theorem exists_isDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Nontrivial ∧ G.IsDominatingSet S :=
  ⟨Set.univ, let ⟨x, y, hxy⟩ := exists_pair_ne V; ⟨x, trivial, y, trivial, hxy⟩,
    G.isDominatingSet_univ⟩

/-- Negative witness for `SimpleGraph.IsDominatingSet`: `∅` never dominates a nontrivial graph. -/
theorem exists_not_isDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, ¬ G.IsDominatingSet S := ⟨∅, by simp [not_isEmpty_of_nonempty]⟩

/-- The **domination number** $\gamma(G)$ of a finite graph `G`: the minimum cardinality of a
dominating set in `G`. Because `Finset.univ` always dominates, the infimum is over a nonempty set
of natural numbers. -/
noncomputable def dominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = k}

lemma dominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber =
      sInf {k | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [dominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a dominating finset achieving its domination number. -/
theorem exists_isDominatingSet_card_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = G.dominationNumber := by
  rw [dominationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma dominationNumber_le_of_isDominatingSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) : G.dominationNumber ≤ S.card := by
  rw [dominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma dominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ Fintype.card V :=
  (G.dominationNumber_le_of_isDominatingSet (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

lemma one_le_dominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]; exact Nat.pos_of_ne_zero fun hc ↦ by simp [Finset.card_eq_zero.mp hc] at hS

@[simp]
lemma dominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.dominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.dominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma dominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_dominationNumber_of_nonempty; omega, fun _ ↦ G.dominationNumber_of_isEmpty⟩

lemma Iso.dominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.dominationNumber = H.dominationNumber := by
  rw [dominationNumber_def, dominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isDominatingSet_image_iff (T : Set W)).mpr hT

end Domination

/-! ### 3. Dominating Finsets, Counts, and Domination Polynomial -/

section DominationPolynomial

variable {V W : Type*}

private lemma sum_X_pow_card_eq_sum_range {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) :
    ∑ S ∈ ℱ, (Polynomial.X : Polynomial ℤ) ^ S.card = ∑ i ∈ Finset.range (Fintype.card α + 1),
        Polynomial.C ((ℱ.filter fun S ↦ S.card = i).card : ℤ) * Polynomial.X ^ i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun S (_ : S ∈ ℱ) ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- The finset of all dominating subsets of a finite graph `G`. -/
noncomputable def dominatingFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ G.IsDominatingSet (S : Set V)

@[simp, grind =]
lemma mem_dominatingFinsets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.dominatingFinsets ↔ G.IsDominatingSet (S : Set V) := by classical simp [dominatingFinsets]

lemma univ_mem_dominatingFinsets [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ G.dominatingFinsets := by simp

/-- The family $\mathcal{D}(G, i)$ of dominating sets of cardinality `i` in `G`. -/
noncomputable def dominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    Finset (Finset V) := by
  classical exact G.dominatingFinsets.filter fun S ↦ S.card = i

@[simp, grind =]
lemma mem_dominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (i : ℕ) (S : Finset V) :
    S ∈ G.dominatingSetsOfCard i ↔ G.IsDominatingSet (S : Set V) ∧ S.card = i := by
  classical simp [dominatingSetsOfCard]

/-- The number $d(G, i) = |\mathcal{D}(G, i)|$ of dominating sets of cardinality `i` in `G`. -/
noncomputable def dominationCount [Fintype V] (G : SimpleGraph V) (i : ℕ) : ℕ :=
  (G.dominatingSetsOfCard i).card

lemma dominationCount_def [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    G.dominationCount i = (G.dominatingSetsOfCard i).card := rfl

lemma dominationCount_eq_zero_of_lt_dominationNumber [Fintype V] (G : SimpleGraph V) {i : ℕ}
    (hi : i < G.dominationNumber) : G.dominationCount i = 0 := by
  rw [dominationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨hdom, hc⟩ := (G.mem_dominatingSetsOfCard i S).mp hS
    Nat.not_lt_of_ge (G.dominationNumber_le_of_isDominatingSet hdom) (hc ▸ hi)

lemma dominationCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {i : ℕ}
    (hi : Fintype.card V < i) : G.dominationCount i = 0 := by
  rw [dominationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨_, hc⟩ := (G.mem_dominatingSetsOfCard i S).mp hS
    Nat.not_lt_of_ge S.card_le_univ (hc ▸ hi)

@[simp]
lemma dominationCount_card_univ [Fintype V] (G : SimpleGraph V) :
    G.dominationCount (Fintype.card V) = 1 := by
  rw [dominationCount_def, Finset.card_eq_one]
  refine ⟨Finset.univ, Finset.ext fun S ↦ ?_⟩
  simp only [mem_dominatingSetsOfCard, Finset.mem_singleton, Finset.card_eq_iff_eq_univ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩

lemma dominationCount_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.dominationCount 0 = 0 :=
  G.dominationCount_eq_zero_of_lt_dominationNumber G.one_le_dominationNumber_of_nonempty

@[simp]
lemma dominationCount_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.dominationCount 0 = 1 := by simpa [Fintype.card_eq_zero] using G.dominationCount_card_univ

/-- The **domination polynomial** $D(G, x) = \sum_{i = \gamma(G)}^{|V(G)|} d(G, i) x^i$. -/
noncomputable def dominationPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ i ∈ Finset.Icc G.dominationNumber (Fintype.card V),
    Polynomial.C (G.dominationCount i : ℤ) * Polynomial.X ^ i

lemma dominationPolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial = ∑ i ∈ Finset.Icc G.dominationNumber (Fintype.card V),
        Polynomial.C (G.dominationCount i : ℤ) * Polynomial.X ^ i := rfl

/-- Expanding the domination polynomial over all cardinalities `0 .. |V|`. -/
theorem dominationPolynomial_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial = ∑ i ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (G.dominationCount i : ℤ) * Polynomial.X ^ i := by
  refine Finset.sum_subset (fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc, not_and] at hnot
  have hlt : i < G.dominationNumber :=
    Nat.lt_of_not_ge fun hge ↦ hnot hge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  simp [G.dominationCount_eq_zero_of_lt_dominationNumber hlt]

/-- Summing `x^|S|` over all dominating finsets yields the domination polynomial. -/
theorem dominationPolynomial_eq_sum_dominatingFinsets [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial = ∑ S ∈ G.dominatingFinsets, Polynomial.X ^ S.card := by
  rw [dominationPolynomial_eq_sum_range, sum_X_pow_card_eq_sum_range]; rfl

@[simp]
lemma coeff_dominationPolynomial [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    G.dominationPolynomial.coeff i = (G.dominationCount i : ℤ) := by
  rw [dominationPolynomial_eq_sum_range, Polynomial.finsetSum_coeff]
  by_cases hi : i < Fintype.card V + 1
  · simp [Finset.mem_range.mpr hi]
  · rw [G.dominationCount_eq_zero_of_card_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun hij ↦ absurd (hij ▸ Finset.mem_range.mp hj) (by omega)

/-- Evaluating the domination polynomial at `1` counts all dominating finsets. -/
theorem eval_one_dominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial.eval 1 = (G.dominatingFinsets.card : ℤ) := by
  rw [dominationPolynomial_eq_sum_dominatingFinsets, Polynomial.eval_finsetSum]; simp

@[simp]
lemma dominationPolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.dominationPolynomial = 1 := by simp [dominationPolynomial_def, Fintype.card_eq_zero]

@[simp]
lemma dominationPolynomial_of_unique [Unique V] (G : SimpleGraph V) :
    G.dominationPolynomial = Polynomial.X := by
  have h1 : G.dominationNumber = 1 := le_antisymm
    (G.dominationNumber_le_card.trans_eq Fintype.card_unique) G.one_le_dominationNumber_of_nonempty
  have hc : G.dominationCount 1 = 1 := by
    simpa [Fintype.card_unique] using G.dominationCount_card_univ
  simp [dominationPolynomial_def, Fintype.card_unique, h1, hc]

lemma dominationPolynomial_bot_unit : (⊥ : SimpleGraph Unit).dominationPolynomial = Polynomial.X :=
  dominationPolynomial_of_unique ⊥

/-- Graph isomorphism induces an equivalence of dominating finsets. -/
@[simps!]
def Iso.dominatingFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.dominatingFinsets ≃ H.dominatingFinsets where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (e.isDominatingSet_image_iff (S.1 : Set V)).mpr
      ((G.mem_dominatingFinsets S.1).mp S.2)⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (e.symm.isDominatingSet_image_iff (T.1 : Set W)).mpr
      ((H.mem_dominatingFinsets T.1).mp T.2)⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

/-- Graph isomorphism induces an equivalence of cardinality-`i` dominating finsets. -/
@[simps!]
def Iso.dominatingSetsOfCardEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (i : ℕ) :
    G.dominatingSetsOfCard i ≃ H.dominatingSetsOfCard i where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    have hS := (G.mem_dominatingSetsOfCard i S.1).mp S.2
    simpa [Finset.coe_map, hS.2] using (e.isDominatingSet_image_iff (S.1 : Set V)).mpr hS.1⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    have hT := (H.mem_dominatingSetsOfCard i T.1).mp T.2
    simpa [Finset.coe_map, hT.2] using (e.symm.isDominatingSet_image_iff (T.1 : Set W)).mpr hT.1⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

lemma Iso.dominationCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : ℕ) : G.dominationCount i = H.dominationCount i := by
  rw [dominationCount_def, dominationCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.dominatingSetsOfCardEquiv i)

/-- Graph isomorphism preserves the domination polynomial. -/
theorem Iso.dominationPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.dominationPolynomial = H.dominationPolynomial := by
  rw [dominationPolynomial_def, dominationPolynomial_def, e.dominationNumber_eq, e.card_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e.dominationCount_eq i]

end DominationPolynomial

/-! ### 4. Hosoya and Merrifield–Simmons Indices -/

section TopologicalIndices

variable {V W : Type*}

/-- A set of unordered vertex pairs `M : Set (Sym2 V)` is a **matching set** in `G` if every
element of `M` is an edge of `G` and any two distinct edges in `M` are vertex-disjoint. -/
def IsMatchingSet (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ M.Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)

@[simp, grind =]
lemma isMatchingSet_iff (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsMatchingSet M ↔
      M ⊆ G.edgeSet ∧ M.Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) := Iff.rfl

lemma isMatchingSet_empty (G : SimpleGraph V) : G.IsMatchingSet ∅ := by simp

lemma isMatchingSet_singleton_iff (G : SimpleGraph V) (e : Sym2 V) :
    G.IsMatchingSet {e} ↔ e ∈ G.edgeSet := by simp

lemma IsMatchingSet.mono {G : SimpleGraph V} {M N : Set (Sym2 V)} (hM : G.IsMatchingSet M)
    (hNM : N ⊆ M) : G.IsMatchingSet N := ⟨hNM.trans hM.1, hM.2.mono hNM⟩

lemma IsMatchingSet.of_le {G H : SimpleGraph V} {M : Set (Sym2 V)} (hM : G.IsMatchingSet M)
    (hGH : G ≤ H) : H.IsMatchingSet M := ⟨hM.1.trans (edgeSet_mono hGH), hM.2⟩

private lemma isMatchingSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : Set (Sym2 V)} (hM : G.IsMatchingSet M) : H.IsMatchingSet (Sym2.map e '' M) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.map_mem_edgeSet_iff.mpr (hM.1 hx), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hd := Set.disjoint_left.mp (hM.2 hx hy fun h ↦ hxy (congrArg (Sym2.map e) h))
  rw [Set.disjoint_left]; intro w hwx hwy
  induction x with | h a b =>
  induction y with | h c d =>
  simp only [Sym2.map_mk, SetLike.mem_coe, Sym2.mem_iff] at hwx hwy
  rcases hwx with rfl | rfl
  · rcases hwy with h | h <;> exact hd (by simp) (by simp [e.injective h] : a ∈ _)
  · rcases hwy with h | h <;> exact hd (by simp) (by simp [e.injective h] : b ∈ _)

lemma Iso.isMatchingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (M : Set (Sym2 V)) : H.IsMatchingSet (Sym2.map e '' M) ↔ G.IsMatchingSet M := by
  refine ⟨fun h ↦ ?_, isMatchingSet_image_imp e⟩
  have heq : Sym2.map e.symm '' (Sym2.map e '' M) = M := by
    rw [Set.image_image]; ext x; simp [Sym2.map_map, e.symm_apply_apply]
  simpa [heq] using isMatchingSet_image_imp e.symm h

/-- Positive witness for `SimpleGraph.IsMatchingSet`: `⊤` on a nontrivial type has an edge. -/
theorem exists_isMatchingSet_nontrivial [Nontrivial V] :
    ∃ M : Set (Sym2 V), M.Nonempty ∧ (⊤ : SimpleGraph V).IsMatchingSet M := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨{s(u, v)}, Set.singleton_nonempty _, by simpa using huv⟩

/-- Negative witness for `SimpleGraph.IsMatchingSet`: a loop pair is never a matching set. -/
theorem exists_not_isMatchingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), ¬ G.IsMatchingSet M := by
  obtain ⟨u, _, _⟩ := exists_pair_ne V; exact ⟨{s(u, u)}, by simp⟩

/-- The finset of all matchings (as edge finsets) of a finite graph `G`. -/
noncomputable def matchingFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact Finset.univ.filter fun M : Finset (Sym2 V) ↦ G.IsMatchingSet (M : Set (Sym2 V))

@[simp, grind =]
lemma mem_matchingFinsets [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    M ∈ G.matchingFinsets ↔ G.IsMatchingSet (M : Set (Sym2 V)) := by
  classical simp [matchingFinsets]

lemma empty_mem_matchingFinsets [Fintype V] (G : SimpleGraph V) : ∅ ∈ G.matchingFinsets := by simp

/-- Graph isomorphism induces an equivalence of matching finsets. -/
@[simps!]
def Iso.matchingFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.matchingFinsets ≃ H.matchingFinsets where
  toFun M := ⟨M.1.map e.toEquiv.toEmbedding.sym2Map, by
    simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (M.1 : Set (Sym2 V))).mpr
      ((G.mem_matchingFinsets M.1).mp M.2)⟩
  invFun N := ⟨N.1.map e.symm.toEquiv.toEmbedding.sym2Map, by
    simpa [Finset.coe_map] using (e.symm.isMatchingSet_image_iff (N.1 : Set (Sym2 W))).mpr
      ((H.mem_matchingFinsets N.1).mp N.2)⟩
  left_inv M := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  right_inv N := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp [Sym2.map_map]

/-- The **Hosoya index** $Z(G)$ of a finite graph `G`: the total number of matchings in `G`. -/
noncomputable def hosoyaIndex [Fintype V] (G : SimpleGraph V) : ℕ := G.matchingFinsets.card

lemma hosoyaIndex_def [Fintype V] (G : SimpleGraph V) :
    G.hosoyaIndex = G.matchingFinsets.card := rfl

lemma one_le_hosoyaIndex [Fintype V] (G : SimpleGraph V) : 1 ≤ G.hosoyaIndex :=
  Finset.card_pos.mpr ⟨∅, by simp⟩

lemma Iso.hosoyaIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.hosoyaIndex = H.hosoyaIndex := by
  rw [hosoyaIndex_def, hosoyaIndex_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr e.matchingFinsetsEquiv

/-- The **matching generating polynomial** $\sum_{M} x^{|M|}$ of a finite graph `G`. -/
noncomputable def matchingGeneratingPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ M ∈ G.matchingFinsets, Polynomial.X ^ M.card

lemma matchingGeneratingPolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.matchingGeneratingPolynomial = ∑ M ∈ G.matchingFinsets, Polynomial.X ^ M.card := rfl

/-- Evaluating the matching generating polynomial at `1` yields the Hosoya index. -/
theorem eval_one_matchingGeneratingPolynomial [Fintype V] (G : SimpleGraph V) :
    G.matchingGeneratingPolynomial.eval 1 = (G.hosoyaIndex : ℤ) := by
  rw [matchingGeneratingPolynomial_def, hosoyaIndex_def, Polynomial.eval_finsetSum]; simp

lemma Iso.matchingGeneratingPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.matchingGeneratingPolynomial = H.matchingGeneratingPolynomial := by
  rw [matchingGeneratingPolynomial_def, matchingGeneratingPolynomial_def,
    ← Finset.sum_coe_sort G.matchingFinsets, ← Finset.sum_coe_sort H.matchingFinsets]
  exact Fintype.sum_equiv e.matchingFinsetsEquiv _ _ fun M ↦ by
    dsimp [Iso.matchingFinsetsEquiv]; rw [Finset.card_map]

/-- The finset of all independent vertex subsets of a finite graph `G`. -/
noncomputable def indepFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)

@[simp, grind =]
lemma mem_indepFinsets [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    I ∈ G.indepFinsets ↔ G.IsIndepSet (I : Set V) := by classical simp [indepFinsets]

lemma empty_mem_indepFinsets [Fintype V] (G : SimpleGraph V) : ∅ ∈ G.indepFinsets := by
  simp [IsIndepSet]

/-- The **Merrifield–Simmons index** $i(G)$ of a finite graph `G`: the total number of
independent sets in `G`. -/
noncomputable def merrifieldSimmonsIndex [Fintype V] (G : SimpleGraph V) : ℕ := G.indepFinsets.card

lemma merrifieldSimmonsIndex_def [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex = G.indepFinsets.card := rfl

lemma one_le_merrifieldSimmonsIndex [Fintype V] (G : SimpleGraph V) :
    1 ≤ G.merrifieldSimmonsIndex := Finset.card_pos.mpr ⟨∅, by simp⟩

/-- The **independence polynomial** $\sum_{I} x^{|I|}$ of a finite graph `G`. -/
noncomputable def independencePolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ I ∈ G.indepFinsets, Polynomial.X ^ I.card

lemma independencePolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial = ∑ I ∈ G.indepFinsets, Polynomial.X ^ I.card := rfl

private lemma card_filter_indepFinsets_eq_indepSetCount [Fintype V]
    (G : SimpleGraph V) (i : ℕ) :
    (G.indepFinsets.filter fun I ↦ I.card = i).card = G.nIndepSetCount i := by
  classical rw [indepSetCount_eq_card_indepSetFinset]
  congr 1; ext I; simp [mem_indepSetFinset_iff, isNIndepSet_iff]

/-- The Merrifield–Simmons index equals the sum of independent-set counts over sizes `0 .. |V|`. -/
theorem merrifieldSimmonsIndex_eq_sum_indepSetCount [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex = ∑ i ∈ Finset.range (Fintype.card V + 1), G.nIndepSetCount i := by
  classical
  rw [merrifieldSimmonsIndex_def, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (Fintype.card V + 1))
    fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le I.card_le_univ)]
  exact Finset.sum_congr rfl fun i _ ↦ card_filter_indepFinsets_eq_indepSetCount G i

/-- Expanding the independence polynomial in terms of `SimpleGraph.nIndepSetCount`. -/
theorem independencePolynomial_eq_sum_indepSetCount [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial = ∑ i ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (G.nIndepSetCount i : ℤ) * Polynomial.X ^ i := by
  classical
  rw [independencePolynomial_def, sum_X_pow_card_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [card_filter_indepFinsets_eq_indepSetCount G i]

/-- Evaluating the independence polynomial at `1` yields the Merrifield–Simmons index. -/
theorem eval_one_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.eval 1 = (G.merrifieldSimmonsIndex : ℤ) := by
  rw [independencePolynomial_def, merrifieldSimmonsIndex_def, Polynomial.eval_finsetSum]; simp

lemma Iso.merrifieldSimmonsIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.merrifieldSimmonsIndex = H.merrifieldSimmonsIndex := by
  rw [merrifieldSimmonsIndex_eq_sum_indepSetCount, merrifieldSimmonsIndex_eq_sum_indepSetCount,
    e.card_eq]
  exact Finset.sum_congr rfl fun i _ ↦ e.indepSetCount_eq i

lemma Iso.independencePolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.independencePolynomial = H.independencePolynomial := by
  rw [independencePolynomial_eq_sum_indepSetCount, independencePolynomial_eq_sum_indepSetCount,
    e.card_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e.indepSetCount_eq i]

end TopologicalIndices

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for domination number: $K_2$ has domination number `1`. -/
theorem dominationNumber_top_fin_two : (⊤ : SimpleGraph (Fin 2)).dominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph (Fin 2)).one_le_dominationNumber_of_nonempty
  refine (⊤ : SimpleGraph (Fin 2)).dominationNumber_le_of_isDominatingSet (S := {0})
    (isDominatingSet_iff.mpr fun u ↦ ?_)
  by_cases hu : u = 0
  · exact Or.inl (by simp [hu])
  · exact Or.inr ⟨0, Finset.mem_singleton_self 0, by simpa using hu⟩

/-- Nontrivial witness for domination number: $\overline{K_2}$ has domination number `2`. -/
theorem dominationNumber_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).dominationNumber = 2 := by
  refine le_antisymm ((⊥ : SimpleGraph (Fin 2)).dominationNumber_le_card.trans_eq (by simp)) ?_
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph (Fin 2)).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    rcases isDominatingSet_iff.mp hS u with hu | ⟨v, _, hadj⟩
    · exact hu
    · exact False.elim ((bot_adj u v).mp hadj)
  rw [← hcard, huniv, Finset.card_univ, Fintype.card_fin]

/-- Nontrivial witness for Hosoya index: $K_2$ has `2` matchings ($\emptyset$ and the edge). -/
theorem hosoyaIndex_top_fin_two : (⊤ : SimpleGraph (Fin 2)).hosoyaIndex = 2 := by
  have hset : (⊤ : SimpleGraph (Fin 2)).matchingFinsets = {∅, {s(0, 1)}} := by
    ext M
    simp only [mem_matchingFinsets, isMatchingSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, _⟩ ↦ Finset.subset_singleton_iff.mp fun e he ↦ by
      induction e with | h a b =>
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj a b := by simpa using hsub (Finset.mem_coe.mpr he)
      fin_cases a <;> fin_cases b <;> simp_all, fun h ↦ ?_⟩
    rcases h with rfl | rfl <;> simp
  rw [hosoyaIndex_def, hset, Finset.card_pair (by simp)]

end Witnesses

end SimpleGraph
