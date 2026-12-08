module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# L-Grundy Domination

Reusable foundations for L-Grundy dominating sequences (sequences of pairwise distinct
vertices whose closed neighborhoods each contribute at least one vertex outside the open
neighborhoods of earlier terms) and the L-Grundy domination number $\gamma_{\mathrm{gr}}^L(G)$ on
Mathlib `SimpleGraph` carriers.

## Main declarations

- **L-Grundy footprints and sequences**: `SimpleGraph.lGrundyFootprint`,
  `SimpleGraph.mem_lGrundyFootprint_iff`, `SimpleGraph.lGrundyFootprint_subset_closedNeighborSet`,
  `SimpleGraph.lGrundyFootprint_eq_sdiff_setNeighborSet_take`,
  `SimpleGraph.eq_getElem_of_lt_of_mem_lGrundyFootprint`, `SimpleGraph.IsLGrundySeq`,
  `SimpleGraph.isLGrundySeq_concat_iff`, `SimpleGraph.IsLGrundySeq.sublist`,
  `SimpleGraph.IsGrundySeq.isLGrundySeq`, `SimpleGraph.IsTotalGrundySeq.isLGrundySeq`,
  `SimpleGraph.Iso.isLGrundySeq_map_iff`, `SimpleGraph.exists_isLGrundySeq_nontrivial`,
  `SimpleGraph.exists_not_isLGrundySeq_nontrivial`.
- **L-Grundy domination number**: `SimpleGraph.lGrundyDominationNumber`,
  `SimpleGraph.exists_isLGrundySeq_length_eq`,
  `SimpleGraph.IsLGrundySeq.isDominatingSet_of_length_eq`,
  `SimpleGraph.grundyDominationNumber_le_lGrundyDominationNumber`,
  `SimpleGraph.totalGrundyDominationNumber_le_lGrundyDominationNumber`,
  `SimpleGraph.lGrundyDominationNumber_induce_le`, `SimpleGraph.Iso.lGrundyDominationNumber_eq`,
  `SimpleGraph.lGrundyDominationNumber_bot`, `SimpleGraph.lGrundyDominationNumber_top`,
  `SimpleGraph.lGrundyDominationNumber_sum`.
- **Full-order graphs and forests**:
  `SimpleGraph.exists_ncard_neighborSet_le_one_of_lGrundyDominationNumber_eq_natCard`,
  `SimpleGraph.exists_degree_le_one_of_lGrundyDominationNumber_eq_card`,
  `SimpleGraph.IsAcyclic.lGrundyDominationNumber_eq_natCard`,
  `SimpleGraph.IsTree.lGrundyDominationNumber_eq_natCard`,
  `SimpleGraph.lGrundyDominationNumber_pathGraph`,
  `SimpleGraph.lGrundyDominationNumber_starGraph`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. L-Grundy Footprints and L-Grundy Sequences -/

section LGrundySeq

variable {V W : Type*}

/-- The **L-Grundy footprint** of position `i` in `S`:
$N[S_i] \setminus \bigcup_{j < i} N(S_j)$. -/
def lGrundyFootprint (G : SimpleGraph V) (S : List V) (i : Fin S.length) : Set V :=
  G.closedNeighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.neighborSet S[j]

lemma lGrundyFootprint_def (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.lGrundyFootprint S i =
      G.closedNeighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.neighborSet S[j] := rfl

@[simp, grind =] lemma mem_lGrundyFootprint_iff (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) (v : V) : v ∈ G.lGrundyFootprint S i ↔
      v ∈ G.closedNeighborSet S[i] ∧ ∀ j : Fin S.length, j < i → v ∉ G.neighborSet S[j] := by
  simp [lGrundyFootprint]

lemma lGrundyFootprint_subset_closedNeighborSet (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) : G.lGrundyFootprint S i ⊆ G.closedNeighborSet S[i] := Set.sdiff_subset

lemma lGrundyFootprint_eq_sdiff_setNeighborSet_take (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) :
    G.lGrundyFootprint S i = G.closedNeighborSet S[i] \ G.setNeighborSet {v | v ∈ S.take i} := by
  ext v
  simp only [mem_lGrundyFootprint_iff, Set.mem_sdiff, mem_setNeighborSet, Set.mem_ofPred_eq,
    not_exists, not_and]
  refine and_congr_right fun _ ↦ ⟨fun h u hu hadj ↦ ?_, fun h j hj hmem ↦ ?_⟩
  · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu
    have hk' : k < S.length := by have := List.length_take_le i S; omega
    have hki : k < i := by rw [List.length_take] at hk; omega
    have hSk : S[k]'hk' = u := by simpa [List.getElem_take] using hget
    exact h ⟨k, hk'⟩ hki (hSk ▸ hadj)
  · exact h S[j] (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩) hmem

/-- If a vertex `w` lies in the L-Grundy footprint of `S` at two indices `i < j`, then the earlier
vertex must be `w` itself (`S[i] = w`) and `S[j]` must be adjacent to `w`. Consequently any
vertex is footprinted at most twice along a duplicate-free sequence. -/
theorem eq_getElem_of_lt_of_mem_lGrundyFootprint {G : SimpleGraph V} {S : List V} (hS : S.Nodup)
    {i j : Fin S.length} (hij : i < j) {w : V} (hi : w ∈ G.lGrundyFootprint S i)
    (hj : w ∈ G.lGrundyFootprint S j) : S[i] = w ∧ G.Adj S[j] w := by
  have hi1 := ((mem_lGrundyFootprint_iff G S i w).mp hi).1
  have hj1 := ((mem_lGrundyFootprint_iff G S j w).mp hj).1
  have hj2 := ((mem_lGrundyFootprint_iff G S j w).mp hj).2 i hij
  rw [mem_closedNeighborSet] at hi1 hj1
  have hsi : S[i] = w := by
    rcases hi1 with rfl | hadj
    · rfl
    · exact absurd hadj hj2
  have hne : w ≠ S[j] := fun h ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hS
    exact (ne_of_lt hij) (hinj (hsi.trans h))
  exact ⟨hsi, hj1.resolve_left hne⟩

/-- A sequence `S` of vertices is an **L-Grundy sequence** of `G` if its terms are pairwise
distinct and every position `i` has a nonempty L-Grundy footprint
$N[S_i] \setminus \bigcup_{j < i} N(S_j)$. -/
def IsLGrundySeq (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (G.lGrundyFootprint S i).Nonempty

lemma isLGrundySeq_def (G : SimpleGraph V) (S : List V) :
    G.IsLGrundySeq S = (S.Nodup ∧ ∀ i : Fin S.length, (G.lGrundyFootprint S i).Nonempty) := rfl

@[simp, grind =] lemma isLGrundySeq_iff (G : SimpleGraph V) (S : List V) :
    G.IsLGrundySeq S ↔ S.Nodup ∧ ∀ i : Fin S.length, (G.lGrundyFootprint S i).Nonempty := Iff.rfl

lemma isLGrundySeq_nil (G : SimpleGraph V) : G.IsLGrundySeq [] :=
  ⟨List.nodup_nil, fun i ↦ Fin.elim0 i⟩

lemma isLGrundySeq_singleton (G : SimpleGraph V) (v : V) : G.IsLGrundySeq [v] :=
  ⟨List.nodup_singleton v, fun i ↦ ⟨v, (mem_lGrundyFootprint_iff G [v] i v).mpr
    ⟨by simp [Fin.eq_zero i], fun j hj ↦ by have : j.1 < i.1 := hj; have : i.1 < 1 := i.2; omega⟩⟩⟩

lemma isLGrundySeq_concat_iff (G : SimpleGraph V) (S : List V) (v : V) :
    G.IsLGrundySeq (S ++ [v]) ↔ G.IsLGrundySeq S ∧ v ∉ S ∧
      (G.closedNeighborSet v \ G.setNeighborSet {u | u ∈ S}).Nonempty := by
  refine ⟨fun ⟨hnod, hfoot⟩ ↦ ?_, fun ⟨⟨hnod, hfoot⟩, hv, hvfoot⟩ ↦ ?_⟩
  · have hnod_split := List.nodup_append.mp hnod
    refine ⟨⟨hnod_split.1, fun i ↦ ?_⟩, fun hvS ↦ hnod_split.2.2 v hvS v (by simp) rfl, ?_⟩
    · have hi : i.1 < (S ++ [v]).length := by simp
      obtain ⟨w, hw⟩ := hfoot ⟨i.1, hi⟩
      rw [mem_lGrundyFootprint_iff] at hw
      refine ⟨w, (mem_lGrundyFootprint_iff G S i w).mpr
        ⟨by simpa [List.getElem_append_left i.2] using hw.1, fun j hj ↦ ?_⟩⟩
      simpa [List.getElem_append_left (lt_trans hj i.2)] using
        hw.2 ⟨j.1, lt_trans hj hi⟩ hj
    · obtain ⟨w, hw⟩ := hfoot ⟨S.length, by simp⟩
      rw [lGrundyFootprint_eq_sdiff_setNeighborSet_take] at hw
      exact ⟨w, by simpa [List.getElem_append_right le_rfl, List.take_left] using hw⟩
  · refine ⟨List.nodup_append.mpr ⟨hnod, List.nodup_singleton v, fun a ha b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hv (h ▸ ha)⟩, fun i ↦ ?_⟩
    by_cases hi : i.1 < S.length
    · obtain ⟨w, hw⟩ := hfoot ⟨i.1, hi⟩
      rw [mem_lGrundyFootprint_iff] at hw
      refine ⟨w, (mem_lGrundyFootprint_iff G (S ++ [v]) i w).mpr
        ⟨by simpa [List.getElem_append_left hi] using hw.1, fun j hj ↦ ?_⟩⟩
      simpa [List.getElem_append_left (lt_trans hj hi)] using
        hw.2 ⟨j.1, lt_trans hj hi⟩ hj
    · have hieq : i.1 = S.length := by have := i.2; simp at this; omega
      rw [lGrundyFootprint_eq_sdiff_setNeighborSet_take]
      simpa [hieq, List.getElem_append_right le_rfl, List.take_left] using hvfoot

lemma IsLGrundySeq.nodup {G : SimpleGraph V} {S : List V} (hS : G.IsLGrundySeq S) : S.Nodup :=
  hS.1

/-- Any sublist of an L-Grundy sequence is again an L-Grundy sequence. -/
theorem IsLGrundySeq.sublist {G : SimpleGraph V} {T S : List V} (hsub : T.Sublist S)
    (hS : G.IsLGrundySeq S) : G.IsLGrundySeq T := by
  have hlift : ∀ {A B : List V}, A.Sublist B → ∀ i : Fin A.length,
      ∃ k : Fin B.length, B[k] = A[i] ∧ ∀ u ∈ A.take i, u ∈ B.take k := by
    intro A B hAB
    induction hAB with
    | slnil => intro i; exact Fin.elim0 i
    | cons _ _ ih =>
      intro i
      obtain ⟨k, hget, htake⟩ := ih i
      exact ⟨k.succ, hget, fun u hu ↦ List.mem_cons_of_mem _ (htake u hu)⟩
    | cons_cons a _ ih =>
      intro i
      rcases i with ⟨_ | m, hm⟩
      · exact ⟨0, rfl, fun _ hu ↦ by simp at hu⟩
      · obtain ⟨k, hget, htake⟩ := ih ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        refine ⟨k.succ, hget, fun u hu ↦ ?_⟩
        simp only [Fin.val_succ, List.take_succ_cons, List.mem_cons] at hu ⊢
        exact hu.imp id fun hu' ↦ htake u hu'
  refine ⟨hS.nodup.sublist hsub, fun i ↦ ?_⟩
  obtain ⟨k, hget, htake⟩ := hlift hsub i
  obtain ⟨w, hw⟩ := hS.2 k
  rw [lGrundyFootprint_eq_sdiff_setNeighborSet_take] at hw ⊢
  refine ⟨w, hget ▸ hw.1, fun hm ↦ hw.2 ?_⟩
  rw [mem_setNeighborSet] at hm ⊢
  obtain ⟨u, hu, hadj⟩ := hm
  exact ⟨u, htake u hu, hadj⟩

lemma IsLGrundySeq.take {G : SimpleGraph V} {S : List V} (hS : G.IsLGrundySeq S) (n : ℕ) :
    G.IsLGrundySeq (S.take n) :=
  hS.sublist (List.take_sublist n S)

/-- In a finite graph, every L-Grundy sequence has length at most `Nat.card V`. -/
theorem IsLGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsLGrundySeq S) : S.length ≤ Nat.card V := by
  simpa using Nat.card_le_card_of_injective (fun i : Fin S.length ↦ S[i])
    (List.nodup_iff_injective_getElem.mp hS.nodup)

/-- Every Grundy dominating sequence is an L-Grundy sequence. -/
theorem IsGrundySeq.isLGrundySeq {G : SimpleGraph V} {S : List V} (hS : G.IsGrundySeq S) :
    G.IsLGrundySeq S := by
  refine ⟨hS.nodup, fun i ↦ ?_⟩
  obtain ⟨w, hw⟩ := hS i
  rw [mem_grundyFootprint_iff] at hw
  exact ⟨w, (mem_lGrundyFootprint_iff G S i w).mpr
    ⟨hw.1, fun j hj hadj ↦ hw.2 j hj (Or.inr hadj)⟩⟩

/-- Every total Grundy dominating sequence is an L-Grundy sequence. -/
theorem IsTotalGrundySeq.isLGrundySeq {G : SimpleGraph V} {S : List V}
    (hS : G.IsTotalGrundySeq S) : G.IsLGrundySeq S := by
  refine ⟨hS.nodup, fun i ↦ ?_⟩
  obtain ⟨w, hw⟩ := hS i
  rw [mem_totalGrundyFootprint_iff] at hw
  exact ⟨w, (mem_lGrundyFootprint_iff G S i w).mpr ⟨Or.inr hw.1, hw.2⟩⟩

/-- Injecting an L-Grundy sequence of an induced subgraph back into the ambient graph preserves the
L-Grundy sequence property. -/
theorem IsLGrundySeq.map_coe_of_induce {G : SimpleGraph V} {U : Set V} {S : List U}
    (hS : (G.induce U).IsLGrundySeq S) : G.IsLGrundySeq (S.map Subtype.val) := by
  refine ⟨hS.nodup.map Subtype.val_injective, fun i ↦ ?_⟩
  have hi : i.1 < S.length := by simpa using i.2
  obtain ⟨w, hw⟩ := hS.2 ⟨i.1, hi⟩
  rw [mem_lGrundyFootprint_iff] at hw
  refine ⟨w.1, (mem_lGrundyFootprint_iff G (S.map Subtype.val) i w.1).mpr ⟨?_, fun j hj hm ↦ ?_⟩⟩
  · simpa [mem_closedNeighborSet, Subtype.ext_iff] using hw.1
  · exact hw.2 ⟨j.1, lt_trans hj hi⟩ hj (by simpa [mem_neighborSet] using hm)

/-- Lifting an L-Grundy sequence whose terms and witnesses lie in `U` produces an L-Grundy sequence
of `G.induce U`. -/
theorem IsLGrundySeq.induce_of_subset {G : SimpleGraph V} {U : Set V} {S : List V} (hSnod : S.Nodup)
    (hSU : ∀ v ∈ S, v ∈ U)
    (hW : ∀ i : Fin S.length, (G.lGrundyFootprint S i ∩ U).Nonempty) :
    (G.induce U).IsLGrundySeq (S.attach.map fun v ↦ ⟨v.1, hSU v.1 v.2⟩) := by
  let T : List U := S.attach.map fun v ↦ ⟨v.1, hSU v.1 v.2⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← List.nodup_map_iff Subtype.val_injective]
    simpa [T, List.map_map] using hSnod
  · have hi : i.1 < S.length := by simpa [T] using i.2
    obtain ⟨w, hw, hwU⟩ := hW ⟨i.1, hi⟩
    rw [mem_lGrundyFootprint_iff] at hw
    have hTi : (T[i] : V) = S[i.1]'hi := by simp [T]
    refine ⟨⟨w, hwU⟩, (mem_lGrundyFootprint_iff (G.induce U) T i ⟨w, hwU⟩).mpr ⟨?_, ?_⟩⟩
    · rw [mem_closedNeighborSet, Subtype.ext_iff, induce_adj, hTi]
      simpa [mem_closedNeighborSet] using hw.1
    · intro j hj hm
      have hj' : j.1 < S.length := lt_trans hj hi
      have hTj : (T[j] : V) = S[j.1]'hj' := by simp [T]
      rw [mem_neighborSet, induce_adj, hTj] at hm
      exact hw.2 ⟨j.1, hj'⟩ hj hm

/-- Graph isomorphisms preserve L-Grundy sequences. -/
theorem Iso.isLGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : List V) : H.IsLGrundySeq (S.map e) ↔ G.IsLGrundySeq S := by
  refine ⟨fun ⟨hnod, hfoot⟩ ↦ ⟨(List.nodup_map_iff e.injective).mp hnod, fun i ↦ ?_⟩,
    fun ⟨hnod, hfoot⟩ ↦ ⟨hnod.map e.injective, fun i ↦ ?_⟩⟩
  · have hi : i.1 < (S.map e).length := by simp [i.2]
    obtain ⟨w, hw⟩ := hfoot ⟨i.1, hi⟩
    rw [mem_lGrundyFootprint_iff] at hw
    refine ⟨e.symm w, (mem_lGrundyFootprint_iff G S i (e.symm w)).mpr ⟨?_, fun j hj hm ↦ ?_⟩⟩
    · have h1 := hw.1
      rw [mem_closedNeighborSet] at h1 ⊢
      exact h1.imp (fun h ↦ by simpa using congrArg e.symm h) fun h ↦ by
        simpa using e.symm.map_adj_iff.mpr h
    · refine hw.2 ⟨j.1, lt_trans hj hi⟩ hj ?_
      rw [mem_neighborSet] at hm ⊢
      simpa [List.getElem_map] using e.map_adj_iff.mpr hm
  · have hi : i.1 < S.length := by simpa using i.2
    obtain ⟨w, hw⟩ := hfoot ⟨i.1, hi⟩
    rw [mem_lGrundyFootprint_iff] at hw
    refine ⟨e w, (mem_lGrundyFootprint_iff H (S.map e) i (e w)).mpr ⟨?_, fun j hj hm ↦ ?_⟩⟩
    · have h1 := hw.1
      rw [mem_closedNeighborSet] at h1 ⊢
      exact h1.imp (fun h ↦ by simpa using congrArg e h) fun h ↦ by
        simpa using e.map_adj_iff.mpr h
    · exact hw.2 ⟨j.1, lt_trans hj hi⟩ hj (by simpa [mem_neighborSet, e.map_adj_iff] using hm)

/-- Positive witness for `SimpleGraph.IsLGrundySeq` on the nontrivial graph `pathGraph 3`. -/
theorem exists_isLGrundySeq_nontrivial :
    ∃ S : List (Fin 3), S.length = 3 ∧ (pathGraph 3).IsLGrundySeq S := by
  refine ⟨[0, 2, 1], rfl, by decide, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨0, (mem_lGrundyFootprint_iff ..).mpr ⟨by simp, fun j hj ↦ by cases hj⟩⟩
  · exact ⟨2, (mem_lGrundyFootprint_iff ..).mpr
      ⟨by simp, fun j hj ↦ by fin_cases j <;> simp_all [pathGraph_adj]⟩⟩
  · exact ⟨2, (mem_lGrundyFootprint_iff ..).mpr
      ⟨by simp [pathGraph_adj], fun j hj ↦ by fin_cases j <;> simp_all [pathGraph_adj]⟩⟩

/-- Negative witness for `SimpleGraph.IsLGrundySeq` on `⊤ : SimpleGraph (Fin 3)`:
any three distinct vertices fail the L-Grundy footprint condition. -/
theorem exists_not_isLGrundySeq_nontrivial :
    ∃ S : List (Fin 3), S.Nodup ∧ ¬ (⊤ : SimpleGraph (Fin 3)).IsLGrundySeq S := by
  refine ⟨[0, 1, 2], by decide, fun ⟨_, hfoot⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hfoot ⟨2, by decide⟩
  rw [mem_lGrundyFootprint_iff] at hw
  fin_cases w
  · exact hw.2 ⟨1, by decide⟩ (by decide) (by decide)
  · exact hw.2 ⟨0, by decide⟩ (by decide) (by decide)
  · exact hw.2 ⟨0, by decide⟩ (by decide) (by decide)

end LGrundySeq

/-! ### 2. L-Grundy Domination Number and Basic Bounds -/

section LGrundyDominationNumber

variable {V W : Type*}

/-- The **L-Grundy domination number** $\gamma_{\mathrm{gr}}^L(G)$: the maximum length of an
L-Grundy sequence of `G`. -/
noncomputable def lGrundyDominationNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : List V, G.IsLGrundySeq S ∧ S.length = k}

lemma lGrundyDominationNumber_def (G : SimpleGraph V) :
    G.lGrundyDominationNumber = sSup {k : ℕ | ∃ S : List V, G.IsLGrundySeq S ∧ S.length = k} :=
  rfl

lemma bddAbove_lGrundySeq_lengths [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : List V, G.IsLGrundySeq S ∧ S.length = k} :=
  ⟨Nat.card V, fun _ ⟨_, hS, hlen⟩ ↦ hlen ▸ hS.length_le_natCard⟩

lemma IsLGrundySeq.length_le_lGrundyDominationNumber [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsLGrundySeq S) : S.length ≤ G.lGrundyDominationNumber :=
  le_csSup (bddAbove_lGrundySeq_lengths G) ⟨S, hS, rfl⟩

lemma lGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    G.lGrundyDominationNumber ≤ n ↔ ∀ S : List V, G.IsLGrundySeq S → S.length ≤ n := by
  rw [lGrundyDominationNumber, csSup_le_iff (bddAbove_lGrundySeq_lengths G)
    ⟨0, [], G.isLGrundySeq_nil, rfl⟩]
  exact ⟨fun h S hS ↦ h S.length ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hlen⟩ ↦ hlen ▸ h S hS⟩

/-- Every finite graph admits an L-Grundy sequence attaining $\gamma_{\mathrm{gr}}^L(G)$. -/
theorem exists_isLGrundySeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, G.IsLGrundySeq S ∧ S.length = G.lGrundyDominationNumber :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : List V, G.IsLGrundySeq S ∧ S.length = k})
    ⟨0, [], G.isLGrundySeq_nil, rfl⟩ (bddAbove_lGrundySeq_lengths G)

lemma lGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.lGrundyDominationNumber ≤ Nat.card V :=
  (lGrundyDominationNumber_le_iff G _).mpr fun _ hS ↦ hS.length_le_natCard

lemma lGrundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.lGrundyDominationNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.lGrundyDominationNumber_le_natCard

lemma one_le_lGrundyDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.lGrundyDominationNumber :=
  let ⟨v⟩ := ‹Nonempty V›; (G.isLGrundySeq_singleton v).length_le_lGrundyDominationNumber

@[simp] lemma lGrundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.lGrundyDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero ((G.lGrundyDominationNumber_le_natCard).trans_eq Nat.card_of_isEmpty)

@[grind =] lemma lGrundyDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.lGrundyDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by have := G.one_le_lGrundyDominationNumber; omega,
    fun _ ↦ G.lGrundyDominationNumber_of_isEmpty⟩

/-- Every maximum-length L-Grundy sequence of a finite graph dominates the entire vertex set. -/
theorem IsLGrundySeq.isDominatingSet_of_length_eq [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsLGrundySeq S) (hlen : S.length = G.lGrundyDominationNumber) :
    G.IsDominatingSet {v : V | v ∈ S} := by
  refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
  by_contra hnot
  have hnot_mem : v ∉ G.setNeighborSet {u : V | u ∈ S} := fun hm ↦ by
    rw [mem_setNeighborSet] at hm
    obtain ⟨u, hu, huv⟩ := hm
    exact hnot ⟨u, hu, huv.symm⟩
  have hS' : G.IsLGrundySeq (S ++ [v]) :=
    (G.isLGrundySeq_concat_iff S v).mpr ⟨hS, hv, v, Or.inl rfl, hnot_mem⟩
  have hle := hS'.length_le_lGrundyDominationNumber
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- Every finite graph satisfies $\gamma_{\mathrm{gr}}(G) \le \gamma_{\mathrm{gr}}^L(G)$. -/
theorem grundyDominationNumber_le_lGrundyDominationNumber [Finite V] (G : SimpleGraph V) :
    G.grundyDominationNumber ≤ G.lGrundyDominationNumber := by
  obtain ⟨S, hS, hlen⟩ := G.exists_isGrundySeq_length_eq
  exact hlen ▸ hS.isLGrundySeq.length_le_lGrundyDominationNumber

/-- Every finite graph satisfies $\gamma_{\mathrm{gr}}^t(G) \le \gamma_{\mathrm{gr}}^L(G)$. -/
theorem totalGrundyDominationNumber_le_lGrundyDominationNumber [Finite V] (G : SimpleGraph V) :
    G.totalGrundyDominationNumber ≤ G.lGrundyDominationNumber := by
  obtain ⟨S, hS, hlen⟩ := G.exists_isTotalGrundySeq_length_eq
  exact hlen ▸ hS.isLGrundySeq.length_le_lGrundyDominationNumber

/-- The L-Grundy domination number is monotone with respect to induced subgraphs. -/
theorem lGrundyDominationNumber_induce_le [Finite V] (G : SimpleGraph V) (U : Set V) :
    (G.induce U).lGrundyDominationNumber ≤ G.lGrundyDominationNumber := by
  obtain ⟨S, hS, hlen⟩ := (G.induce U).exists_isLGrundySeq_length_eq
  simpa [hlen] using hS.map_coe_of_induce.length_le_lGrundyDominationNumber

/-- Graph isomorphisms preserve the L-Grundy domination number. -/
theorem Iso.lGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.lGrundyDominationNumber = H.lGrundyDominationNumber := by
  rw [lGrundyDominationNumber_def, lGrundyDominationNumber_def]
  congr 1; ext k
  exact ⟨fun ⟨S, hS, hlen⟩ ↦ ⟨S.map e, (e.isLGrundySeq_map_iff S).mpr hS, by simp [hlen]⟩,
    fun ⟨T, hT, hlen⟩ ↦ ⟨T.map e.symm, (e.symm.isLGrundySeq_map_iff T).mpr hT, by simp [hlen]⟩⟩

/-- The edgeless graph on a finite vertex set has L-Grundy domination number `Nat.card V`. -/
theorem lGrundyDominationNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).lGrundyDominationNumber = Nat.card V :=
  le_antisymm (lGrundyDominationNumber_le_natCard ⊥)
    ((grundyDominationNumber_bot (V := V)) ▸ grundyDominationNumber_le_lGrundyDominationNumber ⊥)

/-- Any complete graph on at most one vertex has L-Grundy domination number `Nat.card V`. -/
@[simp] theorem lGrundyDominationNumber_top_of_subsingleton [Subsingleton V] :
    (⊤ : SimpleGraph V).lGrundyDominationNumber = Nat.card V := by
  rw [show (⊤ : SimpleGraph V) = ⊥ from Subsingleton.elim _ _, lGrundyDominationNumber_bot]

/-- Every finite complete graph on at least two vertices has L-Grundy domination number `2`. -/
theorem lGrundyDominationNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).lGrundyDominationNumber = 2 := by
  refine le_antisymm ((lGrundyDominationNumber_le_iff ⊤ 2).mpr fun S hS ↦ ?_) ?_
  · by_contra hlt
    have h01 : S[0]'(by omega) ≠ S[1]'(by omega) :=
      (List.nodup_iff_injective_getElem.mp hS.nodup).ne
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (by simp)
    obtain ⟨w, hw⟩ := hS.2 ⟨2, by omega⟩
    rw [mem_lGrundyFootprint_iff] at hw
    by_cases hw0 : S[0]'(by omega) = w
    · exact hw.2 ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [mem_neighborSet, ← hw0] using h01)
    · exact hw.2 ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [mem_neighborSet] using Ne.symm hw0)
  · exact (totalGrundyDominationNumber_top (V := V)) ▸
      totalGrundyDominationNumber_le_lGrundyDominationNumber ⊤

/-- The L-Grundy domination number is additive over disjoint unions of finite graphs. -/
theorem lGrundyDominationNumber_sum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).lGrundyDominationNumber =
      G.lGrundyDominationNumber + H.lGrundyDominationNumber := by
  refine le_antisymm ((lGrundyDominationNumber_le_iff (G ⊕g H) _).mpr fun U hU ↦ ?_) ?_
  · let pL : V ⊕ W → Option V := fun | .inl v => some v | .inr _ => none
    let pR : V ⊕ W → Option W := fun | .inl _ => none | .inr w => some w
    have hL_inj : ∀ {x y : V ⊕ W} {a : V}, pL x = some a → pL y = some a → x = y := by
      intro x y a hx hy; cases x <;> cases y <;> simp_all [pL]
    have hR_inj : ∀ {x y : V ⊕ W} {b : W}, pR x = some b → pR y = some b → x = y := by
      intro x y b hx hy; cases x <;> cases y <;> simp_all [pR]
    have hProj : G.IsLGrundySeq (U.filterMap pL) ∧ H.IsLGrundySeq (U.filterMap pR) ∧
        (U.filterMap pL).length + (U.filterMap pR).length = U.length := by
      induction U using List.reverseRecOn with
      | nil => exact ⟨G.isLGrundySeq_nil, H.isLGrundySeq_nil, rfl⟩
      | append_singleton U₀ x ih =>
        rw [isLGrundySeq_concat_iff] at hU
        obtain ⟨hS, hT, hlen⟩ := ih hU.1
        rcases x with v | w
        · simp only [List.filterMap_append, show [Sum.inl v].filterMap pL = [v] from rfl,
            show [Sum.inl v].filterMap pR = [] from rfl, List.append_nil, List.length_append,
            List.length_singleton]
          refine ⟨(G.isLGrundySeq_concat_iff _ v).mpr ⟨hS, fun hv ↦ ?_, ?_⟩, hT, by omega⟩
          · obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.mp hv
            exact hU.2.1 ((hL_inj (x := y) (y := .inl v) hyp rfl) ▸ hy)
          · obtain ⟨z, hz1, hz2⟩ := hU.2.2
            rcases z with a | b
            · refine ⟨a, by simpa [mem_closedNeighborSet] using hz1, fun hm ↦ hz2 ?_⟩
              rw [mem_setNeighborSet] at hm ⊢
              obtain ⟨u, hu, hau⟩ := hm
              obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.mp hu
              have hyu : y = Sum.inl u := hL_inj hyp (rfl : pL (.inl u) = some u)
              exact ⟨y, hy, by rw [hyu]; simpa using hau⟩
            · simp [mem_closedNeighborSet] at hz1
        · simp only [List.filterMap_append, show [Sum.inr w].filterMap pL = [] from rfl,
            show [Sum.inr w].filterMap pR = [w] from rfl, List.append_nil, List.length_append,
            List.length_singleton]
          refine ⟨hS, (H.isLGrundySeq_concat_iff _ w).mpr ⟨hT, fun hw ↦ ?_, ?_⟩, by omega⟩
          · obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.mp hw
            exact hU.2.1 ((hR_inj (x := y) (y := .inr w) hyp rfl) ▸ hy)
          · obtain ⟨z, hz1, hz2⟩ := hU.2.2
            rcases z with a | b
            · simp [mem_closedNeighborSet] at hz1
            · refine ⟨b, by simpa [mem_closedNeighborSet] using hz1, fun hm ↦ hz2 ?_⟩
              rw [mem_setNeighborSet] at hm ⊢
              obtain ⟨u, hu, hbu⟩ := hm
              obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.mp hu
              have hyu : y = Sum.inr u := hR_inj hyp (rfl : pR (.inr u) = some u)
              exact ⟨y, hy, by rw [hyu]; simpa using hbu⟩
    rw [← hProj.2.2]
    exact Nat.add_le_add hProj.1.length_le_lGrundyDominationNumber
      hProj.2.1.length_le_lGrundyDominationNumber
  · obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
    obtain ⟨T, hT, hTlen⟩ := H.exists_isLGrundySeq_length_eq
    have hApp : (G ⊕g H).IsLGrundySeq (S.map Sum.inl ++ T.map Sum.inr) := by
      clear hTlen
      induction T using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, List.append_nil]
        refine ⟨hS.nodup.map Sum.inl_injective, fun i ↦ ?_⟩
        have hi : i.1 < S.length := by simpa using i.2
        obtain ⟨w, hw⟩ := hS.2 ⟨i.1, hi⟩
        rw [mem_lGrundyFootprint_iff] at hw
        refine ⟨Sum.inl w, (mem_lGrundyFootprint_iff (G ⊕g H) _ i (Sum.inl w)).mpr ⟨?_, ?_⟩⟩
        · simpa [mem_closedNeighborSet] using hw.1
        · intro j hj hm
          exact hw.2 ⟨j.1, lt_trans hj hi⟩ hj (by simpa [mem_neighborSet] using hm)
      | append_singleton T₀ w ih =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc, isLGrundySeq_concat_iff]
        rw [isLGrundySeq_concat_iff] at hT
        obtain ⟨b, hb1, hb2⟩ := hT.2.2
        refine ⟨ih hT.1, fun hm ↦ ?_, Sum.inr b, ?_, fun hm ↦ ?_⟩
        · simp only [List.mem_append, List.mem_map] at hm
          rcases hm with ⟨_, _, h⟩ | ⟨u, hu, h⟩
          · exact Sum.inl_ne_inr h
          · exact hT.2.1 (Sum.inr.inj h ▸ hu)
        · simpa [mem_closedNeighborSet] using hb1
        · rw [mem_setNeighborSet] at hm
          obtain ⟨x, hx, hbx⟩ := hm
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hx
          rcases hx with ⟨_, _, rfl⟩ | ⟨y, hy, rfl⟩
          · simp at hbx
          · exact hb2 ((mem_setNeighborSet H {u | u ∈ T₀} b).mpr ⟨y, hy, by simpa using hbx⟩)
    simpa [hSlen, hTlen] using hApp.length_le_lGrundyDominationNumber

end LGrundyDominationNumber

/-! ### 3. Full-Order Graphs and Finite Forests -/

section FullOrderAndForests

variable {V : Type*}

/-- **Brešar–Gologranc–Henning–Kos (2020) degree criterion**: every nonempty finite graph with
$\gamma_{\mathrm{gr}}^L(G) = |V(G)|$ possesses a vertex whose open neighborhood has cardinality at
most `1`. -/
theorem exists_ncard_neighborSet_le_one_of_lGrundyDominationNumber_eq_natCard
    [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : G.lGrundyDominationNumber = Nat.card V) :
    ∃ u : V, (G.neighborSet u).ncard ≤ 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
  have hcard : S.length = Fintype.card V := by
    rw [hSlen, h, Nat.card_eq_fintype_card]
  have hmem_all : ∀ x : V, x ∈ S := fun x ↦ by
    rw [← List.mem_toFinset, Finset.eq_univ_of_card S.toFinset
      (by rw [List.toFinset_card_of_nodup hS.nodup, hcard])]
    exact Finset.mem_univ x
  have hpos : 0 < S.length := by rw [hcard]; exact Fintype.card_pos
  let lastIdx : Fin S.length := ⟨S.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  let v : V := S[lastIdx]
  obtain ⟨w, hw⟩ := hS.2 lastIdx
  rw [mem_lGrundyFootprint_iff] at hw
  have hnot_later : ∀ x : V, x ≠ v → ¬ G.Adj x w := fun x hxv hxw ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem_all x)
    have hlt : j < S.length - 1 := by
      refine lt_of_le_of_ne (Nat.le_sub_one_of_lt hj) fun heq ↦ hxv ?_
      simp [v, lastIdx, heq]
    exact hw.2 ⟨j, hj⟩ hlt hxw
  refine ⟨w, ?_⟩
  rcases hw.1 with hwv | hvw
  · have hemp : G.neighborSet w = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hwx ↦
      hnot_later x (fun hxv ↦ G.ne_of_adj hwx (hwv.trans hxv.symm)) hwx.symm
    simp [hemp]
  · have hsub : G.neighborSet w ⊆ {v} := fun x hwx ↦ by
      by_contra hxv
      exact hnot_later x hxv hwx.symm
    simpa using Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Finset-degree formulation of the Brešar–Gologranc–Henning–Kos criterion: if
$\gamma_{\mathrm{gr}}^L(G) = |V(G)|$ on a nonempty finite graph, then some vertex has degree at most
`1`. -/
theorem exists_degree_le_one_of_lGrundyDominationNumber_eq_card
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.lGrundyDominationNumber = Fintype.card V) :
    ∃ u : V, G.degree u ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ncard_neighborSet_le_one_of_lGrundyDominationNumber_eq_natCard
    (G := G) (h.trans Nat.card_eq_fintype_card.symm)
  exact ⟨u, by simpa [SimpleGraph.ncard_neighborSet] using hu⟩

/-- **Minimum-degree upper bound for full-order graphs**: if every vertex of a nonempty finite graph
has degree at least `2`, then $\gamma_{\mathrm{gr}}^L(G) \le |V(G)| - 1$. -/
theorem lGrundyDominationNumber_le_card_sub_one_of_two_le_degree
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.lGrundyDominationNumber ≤ Fintype.card V - 1 := by
  have hle := G.lGrundyDominationNumber_le_card
  have hne : G.lGrundyDominationNumber ≠ Fintype.card V := fun heq ↦ by
    obtain ⟨u, hu⟩ := exists_degree_le_one_of_lGrundyDominationNumber_eq_card heq
    have := hdeg u
    omega
  omega

private lemma lGrundyDominationNumber_eq_of_isAcyclic_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsAcyclic → Nat.card V = n → G.lGrundyDominationNumber = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hG hcard
    classical
    have : Fintype V := Fintype.ofFinite V
    have hfcard : Fintype.card V = n := by rwa [← Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hfcard
      exact G.lGrundyDominationNumber_of_isEmpty
    · have : Nonempty V := Fintype.card_pos_iff.mp (hfcard ▸ hn)
      refine le_antisymm (G.lGrundyDominationNumber_le_natCard.trans_eq hcard) ?_
      obtain ⟨v₀, hv₀⟩ := hG.exists_degree_le_one
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv₀ with hv0 | hv1
      · have hiso : ∀ w : V, ¬ G.Adj v₀ w := fun w hw ↦ by
          have : 0 < G.degree v₀ :=
            Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v₀ w).mpr hw⟩
          omega
        let U : Set V := ({v₀} : Set V)ᶜ
        have hUcard : Nat.card U = n - 1 := by
          rw [Nat.card_eq_fintype_card,
            Fintype.card_of_subtype (Finset.univ.erase v₀) (fun x ↦ by simp [U]),
            Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hfcard]
        have hIH := ih (n - 1) (Nat.sub_lt hn Nat.zero_lt_one) (G.induce U) (hG.induce U) hUcard
        obtain ⟨S', hS', hS'len⟩ := (G.induce U).exists_isLGrundySeq_length_eq
        have hS : G.IsLGrundySeq (S'.map Subtype.val ++ [v₀]) := by
          rw [isLGrundySeq_concat_iff]
          refine ⟨hS'.map_coe_of_induce, fun hm ↦ ?_, v₀, Or.inl rfl, fun hm ↦ ?_⟩
          · obtain ⟨⟨a, ha⟩, _, heq⟩ := List.mem_map.mp hm
            exact ha (heq : a = v₀)
          · rw [mem_setNeighborSet] at hm
            obtain ⟨u, _, huv⟩ := hm
            exact hiso u huv.symm
        have hlen := hS.length_le_lGrundyDominationNumber
        simp only [List.length_append, List.length_map, List.length_singleton, hS'len, hIH] at hlen
        omega
      · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hv1
        have hadj : G.Adj v₀ v₁ :=
          (G.mem_neighborFinset v₀ v₁).mp (hv₁_eq ▸ Finset.mem_singleton_self v₁)
        have huniq : ∀ w : V, G.Adj v₀ w → w = v₁ := fun w hw ↦ by
          have hwmem : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).mpr hw
          rw [hv₁_eq, Finset.mem_singleton] at hwmem
          exact hwmem
        have hne : v₀ ≠ v₁ := G.ne_of_adj hadj
        let U : Set V := ({v₀, v₁} : Set V)ᶜ
        have h2le : 2 ≤ n := by
          have := Fintype.one_lt_card_iff.mpr ⟨v₀, v₁, hne⟩
          omega
        have hUcard : Nat.card U = n - 2 := by
          rw [Nat.card_eq_fintype_card,
            Fintype.card_of_subtype ((Finset.univ.erase v₀).erase v₁)
              (fun x ↦ by simp [U, and_comm]),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v₁⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hfcard]
          omega
        have hIH := ih (n - 2) (by omega) (G.induce U) (hG.induce U) hUcard
        obtain ⟨S', hS', hS'len⟩ := (G.induce U).exists_isLGrundySeq_length_eq
        let M : List V := S'.map Subtype.val
        have hM_nodup : M.Nodup := hS'.nodup.map Subtype.val_injective
        have hM_mem : ∀ x ∈ M, x ≠ v₀ ∧ x ≠ v₁ := fun x hx ↦ by
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.mp hx
          simpa [U] using ha
        have hS : G.IsLGrundySeq ([v₀] ++ M ++ [v₁]) := by
          rw [isLGrundySeq_concat_iff]
          refine ⟨⟨?_, fun i ↦ ?_⟩, ?_, v₀, Or.inr hadj.symm, fun hm ↦ ?_⟩
          · rw [List.singleton_append, List.nodup_cons]
            exact ⟨fun hv0M ↦ (hM_mem v₀ hv0M).1 rfl, hM_nodup⟩
          · rcases i with ⟨_ | m, hi⟩
            · exact ⟨v₀, (mem_lGrundyFootprint_iff G ([v₀] ++ M) ⟨0, hi⟩ v₀).mpr
                ⟨Or.inl rfl, fun j hj ↦ by have : j.1 < 0 := hj; omega⟩⟩
            · have hm : m < S'.length := by simp [M] at hi; omega
              obtain ⟨y, hy⟩ := hS'.2 ⟨m, hm⟩
              rw [mem_lGrundyFootprint_iff] at hy
              have hget : ([v₀] ++ M)[m + 1]'hi = (S'[m] : V) := by simp [M]
              refine ⟨y.1, (mem_lGrundyFootprint_iff G ([v₀] ++ M) ⟨m + 1, hi⟩ y.1).mpr
                ⟨?_, fun j hj hjn ↦ ?_⟩⟩
              · rw [mem_closedNeighborSet, Fin.getElem_fin, hget]
                simpa [mem_closedNeighborSet, Subtype.ext_iff] using hy.1
              · rcases j with ⟨_ | r, hj'⟩
                · have hyU : (y : V) ∉ ({v₀, v₁} : Set V) := y.2
                  exact hyU (Or.inr (huniq y.1 (by simpa [mem_neighborSet] using hjn)))
                · have hrm : r < m := by have : r + 1 < m + 1 := hj; omega
                  have hr : r < S'.length := lt_trans hrm hm
                  have hgetr : ([v₀] ++ M)[r + 1]'hj' = (S'[r] : V) := by simp [M]
                  rw [mem_neighborSet, Fin.getElem_fin, hgetr] at hjn
                  exact hy.2 ⟨r, hr⟩ hrm hjn
          · simp only [List.mem_cons, M, List.singleton_append]
            rintro (rfl | hm)
            · exact hne rfl
            · exact (hM_mem v₁ hm).2 rfl
          · rw [mem_setNeighborSet] at hm
            obtain ⟨x, hx, hxv0⟩ := hm
            simp only [Set.mem_ofPred_eq, List.singleton_append, List.mem_cons] at hx
            rcases hx with rfl | hxM
            · exact G.ne_of_adj hxv0 rfl
            · exact (hM_mem x hxM).2 (huniq x hxv0.symm)
        have hlen := hS.length_le_lGrundyDominationNumber
        simp only [List.length_append, List.length_singleton, M, List.length_map,
          hS'len, hIH] at hlen
        omega

/-- **Forest L-Grundy theorem** (Brešar–Gologranc–Henning–Kos): every finite forest (acyclic simple
graph) `G` has L-Grundy domination number equal to `Nat.card V`. -/
theorem IsAcyclic.lGrundyDominationNumber_eq_natCard [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.lGrundyDominationNumber = Nat.card V :=
  lGrundyDominationNumber_eq_of_isAcyclic_aux (Nat.card V) G hG rfl

/-- Every finite tree has L-Grundy domination number equal to its number of vertices. -/
theorem IsTree.lGrundyDominationNumber_eq_natCard [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) : G.lGrundyDominationNumber = Nat.card V :=
  hG.isAcyclic.lGrundyDominationNumber_eq_natCard

/-- Every path graph `pathGraph n` has L-Grundy domination number `n`. -/
@[simp] theorem lGrundyDominationNumber_pathGraph (n : ℕ) :
    (pathGraph n).lGrundyDominationNumber = n := by
  simpa using (isAcyclic_pathGraph n).lGrundyDominationNumber_eq_natCard

/-- Every finite star graph `starGraph r` has L-Grundy domination number `Nat.card V`. -/
theorem lGrundyDominationNumber_starGraph [Finite V] (r : V) :
    (starGraph r).lGrundyDominationNumber = Nat.card V :=
  (isAcyclic_starGraph r).lGrundyDominationNumber_eq_natCard

end FullOrderAndForests

end SimpleGraph
