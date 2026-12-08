module

public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Minimum-Degree Cores, Klein–Schönheim Decompositions, and Ramsey Core Numbers

This module develops minimum-degree cores (`SimpleGraph.HasNonemptyCore`), sharp edge upper bounds
for `d`-degenerate finite graphs, the constructive Klein–Schönheim complete-graph decomposition
into degenerate color classes, and Bickle's multicolor Ramsey core number formula
(`SimpleGraph.ramseyCore`).

## Main declarations

- `SimpleGraph.HasNonemptyCore`, `SimpleGraph.hasNonemptyCore_def`,
  `SimpleGraph.hasNonemptyCore_iff`, `SimpleGraph.HasNonemptyCore.of_hom_injective`,
  `SimpleGraph.HasNonemptyCore.mono_graph`, `SimpleGraph.HasNonemptyCore.of_embedding`,
  `SimpleGraph.HasNonemptyCore.anti_threshold`, `SimpleGraph.Iso.hasNonemptyCore_iff`,
  `SimpleGraph.hasNonemptyCore_zero_iff`, `SimpleGraph.not_hasNonemptyCore_bot`,
  `SimpleGraph.hasNonemptyCore_iff_exists_set_ncard`,
  `SimpleGraph.not_hasNonemptyCore_iff_isSubgraphDegenerate`,
  `SimpleGraph.not_hasNonemptyCore_iff_isDegenerate`
- `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_choose`,
  `SimpleGraph.IsDegenerate.card_edgeFinset_le_mul_sub_choose`
- `SimpleGraph.exists_topEdgeLabeling_isDegenerate`,
  `SimpleGraph.exists_topEdgeLabeling_not_hasNonemptyCore`
- `SimpleGraph.ramseyCore`, `SimpleGraph.ramseyCore_def`,
  `SimpleGraph.isLeast_ramseyCore`, `SimpleGraph.ramseyCore_eq_add_of_choose_le_lt`,
  `SimpleGraph.intCast_ramseyCore_eq_add_ceil`, `SimpleGraph.ramseyCore_eq_add_natCeil`,
  `SimpleGraph.ramseyCore_comp_equiv`, `SimpleGraph.ramseyCore_pair_two_left`
- `SimpleGraph.hasNonemptyCore_witness_completeGraph_fin_four`,
  `SimpleGraph.hasNonemptyCore_witness_pathGraph_four`,
  `SimpleGraph.hasNonemptyCore_witness_cycleGraph_four`,
  `SimpleGraph.ramseyCore_pair_one_three`, `SimpleGraph.ramseyCore_pair_two_two`,
  `SimpleGraph.ramseyCore_pair_two_three`, `SimpleGraph.ramseyCore_triple_two`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Minimum-Degree Cores -/

section NonemptyCore

variable {V W : Type*}

/-- A simple graph `G` has a *nonempty `t`-core* if `G` contains a subgraph `H` with nonempty
vertex set `H.verts` in which every vertex `v ∈ H.verts` has extended neighborhood cardinality
at least `t` (`(t : ENat) ≤ (H.neighborSet v).encard`). -/
def HasNonemptyCore (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧ ∀ v ∈ H.verts, (t : ENat) ≤ (H.neighborSet v).encard

/-- Definitional expansion of `SimpleGraph.HasNonemptyCore`. -/
theorem hasNonemptyCore_def (G : SimpleGraph V) (t : ℕ) :
    G.HasNonemptyCore t =
      (∃ H : G.Subgraph, H.verts.Nonempty ∧
        ∀ v ∈ H.verts, (t : ENat) ≤ (H.neighborSet v).encard) :=
  rfl

-- `@[simp]` omitted on `hasNonemptyCore_iff` so `hasNonemptyCore_zero_iff` and
-- `not_hasNonemptyCore_bot` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.HasNonemptyCore`. -/
@[grind =]
theorem hasNonemptyCore_iff {G : SimpleGraph V} {t : ℕ} :
    G.HasNonemptyCore t ↔
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        ∀ v ∈ H.verts, (t : ENat) ≤ (H.neighborSet v).encard :=
  Iff.rfl

/-- Pushing forward along an injective graph homomorphism preserves
`SimpleGraph.HasNonemptyCore`. -/
theorem HasNonemptyCore.of_hom_injective {G : SimpleGraph V} {G' : SimpleGraph W} {t : ℕ}
    (h : G.HasNonemptyCore t) (f : G →g G') (hf : Function.Injective f) :
    G'.HasNonemptyCore t := by
  obtain ⟨H, hne, hdeg⟩ := h
  refine ⟨H.map f, hne.image f, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hsub : f '' H.neighborSet v ⊆ (H.map f).neighborSet (f v) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨v, w, hw, rfl, rfl⟩
  calc (t : ENat) ≤ (H.neighborSet v).encard := hdeg v hv
    _ = (f '' H.neighborSet v).encard := (hf.encard_image _).symm
    _ ≤ ((H.map f).neighborSet (f v)).encard := Set.encard_le_encard hsub

/-- `SimpleGraph.HasNonemptyCore` is monotone with respect to spanning supergraphs. -/
theorem HasNonemptyCore.mono_graph {G G' : SimpleGraph V} {t : ℕ}
    (h : G.HasNonemptyCore t) (hle : G ≤ G') : G'.HasNonemptyCore t :=
  h.of_hom_injective (Hom.ofLE hle) Function.injective_id

/-- Induced embeddings preserve `SimpleGraph.HasNonemptyCore` covariantly. -/
theorem HasNonemptyCore.of_embedding {G : SimpleGraph V} {G' : SimpleGraph W} {t : ℕ}
    (h : G.HasNonemptyCore t) (f : G ↪g G') : G'.HasNonemptyCore t :=
  h.of_hom_injective f.toHom f.injective

/-- `SimpleGraph.HasNonemptyCore` is antitone in the minimum-degree threshold `t`. -/
theorem HasNonemptyCore.anti_threshold {G : SimpleGraph V} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : G.HasNonemptyCore t₂) : G.HasNonemptyCore t₁ := by
  obtain ⟨H, hne, hdeg⟩ := h
  exact ⟨H, hne, fun v hv ↦ (Nat.cast_le.mpr hle).trans (hdeg v hv)⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasNonemptyCore`. -/
theorem Iso.hasNonemptyCore_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {t : ℕ} :
    G.HasNonemptyCore t ↔ G'.HasNonemptyCore t :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- A simple graph `G` has a nonempty `0`-core if and only if its vertex type `V` is nonempty. -/
@[simp]
theorem hasNonemptyCore_zero_iff {G : SimpleGraph V} :
    G.HasNonemptyCore 0 ↔ Nonempty V := by
  refine ⟨fun ⟨H, ⟨v, _⟩, _⟩ ↦ ⟨v⟩, fun ⟨v⟩ ↦ ?_⟩
  exact ⟨G.singletonSubgraph v, ⟨v, Set.mem_singleton v⟩, fun _ _ ↦ zero_le⟩

/-- For `1 ≤ t`, the edgeless graph `⊥` has no nonempty `t`-core. -/
@[simp]
theorem not_hasNonemptyCore_bot {t : ℕ} (ht : 1 ≤ t) :
    ¬ (⊥ : SimpleGraph V).HasNonemptyCore t := by
  rintro ⟨H, ⟨v, hv⟩, hdeg⟩
  have hempty : H.neighborSet v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ H.adj_sub hw
  have hle : (t : ENat) ≤ 0 := by simpa [hempty] using hdeg v hv
  have h1 : (1 : ENat) ≤ 0 := (Nat.cast_le.mpr ht).trans hle
  exact absurd h1 (by simp)

/-- On an empty vertex type, no simple graph has a nonempty `t`-core. -/
theorem not_hasNonemptyCore_of_isEmpty [IsEmpty V] {G : SimpleGraph V} {t : ℕ} :
    ¬ G.HasNonemptyCore t :=
  fun ⟨_, ⟨v, _⟩, _⟩ ↦ isEmptyElim v

/-- On a finite vertex type, `G` has a nonempty `t`-core if and only if there exists a nonempty
subset `S : Set V` in which every vertex `v ∈ S` has at least `t` `G`-neighbors in `S`. -/
theorem hasNonemptyCore_iff_exists_set_ncard [Finite V] {G : SimpleGraph V} {t : ℕ} :
    G.HasNonemptyCore t ↔ ∃ S : Set V, S.Nonempty ∧ ∀ v ∈ S, t ≤ {w ∈ S | G.Adj v w}.ncard := by
  constructor
  · rintro ⟨H, hne, hdeg⟩
    refine ⟨H.verts, hne, fun v hv ↦ ?_⟩
    have hsub : H.neighborSet v ⊆ {w ∈ H.verts | G.Adj v w} :=
      fun w hw ↦ ⟨H.edge_vert hw.symm, H.adj_sub hw⟩
    have hcast : (t : ENat) ≤ ({w ∈ H.verts | G.Adj v w}.ncard : ENat) := by
      rw [(Set.toFinite {w ∈ H.verts | G.Adj v w}).cast_ncard_eq]
      exact (hdeg v hv).trans (Set.encard_le_encard hsub)
    exact Nat.cast_le.mp hcast
  · rintro ⟨S, hne, hdeg⟩
    refine ⟨(⊤ : G.Subgraph).induce S, hne, fun v hv ↦ ?_⟩
    have heq : ((⊤ : G.Subgraph).induce S).neighborSet v = {w ∈ S | G.Adj v w} := by
      ext w
      exact ⟨fun hw ↦ ⟨hw.2.1, hw.2.2⟩, fun hw ↦ ⟨hv, hw.1, hw.2⟩⟩
    rw [heq, ← (Set.toFinite {w ∈ S | G.Adj v w}).cast_ncard_eq]
    exact Nat.cast_le.mpr (hdeg v hv)

/-- On a finite vertex type and for `1 ≤ t`, `G` fails to have a nonempty `t`-core if and only if
`G` is `(t - 1)`-subgraph-degenerate. -/
theorem not_hasNonemptyCore_iff_isSubgraphDegenerate [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : ¬ G.HasNonemptyCore t ↔ G.IsSubgraphDegenerate (t - 1) := by
  rw [hasNonemptyCore_iff_exists_set_ncard, isSubgraphDegenerate_iff]
  push Not
  refine ⟨fun h S _ hSne ↦ ?_, fun h S hSne ↦ ?_⟩
  · obtain ⟨v, hv, hlt⟩ := h S hSne
    exact ⟨v, hv, by omega⟩
  · obtain ⟨v, hv, hle⟩ := h S (Set.toFinite S) hSne
    exact ⟨v, hv, by omega⟩

/-- On a finite vertex type and for `1 ≤ t`, `G` fails to have a nonempty `t`-core if and only if
`G` is `(t - 1)`-degenerate. -/
theorem not_hasNonemptyCore_iff_isDegenerate [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : ¬ G.HasNonemptyCore t ↔ G.IsDegenerate (t - 1) :=
  (not_hasNonemptyCore_iff_isSubgraphDegenerate ht).trans isSubgraphDegenerate_iff_isDegenerate

/-- On a finite vertex type and for `1 ≤ t`, `G` has a nonempty `t`-core if and only if `G` is not
`(t - 1)`-subgraph-degenerate. -/
theorem hasNonemptyCore_iff_not_isSubgraphDegenerate [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : G.HasNonemptyCore t ↔ ¬ G.IsSubgraphDegenerate (t - 1) :=
  (not_iff_comm.mp (not_hasNonemptyCore_iff_isSubgraphDegenerate ht)).symm

/-- On a finite vertex type and for `1 ≤ t`, `G` has a nonempty `t`-core if and only if `G` is not
`(t - 1)`-degenerate. -/
theorem hasNonemptyCore_iff_not_isDegenerate [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : G.HasNonemptyCore t ↔ ¬ G.IsDegenerate (t - 1) :=
  (not_iff_comm.mp (not_hasNonemptyCore_iff_isDegenerate ht)).symm

end NonemptyCore

/-! ### Sharp Degeneracy Edge Bounds -/

section SharpEdgeBounds

private lemma choose_two_succ (a : ℕ) : (a + 1).choose 2 = a.choose 2 + a := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add_choose_two_succ (a : ℕ) :
    a.choose 2 + (a + 1).choose 2 = a * a := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h1 := choose_two_succ k
    have h2 := choose_two_succ (k + 1)
    calc (k + 1).choose 2 + (k + 1 + 1).choose 2
        = (k.choose 2 + (k + 1).choose 2) + (2 * k + 1) := by omega
      _ = k * k + (2 * k + 1) := by rw [ih]
      _ = (k + 1) * (k + 1) := by ring

private lemma two_mul_choose_two_add (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  have h := choose_two_add_choose_two_succ a
  rw [choose_two_succ] at h
  omega

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, choose_two_succ (a + k), ih, choose_two_succ k]
    ring

private lemma choose_two_sum {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    (∑ i : Fin ℓ, d i).choose 2 =
      (∑ i : Fin ℓ, (d i).choose 2) +
        ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, choose_two_add, ih (fun i ↦ d i.succ), Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    have h0 : Finset.univ.filter ((0 : Fin (m + 1)) < ·) = Finset.univ.image Fin.succ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨j.pred hj.ne', Fin.succ_pred j hj.ne'⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ Fin.succ_pos k⟩
    have hsucc : ∀ i : Fin m,
        Finset.univ.filter (i.succ < ·) = (Finset.univ.filter (i < ·)).image Fin.succ := by
      intro i; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · have hj0 : j ≠ 0 := ((Fin.succ_pos i).trans hj).ne'
        refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
        exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred j hj0])
      · rintro ⟨k, hk, rfl⟩
        exact Fin.succ_lt_succ_iff.mpr hk
    rw [h0, Finset.sum_image (Fin.succ_injective _).injOn, ← Finset.mul_sum]
    have hrest : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i.succ < ·), d i.succ * d j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), d i.succ * d j.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsucc i, Finset.sum_image (Fin.succ_injective _).injOn]
    rw [hrest]
    ring

private lemma sq_sum_eq_sum_sq_add_two_mul {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    (∑ i : Fin ℓ, d i) * (∑ i : Fin ℓ, d i) =
      (∑ i : Fin ℓ, d i * d i) +
        2 * ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j := by
  have h1 := two_mul_choose_two_add (∑ i : Fin ℓ, d i)
  rw [choose_two_sum] at h1
  have h2 : (∑ i : Fin ℓ, d i * d i) = ∑ i : Fin ℓ, (2 * (d i).choose 2 + d i) :=
    Finset.sum_congr rfl fun i _ ↦ (two_mul_choose_two_add (d i)).symm
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

/-- Subtracted form of `IsDegeneracyOrdering.card_edgeFinset_add_choose_le`: for
`d ≤ Fintype.card V`, `#G.edgeFinset ≤ d * Fintype.card V - (d + 1).choose 2`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_choose {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) (hd : d ≤ Fintype.card V) :
    #G.edgeFinset ≤ d * Fintype.card V - (d + 1).choose 2 :=
  Nat.le_sub_of_add_le (h.card_edgeFinset_add_choose_le hd)

/-- Subtracted form of `IsDegenerate.card_edgeFinset_add_choose_le`: for `d ≤ Fintype.card V`,
`#G.edgeFinset ≤ d * Fintype.card V - (d + 1).choose 2`. -/
theorem IsDegenerate.card_edgeFinset_le_mul_sub_choose {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (h : G.IsDegenerate d) (hd : d ≤ Fintype.card V) :
    #G.edgeFinset ≤ d * Fintype.card V - (d + 1).choose 2 :=
  Nat.le_sub_of_add_le (h.card_edgeFinset_add_choose_le hd)

end SharpEdgeBounds

/-! ### Klein–Schönheim Complete-Graph Decomposition -/

section KleinSchonheim

/-- Step A of Klein–Schönheim: in any finite simple graph `M` with
`(m + 1).choose 2 ≤ #M.edgeFinset`, one can select `m` directed edges `f : Fin m → B × B` of `M`
whose initial vertices `(f k).1` are pairwise distinct and whose underlying undirected edges
`s((f k).1, (f k).2)` are pairwise distinct. -/
private lemma exists_distinct_tail_edges {B : Type*} [Finite B]
    (m : ℕ) (M : SimpleGraph B) [Fintype M.edgeSet]
    (hM : (m + 1).choose 2 ≤ #M.edgeFinset) :
    ∃ f : Fin m → B × B,
      (∀ k : Fin m, M.Adj (f k).1 (f k).2) ∧
      Function.Injective (fun k : Fin m ↦ (f k).1) ∧
      Function.Injective (fun k : Fin m ↦ s((f k).1, (f k).2)) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  induction m generalizing M with
  | zero =>
    exact ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | succ m ih =>
    have hc : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := choose_two_succ (m + 1)
    have hpos : 0 < #M.edgeFinset := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with
    | h v w₀ =>
      have hadj₀ : M.Adj v w₀ := mem_edgeFinset.mp he
      by_cases hdeg : m + 1 ≤ M.degree v
      · have henc : ((m + 1 : ℕ) : ENat) ≤ (M.neighborFinset v : Set B).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, card_neighborFinset_eq_degree]
          exact Nat.cast_le.mpr hdeg
        obtain ⟨u, hu_mem, hu_inj⟩ :=
          (Set.le_encard_iff_exists_fin_injective _ (m + 1)).mp henc
        have hu_adj : ∀ k : Fin (m + 1), M.Adj (u k) v := fun k ↦
          ((mem_neighborFinset M v (u k)).mp (hu_mem k)).symm
        refine ⟨fun k ↦ (u k, v), hu_adj, hu_inj, fun k₁ k₂ hsym ↦ ?_⟩
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu_inj h1
        · exact absurd h1 (hu_adj k₁).ne
      · let M' : SimpleGraph B := M.deleteIncidenceSet v
        have hdeg_le : M.degree v ≤ #M.edgeFinset := by
          rw [← M.card_incidenceFinset_eq_degree]
          exact Finset.card_le_card (M.incidenceFinset_subset v)
        have hcard_M' : (m + 1).choose 2 ≤ #M'.edgeFinset := by
          have hd_eq : #M'.edgeFinset = #M.edgeFinset - M.degree v := by
            convert M.card_edgeFinset_deleteIncidenceSet v
          omega
        obtain ⟨f', hf'_adj, hf'_tail, hf'_edge⟩ := ih M' hcard_M'
        let f : Fin (m + 1) → B × B := Fin.lastCases (v, w₀) f'
        have hf'_ne_v : ∀ k : Fin m, (f' k).1 ≠ v ∧ (f' k).2 ≠ v := fun k ↦
          (deleteIncidenceSet_adj.mp (hf'_adj k)).2
        have hf_adj : ∀ k : Fin (m + 1), M.Adj (f k).1 (f k).2 := by
          refine Fin.lastCases ?_ (fun k ↦ ?_)
          · simpa [f] using hadj₀
          · simpa [f] using (deleteIncidenceSet_adj.mp (hf'_adj k)).1
        have hf_tail : Function.Injective (fun k : Fin (m + 1) ↦ (f k).1) := by
          refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
          · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
            exact absurd (by simpa [f] using heq.symm) (hf'_ne_v k₂).1
          · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
            · exact absurd (by simpa [f] using heq) (hf'_ne_v k₁).1
            · exact congrArg Fin.castSucc (hf'_tail (by simpa [f] using heq))
        have hf_edge : Function.Injective (fun k : Fin (m + 1) ↦ s((f k).1, (f k).2)) := by
          have hv_notMem : ∀ k : Fin m, v ∉ s((f' k).1, (f' k).2) := by
            intro k hmem
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact (hf'_ne_v k).1 rfl
            · exact (hf'_ne_v k).2 rfl
          refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
          · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
            have hmem : v ∈ s((f' k₂).1, (f' k₂).2) := by
              have : v ∈ s(v, w₀) := Sym2.mem_mk_left v w₀
              rwa [show s(v, w₀) = s((f' k₂).1, (f' k₂).2) by simpa [f] using heq] at this
            exact absurd hmem (hv_notMem k₂)
          · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
            · have hmem : v ∈ s((f' k₁).1, (f' k₁).2) := by
                have : v ∈ s(v, w₀) := Sym2.mem_mk_left v w₀
                rwa [← (show s((f' k₁).1, (f' k₁).2) = s(v, w₀) by simpa [f] using heq)] at this
              exact absurd hmem (hv_notMem k₁)
            · exact congrArg Fin.castSucc (hf'_edge (by simpa [f] using heq))
        exact ⟨f, hf_adj, hf_tail, hf_edge⟩

/-- Step B of Klein–Schönheim: for `1 ≤ r` and any finite simple graph `M` with
`r.choose 2 ≤ #M.edgeFinset`, iterated peeling extracts directed edges
`g : (Σ m : Fin r, Fin m.1) → B × B` of `M` whose undirected edges are globally pairwise distinct
and whose initial vertices `(g ⟨m, a⟩).1` are pairwise distinct on each level `m : Fin r`. -/
private lemma exists_peeled_distinct_tails {B : Type*} [Finite B]
    {r : ℕ} (hr : 1 ≤ r) (M : SimpleGraph B) [Fintype M.edgeSet]
    (hM : r.choose 2 ≤ #M.edgeFinset) :
    ∃ g : (Σ m : Fin r, Fin m.1) → B × B,
      (∀ p, M.Adj (g p).1 (g p).2) ∧
      Function.Injective (fun p ↦ s((g p).1, (g p).2)) ∧
      ∀ m : Fin r, Function.Injective (fun a : Fin m.1 ↦ (g ⟨m, a⟩).1) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  induction r, hr using Nat.le_induction generalizing M with
  | base =>
    have hempty : ∀ p : Σ m : Fin 1, Fin m.1, False := fun ⟨m, a⟩ ↦ by
      have := m.isLt; have := a.isLt; omega
    exact ⟨fun p ↦ (hempty p).elim, fun p ↦ (hempty p).elim,
      fun p ↦ (hempty p).elim, fun m a ↦ (hempty ⟨m, a⟩).elim⟩
  | succ k hk ih =>
    obtain ⟨f, hf_adj, hf_tail, hf_edge⟩ := exists_distinct_tail_edges k M hM
    let S : Finset (Sym2 B) := Finset.univ.image fun a : Fin k ↦ s((f a).1, (f a).2)
    have hS_sub : S ⊆ M.edgeFinset := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_edgeFinset.mpr (hf_adj a)
    have hS_card : #S = k := by
      rw [Finset.card_image_of_injective _ hf_edge, Finset.card_fin]
    let M' : SimpleGraph B := M.deleteEdges (S : Set (Sym2 B))
    have hM'_card : k.choose 2 ≤ #M'.edgeFinset := by
      have hd_eq : #M'.edgeFinset = #(M.edgeFinset \ S) := by
        congr 1; exact edgeFinset_deleteEdges S
      rw [hd_eq, Finset.card_sdiff_of_subset hS_sub, hS_card]
      have hc : (k + 1).choose 2 = k.choose 2 + k := choose_two_succ k
      omega
    obtain ⟨g', hg'_adj, hg'_edge, hg'_tail⟩ := ih M' hM'_card
    let g : (Σ m : Fin (k + 1), Fin m.1) → B × B := fun ⟨m, a⟩ ↦
      if hm : m.1 < k then g' ⟨⟨m.1, hm⟩, a⟩
      else f (Fin.cast (by omega) a)
    have hg_adj : ∀ p, M.Adj (g p).1 (g p).2 := by
      rintro ⟨m, a⟩
      dsimp only [g]
      split_ifs with hm
      · exact (deleteEdges_adj.mp (hg'_adj ⟨⟨m.1, hm⟩, a⟩)).1
      · exact hf_adj _
    have hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)) := by
      rintro ⟨m₁, a₁⟩ ⟨m₂, a₂⟩ heq
      dsimp only [g] at heq
      by_cases hm₁ : m₁.1 < k <;> by_cases hm₂ : m₂.1 < k
      · simp only [hm₁, hm₂, ↓reduceDIte] at heq
        have hp := hg'_edge heq
        have hm_eq : m₁ = m₂ := Fin.ext (congrArg (fun q ↦ q.1.1) hp)
        subst hm_eq
        exact Sigma.ext rfl (Sigma.mk.inj hp).2
      · simp only [hm₁, hm₂, ↓reduceDIte] at heq
        have hnotMem : s((g' ⟨⟨m₁.1, hm₁⟩, a₁⟩).1, (g' ⟨⟨m₁.1, hm₁⟩, a₁⟩).2) ∉ S := by
          simpa using (deleteEdges_adj.mp (hg'_adj ⟨⟨m₁.1, hm₁⟩, a₁⟩)).2
        have hmem : s((f (Fin.cast (by omega) a₂)).1, (f (Fin.cast (by omega) a₂)).2) ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact absurd (heq ▸ hmem) hnotMem
      · simp only [hm₁, hm₂, ↓reduceDIte] at heq
        have hnotMem : s((g' ⟨⟨m₂.1, hm₂⟩, a₂⟩).1, (g' ⟨⟨m₂.1, hm₂⟩, a₂⟩).2) ∉ S := by
          simpa using (deleteEdges_adj.mp (hg'_adj ⟨⟨m₂.1, hm₂⟩, a₂⟩)).2
        have hmem : s((f (Fin.cast (by omega) a₁)).1, (f (Fin.cast (by omega) a₁)).2) ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact absurd (heq.symm ▸ hmem) hnotMem
      · simp only [hm₁, hm₂, ↓reduceDIte] at heq
        have hm_eq : m₁ = m₂ := Fin.ext (by omega)
        subst hm_eq
        exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ (hf_edge heq)))
    have hg_tail : ∀ m : Fin (k + 1), Function.Injective (fun a : Fin m.1 ↦ (g ⟨m, a⟩).1) := by
      intro m a₁ a₂ heq
      dsimp only [g] at heq
      split_ifs at heq with hm
      · exact hg'_tail ⟨m.1, hm⟩ heq
      · exact Fin.cast_injective _ (hf_tail heq)
    exact ⟨g, hg_adj, hg_edge, hg_tail⟩

/-- Complete multipartite graph on the block sum `Σ i : Fin ℓ, Fin (d i)`. -/
private def multipartiteGraph {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    SimpleGraph (Σ i : Fin ℓ, Fin (d i)) where
  Adj x y := x.1 ≠ y.1
  symm.symm _ _ h := Ne.symm h
  loopless.irrefl _ h := h rfl

private instance {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    DecidableRel (multipartiteGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 ≠ y.1))

private lemma card_edgeFinset_multipartiteGraph {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    #(multipartiteGraph d).edgeFinset =
      ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j := by
  let B := Σ i : Fin ℓ, Fin (d i)
  let P : Finset (B × B) := Finset.univ.filter fun p ↦ p.1.1 < p.2.1
  have hbij : #(multipartiteGraph d).edgeFinset = #P := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_edgeFinset.mpr ((Finset.mem_filter.mp hp).2.ne)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h12, h21⟩
      · exact Prod.ext h1 h2
      · exact absurd (h12 ▸ h21 ▸ hlt₁) (lt_asymm hlt₂)
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        have hne : x.1 ≠ y.1 := mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Sym2.eq_swap⟩
  rw [hbij]
  have hP_sum : #P = ∑ p : B × B, if p.1.1 < p.2.1 then 1 else 0 := by
    simp [P, Finset.sum_boole]
  rw [hP_sum, Fintype.sum_prod_type]
  simp only [B, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have dinner : ∀ j : Fin ℓ, (∑ _ : Fin (d j), if i < j then (1 : ℕ) else 0) =
      if i < j then d j else 0 := by
    intro j
    split_ifs <;> simp
  simp only [dinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_filter, Finset.mul_sum]

/-- Pullback along an embedding `f : V' ↪ V` induces an embedding on each color class
`labelGraph`. -/
private def labelGraphEmbeddingPullback {V V' K : Type*} (C : TopEdgeLabeling V K)
    (f : V' ↪ V) (k : K) : (C.pullback f).labelGraph k ↪g C.labelGraph k where
  toEmbedding := f
  map_rel_iff' := by
    intro x y
    simp only [TopEdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨fun heq ↦ h (congrArg f heq), hc⟩, fun ⟨h, hc⟩ ↦ ⟨f.injective.ne h, hc⟩⟩

/-- Pullback along a bijection `e : V' ≃ V` induces an isomorphism on each color class
`labelGraph`. -/
private def labelGraphIsoPullback {V V' K : Type*} (C : TopEdgeLabeling V K)
    (e : V' ≃ V) (k : K) : (C.pullback e.toEmbedding).labelGraph k ≃g C.labelGraph k where
  toEquiv := e
  map_rel_iff' := (labelGraphEmbeddingPullback C e.toEmbedding k).map_rel_iff'

private noncomputable def ksColCross {ℓ r : ℕ} {d : Fin ℓ → ℕ}
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (m : Fin r) (x : Σ i : Fin ℓ, Fin (d i)) : Fin ℓ :=
  if ha : ∃ a : Fin m.1, (g ⟨m, a⟩).1 = x then (g ⟨m, ha.choose⟩).2.1 else x.1

private noncomputable def ksColBlock {ℓ r : ℕ} {d : Fin ℓ → ℕ}
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (x y : Σ i : Fin ℓ, Fin (d i)) : Fin ℓ :=
  if x.1 = y.1 then x.1
  else if hp' : ∃ p : Σ m : Fin r, Fin m.1, s((g p).1, (g p).2) = s(x, y) then
    (g hp'.choose).1.1
  else max x.1 y.1

private lemma ksColBlock_symm {ℓ r : ℕ} {d : Fin ℓ → ℕ}
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (x y : Σ i : Fin ℓ, Fin (d i)) :
    ksColBlock g y x = ksColBlock g x y := by
  dsimp only [ksColBlock]
  by_cases hxy : x.1 = y.1
  · rw [ite_eq_left hxy.symm, ite_eq_left hxy, hxy]
  · have hyx : y.1 ≠ x.1 := Ne.symm hxy
    rw [ite_eq_right hyx, ite_eq_right hxy]
    split_ifs with hp'' hp' hp'
    · have heq_p : hp''.choose = hp'.choose :=
        hg_edge (hp''.choose_spec.trans (Sym2.eq_swap.trans hp'.choose_spec.symm))
      rw [heq_p]
    · exact absurd ⟨hp''.choose, hp''.choose_spec.trans Sym2.eq_swap⟩ hp'
    · exact absurd ⟨hp'.choose, hp'.choose_spec.trans Sym2.eq_swap⟩ hp''
    · exact max_comm y.1 x.1

/-- Constructive Klein–Schönheim edge coloring on `Fin r ⊕ (Σ i : Fin ℓ, Fin (d i))` from peeled
cross-block pairs `g`. -/
private noncomputable def ksEdgeLabeling {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2))) :
    TopEdgeLabeling (Fin r ⊕ Σ i : Fin ℓ, Fin (d i)) (Fin ℓ) :=
  EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | Sum.inl a, Sum.inl m, h =>
          if ham : a < m then (g ⟨m, ⟨a.1, ham⟩⟩).1.1
          else
            have hma : m < a := lt_of_le_of_ne (not_lt.mp ham)
              (fun heq ↦ h (congrArg Sum.inl heq.symm))
            (g ⟨a, ⟨m.1, hma⟩⟩).1.1
      | Sum.inl m, Sum.inr x, _ => ksColCross g m x
      | Sum.inr x, Sum.inl m, _ => ksColCross g m x
      | Sum.inr x, Sum.inr y, _ => ksColBlock g x y)
    (by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl m =>
          have hne : a ≠ m := fun heq ↦ h (congrArg Sum.inl heq)
          rcases lt_or_gt_of_ne hne with ham | hma
          · simp [ham, not_lt_of_gt ham]
          · simp [hma, not_lt_of_gt hma]
        | inr y => rfl
      | inr x =>
        cases y with
        | inl m => rfl
        | inr y => exact ksColBlock_symm g hg_edge x y)

private lemma ksEdgeLabeling_get_inl_lt {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    {a m : Fin r} (ham : a < m) (h : (Sum.inl a : Fin r ⊕ Σ i, Fin (d i)) ≠ Sum.inl m) :
    (ksEdgeLabeling d g hg_edge).get (Sum.inl a) (Sum.inl m) h = (g ⟨m, ⟨a.1, ham⟩⟩).1.1 := by
  simp [ksEdgeLabeling, EdgeLabeling.get_mk, ham]

private lemma ksEdgeLabeling_get_inl_inr {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (m : Fin r) (x : Σ i : Fin ℓ, Fin (d i))
    (h : (Sum.inl m : Fin r ⊕ Σ i, Fin (d i)) ≠ Sum.inr x) :
    (ksEdgeLabeling d g hg_edge).get (Sum.inl m) (Sum.inr x) h = ksColCross g m x :=
  rfl

private lemma ksEdgeLabeling_get_inr_inl {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (x : Σ i : Fin ℓ, Fin (d i)) (m : Fin r)
    (h : (Sum.inr x : Fin r ⊕ Σ i, Fin (d i)) ≠ Sum.inl m) :
    (ksEdgeLabeling d g hg_edge).get (Sum.inr x) (Sum.inl m) h = ksColCross g m x :=
  rfl

private lemma ksEdgeLabeling_get_inr_inr {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (x y : Σ i : Fin ℓ, Fin (d i))
    (h : (Sum.inr x : Fin r ⊕ Σ i, Fin (d i)) ≠ Sum.inr y) :
    (ksEdgeLabeling d g hg_edge).get (Sum.inr x) (Sum.inr y) h = ksColBlock g x y :=
  rfl

private def ksEquivW {ℓ : ℕ} (d : Fin ℓ → ℕ) (r : ℕ) (c : Fin ℓ)
    {q : ℕ} (eR : Fin q ≃ {x : Σ i : Fin ℓ, Fin (d i) // x.1 ≠ c}) :
    (Fin (d c) ⊕ Fin r) ⊕ Fin q ≃ Fin r ⊕ Σ i : Fin ℓ, Fin (d i) where
  toFun
    | Sum.inl (Sum.inl t) => Sum.inr ⟨c, t⟩
    | Sum.inl (Sum.inr m) => Sum.inl m
    | Sum.inr k => Sum.inr (eR k).1
  invFun
    | Sum.inl m => Sum.inl (Sum.inr m)
    | Sum.inr ⟨i, t⟩ =>
        if hi : i = c then Sum.inl (Sum.inl (hi ▸ t))
        else Sum.inr (eR.symm ⟨⟨i, t⟩, hi⟩)
  left_inv := by
    rintro ((t | m) | k)
    · simp
    · rfl
    · dsimp only
      split_ifs with hic
      · exact absurd hic (eR k).2
      · exact congrArg Sum.inr (eR.symm_apply_apply k)
  right_inv := by
    rintro (m | ⟨i, t⟩)
    · rfl
    · by_cases hi : i = c
      · subst hi; simp
      · simp [hi]

private lemma ks_card_block_eq {ℓ : ℕ} (d : Fin ℓ → ℕ) (c : Fin ℓ) :
    Fintype.card {z : Σ i : Fin ℓ, Fin (d i) // z.1 = c} = d c :=
  (Fintype.card_congr
    { toFun := fun z ↦ z.2 ▸ z.1.2
      invFun := fun t ↦ ⟨⟨c, t⟩, rfl⟩
      left_inv := fun ⟨⟨i, _⟩, hi⟩ ↦ by subst hi; rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin (d c))

private lemma ks_card_apex_le {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_adj : ∀ p, (g p).1.1 ≠ (g p).2.1)
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (hg_tail : ∀ m : Fin r, Function.Injective (fun a : Fin m.1 ↦ (g ⟨m, a⟩).1))
    (c : Fin ℓ) (m : Fin r)
    (S : Finset (Fin (d c) ⊕ Fin r))
    (hS : ∀ s ∈ S, match s with
      | Sum.inl t => ((ksEdgeLabeling d g hg_edge).labelGraph c).Adj (Sum.inr ⟨c, t⟩) (Sum.inl m)
      | Sum.inr a => a < m ∧
          ((ksEdgeLabeling d g hg_edge).labelGraph c).Adj (Sum.inl a) (Sum.inl m)) :
    #S ≤ d c := by
  let B := Σ i : Fin ℓ, Fin (d i)
  let Bc := {z : B // z.1 = c}
  have hcol_a : ∀ {a : Fin r} (hs : Sum.inr a ∈ S),
      (g ⟨m, ⟨a.1, (hS _ hs).1⟩⟩).1.1 = c := by
    intro a hs
    obtain ⟨hlt, hadj⟩ := hS _ hs
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (Sum.inl a) (Sum.inl m)).mp hadj
    rwa [ksEdgeLabeling_get_inl_lt d g hg_edge hlt hne] at hget
  have hmiss : ∀ {t : Fin (d c)}, Sum.inl t ∈ S → ∀ a' : Fin m.1, (g ⟨m, a'⟩).1 ≠ ⟨c, t⟩ := by
    intro t hs a' heq_u
    obtain ⟨hne, hget⟩ :=
      (TopEdgeLabeling.labelGraph_adj (Sum.inr (⟨c, t⟩ : B)) (Sum.inl m)).mp (hS _ hs)
    rw [ksEdgeLabeling_get_inr_inl] at hget
    dsimp only [ksColCross] at hget
    split_ifs at hget with hex
    · rw [hg_tail m (hex.choose_spec.trans heq_u.symm)] at hget
      exact hg_adj ⟨m, a'⟩ (by rw [heq_u, hget])
    · exact hex ⟨a', heq_u⟩
  let φ : S → Bc
    | ⟨Sum.inl t, _⟩ => ⟨⟨c, t⟩, rfl⟩
    | ⟨Sum.inr a, hs⟩ => ⟨(g ⟨m, ⟨a.1, (hS _ hs).1⟩⟩).1, hcol_a hs⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨t₁ | a₁, hs₁⟩ ⟨t₂ | a₂, hs₂⟩ heq
    · have hval : (⟨c, t₁⟩ : B) = ⟨c, t₂⟩ := congrArg Subtype.val heq
      exact Subtype.ext (congrArg Sum.inl (eq_of_heq (Sigma.mk.inj hval).2))
    · exact (hmiss hs₁ _ (congrArg Subtype.val heq).symm).elim
    · exact (hmiss hs₂ _ (congrArg Subtype.val heq)).elim
    · have ha_eq := hg_tail m (congrArg Subtype.val heq)
      exact Subtype.ext (congrArg Sum.inr (Fin.ext (congrArg (fun z : Fin m.1 ↦ z.1) ha_eq)))
  calc #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card Bc := Fintype.card_le_of_injective φ hφ_inj
    _ = d c := ks_card_block_eq d c

private lemma ks_card_outside_le {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (c : Fin ℓ) {x : Σ i : Fin ℓ, Fin (d i)} (hx_ne : x.1 ≠ c)
    (S : Finset (Fin (d c) ⊕ Fin r))
    (hS : ∀ s ∈ S, match s with
      | Sum.inl t => ((ksEdgeLabeling d g hg_edge).labelGraph c).Adj (Sum.inr ⟨c, t⟩) (Sum.inr x)
      | Sum.inr m => ((ksEdgeLabeling d g hg_edge).labelGraph c).Adj (Sum.inl m) (Sum.inr x)) :
    #S ≤ d c := by
  let B := Σ i : Fin ℓ, Fin (d i)
  let Bc := {z : B // z.1 = c}
  have hex_m : ∀ {m : Fin r}, Sum.inr m ∈ S → ∃ a : Fin m.1, (g ⟨m, a⟩).1 = x := by
    intro m hs
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (Sum.inl m) (Sum.inr x)).mp (hS _ hs)
    rw [ksEdgeLabeling_get_inl_inr] at hget
    dsimp only [ksColCross] at hget
    by_contra hno
    simp only [hno, ↓reduceDIte] at hget
    exact hx_ne hget
  have hw_m_c : ∀ {m : Fin r} (hs : Sum.inr m ∈ S), (g ⟨m, (hex_m hs).choose⟩).2.1 = c := by
    intro m hs
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (Sum.inl m) (Sum.inr x)).mp (hS _ hs)
    rw [ksEdgeLabeling_get_inl_inr] at hget
    simpa [ksColCross, hex_m hs] using hget
  have hmiss : ∀ {t : Fin (d c)}, Sum.inl t ∈ S →
      ∀ (m : Fin r) (a : Fin m.1), (g ⟨m, a⟩).1 = x → (g ⟨m, a⟩).2 ≠ ⟨c, t⟩ := by
    intro t hs m a hu_eq hw_eq
    obtain ⟨hne, hget⟩ :=
      (TopEdgeLabeling.labelGraph_adj (Sum.inr (⟨c, t⟩ : B)) (Sum.inr x)).mp (hS _ hs)
    rw [ksEdgeLabeling_get_inr_inr] at hget
    dsimp only [ksColBlock] at hget
    split_ifs at hget with hcx hp'
    · exact hx_ne hcx.symm
    · have hch : hp'.choose = ⟨m, a⟩ := hg_edge <| by
        change s((g hp'.choose).1, (g hp'.choose).2) = s((g ⟨m, a⟩).1, (g ⟨m, a⟩).2)
        rw [hp'.choose_spec, hu_eq, hw_eq, Sym2.eq_swap]
      rw [hch, hu_eq] at hget
      exact hx_ne hget
    · exact hp' ⟨⟨m, a⟩, by rw [hu_eq, hw_eq, Sym2.eq_swap]⟩
  let ψ : S → Bc
    | ⟨Sum.inl t, _⟩ => ⟨⟨c, t⟩, rfl⟩
    | ⟨Sum.inr m, hs⟩ => ⟨(g ⟨m, (hex_m hs).choose⟩).2, hw_m_c hs⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨t₁ | m₁, hs₁⟩ ⟨t₂ | m₂, hs₂⟩ heq
    · have hval : (⟨c, t₁⟩ : B) = ⟨c, t₂⟩ := congrArg Subtype.val heq
      exact Subtype.ext (congrArg Sum.inl (eq_of_heq (Sigma.mk.inj hval).2))
    · exact (hmiss hs₁ m₂ (hex_m hs₂).choose (hex_m hs₂).choose_spec
        (congrArg Subtype.val heq).symm).elim
    · exact (hmiss hs₂ m₁ (hex_m hs₁).choose (hex_m hs₁).choose_spec
        (congrArg Subtype.val heq)).elim
    · set a₁ := (hex_m hs₁).choose
      set a₂ := (hex_m hs₂).choose
      have hu₁ : (g ⟨m₁, a₁⟩).1 = x := (hex_m hs₁).choose_spec
      have hu₂ : (g ⟨m₂, a₂⟩).1 = x := (hex_m hs₂).choose_spec
      have hw₁₂ : (g ⟨m₁, a₁⟩).2 = (g ⟨m₂, a₂⟩).2 := congrArg Subtype.val heq
      have hp_eq : (⟨m₁, a₁⟩ : Σ m : Fin r, Fin m.1) = ⟨m₂, a₂⟩ := hg_edge <| by
        change s((g ⟨m₁, a₁⟩).1, (g ⟨m₁, a₁⟩).2) = s((g ⟨m₂, a₂⟩).1, (g ⟨m₂, a₂⟩).2)
        rw [hu₁, hu₂, hw₁₂]
      exact Subtype.ext (congrArg Sum.inr (congrArg Sigma.fst hp_eq))
  calc #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card Bc := Fintype.card_le_of_injective ψ hψ_inj
    _ = d c := ks_card_block_eq d c

/-- Color-`c` degeneracy verification for `ksEdgeLabeling`. -/
private lemma isDegenerate_ksEdgeLabeling {ℓ r : ℕ} (d : Fin ℓ → ℕ)
    (g : (Σ m : Fin r, Fin m.1) → (Σ i : Fin ℓ, Fin (d i)) × (Σ i : Fin ℓ, Fin (d i)))
    (hg_adj : ∀ p, (g p).1.1 ≠ (g p).2.1)
    (hg_edge : Function.Injective (fun p ↦ s((g p).1, (g p).2)))
    (hg_tail : ∀ m : Fin r, Function.Injective (fun a : Fin m.1 ↦ (g ⟨m, a⟩).1))
    (c : Fin ℓ) :
    ((ksEdgeLabeling d g hg_edge).labelGraph c).IsDegenerate (d c) := by
  let B := Σ i : Fin ℓ, Fin (d i)
  let C₀ := ksEdgeLabeling d g hg_edge
  let Rc := {x : B // x.1 ≠ c}
  let q := Fintype.card Rc
  let eR : Fin q ≃ Rc := (Fintype.equivFin Rc).symm
  let eW := ksEquivW d r c eR
  let eFin : (Fin (d c) ⊕ Fin r) ⊕ Fin q ≃ Fin ((d c + r) + q) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans finSumFinEquiv
  let ord : Fin ((d c + r) + q) ≃ Fin r ⊕ B := eFin.symm.trans eW
  have hord_eFin : ∀ s, ord (eFin s) = eW s := fun s ↦ by simp [ord]
  rw [isDegenerate_iff_exists_equiv_fin]
  refine ⟨(d c + r) + q, ord,
    isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr fun idx ↦ ?_⟩
  set E := (C₀.labelGraph c).earlierNeighborFinset ord idx
  let E' : Finset ((Fin (d c) ⊕ Fin r) ⊕ Fin q) := E.map eFin.symm.toEmbedding
  have hmem_E' : ∀ s', s' ∈ E' ↔ eFin s' < idx ∧ (C₀.labelGraph c).Adj (eW s') (ord idx) := by
    intro s'
    simp only [E', Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨j, hj, hje⟩ ↦ ?_, fun ⟨hlt, hadj⟩ ↦ ⟨eFin s', mem_earlierNeighborFinset.mpr
      ⟨hlt, by rwa [hord_eFin]⟩, eFin.symm_apply_apply s'⟩⟩
    subst hje
    obtain ⟨hlt, hadj⟩ := mem_earlierNeighborFinset.mp hj
    rw [eFin.apply_symm_apply]
    exact ⟨hlt, by simpa [ord] using hadj⟩
  set s := eFin.symm idx with hs_def
  have hidx : idx = eFin s := (eFin.apply_symm_apply idx).symm
  rcases s with ((t₀ | m) | k)
  · have hlt : idx.1 < d c := by rw [hidx]; simp [eFin]
    exact ((C₀.labelGraph c).card_earlierNeighborFinset_le ord idx).trans hlt.le
  · have hord_idx : ord idx = Sum.inl m := by rw [hidx, hord_eFin]; rfl
    have hidx_val : idx.1 = d c + m.1 := by rw [hidx]; simp [eFin]
    let S₂ : Finset (Fin (d c) ⊕ Fin r) := E'.preimage Sum.inl Sum.inl_injective.injOn
    have hsub : E' ⊆ S₂.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro s' hs'
      rcases s' with s₀ | k'
      · exact Finset.mem_map.mpr ⟨s₀, Finset.mem_preimage.mpr hs', rfl⟩
      · have hlt := Fin.lt_def.mp ((hmem_E' _).mp hs').1
        have hkv : (eFin (Sum.inr k')).1 = (d c + r) + k'.1 := by simp [eFin]
        have := m.isLt; omega
    refine ((Finset.card_map _).symm.le.trans ((Finset.card_le_card hsub).trans ?_)).trans
      (ks_card_apex_le d g hg_adj hg_edge hg_tail c m S₂ ?_)
    · exact (Finset.card_map _).le
    · rintro (t | a) hs₀
      · have hadj := ((hmem_E' _).mp (Finset.mem_preimage.mp hs₀)).2
        rwa [hord_idx] at hadj
      · obtain ⟨hlt, hadj⟩ := (hmem_E' _).mp (Finset.mem_preimage.mp hs₀)
        have hav : (eFin (Sum.inl (Sum.inr a))).1 = d c + a.1 := by simp [eFin]
        exact ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega), by rwa [hord_idx] at hadj⟩
  · let x : B := (eR k).1
    have hx_ne : x.1 ≠ c := (eR k).2
    have hord_idx : ord idx = Sum.inr x := by rw [hidx, hord_eFin]; rfl
    let S₃ : Finset (Fin (d c) ⊕ Fin r) := E'.preimage Sum.inl Sum.inl_injective.injOn
    have hsub : E' ⊆ S₃.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro s' hs'
      rcases s' with s₀ | k'
      · exact Finset.mem_map.mpr ⟨s₀, Finset.mem_preimage.mpr hs', rfl⟩
      · let y : B := (eR k').1
        have hy_ne : y.1 ≠ c := (eR k').2
        have hadj := ((hmem_E' _).mp hs').2
        rw [hord_idx] at hadj
        obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (Sum.inr y) (Sum.inr x)).mp hadj
        rw [ksEdgeLabeling_get_inr_inr] at hget
        dsimp only [ksColBlock] at hget
        split_ifs at hget with hyx hp'
        · exact (hy_ne hget).elim
        · rcases Sym2.eq_iff.mp hp'.choose_spec with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hy_ne (h1 ▸ hget)).elim
          · exact (hx_ne (h1 ▸ hget)).elim
        · rcases max_choice y.1 x.1 with hmax | hmax <;> rw [hmax] at hget
          · exact (hy_ne hget).elim
          · exact (hx_ne hget).elim
    refine ((Finset.card_map _).symm.le.trans ((Finset.card_le_card hsub).trans ?_)).trans
      (ks_card_outside_le d g hg_edge c hx_ne S₃ ?_)
    · exact (Finset.card_map _).le
    · rintro (t | m) hs₀
      · have hadj := ((hmem_E' _).mp (Finset.mem_preimage.mp hs₀)).2
        rwa [hord_idx] at hadj
      · have hadj := ((hmem_E' _).mp (Finset.mem_preimage.mp hs₀)).2
        rwa [hord_idx] at hadj

/-- **Klein–Schönheim Complete-Graph Decomposition Theorem** (1993): for any nonnegative integer
parameters `d : Fin ℓ → ℕ` and any `r ≥ 1` satisfying
`r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j`,
there exists an `ℓ`-edge-labeling `C` of the complete graph on `(∑ i, d i) + r` vertices whose
`i`-th color class `C.labelGraph i` is `d i`-degenerate for every `i : Fin ℓ`. -/
theorem exists_topEdgeLabeling_isDegenerate {ℓ : ℕ} (d : Fin ℓ → ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hp : r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j) :
    ∃ C : TopEdgeLabeling (Fin ((∑ i, d i) + r)) (Fin ℓ),
      ∀ i : Fin ℓ, (C.labelGraph i).IsDegenerate (d i) := by
  have hM : r.choose 2 ≤ #(multipartiteGraph d).edgeFinset := by
    rwa [card_edgeFinset_multipartiteGraph]
  obtain ⟨g, hg_adj, hg_edge, hg_tail⟩ :=
    exists_peeled_distinct_tails hr (multipartiteGraph d) hM
  let W := Fin r ⊕ Σ i : Fin ℓ, Fin (d i)
  let C₀ : TopEdgeLabeling W (Fin ℓ) := ksEdgeLabeling d g hg_edge
  have hcard : Fintype.card (Fin ((∑ i, d i) + r)) = Fintype.card W := by
    simp [W, add_comm]
  let e : Fin ((∑ i, d i) + r) ≃ W := Fintype.equivOfCardEq hcard
  refine ⟨C₀.pullback e.toEmbedding, fun i ↦ ?_⟩
  exact (labelGraphIsoPullback C₀ e i).isDegenerate_iff.mpr
    (isDegenerate_ksEdgeLabeling d g hg_adj hg_edge hg_tail i)

/-- Core-avoiding reformulation of `exists_topEdgeLabeling_isDegenerate`: when `1 ≤ t i` for all
`i : Fin ℓ`, `1 ≤ r`, and `r.choose 2 ≤ ∑ i, ∑ j ∈ filter (i < ·), (t i - 1) * (t j - 1)`, the
complete graph on `(∑ i, (t i - 1)) + r` vertices admits an `ℓ`-edge-labeling with no
monochromatic `t i`-core in any color `i`. -/
theorem exists_topEdgeLabeling_not_hasNonemptyCore {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : ∀ i, 1 ≤ t i) {r : ℕ} (hr : 1 ≤ r)
    (hp : r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)) :
    ∃ C : TopEdgeLabeling (Fin ((∑ i, (t i - 1)) + r)) (Fin ℓ),
      ∀ i : Fin ℓ, ¬ (C.labelGraph i).HasNonemptyCore (t i) := by
  obtain ⟨C, hC⟩ := exists_topEdgeLabeling_isDegenerate (fun i ↦ t i - 1) hr hp
  exact ⟨C, fun i ↦ (not_hasNonemptyCore_iff_isDegenerate (ht i)).mpr (hC i)⟩

end KleinSchonheim

/-! ### Ramsey Core Numbers and Bickle's Formula -/

section RamseyCore

/-- The *multicolor Ramsey core number* `ramseyCore t` of a threshold tuple `t : Fin ℓ → ℕ`,
defined as the least `N : ℕ` such that every `ℓ`-edge-labeling of `K_N` (`Fin N`) possesses a
nonempty `t i`-core in some color `i : Fin ℓ`. -/
noncomputable def ramseyCore {ℓ : ℕ} (t : Fin ℓ → ℕ) : ℕ :=
  sInf {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin ℓ),
    ∃ i : Fin ℓ, (C.labelGraph i).HasNonemptyCore (t i)}

/-- Definitional expansion of `SimpleGraph.ramseyCore`. -/
theorem ramseyCore_def {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ramseyCore t =
      sInf {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin ℓ),
        ∃ i : Fin ℓ, (C.labelGraph i).HasNonemptyCore (t i)} :=
  rfl

private lemma sum_card_edgeFinset_labelGraph {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (C : TopEdgeLabeling V K) :
    (∑ k : K, #(C.labelGraph k).edgeFinset) = (Fintype.card V).choose 2 := by
  rw [← card_edgeFinset_top_eq_card_choose_two]
  have hdisj : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint
      (fun k ↦ (C.labelGraph k).edgeFinset) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (C.labelGraph k₁).edgeFinset (C.labelGraph k₂).edgeFinset
    rw [← Finset.disjoint_coe, coe_edgeFinset, coe_edgeFinset]
    exact disjoint_edgeSet.mpr (C.pairwise_disjoint_labelGraph hne)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset]
  refine ⟨fun ⟨k, hk⟩ ↦ edgeSet_mono C.labelGraph_le hk, fun he ↦ ⟨C ⟨e, he⟩, ?_⟩⟩
  induction e using Sym2.ind with
  | h x y =>
    exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨he, rfl⟩

/-- Upper-bound half of Bickle's theorem: if `1 ≤ t i` for all `i` and
`∑_{i < j} (t i - 1) * (t j - 1) < (r + 1).choose 2`, then every `ℓ`-edge-labeling of the complete
graph on `(∑ i, (t i - 1)) + r + 1` vertices contains a nonempty `t i`-core in some color `i`. -/
theorem exists_hasNonemptyCore_of_lt_choose {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) {r : ℕ}
    (hhi : (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)) <
      (r + 1).choose 2)
    (C : TopEdgeLabeling (Fin ((∑ i, (t i - 1)) + r + 1)) (Fin ℓ)) :
    ∃ i : Fin ℓ, (C.labelGraph i).HasNonemptyCore (t i) := by
  by_contra hno
  push Not at hno
  let d : Fin ℓ → ℕ := fun i ↦ t i - 1
  let S : ℕ := ∑ i : Fin ℓ, d i
  let N : ℕ := S + r + 1
  have hdeg : ∀ i : Fin ℓ, (C.labelGraph i).IsDegenerate (d i) :=
    fun i ↦ (not_hasNonemptyCore_iff_isDegenerate (ht i)).mp (hno i)
  have hd_le : ∀ i : Fin ℓ, d i ≤ Fintype.card (Fin N) := by
    intro i
    rw [Fintype.card_fin]
    exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans (by omega)
  have hsum_le : (∑ i : Fin ℓ, #(C.labelGraph i).edgeFinset) +
      ∑ i : Fin ℓ, (d i + 1).choose 2 ≤ S * N := by
    calc (∑ i : Fin ℓ, #(C.labelGraph i).edgeFinset) + ∑ i : Fin ℓ, (d i + 1).choose 2
        = ∑ i : Fin ℓ, (#(C.labelGraph i).edgeFinset + (d i + 1).choose 2) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ i : Fin ℓ, d i * Fintype.card (Fin N) :=
          Finset.sum_le_sum fun i _ ↦ (hdeg i).card_edgeFinset_add_choose_le (hd_le i)
      _ = S * N := by rw [← Finset.sum_mul, Fintype.card_fin]
  rw [sum_card_edgeFinset_labelGraph C, Fintype.card_fin] at hsum_le
  have hN_choose : N.choose 2 =
      (∑ i : Fin ℓ, (d i).choose 2) +
        (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j) +
        (r + 1).choose 2 + S * (r + 1) := by
    have h1 : N = S + (r + 1) := by omega
    rw [h1, choose_two_add S (r + 1), choose_two_sum d]
  have hsum_sq : (∑ i : Fin ℓ, (d i).choose 2) + (∑ i : Fin ℓ, (d i + 1).choose 2) =
      ∑ i : Fin ℓ, d i * d i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ choose_two_add_choose_two_succ (d i)
  have hSN : S * N = (∑ i : Fin ℓ, d i * d i) +
      2 * (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j) + S * (r + 1) := by
    have h1 : N = S + (r + 1) := by omega
    rw [h1, mul_add, sq_sum_eq_sum_sq_add_two_mul d]
  have h_lhs : N.choose 2 + ∑ i : Fin ℓ, (d i + 1).choose 2 =
      (∑ i : Fin ℓ, d i * d i) +
        (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j) +
        (r + 1).choose 2 + S * (r + 1) := by
    rw [hN_choose]
    have := hsum_sq
    omega
  rw [h_lhs, hSN] at hsum_le
  change (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), d i * d j) < (r + 1).choose 2 at hhi
  omega

/-- Lower-bound half of Bickle's theorem: for any `N ≤ (∑ i, (t i - 1)) + r` when `1 ≤ t i`,
`1 ≤ r`, and `r.choose 2 ≤ ∑_{i < j} (t i - 1) * (t j - 1)`, there exists an `ℓ`-edge-labeling of
`K_N` with no monochromatic `t i`-core in any color `i`. -/
theorem exists_topEdgeLabeling_forall_not_hasNonemptyCore_of_le {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : ∀ i, 1 ≤ t i) {r : ℕ} (hr : 1 ≤ r)
    (hlo : r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1))
    {N : ℕ} (hN : N ≤ (∑ i, (t i - 1)) + r) :
    ∃ C : TopEdgeLabeling (Fin N) (Fin ℓ),
      ∀ i : Fin ℓ, ¬ (C.labelGraph i).HasNonemptyCore (t i) := by
  obtain ⟨C₀, hC₀⟩ := exists_topEdgeLabeling_not_hasNonemptyCore ht hr hlo
  let emb : Fin N ↪ Fin ((∑ i, (t i - 1)) + r) := (Fin.castLEOrderEmb hN).toEmbedding
  refine ⟨C₀.pullback emb, fun i hcore ↦ hC₀ i ?_⟩
  exact hcore.of_embedding (labelGraphEmbeddingPullback C₀ emb i)

/-- Every natural number `p` lies in a unique half-open triangular interval
`[r.choose 2, (r + 1).choose 2)` with `1 ≤ r`. -/
private lemma exists_choose_two_le_lt (p : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ r.choose 2 ≤ p ∧ p < (r + 1).choose 2 := by
  induction p with
  | zero => exact ⟨1, le_rfl, by simp, by decide⟩
  | succ p ih =>
    obtain ⟨r, hr, hlo, hhi⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
    · exact ⟨r, hr, by omega, hlt⟩
    · refine ⟨r + 1, by omega, heq.symm.le, ?_⟩
      rw [choose_two_succ (r + 1)]
      omega

private lemma isLeast_ramseyCore_of_choose_le_lt {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i)
    {r : ℕ} (hr : 1 ≤ r)
    (hlo : r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1))
    (hhi : (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)) <
      (r + 1).choose 2) :
    IsLeast {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin ℓ),
      ∃ i : Fin ℓ, (C.labelGraph i).HasNonemptyCore (t i)}
      ((∑ i, (t i - 1)) + r + 1) := by
  refine ⟨exists_hasNonemptyCore_of_lt_choose ht hhi, fun N hN ↦ ?_⟩
  by_contra hlt
  have hle : N ≤ (∑ i, (t i - 1)) + r := by omega
  obtain ⟨C, hC⟩ := exists_topEdgeLabeling_forall_not_hasNonemptyCore_of_le ht hr hlo hle
  obtain ⟨i, hi⟩ := hN C
  exact hC i hi

/-- **Bickle's Triangular-Interval Formula** (2012): if `1 ≤ t i` for all `i : Fin ℓ`, `1 ≤ r`, and
`r.choose 2 ≤ ∑_{i < j} (t i - 1) * (t j - 1) < (r + 1).choose 2`, then
`ramseyCore t = (∑ i, (t i - 1)) + r + 1`. -/
theorem ramseyCore_eq_add_of_choose_le_lt {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i)
    {r : ℕ} (hr : 1 ≤ r)
    (hlo : r.choose 2 ≤ ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1))
    (hhi : (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)) <
      (r + 1).choose 2) :
    ramseyCore t = (∑ i, (t i - 1)) + r + 1 :=
  (isLeast_ramseyCore_of_choose_le_lt ht hr hlo hhi).csInf_eq

/-- Whenever `1 ≤ t i` for all `i : Fin ℓ`, `ramseyCore t` is the least element of the set of
orders `N` on which every `ℓ`-edge-labeling of `K_N` has a monochromatic `t i`-core. -/
theorem isLeast_ramseyCore {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    IsLeast {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin ℓ),
      ∃ i : Fin ℓ, (C.labelGraph i).HasNonemptyCore (t i)} (ramseyCore t) := by
  obtain ⟨r, hr, hlo, hhi⟩ :=
    exists_choose_two_le_lt (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1))
  rw [ramseyCore_eq_add_of_choose_le_lt ht hr hlo hhi]
  exact isLeast_ramseyCore_of_choose_le_lt ht hr hlo hhi

private lemma half_add_sqrt_bounds {p r : ℕ} (hlo : r.choose 2 ≤ p)
    (hhi : p < (r + 1).choose 2) :
    (r : ℝ) < (1 : ℝ) / 2 + Real.sqrt (2 * (p : ℝ) + 9 / 4) ∧
      (1 : ℝ) / 2 + Real.sqrt (2 * (p : ℝ) + 9 / 4) ≤ (r : ℝ) + 1 := by
  have hr_id : (2 * r.choose 2 + r : ℝ) = (r : ℝ) ^ 2 := by
    exact_mod_cast (by rw [two_mul_choose_two_add r, sq])
  have hr1_id : (2 * (r + 1).choose 2 : ℝ) = (r : ℝ) ^ 2 + (r : ℝ) := by
    have hnat : 2 * (r + 1).choose 2 = r * r + r := by
      rw [choose_two_succ r]
      have := two_mul_choose_two_add r
      omega
    exact_mod_cast (by rw [hnat, sq])
  have hlo_R : (r.choose 2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hlo
  have hhi_R : (p : ℝ) + 1 ≤ ((r + 1).choose 2 : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hhi)
  constructor
  · have hlt_sq : ((r : ℝ) - 1 / 2) ^ 2 < 2 * (p : ℝ) + 9 / 4 := by linarith
    have hlt := Real.lt_sqrt_of_sq_lt hlt_sq
    linarith
  · have hle_sq : 2 * (p : ℝ) + 9 / 4 ≤ ((r : ℝ) + 1 / 2) ^ 2 := by linarith
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) + 1 / 2 := by positivity
    have hle := Real.sqrt_le_iff.mpr ⟨hnonneg, hle_sq⟩
    linarith

/-- **Bickle's Closed-Form Ramsey Core Formula** (`ℤ`-ceiling version, 2012): when `1 ≤ t i` for
every `i : Fin ℓ`,
`(ramseyCore t : ℤ) = (∑ i, (t i - 1)) + ⌈1 / 2 + √(2 * p + 9 / 4)⌉`,
where `p = ∑_{i < j} (t i - 1) * (t j - 1)`. -/
theorem intCast_ramseyCore_eq_add_ceil {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    (ramseyCore t : ℤ) = (∑ i, (t i - 1) : ℕ) +
      ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·),
        (t i - 1) * (t j - 1) : ℕ) + 9 / 4)⌉ := by
  set p : ℕ := ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)
  obtain ⟨r, hr, hlo, hhi⟩ := exists_choose_two_le_lt p
  obtain ⟨hb_lo, hb_hi⟩ := half_add_sqrt_bounds hlo hhi
  have hceil : ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (p : ℝ) + 9 / 4)⌉ = (r + 1 : ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, hb_hi⟩
  rw [ramseyCore_eq_add_of_choose_le_lt ht hr hlo hhi, hceil]
  omega

/-- **Bickle's Closed-Form Ramsey Core Formula** (`ℕ`-ceiling version, 2012): when `1 ≤ t i` for
every `i : Fin ℓ`,
`ramseyCore t = (∑ i, (t i - 1)) + ⌈1 / 2 + √(2 * p + 9 / 4)⌉₊`,
where `p = ∑_{i < j} (t i - 1) * (t j - 1)`. -/
theorem ramseyCore_eq_add_natCeil {ℓ : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, 1 ≤ t i) :
    ramseyCore t = (∑ i, (t i - 1)) +
      ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·),
        (t i - 1) * (t j - 1) : ℕ) + 9 / 4)⌉₊ := by
  set p : ℕ := ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·), (t i - 1) * (t j - 1)
  obtain ⟨r, hr, hlo, hhi⟩ := exists_choose_two_le_lt p
  obtain ⟨hb_lo, hb_hi⟩ := half_add_sqrt_bounds hlo hhi
  have hceil : ⌈(1 : ℝ) / 2 + Real.sqrt (2 * (p : ℝ) + 9 / 4)⌉₊ = r + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨hb_lo, hb_hi⟩
  rw [ramseyCore_eq_add_of_choose_le_lt ht hr hlo hhi, hceil, add_assoc]

/-- Symmetry of `SimpleGraph.ramseyCore` under arbitrary reindexing equivalences of the color
types. -/
theorem ramseyCore_comp_equiv {ℓ ℓ' : ℕ} (e : Fin ℓ' ≃ Fin ℓ) {t : Fin ℓ → ℕ}
    (ht : ∀ i, 1 ≤ t i) : ramseyCore (t ∘ e) = ramseyCore t := by
  rw [ramseyCore_eq_add_natCeil (t := t ∘ e) (fun j ↦ ht (e j)), ramseyCore_eq_add_natCeil ht]
  let d : Fin ℓ → ℕ := fun i ↦ t i - 1
  have hsum : (∑ j : Fin ℓ', d (e j)) = ∑ i : Fin ℓ, d i := Equiv.sum_comp e d
  have hsq : (∑ j : Fin ℓ', d (e j) * d (e j)) = ∑ i : Fin ℓ, d i * d i :=
    Equiv.sum_comp e (fun i ↦ d i * d i)
  have hp : (∑ j : Fin ℓ', ∑ k ∈ Finset.univ.filter (j < ·), d (e j) * d (e k)) =
      ∑ i : Fin ℓ, ∑ k ∈ Finset.univ.filter (i < ·), d i * d k := by
    have h1 := sq_sum_eq_sum_sq_add_two_mul (d ∘ e)
    have h2 := sq_sum_eq_sum_sq_add_two_mul d
    dsimp only [Function.comp_apply] at h1
    rw [hsum, hsq] at h1
    omega
  simp only [d] at hsum hp
  simp only [Function.comp_apply]
  rw [hsum, hp]

/-- Forest-vs-core specialization of Bickle's formula (`ramseyCore ![2, t]`): for `1 ≤ t` and
`1 ≤ r` with `r.choose 2 < t ≤ (r + 1).choose 2`, `ramseyCore ![2, t] = t + r + 1`. -/
theorem ramseyCore_pair_two_left {t : ℕ} (ht : 1 ≤ t) {r : ℕ} (hr : 1 ≤ r)
    (hlo : r.choose 2 < t) (hhi : t ≤ (r + 1).choose 2) :
    ramseyCore ![2, t] = t + r + 1 := by
  have ht' : ∀ i : Fin 2, 1 ≤ (![2, t] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> simp [ht]
  have hp_eq : (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
      ((![2, t] : Fin 2 → ℕ) i - 1) * ((![2, t] : Fin 2 → ℕ) j - 1)) = t - 1 := by
    rw [Fin.sum_univ_two]
    have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    simp [h0, h1]
  have hsum_eq : (∑ i : Fin 2, ((![2, t] : Fin 2 → ℕ) i - 1)) = t := by
    rw [Fin.sum_univ_two]; simp; omega
  rw [ramseyCore_eq_add_of_choose_le_lt ht' hr (hp_eq ▸ by omega) (hp_eq ▸ by omega), hsum_eq]

end RamseyCore

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Complete graph witness `completeGraph (Fin 4)` ($K_4$): possesses a nonempty `3`-core, has no
nonempty `4`-core. -/
theorem hasNonemptyCore_witness_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasNonemptyCore 3 ∧
    ¬ (completeGraph (Fin 4)).HasNonemptyCore 4 := by
  have hw := degeneracy_witness_completeGraph_fin_four
  exact ⟨(hasNonemptyCore_iff_not_isDegenerate (by decide)).mpr hw.2.2.1,
    (not_hasNonemptyCore_iff_isDegenerate (by decide)).mpr hw.2.1⟩

/-- Path graph witness `pathGraph 4` ($P_4$): possesses a nonempty `1`-core, has no nonempty
`2`-core (since `P_4` is acyclic). -/
theorem hasNonemptyCore_witness_pathGraph_four :
    (pathGraph 4).HasNonemptyCore 1 ∧
    ¬ (pathGraph 4).HasNonemptyCore 2 := by
  have hw := degeneracy_witness_pathGraph_four
  exact ⟨(hasNonemptyCore_iff_not_isDegenerate (by decide)).mpr hw.2.2.2.1,
    (not_hasNonemptyCore_iff_isDegenerate (by decide)).mpr hw.2.2.1⟩

/-- Cycle graph witness `cycleGraph 4` ($C_4$): possesses a nonempty `2`-core (itself), has no
nonempty `3`-core. -/
theorem hasNonemptyCore_witness_cycleGraph_four :
    (cycleGraph 4).HasNonemptyCore 2 ∧
    ¬ (cycleGraph 4).HasNonemptyCore 3 := by
  have hw := degeneracy_witness_cycleGraph_four
  exact ⟨(hasNonemptyCore_iff_not_isDegenerate (by decide)).mpr hw.2.2.2.1,
    (not_hasNonemptyCore_iff_isDegenerate (by decide)).mpr hw.2.2.1⟩

/-- Concrete Ramsey core witness: `ramseyCore ![1, 3] = 4`. -/
theorem ramseyCore_pair_one_three : ramseyCore ![1, 3] = 4 := by
  have ht : ∀ i : Fin 2, 1 ≤ (![1, 3] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> decide
  exact ramseyCore_eq_add_of_choose_le_lt ht (r := 1) (by decide) (by decide) (by decide)

/-- Concrete Ramsey core witness: `ramseyCore ![2, 2] = 5` (`K_4` decomposes into two `P_4`
forests, whereas `K_5` forces a monochromatic cycle). -/
theorem ramseyCore_pair_two_two : ramseyCore ![2, 2] = 5 :=
  ramseyCore_pair_two_left (by decide) (r := 2) (by decide) (by decide) (by decide)

/-- Concrete Ramsey core witness: `ramseyCore ![2, 3] = 6`. -/
theorem ramseyCore_pair_two_three : ramseyCore ![2, 3] = 6 :=
  ramseyCore_pair_two_left (by decide) (r := 2) (by decide) (by decide) (by decide)

/-- Concrete three-color Ramsey core witness: `ramseyCore ![2, 2, 2] = 7` (`K_6` decomposes into
three forests, whereas `K_7` forces a monochromatic cycle). -/
theorem ramseyCore_triple_two : ramseyCore ![2, 2, 2] = 7 := by
  have ht : ∀ i : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide
  exact ramseyCore_eq_add_of_choose_le_lt ht (r := 3) (by decide) (by decide) (by decide)

end Witnesses

end SimpleGraph
