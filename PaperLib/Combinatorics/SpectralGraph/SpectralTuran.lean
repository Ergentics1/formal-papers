/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Motzkin–Straus Theorem, Nikiforov's Spectral Turán Bound, and Degree-Square Inequalities

Formalizes the spectral extremal theory of clique-free finite simple graphs:
1. **Complete bipartite & Turán characterizations**: `SimpleGraph.IsCompleteBipartite` and bridges
   to `Finset` bipartitions, `completeBipartiteGraph`, `SimpleGraph.IsSemiRegularBipartite`,
   `turanGraph`, and `completeEquipartiteGraph`.
2. **Motzkin–Straus theorem (1965) & rigidity**: homogeneous and simplex bounds
   `x ⬝ᵥ (A *ᵥ x) ≤ (1 - 1 / r) * (∑ v, x v) ^ 2` for `K_{r+1}`-free graphs (`1 ≤ r`, `x ≥ 0`),
   and the complete `r`-partite positive-support `iff` characterization of equality.
3. **Nikiforov's size-spectral Turán theorem (2002 / 2006) & Wilf's bound (1986)**:
   `G.adjSpectralRadius ^ 2 ≤ (1 - 1 / r) * (2 * #G.edgeFinset)` with equality characterizations
   for `r = 2` and `3 ≤ r`, plus Wilf's bound `G.adjSpectralRadius ≤ (1 - 1 / r) * |V|` (`iff`).
4. **Nikiforov–Rousseau degree-square inequality (2004) & Turán corollary**:
   Hofmeister positivity `∀ v, 0 < G.degree v`, `∑ v, d_v ^ 2 ≤ 2 * (1 - 1 / r) * #E * |V|` with
   unconditional equality characterizations (`0 < #E`), and Turán's real edge bound (`iff`).
5. **Concrete witnesses**: `K_{1, 2}`, `pathGraph 4`, `turanGraph 6 3`, and `K_{1, 2, 2}`.

## Main declarations

- `SimpleGraph.IsCompleteBipartite`, `SimpleGraph.isCompleteBipartite_iff_exists_finset`,
  `SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph`,
  `SimpleGraph.dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph`,
  `SimpleGraph.dvd_card_and_iso_turanGraph_iff_isRegular_and_completeMultipartite`.
- `SimpleGraph.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum`,
  `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one`,
  `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_le`,
  `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_eq_iff_of_sum_eq_one`,
  `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_eq_iff`.
- `SimpleGraph.CliqueFree.adjSpectralRadius_sq_le`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_sq_eq_iff_isCompleteBipartite`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_sq_eq_iff_dvd_card_and_iso_turanGraph`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_le_one_sub_inv_mul_card`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_eq_one_sub_inv_mul_card_iff`.
- `SimpleGraph.one_le_adjSpectralRadius_of_card_edgeFinset_pos`,
  `SimpleGraph.degree_pos_of_sum_sq_degree_eq_card_mul_adjSpectralRadius_sq`,
  `SimpleGraph.CliqueFree.sum_sq_degree_le`,
  `SimpleGraph.CliqueFree.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite`,
  `SimpleGraph.CliqueFree.sum_sq_degree_eq_iff_isCompleteBipartite`,
  `SimpleGraph.CliqueFree.sum_sq_degree_eq_iff_dvd_card_and_iso_turanGraph`,
  `SimpleGraph.CliqueFree.card_edgeFinset_le_one_sub_inv_mul_card_sq_div_two`,
  `SimpleGraph.CliqueFree.card_edgeFinset_eq_one_sub_inv_mul_card_sq_div_two_iff`.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### Private Algebraic and Partition Helpers -/

private lemma sum_sub_sq_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    2 * ((#s : ℝ) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      (#s : ℝ) * g i ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i _ ↦ by
    have hc : ∑ j ∈ s, (g i - g j) ^ 2 = ∑ j ∈ s, ((g i ^ 2 - 2 * g i * g j) + g j ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hmul : (∑ x ∈ s, 2 * g x * ∑ j ∈ s, g j) = 2 * (∑ i ∈ s, g i) * ∑ j ∈ s, g j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]; ring

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sub_sq_eq s g]

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 = (#s : ℝ) * (∑ i ∈ s, g i ^ 2) ↔ ∀ i ∈ s, ∀ j ∈ s, g i = g j := by
  have hid := sum_sub_sq_eq s g
  refine ⟨fun heq i hi j hj ↦ ?_, fun hconst ↦ ?_⟩
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 := by linarith
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (g a - g b)).mp hz i hi
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (g i - g b)).mp ha j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hconst a ha b hb]
    linarith

private noncomputable def isoCompleteEquipartiteOfParts {V : Type*}
    {G : SimpleGraph V} {r t : ℕ} {P : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (huniv : (⋃ i, (P i : Set V)) = Set.univ)
    (hindep : ∀ i, G.IsIndepSet (P i : Set V))
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V))
    (hcard : ∀ i, #(P i) = t) :
    G ≃g completeEquipartiteGraph r t := by
  classical
  have hmem : ∀ v : V, ∃ i : Fin r, v ∈ P i := fun v ↦ by
    have hv : v ∈ ⋃ i, (P i : Set V) := huniv.symm ▸ Set.mem_univ v; simpa using hv
  have huniq : ∀ {v : V} {i j : Fin r}, v ∈ P i → v ∈ P j → i = j := fun hi hj ↦ by
    by_contra hij; exact Finset.disjoint_left.mp (hdisj hij) hi hj
  let ePart : ∀ i : Fin r, {v : V // v ∈ P i} ≃ Fin t := fun i ↦
    Fintype.equivFinOfCardEq (by simp [hcard i])
  let idx : V → Fin r := fun v ↦ (hmem v).choose
  have hidx : ∀ v : V, v ∈ P (idx v) := fun v ↦ (hmem v).choose_spec
  let toF : V → Fin r × Fin t := fun v ↦ (idx v, ePart (idx v) ⟨v, hidx v⟩)
  let invF : Fin r × Fin t → V := fun ⟨i, a⟩ ↦ ((ePart i).symm a).1
  refine { toFun := toF, invFun := invF, left_inv := fun v ↦ by simp [toF, invF],
           right_inv := fun ⟨i, a⟩ ↦ ?_, map_rel_iff' := fun {u v} ↦ ?_ }
  · have h : ∀ (j : Fin r) (hj : invF (i, a) ∈ P j), (j, ePart j ⟨invF (i, a), hj⟩) = (i, a) := by
      intro j hj; cases huniq hj ((ePart i).symm a).2; simp [invF]
    exact h (idx (invF (i, a))) (hidx _)
  · change idx u ≠ idx v ↔ G.Adj u v
    exact ⟨fun hne ↦ hcomp hne (hidx u) (hidx v),
      fun hadj hEq ↦ hindep (idx u) (hidx u) (hEq ▸ hidx v) hadj.ne hadj⟩

/-! ### 1. Complete Bipartite and Balanced Turán Graph Characterizations -/

section CompleteBipartiteAndTuran

/-- A simple graph `G` is **complete bipartite** if `Set.univ` partitions into two nonempty
disjoint vertex sets `A` and `B` such that `G.Adj u v` holds iff `u` and `v` lie in opposite
parts. -/
def IsCompleteBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

theorem isCompleteBipartite_def {V : Type*} (G : SimpleGraph V) :
    G.IsCompleteBipartite ↔ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = Set.univ ∧ ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := Iff.rfl

@[simp, grind =]
theorem isCompleteBipartite_iff {V : Type*} (G : SimpleGraph V) :
    G.IsCompleteBipartite ↔ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = Set.univ ∧ ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := Iff.rfl

private lemma iso_isCompleteBipartite_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.IsCompleteBipartite) : H.IsCompleteBipartite := by
  rcases h with ⟨A, B, hA, hB, hdisj, hunion, hadj⟩
  refine ⟨e '' A, e '' B, hA.image e, hB.image e,
    Set.disjoint_image_of_injective e.injective hdisj,
    by rw [← Set.image_union, hunion, Set.image_univ_of_surjective e.surjective], fun u v ↦ ?_⟩
  have hm : ∀ S : Set V, ∀ x : W, e.symm x ∈ S ↔ x ∈ e '' S := fun S x ↦
    ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [← e.symm.map_rel_iff, hadj, hm A, hm B, hm B, hm A]

/-- Graph isomorphisms preserve `SimpleGraph.IsCompleteBipartite`. -/
theorem Iso.isCompleteBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsCompleteBipartite ↔ H.IsCompleteBipartite :=
  ⟨iso_isCompleteBipartite_imp e, iso_isCompleteBipartite_imp e.symm⟩

/-- For nonempty types `α` and `β`, `completeBipartiteGraph α β` satisfies
`SimpleGraph.IsCompleteBipartite`. -/
theorem isCompleteBipartite_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).IsCompleteBipartite := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ⟨Sum.inl a₀, a₀, rfl⟩, ⟨Sum.inr b₀, b₀, rfl⟩,
    Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb),
    Set.ext (fun x ↦ by rcases x with a | b <;> simp),
    fun u v ↦ by rcases u with a | b <;> rcases v with a' | b' <;> simp⟩

/-- Every complete bipartite graph is bipartite. -/
theorem IsCompleteBipartite.isBipartite {V : Type*} {G : SimpleGraph V}
    (h : G.IsCompleteBipartite) : G.IsBipartite :=
  let ⟨_, _, _, _, hdisj, _, hadj⟩ := h
  IsBipartiteWith.isBipartite ⟨hdisj, fun u v huv ↦ (hadj u v).mp huv⟩

/-- Every complete bipartite graph is triangle-free (`CliqueFree 3`). -/
theorem IsCompleteBipartite.cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (h : G.IsCompleteBipartite) : G.CliqueFree 3 :=
  h.isBipartite.cliqueFree (by omega)

/-- Every complete bipartite graph is complete multipartite (non-adjacency is transitive). -/
theorem IsCompleteBipartite.isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (h : G.IsCompleteBipartite) : G.IsCompleteMultipartite := by
  rcases h with ⟨A, B, -, -, _, hunion, hadj⟩
  refine ⟨fun u v w huv hvw huw ↦ ?_⟩
  rcases (hadj u w).mp huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩ <;>
    rcases (hunion.symm ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
  exacts [hvw ((hadj v w).mpr (Or.inl ⟨hvA, hwB⟩)), huv ((hadj u v).mpr (Or.inl ⟨huA, hvB⟩)),
    huv ((hadj u v).mpr (Or.inr ⟨huB, hvA⟩)), hvw ((hadj v w).mpr (Or.inr ⟨hvB, hwA⟩))]

/-- On a finite vertex type with decidable equality, `G.IsCompleteBipartite` is equivalent to a
displayed `Finset` bipartition `(A, B)` of `Finset.univ` into nonempty disjoint parts with full
cross-adjacency. -/
theorem isCompleteBipartite_iff_exists_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.IsCompleteBipartite ↔
      ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.Nonempty ∧ B.Nonempty ∧
        ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  classical
  refine ⟨fun ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hadj⟩ ↦ ?_,
    fun ⟨A, B, hdisj, hunion, hA, hB, hadj⟩ ↦ ?_⟩
  · let Af := Finset.univ.filter (· ∈ A); let Bf := Finset.univ.filter (· ∈ B)
    refine ⟨Af, Bf, Finset.disjoint_left.mpr fun v hvA hvB ↦
      Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2,
      Finset.ext fun v ↦ ?_, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩,
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩, fun u v ↦ by simp [Af, Bf, hadj u v]⟩
    simp only [Af, Bf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hv : v ∈ A ∪ B := hunion.symm ▸ Set.mem_univ v; exact hv
  · refine ⟨(A : Set V), (B : Set V), by exact_mod_cast hA, by exact_mod_cast hB,
      Finset.disjoint_coe.mpr hdisj, ?_, fun u v ↦ by simpa using hadj u v⟩
    rw [← Finset.coe_union, hunion, Finset.coe_univ]

/-- On a finite vertex type, `G.IsCompleteBipartite` holds if and only if `G` is isomorphic to
`completeBipartiteGraph (Fin a) (Fin b)` for some positive integers `a, b`. -/
theorem isCompleteBipartite_iff_exists_iso_completeBipartiteGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsCompleteBipartite ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  have := Fintype.ofFinite V; rw [isCompleteBipartite_iff_exists_finset]
  refine ⟨fun ⟨A, B, hdisj, hunion, hA, hB, hadj⟩ ↦ ?_, fun ⟨a, b, ha, hb, ⟨e⟩⟩ ↦ ?_⟩
  · let eA : {v : V // v ∈ A} ≃ Fin #A := Fintype.equivFinOfCardEq (by simp)
    let eB : {v : V // v ∈ B} ≃ Fin #B := Fintype.equivFinOfCardEq (by simp)
    have hnotA : ∀ v : V, v ∉ A ↔ v ∈ B := fun v ↦
      ⟨(Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left,
        fun hvB hvA ↦ Finset.disjoint_left.mp hdisj hvA hvB⟩
    let toF : V → Fin #A ⊕ Fin #B := fun v ↦
      if hv : v ∈ A then Sum.inl (eA ⟨v, hv⟩) else Sum.inr (eB ⟨v, (hnotA v).mp hv⟩)
    let invF : Fin #A ⊕ Fin #B → V := Sum.elim (fun x ↦ (eA.symm x).1) (fun y ↦ (eB.symm y).1)
    refine ⟨#A, #B, Finset.card_pos.mpr hA, Finset.card_pos.mpr hB, ⟨{
      toFun := toF, invFun := invF
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [toF, invF, hv]
      right_inv := fun | Sum.inl x => by simp [toF, invF, (eA.symm x).2]
                       | Sum.inr y => by simp [toF, invF, (hnotA _).mpr (eB.symm y).2]
      map_rel_iff' := fun {u v} ↦ by
        change (completeBipartiteGraph (Fin #A) (Fin #B)).Adj (toF u) (toF v) ↔ G.Adj u v
        rw [hadj u v]
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
          simp [toF, hu, hv, ← hnotA u, ← hnotA v] }⟩⟩
  · have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
    have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
    exact (isCompleteBipartite_iff_exists_finset G).mp
      (e.isCompleteBipartite_iff.mpr isCompleteBipartite_completeBipartiteGraph)

private lemma degree_completeBipartiteGraph_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (x : α) :
    (completeBipartiteGraph α β).degree (Sum.inl x) = Fintype.card β := by
  classical
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph α β).neighborFinset
    (Sum.inl x) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from
    Finset.ext fun z ↦ by rcases z with z | z <;> simp, Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (y : β) :
    (completeBipartiteGraph α β).degree (Sum.inr y) = Fintype.card α := by
  classical
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph α β).neighborFinset
    (Sum.inr y) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from
    Finset.ext fun z ↦ by rcases z with z | z <;> simp, Finset.card_map, Finset.card_univ]

/-- Every finite complete bipartite graph is semi-regular bipartite. -/
theorem IsCompleteBipartite.isSemiRegularBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsCompleteBipartite) : G.IsSemiRegularBipartite := by
  classical
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := (isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp h
  refine e.isSemiRegularBipartite_iff.mpr ⟨Set.range Sum.inl, Set.range Sum.inr, b, a,
    ⟨Sum.inl ⟨0, ha⟩, ⟨0, ha⟩, rfl⟩, ⟨Sum.inr ⟨0, hb⟩, ⟨0, hb⟩, rfl⟩,
    Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, hc⟩; cases hc),
    Set.ext (fun x ↦ by rcases x with x | y <;> simp),
    fun u v huv ↦ by rcases u with u | u <;> rcases v with v | v <;> simp_all, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; simpa using degree_completeBipartiteGraph_inl (β := Fin b) x
  · rintro _ ⟨y, rfl⟩; simpa using degree_completeBipartiteGraph_inr (α := Fin a) y

/-- Every vertex in a finite complete bipartite graph has strictly positive degree. -/
theorem IsCompleteBipartite.degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsCompleteBipartite) (v : V) : 0 < G.degree v := by
  rcases h with ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, _, hunion, hadj⟩
  have hv : v ∈ A ∪ B := hunion.symm ▸ Set.mem_univ v
  exact hv.elim
    (fun hvA ↦ (G.degree_pos_iff_exists_adj v).mpr ⟨b₀, (hadj v b₀).mpr (Or.inl ⟨hvA, hb₀⟩)⟩)
    (fun hvB ↦ (G.degree_pos_iff_exists_adj v).mpr ⟨a₀, (hadj v a₀).mpr (Or.inr ⟨hvB, ha₀⟩)⟩)

/-- Every finite complete bipartite graph has at least one edge. -/
theorem IsCompleteBipartite.card_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsCompleteBipartite) : 0 < #G.edgeFinset := by
  obtain ⟨a₀, _⟩ := h.choose_spec.choose_spec.1
  obtain ⟨w, hadj⟩ := (G.degree_pos_iff_exists_adj a₀).mp (h.degree_pos a₀)
  exact Finset.card_pos.mpr ⟨s(a₀, w), G.mem_edgeFinset.mpr hadj⟩

/-- For any finite complete bipartite graph `G`, `G.adjSpectralRadius ^ 2 = #G.edgeFinset`. -/
theorem IsCompleteBipartite.adjSpectralRadius_sq_eq_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsCompleteBipartite) :
    G.adjSpectralRadius ^ 2 = (#G.edgeFinset : ℝ) := by
  classical
  obtain ⟨a, b, _, _, ⟨e⟩⟩ := (isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp h
  let H := completeBipartiteGraph (Fin a) (Fin b)
  rw [e.adjSpectralRadius_eq, e.card_edgeFinset_eq, adjSpectralRadius_completeBipartiteGraph,
    Fintype.card_fin, Fintype.card_fin,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))]
  have h2 := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp only [H, degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have hedges : #H.edgeFinset = a * b := by nlinarith
  rw [hedges, Nat.cast_mul]

/-- On a nonempty finite vertex type, `r ∣ |V| ∧ Nonempty (G ≃g turanGraph |V| r)` holds if and
only if `G` is isomorphic to `completeEquipartiteGraph r t` for some `0 < t`. -/
theorem dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    (r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)) ↔
      ∃ t : ℕ, 0 < t ∧ Nonempty (G ≃g completeEquipartiteGraph r t) := by
  refine ⟨fun ⟨⟨t, hcard⟩, ⟨e⟩⟩ ↦ ?_, fun ⟨t, _, ⟨e⟩⟩ ↦ ?_⟩
  · have ht : 0 < t := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      rw [hcard] at hpos; exact Nat.pos_of_ne_zero fun ht0 ↦ by simp [ht0] at hpos
    exact ⟨t, ht, ⟨e.trans (hcard ▸ completeEquipartiteGraph.turanGraph.symm)⟩⟩
  · have hcard : Fintype.card V = r * t := by simpa using e.card_eq
    exact ⟨⟨t, hcard⟩, ⟨hcard ▸ e.trans completeEquipartiteGraph.turanGraph⟩⟩

/-- On a nonempty finite vertex type with `1 ≤ r`, `r ∣ |V| ∧ Nonempty (G ≃g turanGraph |V| r)`
holds iff `G` is regular and isomorphic to `completeMultipartiteGraphFin p` with `1 ≤ p i`. -/
theorem dvd_card_and_iso_turanGraph_iff_isRegular_and_completeMultipartite {V : Type*}
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    (r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)) ↔
      G.IsRegular ∧ ∃ p : Fin r → ℕ, (∀ i, 1 ≤ p i) ∧
        Nonempty (G ≃g completeMultipartiteGraphFin p) := by
  rw [dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r]
  refine ⟨fun ⟨t, ht, ⟨e⟩⟩ ↦
    ⟨e.isRegular_iff.mpr (isRegularOfDegree_completeEquipartiteGraph r t).isRegular,
      fun _ ↦ t, fun _ ↦ ht, ⟨e.trans completeEquipartiteGraph.completeMultipartiteGraph⟩⟩,
    fun ⟨hreg, p, hp, ⟨e⟩⟩ ↦ ?_⟩
  classical
  obtain ⟨d, hd⟩ := e.isRegular_iff.mp hreg
  let i₀ : Fin r := ⟨0, hr⟩; let t : ℕ := p i₀; let S : ℕ := ∑ k : Fin r, p k
  have hp_eq : ∀ i : Fin r, p i = t := fun i ↦ by
    have hdi : S - p i = d := by
      simpa [S, degree_completeMultipartiteGraphFin] using hd ⟨i, ⟨0, hp i⟩⟩
    have hd0 : S - p i₀ = d := by
      simpa [S, degree_completeMultipartiteGraphFin] using hd ⟨i₀, ⟨0, hp i₀⟩⟩
    have h1 : p i ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h0 : p i₀ ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    change p i = p i₀; omega
  exact ⟨t, hp i₀, ⟨e.trans
    { toFun := fun ⟨i, x⟩ ↦ (i, finCongr (hp_eq i) x)
      invFun := fun ⟨i, x⟩ ↦ ⟨i, (finCongr (hp_eq i)).symm x⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_rel_iff' := Iff.rfl }⟩⟩

/-- If `1 ≤ r`, `r ∣ |V|`, and `G ≃g turanGraph |V| r`, then
`G.adjSpectralRadius = (1 - 1 / r) * |V|`. -/
theorem adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) (hiso : Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    G.adjSpectralRadius = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨t, ht, ⟨e⟩⟩ :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mp ⟨hdvd, hiso⟩
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
    have hcard : Fintype.card V = r * t := by simpa using e.card_eq
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [e.adjSpectralRadius_eq,
      (isRegularOfDegree_completeEquipartiteGraph r t).adjSpectralRadius_eq,
      hcard, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    field_simp [hr_pos.ne']; push_cast; ring

/-- If `1 ≤ r`, `r ∣ |V|`, and `G ≃g turanGraph |V| r`, then
`2 * (#G.edgeFinset : ℝ) = (1 - 1 / r) * |V| ^ 2`. -/
theorem two_mul_card_edgeFinset_eq_of_dvd_card_of_iso_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) (hiso : Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    2 * (#G.edgeFinset : ℝ) = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim G.edgeFinset ∅]
  · obtain ⟨t, _, ⟨e⟩⟩ :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mp ⟨hdvd, hiso⟩
    let H := completeEquipartiteGraph r t
    have hcard : Fintype.card V = r * t := by simpa using e.card_eq
    have h2 : 2 * #H.edgeFinset = r * t * ((r - 1) * t) := by
      have hs := H.sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : Fin r × Fin t, H.degree v = r * t * ((r - 1) * t) := by
        rw [Finset.sum_congr rfl fun v _ ↦ degree_completeEquipartiteGraph v, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      omega
    have h2r : (2 : ℝ) * (#H.edgeFinset : ℝ) = (r : ℝ) * (t : ℝ) * (((r : ℝ) - 1) * (t : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_sub hr] using congrArg (Nat.cast (R := ℝ)) h2
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [e.card_edgeFinset_eq, h2r, hcard, Nat.cast_mul]; field_simp [hr_pos.ne']

/-- If `1 ≤ r`, `r ∣ |V|`, and `G ≃g turanGraph |V| r`, then
`G.adjSpectralRadius ^ 2 = (1 - 1 / r) * (2 * #G.edgeFinset)`. -/
theorem adjSpectralRadius_sq_eq_of_dvd_card_of_iso_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) (hiso : Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    G.adjSpectralRadius ^ 2 = (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
  rw [adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph hr hdvd hiso,
    two_mul_card_edgeFinset_eq_of_dvd_card_of_iso_turanGraph hr hdvd hiso]; ring

/-- If `1 ≤ r`, `r ∣ |V|`, and `G ≃g turanGraph |V| r`, then
`∑ v, (G.degree v : ℝ) ^ 2 = 2 * (1 - 1 / r) * #G.edgeFinset * |V|`. -/
theorem sum_sq_degree_eq_of_dvd_card_of_iso_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) (hiso : Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 =
      2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨t, _, ⟨e⟩⟩ :=
      (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mp ⟨hdvd, hiso⟩
    have hreg : G.IsRegular :=
      e.isRegular_iff.mpr (isRegularOfDegree_completeEquipartiteGraph r t).isRegular
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq := G.sq_quadMeanDegree
    rw [← hreg.adjSpectralRadius_eq_quadMeanDegree, eq_div_iff hcard_ne] at hsq
    rw [← hsq, adjSpectralRadius_sq_eq_of_dvd_card_of_iso_turanGraph hr hdvd hiso]; ring

end CompleteBipartiteAndTuran

/-! ### 2. Motzkin–Straus Theorem and Complete Multipartite Equality Rigidity -/

section MotzkinStraus

private lemma clique_card_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hcf : G.CliqueFree (r + 1)) {S : Finset V} (hcliq : G.IsClique (S : Set V)) : #S ≤ r := by
  by_contra! hgt
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact hcf T ⟨hcliq.subset (Finset.coe_subset.mpr hTS), hcard⟩

variable {V : Type*} [Fintype V]

/-- **Undirected edge-sum identity for the adjacency quadratic form**: for every finite simple
graph `G` and vertex vector `x : V → ℝ`,
`x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 * ∑_{uv ∈ E(G)} x u * x v`. -/
theorem dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * G.symEdgeWeightSum (fun u v ↦ x u * x v) (fun u v ↦ mul_comm (x u) (x v)) := by
  rw [G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset x x, edgeWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

private lemma quad_shift_identity [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (u w : V) (t : ℝ) :
    let d : V → ℝ := Pi.single u 1 - Pi.single w 1
    (x + t • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (x + t • d)) =
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) +
        2 * t * ((G.adjMatrix ℝ *ᵥ x) u - (G.adjMatrix ℝ *ᵥ x) w) -
        2 * t ^ 2 * G.adjMatrix ℝ u w := by
  intro d
  have hsym : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hd_dot : ∀ z : V → ℝ, d ⬝ᵥ z = z u - z w := fun z ↦ by simp [d, sub_dotProduct]
  have hxd : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ d) = (G.adjMatrix ℝ *ᵥ x) u - (G.adjMatrix ℝ *ᵥ x) w := by
    rw [hsym.dotProduct_mulVec_comm, hd_dot]
  have hdd : d ⬝ᵥ (G.adjMatrix ℝ *ᵥ d) = -2 * G.adjMatrix ℝ u w := by
    rw [hd_dot, show (G.adjMatrix ℝ *ᵥ d) u = G.adjMatrix ℝ u u - G.adjMatrix ℝ u w by simp [d],
      show (G.adjMatrix ℝ *ᵥ d) w = G.adjMatrix ℝ w u - G.adjMatrix ℝ w w by simp [d],
      show G.adjMatrix ℝ u u = 0 by simp, show G.adjMatrix ℝ w w = 0 by simp, hsym.apply w u]; ring
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
  rw [hxd, hd_dot (G.adjMatrix ℝ *ᵥ x), hdd]; ring

private lemma simplex_supp_props {y : V → ℝ} [DecidablePred (0 < y ·)]
    (hy : ∀ v, 0 ≤ y v) (hysum : ∑ v : V, y v = 1) :
    let S := Finset.univ.filter (0 < y ·)
    (∀ v, v ∉ S → y v = 0) ∧ (∑ v ∈ S, y v = 1) ∧ S.Nonempty := by
  classical
  intro S
  have hzero : ∀ v, v ∉ S → y v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)) (hy v)
  have hsumS : ∑ v ∈ S, y v = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hzero v hv, hysum]
  exact ⟨hzero, hsumS, Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hsumS⟩

private lemma simplex_mass_transfer [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) (hysum : ∑ v : V, y v = 1)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (hya : 0 < y a) (hyb : 0 < y b) :
    ∃ y' : V → ℝ, (∀ v, y' v = if v = a then y a + y b else if v = b then 0 else y v) ∧
      (∀ v, 0 ≤ y' v) ∧ (∑ v : V, y' v = 1) ∧ (∀ v, 0 < y' v ↔ v ≠ b ∧ 0 < y v) ∧
      y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) +
        2 * y b * ((G.adjMatrix ℝ *ᵥ y) a - (G.adjMatrix ℝ *ᵥ y) b) ∧
      (G.adjMatrix ℝ *ᵥ y') b = (G.adjMatrix ℝ *ᵥ y) b := by
  let d : V → ℝ := Pi.single a 1 - Pi.single b 1; let y' : V → ℝ := y + y b • d
  have hy'_apply : ∀ v, y' v = if v = a then y a + y b else if v = b then 0 else y v := fun v ↦ by
    by_cases hva : v = a; · subst hva; simp [y', d, hab]
    by_cases hvb : v = b; · subst hvb; simp [y', d, hva]
    simp [y', d, hva, hvb]
  have hy'_sum : ∑ v : V, y' v = 1 := by
    have hd_sum : ∑ v : V, d v = 0 := by simp [d]
    simp [y', Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hysum]
  have hpos_iff : ∀ v, 0 < y' v ↔ v ≠ b ∧ 0 < y v := fun v ↦ by
    rw [hy'_apply]; by_cases hva : v = a; · subst hva; simp [hab, hya, add_pos hya hyb]
    by_cases hvb : v = b <;> simp_all
  have hquad : y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) +
      2 * y b * ((G.adjMatrix ℝ *ᵥ y) a - (G.adjMatrix ℝ *ᵥ y) b) := by
    have hid := quad_shift_identity G y a b (y b)
    have hAab : G.adjMatrix ℝ a b = 0 := by simp [adjMatrix_apply, hnadj]
    change (y + y b • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (y + y b • d)) = _; rw [hid, hAab]; ring
  have hAb : (G.adjMatrix ℝ *ᵥ y') b = (G.adjMatrix ℝ *ᵥ y) b := by
    have hAd_b : (G.adjMatrix ℝ *ᵥ d) b = 0 := by simp [d, show ¬ G.Adj b a from (hnadj ·.symm)]
    rw [show y' = y + y b • d from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, hAd_b, smul_zero, add_zero]
  exact ⟨y', hy'_apply, fun v ↦ by rw [hy'_apply]; split_ifs <;> linarith [hy v],
    hy'_sum, hpos_iff, hquad, hAb⟩

private lemma quad_eq_one_sub_sum_sq_of_isClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} {S : Finset V} (hsupp : ∀ v, v ∉ S → x v = 0) (hsumS : ∑ v ∈ S, x v = 1)
    (hcliq : G.IsClique (S : Set V)) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - ∑ v ∈ S, x v ^ 2 := by
  classical
  have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v * x u * x v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hsupp u hu]]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
      simp [hsupp v hv]]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v * x u * x v = x u * (1 - x u) := fun u hu ↦ by
    have hterm : ∀ v ∈ S, G.adjMatrix ℝ u v * x u * x v =
        x u * x v - if v = u then x u * x u else 0 := fun v hv ↦ by
      by_cases hvu : v = u; · subst hvu; simp
      simp [adjMatrix_apply, hcliq hu hv (Ne.symm hvu), hvu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumS]
    simp [hu]; ring
  rw [hdot, Finset.sum_congr rfl hinner,
    show ∑ u ∈ S, x u * (1 - x u) = (∑ u ∈ S, x u) - ∑ u ∈ S, x u ^ 2 from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsumS]

/-- **Motzkin–Straus theorem on the unit simplex (1965)**: if `1 ≤ r`, `G.CliqueFree (r + 1)`,
`∀ v, 0 ≤ x v`, and `∑ v, x v = 1`, then `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 1 - 1 / r`. -/
theorem CliqueFree.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hsum : ∑ v : V, x v = 1) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 1 - 1 / (r : ℝ) := by
  classical
  let supp : (V → ℝ) → Finset V := fun y ↦ Finset.univ.filter (0 < y ·)
  suffices ∀ (k : ℕ) (y : V → ℝ), (∀ v, 0 ≤ y v) → ∑ v : V, y v = 1 → #(supp y) = k →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 1 - 1 / (r : ℝ) from this #(supp x) x hx hsum rfl
  intro k; induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro y hy hysum hcard
  let S := supp y
  obtain ⟨hzero, hsumS, hSne⟩ := simplex_supp_props hy hysum
  change ∑ v ∈ S, y v = 1 at hsumS
  by_cases hcliq : G.IsClique (S : Set V)
  · have hSle : #S ≤ r := clique_card_le_of_cliqueFree hcf hcliq
    have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
    have hcs := sq_sum_le_card_mul_sum_sq_real S y; rw [hsumS, one_pow] at hcs
    have hinvS : 1 / (#S : ℝ) ≤ ∑ v ∈ S, y v ^ 2 := (div_le_iff₀ hSpos).mpr (by linarith)
    have hinvr : 1 / (r : ℝ) ≤ 1 / (#S : ℝ) :=
      (one_div_le_one_div (Nat.cast_pos.mpr hr) hSpos).mpr (Nat.cast_le.mpr hSle)
    rw [quad_eq_one_sub_sum_sq_of_isClique hzero hsumS hcliq]; linarith
  · simp only [IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hcliq
    obtain ⟨u₀, hu₀, w₀, hw₀, hne₀, hnadj₀⟩ := hcliq
    obtain ⟨u, w, hu, hw, hne, hnadj, hle_Aw⟩ :
        ∃ u w, u ∈ S ∧ w ∈ S ∧ u ≠ w ∧ ¬ G.Adj u w ∧
          (G.adjMatrix ℝ *ᵥ y) w ≤ (G.adjMatrix ℝ *ᵥ y) u :=
      (le_total ((G.adjMatrix ℝ *ᵥ y) w₀) ((G.adjMatrix ℝ *ᵥ y) u₀)).elim
        (fun h ↦ ⟨u₀, w₀, hu₀, hw₀, hne₀, hnadj₀, h⟩)
        (fun h ↦ ⟨w₀, u₀, hw₀, hu₀, hne₀.symm, fun ha ↦ hnadj₀ ha.symm, h⟩)
    have hyu_pos : 0 < y u := (Finset.mem_filter.mp hu).2
    have hyw_pos : 0 < y w := (Finset.mem_filter.mp hw).2
    obtain ⟨y', _, hy'_nn, hy'_sum, hpos_iff, hquad_eq, _⟩ :=
      simplex_mass_transfer G hy hysum hne hnadj hyu_pos hyw_pos
    have hsupp_y' : supp y' = S.erase w := Finset.ext fun v ↦ by
      simp only [supp, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        hpos_iff v]
    have hlt_card : #(supp y') < k := by
      rw [hsupp_y', Finset.card_erase_of_mem hw, ← hcard]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨w, hw⟩) zero_lt_one
    have hquad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') := by
      rw [hquad_eq]; nlinarith
    exact hquad.trans (ih #(supp y') hlt_card y' hy'_nn hy'_sum rfl)

/-- **Motzkin–Straus theorem (homogeneous form, 1965)**: if `1 ≤ r`, `G.CliqueFree (r + 1)`, and
`∀ v, 0 ≤ x v`, then `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (1 - 1 / r) * (∑ v, x v) ^ 2`. -/
theorem CliqueFree.dotProduct_adjMatrix_mulVec_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (1 - 1 / (r : ℝ)) * (∑ v : V, x v) ^ 2 := by
  let s : ℝ := ∑ v : V, x v
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun v _ ↦ hx v : 0 ≤ s) with hs0 | hs_pos
  · simp [show x = 0 from funext fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hx u).mp hs0.symm v (Finset.mem_univ v)]
  · have hs_ne : s ≠ 0 := hs_pos.ne'; let y : V → ℝ := s⁻¹ • x
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx v)
    have hy_sum : ∑ v : V, y v = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_ne
    have hle := hcf.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one hr hy_nn hy_sum
    have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = s ^ 2 * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
      conv_lhs => rw [show x = s • y from funext fun v ↦ (mul_inv_cancel_left₀ hs_ne (x v)).symm]
      simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hquad]; linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg s)]

private lemma motzkin_straus_kkt {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hcf : G.CliqueFree (r + 1)) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hsum : ∑ v : V, x v = 1)
    (heq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - 1 / (r : ℝ)) :
    (∀ w, 0 < x w → (G.adjMatrix ℝ *ᵥ x) w = 1 - 1 / (r : ℝ)) ∧
      (∀ u, (G.adjMatrix ℝ *ᵥ x) u ≤ 1 - 1 / (r : ℝ)) := by
  classical
  have hle_supp : ∀ u w : V, 0 < x w → (G.adjMatrix ℝ *ᵥ x) u ≤ (G.adjMatrix ℝ *ᵥ x) w := by
    intro u w hxw; by_cases huw : u = w; · subst huw; exact le_rfl
    by_contra! hgt
    let δ : ℝ := (G.adjMatrix ℝ *ᵥ x) u - (G.adjMatrix ℝ *ᵥ x) w; have hδ : 0 < δ := sub_pos.mpr hgt
    let t : ℝ := min (x w) (δ / 2); have ht_pos : 0 < t := lt_min hxw (half_pos hδ)
    have ht_xw : t ≤ x w := min_le_left _ _; have ht_half : t ≤ δ / 2 := min_le_right _ _
    let d : V → ℝ := Pi.single u 1 - Pi.single w 1; let y : V → ℝ := x + t • d
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ by
      by_cases hvu : v = u; · subst hvu; simp [y, d, huw]; linarith [hx v]
      by_cases hvw : v = w; · subst hvw; simp [y, d, hvu]; linarith
      simp [y, d, hvu, hvw, hx v]
    have hy_sum : ∑ v : V, y v = 1 := by
      have hd_sum : ∑ v : V, d v = 0 := by simp [d]
      simp [y, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, hsum]
    have hupper := hcf.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one hr hy_nn hy_sum
    have hid := quad_shift_identity G x u w t
    change (x + t • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (x + t • d)) ≤ 1 - 1 / (r : ℝ) at hupper
    have hA_le : G.adjMatrix ℝ u w ≤ 1 := by simp only [adjMatrix_apply]; split_ifs <;> norm_num
    rw [hid, heq] at hupper
    linarith [show t ^ 2 * G.adjMatrix ℝ u w ≤ t ^ 2 by nlinarith [sq_nonneg t],
      show 0 < 2 * t * δ - 2 * t ^ 2 by nlinarith]
  obtain ⟨hzero, hsumS, w₀, hw₀⟩ := simplex_supp_props hx hsum
  let S := Finset.univ.filter (0 < x ·); have hw₀_pos : 0 < x w₀ := (Finset.mem_filter.mp hw₀).2
  have hconstS : ∀ w ∈ S, (G.adjMatrix ℝ *ᵥ x) w = (G.adjMatrix ℝ *ᵥ x) w₀ := fun w hw ↦
    le_antisymm (hle_supp w w₀ hw₀_pos) (hle_supp w₀ w (Finset.mem_filter.mp hw).2)
  have hval_w₀ : (G.adjMatrix ℝ *ᵥ x) w₀ = 1 - 1 / (r : ℝ) := by
    have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ w ∈ S, x w * (G.adjMatrix ℝ *ᵥ x) w := by
      simp only [dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ by simp [hzero w hw]).symm
    have hsum_c : ∑ w ∈ S, x w * (G.adjMatrix ℝ *ᵥ x) w =
        (∑ w ∈ S, x w) * (G.adjMatrix ℝ *ᵥ x) w₀ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw ↦ by rw [hconstS w hw]
    change ∑ v ∈ S, x v = 1 at hsumS; rw [hdot, hsum_c, hsumS, one_mul] at heq; exact heq
  exact ⟨fun w hxw ↦ (hconstS w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hxw⟩)).trans hval_w₀,
    fun u ↦ (hle_supp u w₀ hw₀_pos).trans_eq hval_w₀⟩

private lemma quad_eq_of_partition {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {P : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hsupp : (⋃ i, (P i : Set V)) = {v : V | 0 < x v})
    (hindep : ∀ i, G.IsIndepSet (P i : Set V))
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V))
    (hpart_sum : ∀ i, ∑ u ∈ P i, x u = (∑ v : V, x v) / (r : ℝ)) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (1 - 1 / (r : ℝ)) * (∑ v : V, x v) ^ 2 := by
  classical
  let s : ℝ := ∑ v : V, x v; let U : Finset V := Finset.univ.biUnion P
  have hU_coe : (U : Set V) = {v : V | 0 < x v} := by simpa [U, Finset.coe_biUnion] using hsupp
  have hzero : ∀ v, v ∉ U → x v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hm ↦ hv (Finset.mem_coe.mp (hU_coe.symm ▸ hm))) (hx v)
  have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ u ∈ P i, ∑ v ∈ P j, G.adjMatrix ℝ u v * x u * x v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ U) fun u _ hu ↦ by simp [hzero u hu]]
    have h1 : ∀ u ∈ U, x u * (∑ v : V, G.adjMatrix ℝ u v * x v) =
        ∑ j : Fin r, ∑ v ∈ P j, G.adjMatrix ℝ u v * x u * x v := fun u _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ U) fun v _ hv ↦ by
        simp [hzero v hv], Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hij_val : ∀ i j : Fin r, (∑ u ∈ P i, ∑ v ∈ P j, G.adjMatrix ℝ u v * x u * x v) =
      if i = j then 0 else (s / (r : ℝ)) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero ?_
      intro v hv; by_cases huv : u = v; · subst huv; simp
      simp [adjMatrix_apply, hindep i hu hv huv]
    · simp only [hij, ↓reduceIte]
      have h1 : ∀ u ∈ P i, ∑ v ∈ P j, G.adjMatrix ℝ u v * x u * x v = x u * ∑ v ∈ P j, x v :=
        fun u hu ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv ↦ by simp [hcomp hij hu hv]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hpart_sum i, hpart_sum j, sq]
  have hsum_i : ∀ i : Fin r,
      (∑ j : Fin r, ∑ u ∈ P i, ∑ v ∈ P j, G.adjMatrix ℝ u v * x u * x v) =
        ((r : ℝ) - 1) * (s / (r : ℝ)) ^ 2 := fun i ↦ by
    simp only [hij_val, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ ↦ (s / (r : ℝ)) ^ 2) fun j hj ↦ by
      simp [(Finset.ne_of_mem_erase hj).symm], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
  rw [hdot]; simp only [hsum_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; field_simp [hr_pos.ne']; rfl

/-- **Motzkin–Straus equality rigidity on the unit simplex**: if `1 ≤ r`, `G.CliqueFree (r + 1)`,
`∀ v, 0 ≤ x v`, and `∑ v, x v = 1`, then `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - 1 / r` holds iff
`{v : V | 0 < x v}` partitions into `r` nonempty pairwise disjoint independent sets `P i` of `G`
that are pairwise completely joined in `G` and satisfy `∑ u ∈ P i, x u = 1 / r`. -/
theorem CliqueFree.dotProduct_adjMatrix_mulVec_eq_iff_of_sum_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hsum : ∑ v : V, x v = 1) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 1 - 1 / (r : ℝ) ↔
      ∃ P : Fin r → Finset V, (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ((⋃ i, (P i : Set V)) = {v : V | 0 < x v}) ∧ (∀ i, G.IsIndepSet (P i : Set V)) ∧
        Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) ∧
        ∀ i, ∑ u ∈ P i, x u = 1 / (r : ℝ) := by
  constructor
  · intro heq
    classical
    let supp : (V → ℝ) → Finset V := fun y ↦ Finset.univ.filter (0 < y ·)
    suffices ∀ (k : ℕ) (y : V → ℝ), (∀ v, 0 ≤ y v) → ∑ v : V, y v = 1 →
        y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 1 - 1 / (r : ℝ) → #(supp y) = k →
        ∃ P : Fin r → Finset V, (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
          ((⋃ i, (P i : Set V)) = {v : V | 0 < y v}) ∧ (∀ i, G.IsIndepSet (P i : Set V)) ∧
          Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) ∧
          ∀ i, ∑ u ∈ P i, y u = 1 / (r : ℝ) from this #(supp x) x hx hsum heq rfl
    intro k; induction k using Nat.strong_induction_on with | _ k ih => ?_
    intro y hy hysum hyeq hcard; let S := supp y
    obtain ⟨hzero, hsumS, hSne⟩ := simplex_supp_props hy hysum
    change ∑ v ∈ S, y v = 1 at hsumS
    by_cases hcliq : G.IsClique (S : Set V)
    · have hSle : #S ≤ r := clique_card_le_of_cliqueFree hcf hcliq
      have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
      have hcs := sq_sum_le_card_mul_sum_sq_real S y; rw [hsumS, one_pow] at hcs
      have hinvS : 1 / (#S : ℝ) ≤ ∑ v ∈ S, y v ^ 2 := (div_le_iff₀ hSpos).mpr (by linarith)
      have hinvr : 1 / (r : ℝ) ≤ 1 / (#S : ℝ) :=
        one_div_le_one_div_of_le hSpos (Nat.cast_le.mpr hSle)
      have hquad := quad_eq_one_sub_sum_sq_of_isClique hzero hsumS hcliq
      have hSr_real : (#S : ℝ) = (r : ℝ) :=
        inv_inj.mp (by simpa only [one_div] using (by linarith : 1 / (#S : ℝ) = 1 / (r : ℝ)))
      have hSr : #S = r := Nat.cast_injective hSr_real
      have hcs_eq : (∑ v ∈ S, y v) ^ 2 = (#S : ℝ) * ∑ v ∈ S, y v ^ 2 := by
        rw [hsumS, show ∑ v ∈ S, y v ^ 2 = 1 / (#S : ℝ) by linarith, mul_one_div_cancel hSpos.ne']
        norm_num
      have hconst := (sq_sum_eq_card_mul_sum_sq_iff S y).mp hcs_eq
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hy_val : ∀ u ∈ S, y u = 1 / (r : ℝ) := fun u hu ↦ by
        have hs : ∑ v ∈ S, y v = (#S : ℝ) * y u := by
          rw [Finset.sum_congr rfl fun v hv ↦ hconst v hv u hu, Finset.sum_const, nsmul_eq_mul]
        rw [hsumS, hSr_real] at hs; exact (eq_div_iff hr_pos.ne').mpr (by linarith)
      let eS : Fin r ≃ {v : V // v ∈ S} := (Fintype.equivFinOfCardEq (by simp [hSr])).symm
      refine ⟨fun i ↦ {(eS i).1}, fun _ ↦ Finset.singleton_nonempty _, fun i j hij ↦ ?_,
        Set.ext fun v ↦ ?_, fun _ ↦ by simp [IsIndepSet, Set.pairwise_singleton],
        fun i j hij u hu v hv ↦ ?_, fun i ↦ by rw [Finset.sum_singleton]; exact hy_val _ (eS i).2⟩
      · simp only [Finset.disjoint_singleton]; exact fun hv ↦ hij (eS.injective (Subtype.ext hv))
      · simp only [Set.mem_iUnion, Finset.coe_singleton, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (Finset.mem_filter.mp (eS i).2).2,
          fun hv ↦ ⟨eS.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩, by simp⟩⟩
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv; subst hu hv
        exact hcliq (eS i).2 (eS j).2 fun hv ↦ hij (eS.injective (Subtype.ext hv))
    · simp only [IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hcliq
      obtain ⟨u, hu, w, hw, hne, hnadj⟩ := hcliq
      obtain ⟨hkkt_eq, _⟩ := motzkin_straus_kkt hr hcf hy hysum hyeq
      have hyu_pos : 0 < y u := (Finset.mem_filter.mp hu).2
      have hyw_pos : 0 < y w := (Finset.mem_filter.mp hw).2
      have hAu_eq : (G.adjMatrix ℝ *ᵥ y) u = 1 - 1 / (r : ℝ) := hkkt_eq u hyu_pos
      have hAw_eq : (G.adjMatrix ℝ *ᵥ y) w = 1 - 1 / (r : ℝ) := hkkt_eq w hyw_pos
      obtain ⟨y', hy'_apply, hy'_nn, hy'_sum, hpos_iff, hquad_eq, hAy'_u_eq⟩ :=
        simplex_mass_transfer G hy hysum hne.symm (fun h ↦ hnadj h.symm) hyw_pos hyu_pos
      have hy'_eq : y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') = 1 - 1 / (r : ℝ) := by
        rw [hquad_eq, hAw_eq, hAu_eq, hyeq]; ring
      have hsupp_y' : supp y' = S.erase u := Finset.ext fun v ↦ by
        simp only [supp, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          hpos_iff v]
      have hlt_card : #(supp y') < k := by
        rw [hsupp_y', Finset.card_erase_of_mem hu, ← hcard]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨u, hu⟩) zero_lt_one
      obtain ⟨P', hP'_ne, hP'_disj, hP'_supp, hP'_indep, hP'_comp, hP'_sum⟩ :=
        ih #(supp y') hlt_card y' hy'_nn hy'_sum hy'_eq rfl
      obtain ⟨k₀, hwk₀_fin⟩ : ∃ k₀, w ∈ P' k₀ := by
        have hw_u : w ∈ ⋃ i, (P' i : Set V) := by
          rw [hP'_supp]; change 0 < y' w; exact (hpos_iff w).mpr ⟨hne.symm, hyw_pos⟩
        simpa using hw_u
      have hy'_pos : ∀ i, ∀ z ∈ P' i, 0 < y' z := fun i z hz ↦
        Set.ext_iff.mp hP'_supp z |>.mp (Set.mem_iUnion.mpr ⟨i, hz⟩)
      have hu_not_P' : ∀ i, u ∉ P' i := fun i hui ↦ ((hpos_iff u).mp (hy'_pos i u hui)).1 rfl
      have hAy'_u : (G.adjMatrix ℝ *ᵥ y') u = 1 - 1 / (r : ℝ) := hAy'_u_eq.trans hAu_eq
      have hAy'_parts : (G.adjMatrix ℝ *ᵥ y') u =
          ∑ i : Fin r, ∑ z ∈ P' i, G.adjMatrix ℝ u z * y' z := by
        let U' : Finset V := Finset.univ.biUnion P'
        have hU'_coe : (U' : Set V) = {v : V | 0 < y' v} := by
          simpa [U', Finset.coe_biUnion] using hP'_supp
        have hzero' : ∀ v, v ∉ U' → y' v = 0 := fun v hv ↦
          le_antisymm (le_of_not_gt fun hm ↦ hv (Finset.mem_coe.mp (hU'_coe.symm ▸ hm))) (hy'_nn v)
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ U') fun z _ hz ↦ by simp [hzero' z hz],
          Finset.sum_biUnion fun _ _ _ _ hij ↦ hP'_disj hij]
      have hnn_sub : ∀ z, 0 ≤ (1 - G.adjMatrix ℝ u z) * y' z := fun v ↦ mul_nonneg
        (sub_nonneg.mpr (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)) (hy'_nn v)
      let gap : Fin r → ℝ := fun i ↦ ∑ z ∈ P' i, (1 - G.adjMatrix ℝ u z) * y' z
      have hgap_nn : ∀ i, 0 ≤ gap i := fun i ↦ Finset.sum_nonneg fun z _ ↦ hnn_sub z
      have hgap_eq : ∀ i, gap i = 1 / (r : ℝ) - ∑ z ∈ P' i, G.adjMatrix ℝ u z * y' z := fun i ↦ by
        rw [← hP'_sum i, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hgap_sum : ∑ i : Fin r, gap i = 1 / (r : ℝ) := by
        simp only [hgap_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← hAy'_parts, hAy'_u]
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; field_simp [hr_pos.ne']; ring
      have hgap_k₀_pos : 0 < gap k₀ := by
        have hAuw0 : G.adjMatrix ℝ u w = 0 := by simp [adjMatrix_apply, hnadj]
        have hle := Finset.single_le_sum (fun z _ ↦ hnn_sub z) hwk₀_fin
        change (1 - G.adjMatrix ℝ u w) * y' w ≤ gap k₀ at hle
        rw [hAuw0] at hle; linarith [hy'_pos k₀ w hwk₀_fin]
      have hno_nbr_k₀ : ∀ z ∈ P' k₀, ¬ G.Adj u z := fun z₀ hz₀ hadj₀ ↦ by
        have hall : ∀ i : Fin r, i ≠ k₀ → ∃ z ∈ P' i, G.Adj u z := by
          intro j hj; by_contra! hnone
          have hgj : gap j = 1 / (r : ℝ) := by
            rw [hgap_eq, Finset.sum_eq_zero fun z hz ↦ by simp [adjMatrix_apply, hnone z hz],
              sub_zero]
          have hpair : gap k₀ + gap j ≤ ∑ i : Fin r, gap i := by
            rw [← Finset.sum_pair hj.symm]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hgap_nn i
          linarith
        let f : Option (Fin r) → V
          | none => u
          | some i => if h : i = k₀ then z₀ else (hall i h).choose
        have hf_mem : ∀ i : Fin r, f (some i) ∈ P' i := fun i ↦ by
          by_cases hik : i = k₀; · rw [hik]; simpa [f] using hz₀
          simp [f, hik, (hall i hik).choose_spec.1]
        have hf_adj : ∀ i : Fin r, G.Adj u (f (some i)) := fun i ↦ by
          by_cases hik : i = k₀; · rw [hik]; simpa [f] using hadj₀
          simp [f, hik, (hall i hik).choose_spec.2]
        have hf_inj : Function.Injective f := by
          rintro (_ | i) (_ | j) heq; · rfl
          · exact False.elim ((hf_adj j).ne heq)
          · exact False.elim ((hf_adj i).ne heq.symm)
          · by_contra hij
            exact Finset.disjoint_left.mp (hP'_disj fun h ↦ hij (congrArg some h))
              (hf_mem i) (heq ▸ hf_mem j)
        refine hcf (Finset.univ.map ⟨f, hf_inj⟩) ⟨fun a ha b hb hab ↦ ?_, by simp⟩
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
          Finset.mem_univ, true_and] at ha hb
        rcases ha with ⟨_ | i, rfl⟩ <;> rcases hb with ⟨_ | j, rfl⟩
        · exact absurd rfl hab
        · exact hf_adj j
        · exact (hf_adj i).symm
        · exact hP'_comp (fun h ↦ hab (congrArg (fun t ↦ f (some t)) h)) (hf_mem i) (hf_mem j)
      have hall_other_adj : ∀ j : Fin r, j ≠ k₀ → ∀ z ∈ P' j, G.Adj u z := by
        have hgk₀ : gap k₀ = 1 / (r : ℝ) := by
          rw [hgap_eq, Finset.sum_eq_zero fun z hz ↦ by simp [adjMatrix_apply, hno_nbr_k₀ z hz],
            sub_zero]
        have herase0 : ∑ j ∈ Finset.univ.erase k₀, gap j = 0 := by
          linarith [Finset.add_sum_erase Finset.univ gap (Finset.mem_univ k₀)]
        intro j hj z hz
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hgap_nn i).mp herase0 j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn_sub v).mp hj0 z hz
        have hA1 : G.adjMatrix ℝ u z = 1 := by
          rcases mul_eq_zero.mp hz0 with h1 | h2 <;> linarith [hy'_pos j z hz]
        by_contra hn; simp [adjMatrix_apply, hn] at hA1
      let P : Fin r → Finset V := fun i ↦ if i = k₀ then insert u (P' k₀) else P' i
      refine ⟨P,
        fun i ↦ by dsimp only [P]; split_ifs; exacts [Finset.insert_nonempty _ _, hP'_ne i],
        fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> simp only [P, hi, hj, ↓reduceIte]
        exacts [absurd (hi.trans hj.symm) hij,
          Finset.disjoint_insert_left.mpr ⟨hu_not_P' j, hP'_disj (hi ▸ hij)⟩,
          Finset.disjoint_insert_right.mpr ⟨hu_not_P' i, hP'_disj (hj ▸ hij)⟩, hP'_disj hij]
      · have hunP : v ∈ (⋃ i, (P i : Set V)) ↔ v = u ∨ v ∈ (⋃ i, (P' i : Set V)) := by
          simp only [P, Set.mem_iUnion]
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun hv ↦ ⟨k₀, by simp [hv]⟩) fun ⟨i, hi⟩ ↦ ?_⟩
          · by_cases hik : i = k₀
            · rw [hik] at hi; simp only [↓reduceIte, Finset.coe_insert, Set.mem_insert_iff] at hi
              exact hi.imp_right fun h ↦ ⟨k₀, h⟩
            · simp only [hik, ↓reduceIte] at hi; exact Or.inr ⟨i, hi⟩
          · by_cases hik : i = k₀; · rw [hik] at hi; exact ⟨k₀, by simp [hi]⟩
            · exact ⟨i, by simp [hik, hi]⟩
        rw [hunP, hP'_supp]; change v = u ∨ 0 < y' v ↔ 0 < y v; rw [hpos_iff v]
        by_cases hvu : v = u <;> simp [hvu, hyu_pos]
      · by_cases hik : i = k₀ <;> simp only [P, hik, ↓reduceIte]
        · intro a ha b hb hab; rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          exacts [absurd rfl hab, hno_nbr_k₀ b hb, (hno_nbr_k₀ a ha ·.symm), hP'_indep k₀ ha hb hab]
        · exact hP'_indep i
      · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> simp only [P, hi, hj, ↓reduceIte]
        · exact absurd (hi.trans hj.symm) hij
        · intro a ha b hb; rw [Finset.coe_insert, Set.mem_insert_iff] at ha
          exact ha.elim (fun h ↦ h ▸ hall_other_adj j (Ne.symm (hi ▸ hij)) b hb)
            fun h ↦ hP'_comp (hi ▸ hij) h hb
        · intro a ha b hb; rw [Finset.coe_insert, Set.mem_insert_iff] at hb
          exact hb.elim (fun h ↦ h ▸ (hall_other_adj i (hj ▸ hij) a ha).symm)
            fun h ↦ hP'_comp (hj ▸ hij) ha h
        · exact hP'_comp hij
      · by_cases hik : i = k₀ <;> simp only [P, hik, ↓reduceIte]
        · rw [Finset.sum_insert (hu_not_P' k₀), ← Finset.add_sum_erase _ _ hwk₀_fin]
          have hsk := hP'_sum k₀; rw [← Finset.add_sum_erase _ _ hwk₀_fin] at hsk
          have hy'w : y' w = y w + y u := by simp [hy'_apply]
          have herase : ∑ z ∈ (P' k₀).erase w, y z = ∑ z ∈ (P' k₀).erase w, y' z :=
            Finset.sum_congr rfl fun z hz ↦ by
              rw [hy'_apply]; simp [Finset.ne_of_mem_erase hz,
                show z ≠ u from fun h ↦ hu_not_P' k₀ (h ▸ Finset.mem_of_mem_erase hz)]
          rw [herase]; linarith
        · rw [Finset.sum_congr rfl (g := y') fun z hz ↦ Eq.symm (by
            rw [hy'_apply]
            simp [show z ≠ w from fun h ↦ Finset.disjoint_left.mp (hP'_disj hik) hz (h ▸ hwk₀_fin),
              show z ≠ u from fun h ↦ hu_not_P' i (h ▸ hz)]), hP'_sum i]
  · rintro ⟨P, _, hdisj, hsupp, hindep, hcomp, hpart⟩
    simpa [hsum] using quad_eq_of_partition hr hx hdisj hsupp hindep hcomp
      (fun i ↦ by simpa [hsum] using hpart i)

/-- **Motzkin–Straus equality rigidity (homogeneous form)**: if `1 ≤ r`, `G.CliqueFree (r + 1)`,
`∀ v, 0 ≤ x v`, and `0 < ∑ v, x v`, then
`x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (1 - 1 / r) * (∑ v, x v) ^ 2` holds iff `{v : V | 0 < x v}`
partitions into `r` nonempty pairwise disjoint independent sets `P i` of `G` that are pairwise
completely joined in `G` and satisfy `∑ u ∈ P i, x u = (∑ v, x v) / r`. -/
theorem CliqueFree.dotProduct_adjMatrix_mulVec_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hsum_pos : 0 < ∑ v : V, x v) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (1 - 1 / (r : ℝ)) * (∑ v : V, x v) ^ 2 ↔
      ∃ P : Fin r → Finset V, (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ((⋃ i, (P i : Set V)) = {v : V | 0 < x v}) ∧ (∀ i, G.IsIndepSet (P i : Set V)) ∧
        Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) ∧
        ∀ i, ∑ u ∈ P i, x u = (∑ v : V, x v) / (r : ℝ) := by
  let s : ℝ := ∑ v : V, x v; have hs_ne : s ≠ 0 := hsum_pos.ne'; let y : V → ℝ := s⁻¹ • x
  have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hx v)
  have hy_sum : ∑ v : V, y v = 1 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_ne
  have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = s ^ 2 * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
    conv_lhs => rw [show x = s • y from funext fun v ↦ (mul_inv_cancel_left₀ hs_ne (x v)).symm]
    simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  have hsupp_eq : {v : V | 0 < y v} = {v : V | 0 < x v} := Set.ext fun v ↦
    ⟨fun h ↦ pos_of_mul_pos_right h (inv_nonneg.mpr hsum_pos.le), mul_pos (inv_pos.mpr hsum_pos)⟩
  rw [show x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (1 - 1 / (r : ℝ)) * s ^ 2 ↔
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 1 - 1 / (r : ℝ) by
    rw [hquad, mul_comm (1 - 1 / (r : ℝ)) (s ^ 2), mul_right_inj' (sq_pos_of_pos hsum_pos).ne'],
    hcf.dotProduct_adjMatrix_mulVec_eq_iff_of_sum_eq_one hr hy_nn hy_sum]
  constructor
  · rintro ⟨P, hne, hdisj, hsupp, hindep, hcomp, hpart⟩
    refine ⟨P, hne, hdisj, hsupp.trans hsupp_eq, hindep, hcomp, fun i ↦ ?_⟩
    have hp := hpart i; simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hp
    have hm := congrArg (s * ·) (hp : s⁻¹ * ∑ u ∈ P i, x u = 1 / (r : ℝ))
    rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, mul_one_div] at hm
  · rintro ⟨P, hne, hdisj, hsupp, hindep, hcomp, hpart⟩
    refine ⟨P, hne, hdisj, hsupp.trans hsupp_eq.symm, hindep, hcomp, fun i ↦ ?_⟩
    simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hpart i]
    change s⁻¹ * (s / (r : ℝ)) = 1 / (r : ℝ)
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul, one_div]

end MotzkinStraus

/-! ### 3. Nikiforov's Size-Spectral Turán Theorem and Wilf's Bound -/

section NikiforovAndWilf

variable {V : Type*} [Fintype V]

private lemma one_sub_one_div_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ 1 - 1 / (r : ℝ) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [sub_nonneg, div_le_one (by positivity)]; exact hr1

private lemma one_sub_one_div_pos {r : ℕ} (hr : 2 ≤ r) : 0 < 1 - 1 / (r : ℝ) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [sub_pos, div_lt_one (by linarith)]; linarith

private lemma exists_unit_nonneg_eigenvector_edge_sq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ x = 1 ∧
      G.adjSpectralRadius = 2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩ e ∧
      (fun v ↦ x v ^ 2) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun v ↦ x v ^ 2) = 2 * ∑ e ∈ G.edgeFinset,
        (Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩ e) ^ 2 := by
  obtain ⟨x, hx_nn, hx_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  refine ⟨x, hx_nn, hx_unit, ?_, ?_⟩
  · have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
    rw [← hdot, G.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum, edgeWeightSum_def]
  · rw [G.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum, edgeWeightSum_def]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

/-- **Nikiforov's size-spectral Turán inequality (2002 / 2006)**: if `1 ≤ r` and
`G.CliqueFree (r + 1)`, then `G.adjSpectralRadius ^ 2 ≤ (1 - 1 / r) * (2 * #G.edgeFinset)`. -/
theorem CliqueFree.adjSpectralRadius_sq_le {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    G.adjSpectralRadius ^ 2 ≤ (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim G.edgeFinset ∅]
  · obtain ⟨x, _, hx_unit, hρ, hw_quad⟩ := G.exists_unit_nonneg_eigenvector_edge_sq
    let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩
    have hcs := sq_sum_le_card_mul_sum_sq_real G.edgeFinset g
    have hms := hcf.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one hr (fun v ↦ sq_nonneg (x v))
      (by simpa [dotProduct, sq] using hx_unit)
    have h1 : G.adjSpectralRadius ^ 2 ≤
        2 * (#G.edgeFinset : ℝ) * ((fun v ↦ x v ^ 2) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun v ↦ x v ^ 2)) := by
      rw [hρ, hw_quad]; linarith
    exact h1.trans (by linarith [mul_le_mul_of_nonneg_left hms (by positivity :
      (0 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ))])

private lemma nikiforov_equality_structure {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 2 ≤ r) (hcf : G.CliqueFree (r + 1)) (hE : 0 < #G.edgeFinset)
    (hdeg : ∀ v, 0 < G.degree v)
    (heq : G.adjSpectralRadius ^ 2 = (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ))) :
    ∃ (x : V → ℝ) (c : ℝ) (P : Fin r → Finset V),
      0 < c ∧ (∀ v, 0 < x v) ∧ (∀ u v, G.Adj u v → x u * x v = c) ∧
      (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      ((⋃ i, (P i : Set V)) = Set.univ) ∧ (∀ i, G.IsIndepSet (P i : Set V)) ∧
      Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) ∧
      ∀ i, ∑ u ∈ P i, x u ^ 2 = 1 / (r : ℝ) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hE
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u₀ _ => exact ⟨u₀⟩
  obtain ⟨x, hx_nn, hx_unit, hρ, hw_quad⟩ := G.exists_unit_nonneg_eigenvector_edge_sq
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩
  let w : V → ℝ := fun v ↦ x v ^ 2
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ sq_nonneg (x v)
  have hw_sum : ∑ v : V, w v = 1 := by simpa [w, dotProduct, sq] using hx_unit
  have hr1 : 1 ≤ r := by omega
  have hcs := sq_sum_le_card_mul_sum_sq_real G.edgeFinset g
  have hms := hcf.dotProduct_adjMatrix_mulVec_le_of_sum_eq_one hr1 hw_nn hw_sum
  have h2m_pos : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) := by
    linarith [show (0 : ℝ) < (#G.edgeFinset : ℝ) from Nat.cast_pos.mpr hE]
  have h1 : G.adjSpectralRadius ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) * (w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)) := by
    rw [hρ, hw_quad]; linarith
  have hms_eq : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = 1 - 1 / (r : ℝ) :=
    mul_left_cancel₀ h2m_pos.ne' (by linarith [mul_le_mul_of_nonneg_left hms h2m_pos.le])
  have hcs_eq : (∑ e ∈ G.edgeFinset, g e) ^ 2 =
      (#G.edgeFinset : ℝ) * ∑ e ∈ G.edgeFinset, g e ^ 2 := by
    have heq' := heq; rw [← hms_eq, hw_quad, hρ] at heq'; linarith
  have hg_const := (sq_sum_eq_card_mul_sum_sq_iff G.edgeFinset g).mp hcs_eq
  let c : ℝ := g e₀
  have hg_eq_c : ∀ e ∈ G.edgeFinset, g e = c := fun e he ↦ hg_const e he e₀ he₀
  have hρ_pos : 0 < G.adjSpectralRadius := by
    have hsq_pos : 0 < G.adjSpectralRadius ^ 2 := heq ▸ mul_pos (one_sub_one_div_pos hr) h2m_pos
    exact lt_of_le_of_ne G.adjSpectralRadius_nonneg fun h0 ↦ by simp [← h0] at hsq_pos
  have hc_pos : 0 < c := by
    have hsum_c : ∑ e ∈ G.edgeFinset, g e = (#G.edgeFinset : ℝ) * c := by
      rw [Finset.sum_congr rfl hg_eq_c, Finset.sum_const, nsmul_eq_mul]
    change G.adjSpectralRadius = 2 * ∑ e ∈ G.edgeFinset, g e at hρ
    rw [hsum_c] at hρ; nlinarith
  have hadj_c : ∀ u v, G.Adj u v → x u * x v = c := fun u v huv ↦ by
    simpa [g] using hg_eq_c s(u, v) (G.mem_edgeFinset.mpr huv)
  have hx_pos : ∀ v, 0 < x v := fun v ↦ by
    obtain ⟨u, huv⟩ := (G.degree_pos_iff_exists_adj v).mp (hdeg v)
    have hp := hadj_c v u huv
    exact lt_of_le_of_ne (hx_nn v) (fun h0 ↦ by simp [← h0] at hp; linarith)
  obtain ⟨P, hP_ne, hP_disj, hP_supp, hP_indep, hP_comp, hP_sum⟩ :=
    (hcf.dotProduct_adjMatrix_mulVec_eq_iff_of_sum_eq_one hr1 hw_nn hw_sum).mp hms_eq
  exact ⟨x, c, P, hc_pos, hx_pos, hadj_c, hP_ne, hP_disj,
    hP_supp.trans (Set.ext fun v ↦ by simp [w, sq_pos_of_pos (hx_pos v)]), hP_indep, hP_comp,
    hP_sum⟩

/-- **Nikiforov equality characterization for triangle-free graphs (`r = 2`)**: if `G.CliqueFree 3`,
`0 < #G.edgeFinset`, and `∀ v, 0 < G.degree v`, then `G.adjSpectralRadius ^ 2 = #G.edgeFinset` holds
if and only if `G.IsCompleteBipartite`. -/
theorem CliqueFree.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hE : 0 < #G.edgeFinset)
    (hdeg : ∀ v, 0 < G.degree v) :
    G.adjSpectralRadius ^ 2 = (#G.edgeFinset : ℝ) ↔ G.IsCompleteBipartite := by
  refine ⟨fun heq ↦ ?_, fun hcb ↦ hcb.adjSpectralRadius_sq_eq_card_edgeFinset⟩
  obtain ⟨_, _, P, _, _, _, hP_ne, hP_disj, hP_univ, hP_indep, hP_comp, _⟩ :=
    nikiforov_equality_structure (r := 2) (by omega) hcf hE hdeg (by linarith)
  let A : Set V := P 0; let B : Set V := P 1
  have hunion : A ∪ B = Set.univ := Set.ext fun v ↦ by
    simp only [A, B, Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP_univ.symm ▸ Set.mem_univ v)
    fin_cases i; exacts [Or.inl hi, Or.inr hi]
  refine ⟨A, B, by exact_mod_cast hP_ne 0, by exact_mod_cast hP_ne 1,
    Finset.disjoint_coe.mpr (hP_disj (by decide)), hunion, fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
  · rcases (hunion.symm ▸ Set.mem_univ u : u ∈ A ∪ B) with huA | huB <;>
      rcases (hunion.symm ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
    exacts [absurd huv (hP_indep 0 huA hvA huv.ne), Or.inl ⟨huA, hvB⟩,
      Or.inr ⟨huB, hvA⟩, absurd huv (hP_indep 1 huB hvB huv.ne)]
  · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
    exacts [hP_comp (by decide : (0 : Fin 2) ≠ 1) huA hvB,
      hP_comp (by decide : (1 : Fin 2) ≠ 0) huB hvA]

/-- **Nikiforov equality characterization (`r = 2`, Turán-factor form)**: if `G.CliqueFree 3`,
`0 < #G.edgeFinset`, and `∀ v, 0 < G.degree v`, then
`G.adjSpectralRadius ^ 2 = (1 - 1 / 2) * (2 * #G.edgeFinset)` holds iff `G.IsCompleteBipartite`. -/
theorem CliqueFree.adjSpectralRadius_sq_eq_iff_isCompleteBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hE : 0 < #G.edgeFinset)
    (hdeg : ∀ v, 0 < G.degree v) :
    G.adjSpectralRadius ^ 2 = (1 - 1 / (2 : ℝ)) * (2 * (#G.edgeFinset : ℝ)) ↔
      G.IsCompleteBipartite := by
  rw [show (1 - 1 / (2 : ℝ)) * (2 * (#G.edgeFinset : ℝ)) = (#G.edgeFinset : ℝ) by ring]
  exact hcf.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite hE hdeg

/-- **Nikiforov equality characterization for `3 ≤ r`**: if `3 ≤ r`, `G.CliqueFree (r + 1)`,
`0 < #G.edgeFinset`, and `∀ v, 0 < G.degree v`, then
`G.adjSpectralRadius ^ 2 = (1 - 1 / r) * (2 * #G.edgeFinset)` holds if and only if
`r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)`. -/
theorem CliqueFree.adjSpectralRadius_sq_eq_iff_dvd_card_and_iso_turanGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hcf : G.CliqueFree (r + 1))
    (hE : 0 < #G.edgeFinset) (hdeg : ∀ v, 0 < G.degree v) :
    G.adjSpectralRadius ^ 2 = (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) ↔
      r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  refine ⟨fun heq ↦ ?_,
    fun ⟨hdvd, hiso⟩ ↦ adjSpectralRadius_sq_eq_of_dvd_card_of_iso_turanGraph (by omega) hdvd hiso⟩
  obtain ⟨x, _, P, _, hx_pos, hadj_c, hP_ne, hP_disj, hP_univ, hP_indep, hP_comp, hP_sum⟩ :=
    nikiforov_equality_structure (by omega) hcf hE hdeg heq
  let rep : Fin r → V := fun i ↦ (hP_ne i).choose
  have hrep : ∀ i, rep i ∈ P i := fun i ↦ (hP_ne i).choose_spec
  have hx_part : ∀ (i : Fin r) (u : V), u ∈ P i → x u = x (rep i) := fun i u hu ↦ by
    let j : Fin r := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [j] at hv; split_ifs at hv <;> simp_all
    exact mul_right_cancel₀ (hx_pos (rep j)).ne'
      ((hadj_c u (rep j) (hP_comp hij hu (hrep j))).trans
        (hadj_c (rep i) (rep j) (hP_comp hij (hrep i) (hrep j))).symm)
  let i₀ : Fin r := ⟨0, by omega⟩
  have hx_rep : ∀ i : Fin r, x (rep i) = x (rep i₀) := fun i ↦ by
    by_cases hi : i = i₀; · rw [hi]
    let k : Fin r := if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hi0 : i.1 ≠ 0 := fun hz ↦ hi (Fin.ext hz)
    have hki : i ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [k] at hv; split_ifs at hv <;> simp_all
    have hk0 : i₀ ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [k, i₀] at hv; split_ifs at hv
    exact mul_right_cancel₀ (hx_pos (rep k)).ne'
      ((hadj_c (rep i) (rep k) (hP_comp hki (hrep i) (hrep k))).trans
        (hadj_c (rep i₀) (rep k) (hP_comp hk0 (hrep i₀) (hrep k))).symm)
  let α : ℝ := x (rep i₀); let t : ℕ := #(P i₀)
  have hsum_P : ∀ i : Fin r, ∑ u ∈ P i, x u ^ 2 = (#(P i) : ℝ) * α ^ 2 := fun i ↦ by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hx_part i u hu, hx_rep i], Finset.sum_const,
      nsmul_eq_mul]
  have hcard_eq : ∀ i : Fin r, #(P i) = t := fun i ↦ Nat.cast_injective
    (mul_right_cancel₀ (sq_pos_of_pos (hx_pos (rep i₀))).ne'
      (by linarith [hP_sum i, hP_sum i₀, hsum_P i, hsum_P i₀]))
  have : Nonempty V := ⟨rep i₀⟩
  exact (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mpr
    ⟨t, Finset.card_pos.mpr (hP_ne i₀),
      ⟨isoCompleteEquipartiteOfParts hP_disj hP_univ hP_indep hP_comp hcard_eq⟩⟩

/-- **Wilf's spectral Turán bound (1986)**: if `1 ≤ r` and `G.CliqueFree (r + 1)`, then
`G.adjSpectralRadius ≤ (1 - 1 / r) * |V|`. -/
theorem CliqueFree.adjSpectralRadius_le_one_sub_inv_mul_card {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    G.adjSpectralRadius ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨x, hx_nn, hx_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hρ : G.adjSpectralRadius = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
    have hcs : (∑ v : V, x v) ^ 2 ≤ (Fintype.card V : ℝ) := by
      have hx2 : ∑ v : V, x v ^ 2 = 1 := by simpa [dotProduct, sq] using hx_unit
      simpa [hx2] using sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) x
    rw [hρ]; exact (hcf.dotProduct_adjMatrix_mulVec_le hr hx_nn).trans
      (mul_le_mul_of_nonneg_left hcs (one_sub_one_div_nonneg hr))

/-- **Equality characterization for Wilf's spectral bound**: for `1 ≤ r` and
`G.CliqueFree (r + 1)`, `G.adjSpectralRadius = (1 - 1 / r) * |V|` holds if and only if
`r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)`. -/
theorem CliqueFree.adjSpectralRadius_eq_one_sub_inv_mul_card_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    G.adjSpectralRadius = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ↔
      r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  refine ⟨fun heq ↦ ?_,
    fun ⟨hdvd, hiso⟩ ↦ adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph hr hdvd hiso⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Fintype.card_eq_zero]
    exact ⟨dvd_zero r, ⟨{ Fintype.equivFinOfCardEq Fintype.card_eq_zero with
      map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩⟩
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · refine ⟨one_dvd _, ⟨?_⟩⟩; rw [cliqueFree_two.mp hcf, turanGraph_one]
      exact { Fintype.equivFin V with map_rel_iff' := by simp }
    · obtain ⟨x, hx_nn, hx_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hρ : G.adjSpectralRadius = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
      have hms := hcf.dotProduct_adjMatrix_mulVec_le hr hx_nn
      have hx2 : ∑ v : V, x v ^ 2 = 1 := by simpa [dotProduct, sq] using hx_unit
      have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) x
      have h1r_pos : 0 < 1 - 1 / (r : ℝ) := one_sub_one_div_pos hr2
      have hcs_eq : (∑ v : V, x v) ^ 2 = (Fintype.card V : ℝ) * ∑ v : V, x v ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hcs h1r_pos.le
        simp only [Finset.card_univ, hx2, mul_one] at hcs hm ⊢
        exact mul_left_cancel₀ h1r_pos.ne' (le_antisymm hm (by linarith [hρ, heq, hms]))
      have hms_eq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (1 - 1 / (r : ℝ)) * (∑ v : V, x v) ^ 2 := by
        rw [hcs_eq, hx2, mul_one, ← hρ, heq]
      have hconst := (sq_sum_eq_card_mul_sum_sq_iff (Finset.univ : Finset V) x).mp hcs_eq
      have ⟨v₀⟩ := hV
      have hxv₀_pos : 0 < x v₀ := by
        have hc : ∑ v : V, x v ^ 2 = (Fintype.card V : ℝ) * x v₀ ^ 2 := by
          rw [Finset.sum_congr rfl fun v _ ↦ by
            rw [hconst v (Finset.mem_univ v) v₀ (Finset.mem_univ v₀)], Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
        rw [hx2] at hc; exact lt_of_le_of_ne (hx_nn v₀) (fun h0 ↦ by simp [← h0] at hc)
      have hx_pos : ∀ v : V, 0 < x v := fun v ↦
        hconst v (Finset.mem_univ v) v₀ (Finset.mem_univ v₀) ▸ hxv₀_pos
      have hsum_pos : 0 < ∑ v : V, x v := Finset.sum_pos (fun v _ ↦ hx_pos v) Finset.univ_nonempty
      obtain ⟨P, hP_ne, hP_disj, hP_supp, hP_indep, hP_comp, hP_sum⟩ :=
        (hcf.dotProduct_adjMatrix_mulVec_eq_iff hr hx_nn hsum_pos).mp hms_eq
      let i₀ : Fin r := ⟨0, hr⟩; let t : ℕ := #(P i₀)
      have hsum_P : ∀ i : Fin r, ∑ u ∈ P i, x u = (#(P i) : ℝ) * x v₀ := fun i ↦ by
        rw [Finset.sum_congr rfl fun u _ ↦ hconst u (Finset.mem_univ u) v₀ (Finset.mem_univ v₀),
          Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : ∀ i : Fin r, #(P i) = t := fun i ↦ Nat.cast_injective
        (mul_right_cancel₀ hxv₀_pos.ne' (by linarith [hP_sum i, hP_sum i₀, hsum_P i, hsum_P i₀]))
      exact (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G r).mpr
        ⟨t, Finset.card_pos.mpr (hP_ne i₀),
          ⟨isoCompleteEquipartiteOfParts hP_disj
            (hP_supp.trans (Set.ext fun v ↦ by simp [hx_pos v])) hP_indep hP_comp hcard_eq⟩⟩

end NikiforovAndWilf

/-! ### 4. Nikiforov–Rousseau Degree-Square Inequality and Turán Corollary -/

section NikiforovRousseau

variable {V : Type*} [Fintype V]

/-- Every finite simple graph with at least one edge satisfies `1 ≤ G.adjSpectralRadius`. -/
theorem one_le_adjSpectralRadius_of_card_edgeFinset_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : 0 < #G.edgeFinset) : 1 ≤ G.adjSpectralRadius := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hE
  induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he; have hne : u ≠ v := huv.ne
    let c : V → ℝ := Pi.single u 1 + Pi.single v 1
    have hc_ne : c ≠ 0 := Function.ne_iff.mpr ⟨u, by simp [c, hne]⟩
    have hcc : c ⬝ᵥ c = 2 := by simp [c, dotProduct_add, hne, hne.symm]; norm_num
    have hcAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 2 := by
      simp [c, add_dotProduct, dotProduct_add, Matrix.mulVec_add, adjMatrix_apply, huv, huv.symm]
      norm_num
    exact G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne (by linarith)

/-- **No-isolated-vertex rigidity of Hofmeister equality**: if
`∑ v, (G.degree v : ℝ) ^ 2 = |V| * G.adjSpectralRadius ^ 2` and `0 < G.adjSpectralRadius`, then
`0 < G.degree v` for every vertex `v : V`. -/
theorem degree_pos_of_sum_sq_degree_eq_card_mul_adjSpectralRadius_sq {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (heq : ∑ v : V, (G.degree v : ℝ) ^ 2 = (Fintype.card V : ℝ) * G.adjSpectralRadius ^ 2)
    (hρ : 0 < G.adjSpectralRadius) (v : V) : 0 < G.degree v := by
  have hone : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
  have hnorm : (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) =
      G.adjSpectralRadius ^ 2 * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
    rw [G.adjMatrix_mulVec_one, G.dotProduct_degreeVec_self, hone, heq, mul_comm]
  have hv := congrFun
    ((G.dotProduct_adjMatrix_mulVec_self_eq_adjSpectralRadius_sq_iff _).mp hnorm) v
  rw [G.adjMatrix_mulVec_one, adjMatrix_mulVec_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one] at hv
  by_contra hdeg0
  have hempty : G.neighborFinset v = ∅ :=
    Finset.card_eq_zero.mp (G.card_neighborFinset_eq_degree v ▸ Nat.eq_zero_of_not_pos hdeg0)
  rw [hempty, Finset.sum_empty] at hv; linarith [sq_pos_of_pos hρ]

/-- **Nikiforov–Rousseau degree-square inequality (2004)**: if `1 ≤ r` and `G.CliqueFree (r + 1)`,
then `∑ v, (G.degree v : ℝ) ^ 2 ≤ 2 * (1 - 1 / r) * #G.edgeFinset * |V|`. -/
theorem CliqueFree.sum_sq_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by
  linarith [G.sum_sq_degree_le_card_mul_adjSpectralRadius_sq,
    mul_le_mul_of_nonneg_left (hcf.adjSpectralRadius_sq_le hr) (Nat.cast_nonneg (Fintype.card V))]

private lemma hofmeister_and_nikiforov_eq_of_sum_sq_degree_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hcf : G.CliqueFree (r + 1)) (hE : 0 < #G.edgeFinset)
    (heq : ∑ v : V, (G.degree v : ℝ) ^ 2 =
      2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) :
    (G.adjSpectralRadius ^ 2 = (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ))) ∧
      (∀ v : V, 0 < G.degree v) := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hE
  have : Nonempty V := by induction e₀ using Sym2.ind with | _ u₀ _ => exact ⟨u₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hhof := G.sum_sq_degree_le_card_mul_adjSpectralRadius_sq
  have hnik_mul := mul_le_mul_of_nonneg_left (hcf.adjSpectralRadius_sq_le (by omega)) hcard_pos.le
  have hhof_eq : ∑ v : V, (G.degree v : ℝ) ^ 2 =
      (Fintype.card V : ℝ) * G.adjSpectralRadius ^ 2 := by linarith
  refine ⟨mul_left_cancel₀ hcard_pos.ne' (by linarith),
    degree_pos_of_sum_sq_degree_eq_card_mul_adjSpectralRadius_sq hhof_eq
      (lt_of_lt_of_le zero_lt_one (one_le_adjSpectralRadius_of_card_edgeFinset_pos hE))⟩

/-- **Nikiforov–Rousseau equality characterization for triangle-free graphs (`r = 2`, no
isolated-vertex hypothesis)**: if `G.CliqueFree 3` and `0 < #G.edgeFinset`, then
`∑ v, (G.degree v : ℝ) ^ 2 = #G.edgeFinset * |V|` holds if and only if `G.IsCompleteBipartite`. -/
theorem CliqueFree.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hE : 0 < #G.edgeFinset) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 = (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) ↔
      G.IsCompleteBipartite := by
  refine ⟨fun heq ↦ ?_, fun hcb ↦ ?_⟩
  · obtain ⟨hnik_eq, hdeg⟩ :=
      hofmeister_and_nikiforov_eq_of_sum_sq_degree_eq (r := 2) (by omega) hcf hE (by linarith)
    exact (hcf.adjSpectralRadius_sq_eq_iff_isCompleteBipartite hE hdeg).mp hnik_eq
  · obtain ⟨a₀, _⟩ := hcb.choose_spec.choose_spec.1; have : Nonempty V := ⟨a₀⟩
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq := G.sq_quadMeanDegree
    rw [← hcb.isSemiRegularBipartite.adjSpectralRadius_eq_quadMeanDegree,
      eq_div_iff hcard_ne, hcb.adjSpectralRadius_sq_eq_card_edgeFinset] at hsq
    linarith

/-- **Nikiforov–Rousseau equality characterization (`r = 2`, Turán-factor form, no isolated-vertex
hypothesis)**: if `G.CliqueFree 3` and `0 < #G.edgeFinset`, then
`∑ v, (G.degree v : ℝ) ^ 2 = 2 * (1 - 1 / 2) * #G.edgeFinset * |V|` holds iff
`G.IsCompleteBipartite`. -/
theorem CliqueFree.sum_sq_degree_eq_iff_isCompleteBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hE : 0 < #G.edgeFinset) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 =
        2 * (1 - 1 / (2 : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) ↔
      G.IsCompleteBipartite := by
  rw [show 2 * (1 - 1 / (2 : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) =
    (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) by ring]
  exact hcf.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite hE

/-- **Nikiforov–Rousseau equality characterization for `3 ≤ r` (no isolated-vertex hypothesis)**:
if `3 ≤ r`, `G.CliqueFree (r + 1)`, and `0 < #G.edgeFinset`, then
`∑ v, (G.degree v : ℝ) ^ 2 = 2 * (1 - 1 / r) * #G.edgeFinset * |V|` holds if and only if
`r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)`. -/
theorem CliqueFree.sum_sq_degree_eq_iff_dvd_card_and_iso_turanGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hcf : G.CliqueFree (r + 1))
    (hE : 0 < #G.edgeFinset) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 =
        2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) ↔
      r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  refine ⟨fun heq ↦ ?_,
    fun ⟨hdvd, hiso⟩ ↦ sum_sq_degree_eq_of_dvd_card_of_iso_turanGraph (by omega) hdvd hiso⟩
  obtain ⟨hnik_eq, hdeg⟩ := hofmeister_and_nikiforov_eq_of_sum_sq_degree_eq (by omega) hcf hE heq
  exact (hcf.adjSpectralRadius_sq_eq_iff_dvd_card_and_iso_turanGraph hr hE hdeg).mp hnik_eq

/-- **Turán's real edge-density bound (corollary of Nikiforov–Rousseau + Cauchy–Schwarz)**:
if `1 ≤ r` and `G.CliqueFree (r + 1)`, then
`(#G.edgeFinset : ℝ) ≤ (1 - 1 / r) * |V| ^ 2 / 2`. -/
theorem CliqueFree.card_edgeFinset_le_one_sub_inv_mul_card_sq_div_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le #G.edgeFinset) with hm0 | hm_pos
  · rw [← hm0, Nat.cast_zero]; exact div_nonneg (mul_nonneg (one_sub_one_div_nonneg hr)
      (sq_nonneg _)) zero_le_two
  · have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) (fun v ↦ (G.degree v : ℝ))
    simp only [Finset.card_univ, hsum_deg] at hcs
    have hnr := mul_le_mul_of_nonneg_left (hcf.sum_sq_degree_le hr)
      (Nat.cast_nonneg (Fintype.card V))
    have hcancel : 4 * (#G.edgeFinset : ℝ) ≤ 2 * (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.mpr hm_pos)
    linarith

/-- **Equality characterization for Turán's real edge-density bound**: for `1 ≤ r` and
`G.CliqueFree (r + 1)`, `(#G.edgeFinset : ℝ) = (1 - 1 / r) * |V| ^ 2 / 2` holds if and only if
`r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)`. -/
theorem CliqueFree.card_edgeFinset_eq_one_sub_inv_mul_card_sq_div_two_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 ↔
      r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hdvd, hiso⟩ ↦ by
    linarith [two_mul_card_edgeFinset_eq_of_dvd_card_of_iso_turanGraph hr hdvd hiso]⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Fintype.card_eq_zero]
    exact ⟨dvd_zero r, ⟨{ Fintype.equivFinOfCardEq Fintype.card_eq_zero with
      map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩⟩
  · have ⟨v₀⟩ := hV
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) (fun v ↦ (G.degree v : ℝ))
    simp only [Finset.card_univ] at hcs
    have hnr := mul_le_mul_of_nonneg_left (hcf.sum_sq_degree_le hr)
      (Nat.cast_nonneg (Fintype.card V))
    have h4eq : (∑ v : V, (G.degree v : ℝ)) ^ 2 = (Fintype.card V : ℝ) *
        (2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) := by
      rw [hsum_deg, heq]; ring
    have hcs_eq : (∑ v : V, (G.degree v : ℝ)) ^ 2 =
        (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := le_antisymm hcs (by linarith)
    have hconst := (sq_sum_eq_card_mul_sum_sq_iff (Finset.univ : Finset V)
      (fun v ↦ (G.degree v : ℝ))).mp hcs_eq
    have hreg : G.IsRegularOfDegree (G.degree v₀) := fun v ↦ Nat.cast_injective
      (hconst v (Finset.mem_univ v) v₀ (Finset.mem_univ v₀))
    have hsum_reg : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * G.adjSpectralRadius := by
      rw [hreg.adjSpectralRadius_eq,
        Finset.sum_congr rfl fun v _ ↦ congrArg (Nat.cast (R := ℝ)) (hreg v),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul_eq : (Fintype.card V : ℝ) * G.adjSpectralRadius =
        (Fintype.card V : ℝ) * ((1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)) := by
      rw [← hsum_reg, hsum_deg, heq]; ring
    exact (hcf.adjSpectralRadius_eq_one_sub_inv_mul_card_iff hr).mp
      (mul_left_cancel₀ hcard_ne hmul_eq)

end NikiforovRousseau

/-! ### 5. Concrete `[Nontrivial]` Extremal and Strict-Inequality Witnesses -/

section Witnesses

/-- Unbalanced complete bipartite witness `K_{1, 2}` (`r = 2`): complete bipartite, triangle-free,
and non-regular, attaining both Nikiforov's bound (`ρ ^ 2 = 2`) and the Nikiforov–Rousseau
degree-square bound (`∑ d_v ^ 2 = 6`) while strictly missing Wilf's bound (`ρ < 3 / 2`). -/
theorem completeBipartiteGraph_fin_one_two_extremal_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    let G := completeBipartiteGraph (Fin 1) (Fin 2)
    G.IsCompleteBipartite ∧ G.CliqueFree 3 ∧ ¬ G.IsRegular ∧ #G.edgeFinset = 2 ∧
      G.adjSpectralRadius ^ 2 = 2 ∧ (∑ v, (G.degree v : ℝ) ^ 2) = 6 ∧
      G.adjSpectralRadius < (1 - 1 / (2 : ℝ)) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
  intro G
  have hcb : G.IsCompleteBipartite := isCompleteBipartite_completeBipartiteGraph
  have hcf : G.CliqueFree 3 := hcb.cliqueFree_three
  have hρ : G.adjSpectralRadius = Real.sqrt 2 := by simp [G]
  have hρ2 : G.adjSpectralRadius ^ 2 = 2 := by rw [hρ]; norm_num
  have hedges : #G.edgeFinset = 2 := by
    have h := hcb.adjSpectralRadius_sq_eq_card_edgeFinset; rw [hρ2] at h; exact_mod_cast h.symm
  have hm_pos : 0 < #G.edgeFinset := by rw [hedges]; decide
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 : G.degree (Sum.inl 0) = 2 := by
      simpa [G] using degree_completeBipartiteGraph_inl (α := Fin 1) (β := Fin 2) 0
    have h1 : G.degree (Sum.inr 0) = 1 := by
      simpa [G] using degree_completeBipartiteGraph_inr (α := Fin 1) (β := Fin 2) 0
    have := hd (Sum.inl 0); have := hd (Sum.inr 0); omega
  have hsum_sq : (∑ v, (G.degree v : ℝ) ^ 2) = 6 := by
    have hnr := (hcf.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite
      hm_pos).mpr hcb
    rw [hnr, hedges, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hlt_wilf : G.adjSpectralRadius <
      (1 - 1 / (2 : ℝ)) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hρ, show (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) = 3 by norm_num]
    nlinarith [Real.sqrt_nonneg 2, show Real.sqrt 2 ^ 2 < ((3 : ℝ) / 2) ^ 2 by norm_num]
  exact ⟨hcb, hcf, hnreg, hedges, hρ2, hsum_sq, hlt_wilf⟩

/-- Path graph witness `pathGraph 4` (`r = 2`): triangle-free with `#E = 3`, not complete
bipartite, and satisfying strict inequality `∑ d_v ^ 2 = 10 < 12 = #E * |V|` in the
Nikiforov–Rousseau bound. -/
theorem pathGraph_four_not_isCompleteBipartite_and_sum_sq_degree_lt :
    let G := pathGraph 4
    G.CliqueFree 3 ∧ #G.edgeFinset = 3 ∧ ¬ G.IsCompleteBipartite ∧
      (∑ v : Fin 4, (G.degree v : ℝ) ^ 2) = 10 ∧
      (∑ v : Fin 4, (G.degree v : ℝ) ^ 2) < (#G.edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) := by
  intro G
  have hcf : G.CliqueFree 3 := (IsBipartite.pathGraph 4).cliqueFree (by omega)
  have hedges : #G.edgeFinset = 3 := by decide
  have hm_pos : 0 < #G.edgeFinset := by rw [hedges]; decide
  have hsum_nat : (∑ v : Fin 4, G.degree v ^ 2) = 10 := by decide
  have hsum : (∑ v : Fin 4, (G.degree v : ℝ) ^ 2) = 10 := by exact_mod_cast hsum_nat
  have hlt : (∑ v : Fin 4, (G.degree v : ℝ) ^ 2) <
      (#G.edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) := by
    rw [hsum, hedges, Fintype.card_fin]; norm_num
  have hncb : ¬ G.IsCompleteBipartite := fun hcb ↦
    hlt.ne ((hcf.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite hm_pos).mpr hcb)
  exact ⟨hcf, hedges, hncb, hsum, hlt⟩

/-- Balanced Turán witness `turanGraph 6 3` (`r = 3`, `K_{2, 2, 2}`): `K_4`-free with `#E = 12`,
`ρ = 4`, `ρ ^ 2 = 16`, and `∑ d_v ^ 2 = 96`, attaining Wilf's, Nikiforov's, and
Nikiforov–Rousseau's bounds simultaneously. -/
theorem turanGraph_six_three_extremal_witness :
    let G := turanGraph 6 3
    G.CliqueFree 4 ∧ #G.edgeFinset = 12 ∧ G.adjSpectralRadius = 4 ∧
      G.adjSpectralRadius ^ 2 = (1 - 1 / (3 : ℝ)) * (2 * (#G.edgeFinset : ℝ)) ∧
      (∑ v : Fin 6, (G.degree v : ℝ) ^ 2) = 96 := by
  intro G
  have hcf : G.CliqueFree 4 := turanGraph_cliqueFree (by omega)
  have hdvd : 3 ∣ Fintype.card (Fin 6) := by norm_num
  have hiso : Nonempty (G ≃g turanGraph (Fintype.card (Fin 6)) 3) := by
    rw [Fintype.card_fin]; exact ⟨Iso.refl⟩
  have hρ : G.adjSpectralRadius = 4 := by
    have h := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 3)
      (by omega) hdvd hiso
    rw [Fintype.card_fin] at h; linarith
  have hedges : #G.edgeFinset = 12 := by decide
  have hnik := adjSpectralRadius_sq_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 3)
    (by omega) hdvd hiso
  have hnr := sum_sq_degree_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 3)
    (by omega) hdvd hiso
  exact ⟨hcf, hedges, hρ, hnik, by rw [hedges, Fintype.card_fin] at hnr; linarith⟩

/-- Unbalanced complete tripartite witness `completeMultipartiteGraphFin ![1, 2, 2]` (`K_{1, 2, 2}`,
`r = 3`): `K_4`-free with `#E = 8` and positive vertex degrees, yet satisfying strict inequalities
in both Nikiforov's bound and the Nikiforov–Rousseau degree-square bound since `¬ (3 ∣ 5)`. -/
theorem completeMultipartiteGraphFin_one_two_two_strict_ineq_witness :
    let p : Fin 3 → ℕ := ![1, 2, 2]
    let G := completeMultipartiteGraphFin p
    G.CliqueFree 4 ∧ (∀ v, 0 < G.degree v) ∧ #G.edgeFinset = 8 ∧
      (∑ v, (G.degree v : ℝ) ^ 2) = 52 ∧
      (∑ v, (G.degree v : ℝ) ^ 2) <
        2 * (1 - 1 / (3 : ℝ)) * (#G.edgeFinset : ℝ) *
          (Fintype.card (Σ i : Fin 3, Fin (p i)) : ℝ) ∧
      G.adjSpectralRadius ^ 2 < (1 - 1 / (3 : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
  intro p G
  have hcol : G.Colorable 3 := ⟨Coloring.mk (fun v ↦ v.1) fun h ↦ h⟩
  have hcf : G.CliqueFree 4 := hcol.cliqueFree (by omega)
  have hcard : Fintype.card (Σ i : Fin 3, Fin (p i)) = 5 := by decide
  have hdeg_pos : ∀ v : Σ i : Fin 3, Fin (p i), 0 < G.degree v := by decide
  have hedges : #G.edgeFinset = 8 := by decide
  have hm_pos : 0 < #G.edgeFinset := by rw [hedges]; decide
  have hsum_nat : (∑ v : Σ i : Fin 3, Fin (p i), G.degree v ^ 2) = 52 := by decide
  have hsum_sq : (∑ v : Σ i : Fin 3, Fin (p i), (G.degree v : ℝ) ^ 2) = 52 := by
    exact_mod_cast hsum_nat
  have hnr_lt : (∑ v, (G.degree v : ℝ) ^ 2) < 2 * (1 - 1 / (3 : ℝ)) * (#G.edgeFinset : ℝ) *
      (Fintype.card (Σ i : Fin 3, Fin (p i)) : ℝ) := by rw [hsum_sq, hedges, hcard]; norm_num
  have hnik_le := hcf.adjSpectralRadius_sq_le (by decide : 1 ≤ 3)
  have hnik_ne : G.adjSpectralRadius ^ 2 ≠ (1 - 1 / (3 : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
    intro heq
    have hdvd := ((hcf.adjSpectralRadius_sq_eq_iff_dvd_card_and_iso_turanGraph (r := 3) le_rfl
      hm_pos hdeg_pos).mp heq).1
    rw [hcard] at hdvd; omega
  exact ⟨hcf, hdeg_pos, hedges, hsum_sq, hnr_lt, lt_of_le_of_ne hnik_le hnik_ne⟩

end Witnesses

end SimpleGraph
