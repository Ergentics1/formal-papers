module

public import PaperLib.Combinatorics.SimpleGraph.SteinerTree
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases

/-!
# Steiner Distance Hypermatrices of Simple Graphs

This module develops the order-`k` *Steiner distance hypermatrix* `G.steinerHypermatrix k` of a
simple graph `G : SimpleGraph V` with entries in a scalar type `R`, bridging
`PaperLib.SimpleGraph.steinerDist` and `Hypermatrix`:

1. **Definition and structural invariants (`SimpleGraph.steinerHypermatrix`)**: for `k : ℕ`,
   `G.steinerHypermatrix k : Hypermatrix k V R` assigns to each `k`-tuple `i : Fin k → V` the
   cast Steiner distance `(PaperLib.SimpleGraph.steinerDist G (Set.range i) : R)`. We establish
   the definitional and `@[simp, grind =]` entry formulas (`steinerHypermatrix_def`,
   `steinerHypermatrix_apply`), ring-homomorphism compatibility (`steinerHypermatrix_map`), full
   mode-permutation symmetry (`isSymmetric_steinerHypermatrix`), entrywise nonnegativity over
   ordered semirings (`isNonneg_steinerHypermatrix`), main-diagonal vanishing for `1 ≤ k`
   (`steinerHypermatrix_diag_eq_zero`), order-`2` reduction to graph distance in connected graphs
   (`steinerHypermatrix_two_eq_dist`), and graph-isomorphism invariance
   (`Iso.steinerHypermatrix_eq`).
2. **Tree edge-cut sum decomposition and `K_2` formula**: in any finite tree `T` with `1 ≤ k`,
   the entry `(T.steinerHypermatrix k) i` counts edges of `T` lying in
   `(T.subtreeHull (Set.range i)).edgeFinset'`
   (`IsTree.steinerHypermatrix_apply_eq_card_filter`), decomposes as an edge-cut indicator sum
   over `T.edgeFinset` (`IsTree.steinerHypermatrix_apply_eq_sum`,
   `IsTree.steinerHypermatrix_apply_eq_sum_edgeSide`), and gives an explicit edge-cut formula for
   the degree-`k` homogeneous form `Hypermatrix.eval` (`IsTree.eval_steinerHypermatrix_eq_sum`).
   Specializing to `completeGraph (Fin 2)` (proved to be a tree in
   `isTree_completeGraph_fin_two`), `(completeGraph (Fin 2)).steinerHypermatrix k` vanishes on
   constant tuples and equals `1` elsewhere (`steinerHypermatrix_completeGraph_fin_two`),
   coinciding over rings with
   `Hypermatrix.allOnesTensor k (Fin 2) - Hypermatrix.unitTensor k (Fin 2)`
   (`steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit`) and admitting closed-form
   contraction and homogeneous form (`contract_steinerHypermatrix_completeGraph_fin_two`,
   `eval_steinerHypermatrix_completeGraph_fin_two`).
3. **Concrete positive and sharpness witnesses**: on `pathGraph 4` (`Fin 4`),
   `(pathGraph 4).steinerHypermatrix 3` takes value `3` at `![0, 2, 3]` and `0` on the diagonal
   `![1, 1, 1]` while being symmetric and nonnegative (`steinerHypermatrix_pathGraph_four_witness`);
   comparing the edgeless graph `⊥ : SimpleGraph (Fin 2)` with `completeGraph (Fin 2)` witnesses
   `PaperLib.SimpleGraph.steinerDist (⊥ : SimpleGraph (Fin 2)) Set.univ = 0` versus
   `PaperLib.SimpleGraph.steinerDist (completeGraph (Fin 2)) Set.univ = 1`
   (`steinerDist_bot_vs_completeGraph_fin_two_witness`); and on `completeGraph (Fin 2)` at order
   `3`, the off-diagonal repeated-index entry at `![0, 0, 1]` is `1 ≠ 0`
   (`steinerHypermatrix_completeGraph_fin_two_order_three_witness`).

## Main declarations

- `SimpleGraph.steinerHypermatrix`, `SimpleGraph.steinerHypermatrix_def`,
  `SimpleGraph.steinerHypermatrix_apply`, `SimpleGraph.steinerHypermatrix_map`,
  `SimpleGraph.isSymmetric_steinerHypermatrix`, `SimpleGraph.isNonneg_steinerHypermatrix`,
  `SimpleGraph.steinerHypermatrix_diag_eq_zero`, `SimpleGraph.steinerHypermatrix_two_eq_dist`,
  `SimpleGraph.Iso.steinerHypermatrix_eq`.
- `SimpleGraph.IsTree.steinerHypermatrix_apply_eq_card_filter`,
  `SimpleGraph.IsTree.steinerHypermatrix_apply_eq_sum`,
  `SimpleGraph.IsTree.steinerHypermatrix_apply_eq_sum_edgeSide`,
  `SimpleGraph.IsTree.eval_steinerHypermatrix_eq_sum`.
- `SimpleGraph.isTree_completeGraph_fin_two`,
  `SimpleGraph.steinerHypermatrix_completeGraph_fin_two`,
  `SimpleGraph.steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit`,
  `SimpleGraph.contract_steinerHypermatrix_completeGraph_fin_two`,
  `SimpleGraph.eval_steinerHypermatrix_completeGraph_fin_two`.
- `SimpleGraph.steinerHypermatrix_pathGraph_four_witness`,
  `SimpleGraph.steinerDist_bot_vs_completeGraph_fin_two_witness`,
  `SimpleGraph.steinerHypermatrix_completeGraph_fin_two_order_three_witness`.
-/

public section

namespace SimpleGraph

/-! ### Steiner Distance Hypermatrix and Structural Invariants -/

section Basic

variable {V R : Type*}

/-- The order-`k` *Steiner distance hypermatrix* `G.steinerHypermatrix k : Hypermatrix k V R` of a
simple graph `G`, whose `i`-th entry is the cast Steiner distance
`(PaperLib.SimpleGraph.steinerDist G (Set.range i) : R)`. -/
noncomputable def steinerHypermatrix [NatCast R] (G : SimpleGraph V) (k : ℕ) :
    Hypermatrix k V R :=
  fun i ↦ (PaperLib.SimpleGraph.steinerDist G (Set.range i) : R)

/-- Definitional formula for `SimpleGraph.steinerHypermatrix`. -/
theorem steinerHypermatrix_def [NatCast R] (G : SimpleGraph V) (k : ℕ) :
    (G.steinerHypermatrix k : Hypermatrix k V R) =
      fun i ↦ (PaperLib.SimpleGraph.steinerDist G (Set.range i) : R) := by
  rfl

/-- Entrywise evaluation of `SimpleGraph.steinerHypermatrix`. -/
@[simp, grind =]
theorem steinerHypermatrix_apply [NatCast R] (G : SimpleGraph V) (k : ℕ) (i : Fin k → V) :
    (G.steinerHypermatrix k : Hypermatrix k V R) i =
      (PaperLib.SimpleGraph.steinerDist G (Set.range i) : R) := by
  rfl

/-- Semiring homomorphisms preserve entries of `SimpleGraph.steinerHypermatrix`. -/
theorem steinerHypermatrix_map {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (G : SimpleGraph V) (k : ℕ) (i : Fin k → V) :
    φ ((G.steinerHypermatrix k : Hypermatrix k V R) i) =
      (G.steinerHypermatrix k : Hypermatrix k V S) i := by
  simp [steinerHypermatrix_apply]

/-- Every Steiner distance hypermatrix is symmetric under all mode permutations. -/
theorem isSymmetric_steinerHypermatrix [NatCast R] (G : SimpleGraph V) (k : ℕ) :
    (G.steinerHypermatrix k : Hypermatrix k V R).IsSymmetric := by
  rw [Hypermatrix.isSymmetric_iff]
  intro σ i
  have hrange : Set.range (i ∘ σ) = Set.range i := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  simp [steinerHypermatrix_apply, hrange]

/-- Over an ordered semiring, every Steiner distance hypermatrix is entrywise nonnegative. -/
theorem isNonneg_steinerHypermatrix [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (G : SimpleGraph V) (k : ℕ) :
    (G.steinerHypermatrix k : Hypermatrix k V R).IsNonneg := by
  rw [Hypermatrix.isNonneg_iff]
  intro i
  simp [steinerHypermatrix_apply]

/-- For `1 ≤ k`, every main-diagonal entry `(v, …, v)` of `G.steinerHypermatrix k` is `0`. -/
theorem steinerHypermatrix_diag_eq_zero [AddMonoidWithOne R] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (v : V) :
    (G.steinerHypermatrix k : Hypermatrix k V R) (fun _ ↦ v) = 0 := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [steinerHypermatrix_apply, Set.range_const, PaperLib.SimpleGraph.steinerDist_singleton,
    Nat.cast_zero]

/-- In a connected graph `G`, the order-`2` Steiner distance hypermatrix agrees entrywise with the
cast graph distance `(G.dist (i 0) (i 1) : R)`. -/
theorem steinerHypermatrix_two_eq_dist [NatCast R] {G : SimpleGraph V} (hG : G.Connected)
    (i : Fin 2 → V) :
    (G.steinerHypermatrix 2 : Hypermatrix 2 V R) i = (G.dist (i 0) (i 1) : R) := by
  have hrange : Set.range i = {i 0, i 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [steinerHypermatrix_apply, hrange,
    PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist hG]

/-- Graph isomorphisms preserve `SimpleGraph.steinerHypermatrix`. -/
theorem Iso.steinerHypermatrix_eq {W : Type*} [NatCast R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (i : Fin k → V) :
    (H.steinerHypermatrix k : Hypermatrix k W R) (e ∘ i) =
      (G.steinerHypermatrix k : Hypermatrix k V R) i := by
  rw [steinerHypermatrix_apply, steinerHypermatrix_apply, Set.range_comp,
    PaperLib.SimpleGraph.Iso.steinerDist_image e]

end Basic

/-! ### Tree Edge-Cut Sum Decomposition and `K_2` Formula -/

section TreeAndCompleteGraph

private lemma sum_ite_forall_mem_mul_prod {V R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] (k : ℕ) (S : Finset V) (x : V → R) :
    (∑ i : Fin k → V,
        (if ∀ j : Fin k, i j ∈ S then (1 : R) else 0) * ∏ j : Fin k, x (i j)) =
      (∑ v ∈ S, x v) ^ k := by
  have hprod :
      (∑ v ∈ S, x v) ^ k =
        ∏ _ : Fin k, ∑ v : V, (if v ∈ S then x v else 0) := by
    simp [Finset.sum_ite_mem]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ∀ j : Fin k, i j ∈ S
  · simp [hi]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hi
    rw [ite_eq_right_iff.mpr fun hp ↦ (hi hp).elim, zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm

/-- In a finite tree `T` with `1 ≤ k`, the entry `(T.steinerHypermatrix k) i` equals the cast
number of edges of `T` belonging to `(T.subtreeHull (Set.range i)).edgeFinset'`. -/
theorem IsTree.steinerHypermatrix_apply_eq_card_filter {V R : Type*} [NatCast R]
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) :
    (T.steinerHypermatrix k : Hypermatrix k V R) i =
      ((T.edgeFinset.filter fun e ↦ e ∈ (T.subtreeHull (Set.range i)).edgeFinset').card :
        R) := by
  rw [steinerHypermatrix_apply, hT.steinerDist_range_eq_card_edgeFinset' hk i]
  congr 2
  exact Finset.ext fun e ↦
    ⟨fun h ↦ Finset.mem_filter.mpr ⟨(T.subtreeHull (Set.range i)).edgeFinset'_subset h, h⟩,
      fun h ↦ (Finset.mem_filter.mp h).2⟩

/-- Edge-indicator sum decomposition of `(T.steinerHypermatrix k) i` over `T.edgeFinset` in a
finite tree `T` (`1 ≤ k`). -/
theorem IsTree.steinerHypermatrix_apply_eq_sum {V R : Type*} [AddCommMonoidWithOne R]
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) :
    (T.steinerHypermatrix k : Hypermatrix k V R) i =
      ∑ e ∈ T.edgeFinset,
        if e ∈ (T.subtreeHull (Set.range i)).edgeFinset' then (1 : R) else 0 := by
  rw [hT.steinerHypermatrix_apply_eq_card_filter hk i, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- Explicit `T.edgeSide`-cut sum decomposition of `(T.steinerHypermatrix k) i` over `T.edgeFinset`
in a finite tree `T` (`1 ≤ k`). -/
theorem IsTree.steinerHypermatrix_apply_eq_sum_edgeSide {V R : Type*} [AddCommMonoidWithOne R]
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) :
    (T.steinerHypermatrix k : Hypermatrix k V R) i =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦
            if (∃ j₁ : Fin k, i j₁ ∈ T.edgeSide u v) ∧
              (∃ j₂ : Fin k, i j₂ ∈ T.edgeSide v u) then (1 : R) else 0,
          fun _ _ ↦ ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩ e := by
  rw [hT.steinerHypermatrix_apply_eq_sum hk]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' : e ∈ T.edgeSet := mem_edgeFinset.mp he
  have hne : (Set.range i).Nonempty := ⟨i ⟨0, hk⟩, Set.mem_range_self _⟩
  have hiff := hT.mem_edgeFinset'_subtreeHull_of_mem_edgeSet hne he'
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.lift_mk]
  refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hiff, Sym2.lift_mk]
  simp only [Set.mem_range, exists_exists_eq_and]

/-- Edge-cut decomposition of the degree-`k` homogeneous form
`Hypermatrix.eval (T.steinerHypermatrix k) x` for a finite tree `T` and `1 ≤ k`. -/
theorem IsTree.eval_steinerHypermatrix_eq_sum {V R : Type*} [CommRing R]
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (x : V → R) :
    Hypermatrix.eval (T.steinerHypermatrix k : Hypermatrix k V R) x =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦
            (∑ v' : V, x v') ^ k - (∑ v' ∈ T.edgeSide u v, x v') ^ k -
              (∑ v' ∈ T.edgeSide v u, x v') ^ k,
          fun _ _ ↦ by simp only [sub_sub, add_comm]⟩ e := by
  classical
  rw [Hypermatrix.eval_def]
  simp_rw [hT.steinerHypermatrix_apply_eq_sum hk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.lift_mk]
  have huv : T.Adj u v := mem_edgeFinset.mp he
  have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hdisj : Disjoint (T.edgeSide u v) (T.edgeSide v u) := hbr.disjoint_edgeSide
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    hbr.compl_edgeSide hT.connected.preconnected
  have hind (i : Fin k → V) :
      (if s(u, v) ∈ (T.subtreeHull (Set.range i)).edgeFinset' then (1 : R) else 0) =
        1 - (if ∀ j : Fin k, i j ∈ T.edgeSide u v then 1 else 0) -
          (if ∀ j : Fin k, i j ∈ T.edgeSide v u then 1 else 0) := by
    by_cases hq1 : ∀ j : Fin k, i j ∈ T.edgeSide u v <;>
      by_cases hq2 : ∀ j : Fin k, i j ∈ T.edgeSide v u
    · exact False.elim (Finset.disjoint_left.mp hdisj (hq1 ⟨0, hk⟩) (hq2 ⟨0, hk⟩))
    · have hnot : s(u, v) ∉ (T.subtreeHull (Set.range i)).edgeFinset' := by
        rw [hT.mem_edgeFinset'_subtreeHull_range_iff hk i huv]
        exact fun ⟨_, j₂, hj₂⟩ ↦ Finset.disjoint_left.mp hdisj (hq1 j₂) hj₂
      rw [ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hq1).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hq2 hp).elim, sub_self, sub_zero]
    · have hnot : s(u, v) ∉ (T.subtreeHull (Set.range i)).edgeFinset' := by
        rw [hT.mem_edgeFinset'_subtreeHull_range_iff hk i huv]
        exact fun ⟨⟨j₁, hj₁⟩, _⟩ ↦ Finset.disjoint_left.mp hdisj hj₁ (hq2 j₁)
      rw [ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hq1 hp).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hq2).elim, sub_zero, sub_self]
    · have hmem : s(u, v) ∈ (T.subtreeHull (Set.range i)).edgeFinset' := by
        rw [hT.mem_edgeFinset'_subtreeHull_range_iff hk i huv]
        obtain ⟨j₁, hj₁⟩ := not_forall.mp hq1
        obtain ⟨j₂, hj₂⟩ := not_forall.mp hq2
        rw [← Finset.mem_compl, hcompl] at hj₁
        rw [← hcompl, Finset.mem_compl, not_not] at hj₂
        exact ⟨⟨j₂, hj₂⟩, ⟨j₁, hj₁⟩⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hq1 hp).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hq2 hp).elim, sub_zero, sub_zero]
  simp_rw [hind, sub_mul, one_mul, Finset.sum_sub_distrib]
  have huniv_eq :
      (∑ i : Fin k → V, ∏ j : Fin k, x (i j)) =
        ∑ i : Fin k → V,
          (if ∀ j : Fin k, i j ∈ (Finset.univ : Finset V) then (1 : R) else 0) *
            ∏ j : Fin k, x (i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hall : ∀ j : Fin k, i j ∈ (Finset.univ : Finset V) := fun j ↦ Finset.mem_univ _
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hall).elim, one_mul]
  rw [huniv_eq, sum_ite_forall_mem_mul_prod k Finset.univ x,
    sum_ite_forall_mem_mul_prod k (T.edgeSide u v) x,
    sum_ite_forall_mem_mul_prod k (T.edgeSide v u) x]

/-- The complete graph `K_2 = completeGraph (Fin 2)` is a tree. -/
theorem isTree_completeGraph_fin_two : (completeGraph (Fin 2)).IsTree := by
  have heq : completeGraph (Fin 2) = pathGraph 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pathGraph_adj]
  rw [heq]
  exact isTree_pathGraph_add_one 1

/-- Explicit entry formula for `(completeGraph (Fin 2)).steinerHypermatrix k` (`1 ≤ k`): an entry
is `0` when all `k` indices coincide and `1` otherwise. -/
theorem steinerHypermatrix_completeGraph_fin_two {R : Type*} [AddMonoidWithOne R] {k : ℕ}
    (hk : 1 ≤ k) (i : Fin k → Fin 2) :
    ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R) i =
      if (∀ j : Fin k, i j = 0) ∨ (∀ j : Fin k, i j = 1) then 0 else 1 := by
  by_cases h : (∀ j : Fin k, i j = 0) ∨ (∀ j : Fin k, i j = 1)
  · simp only [h, ↓reduceIte]
    rcases h with h0 | h1
    · have hi : i = fun _ ↦ 0 := funext h0
      rw [hi]
      exact steinerHypermatrix_diag_eq_zero (completeGraph (Fin 2)) hk 0
    · have hi : i = fun _ ↦ 1 := funext h1
      rw [hi]
      exact steinerHypermatrix_diag_eq_zero (completeGraph (Fin 2)) hk 1
  · simp only [h, ↓reduceIte]
    rw [not_or] at h
    rcases h with ⟨h0, h1⟩
    push Not at h0 h1
    obtain ⟨j₀, hj₀⟩ := h0
    obtain ⟨j₁, hj₁⟩ := h1
    have hi0 : i j₀ = 1 := by omega
    have hi1 : i j₁ = 0 := by omega
    have hrange : Set.range i = ({0, 1} : Set (Fin 2)) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y : Fin 2, i j = y := ⟨i j, rfl⟩
        fin_cases y <;> simp [hy]
      · rintro (rfl | rfl)
        · exact ⟨j₁, hi1⟩
        · exact ⟨j₀, hi0⟩
    rw [steinerHypermatrix_apply, hrange,
      PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist isTree_completeGraph_fin_two.connected
        0 1]
    have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]

/-- Over any ring `R`, `(completeGraph (Fin 2)).steinerHypermatrix k` (`1 ≤ k`) equals
`Hypermatrix.allOnesTensor k (Fin 2) - Hypermatrix.unitTensor k (Fin 2)`. -/
theorem steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit {R : Type*} [Ring R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R) =
      Hypermatrix.allOnesTensor k (Fin 2) - Hypermatrix.unitTensor k (Fin 2) := by
  ext i
  rw [Pi.sub_apply, Hypermatrix.allOnesTensor_apply, Hypermatrix.unitTensor_apply_of_pos hk,
    steinerHypermatrix_completeGraph_fin_two hk i]
  have hiff : ((∀ j : Fin k, i j = 0) ∨ (∀ j : Fin k, i j = 1)) ↔
      ∀ j : Fin k, i j = i ⟨0, hk⟩ := by
    constructor
    · rintro (h0 | h1) j
      · rw [h0 j, h0 ⟨0, hk⟩]
      · rw [h1 j, h1 ⟨0, hk⟩]
    · intro hall
      obtain ⟨y, h0⟩ : ∃ y : Fin 2, i ⟨0, hk⟩ = y := ⟨i ⟨0, hk⟩, rfl⟩
      fin_cases y
      · exact Or.inl fun j ↦ (hall j).trans h0
      · exact Or.inr fun j ↦ (hall j).trans h0
  by_cases h : (∀ j : Fin k, i j = 0) ∨ (∀ j : Fin k, i j = 1)
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp h)).elim, sub_self]
  · have h' : ¬ ∀ j : Fin k, i j = i ⟨0, hk⟩ := fun hall ↦ h (hiff.mpr hall)
    rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim,
      ite_eq_right_iff.mpr fun hp ↦ (h' hp).elim, sub_zero]

/-- Contraction of `(completeGraph (Fin 2)).steinerHypermatrix k` (`1 ≤ k`) with `x : Fin 2 → R`. -/
theorem contract_steinerHypermatrix_completeGraph_fin_two {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (x : Fin 2 → R) (i : Fin 2) :
    Hypermatrix.contract
        ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R) x i =
      (x 0 + x 1) ^ (k - 1) - x i ^ (k - 1) := by
  rw [steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit hk, Hypermatrix.contract_sub,
    Pi.sub_apply, Hypermatrix.contract_allOnesTensor_apply hk,
    Hypermatrix.contract_unitTensor_apply hk, Fin.sum_univ_two]

/-- Homogeneous form of `(completeGraph (Fin 2)).steinerHypermatrix k` (`1 ≤ k`). -/
theorem eval_steinerHypermatrix_completeGraph_fin_two {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (x : Fin 2 → R) :
    Hypermatrix.eval
        ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) R) x =
      (x 0 + x 1) ^ k - (x 0 ^ k + x 1 ^ k) := by
  rw [steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit hk, Hypermatrix.eval_sub,
    Hypermatrix.eval_allOnesTensor, Hypermatrix.eval_unitTensor hk, Fin.sum_univ_two,
    Fin.sum_univ_two]

end TreeAndCompleteGraph

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `pathGraph 4` (`Fin 4`)**: `(pathGraph 4).steinerHypermatrix 3` has
entry `3` at `![0, 2, 3]`, entry `0` on the diagonal `![1, 1, 1]`, and satisfies both
`Hypermatrix.IsSymmetric` and `Hypermatrix.IsNonneg`. -/
theorem steinerHypermatrix_pathGraph_four_witness {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] :
    ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R) ![0, 2, 3] = 3 ∧
      ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R) ![1, 1, 1] = 0 ∧
      ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R).IsSymmetric ∧
      ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R).IsNonneg := by
  have hrange : Set.range (![0, 2, 3] : Fin 3 → Fin 4) = ({0, 2, 3} : Set (Fin 4)) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have h023 :
      ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R) ![0, 2, 3] = 3 := by
    rw [steinerHypermatrix_apply, hrange, steinerDist_pathGraph_four_witness.2.1]
    norm_num
  have hdiag : (fun _ : Fin 3 ↦ (1 : Fin 4)) = ![1, 1, 1] := by
    ext j
    fin_cases j <;> rfl
  have h111 :
      ((pathGraph 4).steinerHypermatrix 3 : Hypermatrix 3 (Fin 4) R) ![1, 1, 1] = 0 := by
    rw [← hdiag]
    exact steinerHypermatrix_diag_eq_zero (pathGraph 4) (by decide) 1
  exact ⟨h023, h111, isSymmetric_steinerHypermatrix (pathGraph 4) 3,
    isNonneg_steinerHypermatrix (pathGraph 4) 3⟩

/-- **Sharpness witness on disconnected vs. connected graphs on `Fin 2`**: on the edgeless
graph `⊥ : SimpleGraph (Fin 2)`,
`PaperLib.SimpleGraph.steinerDist (⊥ : SimpleGraph (Fin 2)) Set.univ = 0` and
`((⊥ : SimpleGraph (Fin 2)).steinerHypermatrix 2) ![0, 1] = 0`, whereas on the connected graph
`completeGraph (Fin 2)`,
`PaperLib.SimpleGraph.steinerDist (completeGraph (Fin 2)) Set.univ = 1` and
`((completeGraph (Fin 2)).steinerHypermatrix 2) ![0, 1] = 1`. -/
theorem steinerDist_bot_vs_completeGraph_fin_two_witness :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      PaperLib.SimpleGraph.steinerDist (⊥ : SimpleGraph (Fin 2)) Set.univ = 0 ∧
      ((⊥ : SimpleGraph (Fin 2)).steinerHypermatrix 2 : Hypermatrix 2 (Fin 2) ℝ) ![0, 1] = 0 ∧
      (completeGraph (Fin 2)).Connected ∧
      PaperLib.SimpleGraph.steinerDist (completeGraph (Fin 2)) Set.univ = 1 ∧
      ((completeGraph (Fin 2)).steinerHypermatrix 2 : Hypermatrix 2 (Fin 2) ℝ) ![0, 1] = 1 := by
  have hnotconn : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := fun h ↦ by
    obtain ⟨w⟩ := h.preconnected 0 1
    cases w with
    | cons hadj _ => exact hadj
  have hbot_dist : PaperLib.SimpleGraph.steinerDist (⊥ : SimpleGraph (Fin 2)) Set.univ = 0 :=
    PaperLib.SimpleGraph.steinerDist_bot_fin_two_univ
  have huniv2 : (Set.univ : Set (Fin 2)) = {0, 1} := by
    ext x
    fin_cases x <;> simp
  have hrange01 : Set.range (![0, 1] : Fin 2 → Fin 2) = Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hbot_mat :
      ((⊥ : SimpleGraph (Fin 2)).steinerHypermatrix 2 : Hypermatrix 2 (Fin 2) ℝ) ![0, 1] = 0 := by
    rw [steinerHypermatrix_apply, hrange01, hbot_dist, Nat.cast_zero]
  have hk2_dist : PaperLib.SimpleGraph.steinerDist (completeGraph (Fin 2)) Set.univ = 1 := by
    rw [huniv2, PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist
      isTree_completeGraph_fin_two.connected 0 1]
    have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hk2_mat :
      ((completeGraph (Fin 2)).steinerHypermatrix 2 : Hypermatrix 2 (Fin 2) ℝ) ![0, 1] = 1 := by
    rw [steinerHypermatrix_apply, hrange01, hk2_dist, Nat.cast_one]
  exact ⟨hnotconn, hbot_dist, hbot_mat, isTree_completeGraph_fin_two.connected, hk2_dist, hk2_mat⟩

/-- **Sharpness witness on `completeGraph (Fin 2)` at order `3`**: even when two coordinates
coincide, the off-diagonal entry `((completeGraph (Fin 2)).steinerHypermatrix 3) ![0, 0, 1]`
equals `1 ≠ 0`. -/
theorem steinerHypermatrix_completeGraph_fin_two_order_three_witness :
    ((completeGraph (Fin 2)).steinerHypermatrix 3 : Hypermatrix 3 (Fin 2) ℝ) ![0, 0, 1] = 1 ∧
      ((completeGraph (Fin 2)).steinerHypermatrix 3 : Hypermatrix 3 (Fin 2) ℝ) ![0, 0, 1] ≠ 0 := by
  have hval :
      ((completeGraph (Fin 2)).steinerHypermatrix 3 : Hypermatrix 3 (Fin 2) ℝ) ![0, 0, 1] = 1 := by
    rw [steinerHypermatrix_completeGraph_fin_two (by decide)]
    have hnot : ¬ ((∀ j : Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) j = 0) ∨
        (∀ j : Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) j = 1)) := by
      rintro (h0 | h1)
      · exact absurd (h0 2) (by decide)
      · exact absurd (h1 0) (by decide)
    simp [hnot]
  exact ⟨hval, hval ▸ one_ne_zero⟩

end Witnesses

end SimpleGraph
