/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic

import PaperLib.Combinatorics.WeightedMatching.Basic
import PaperLib.Combinatorics.WeightedMatching.CellStarSplitting
import PaperLib.Combinatorics.WeightedMatching.Spider
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Tetracellular Decompositions and Power-of-Three Divisibility

This module develops tetracellular edge decompositions of finite simple graphs into `4`-cliques
and proves global power-of-three divisibility for their perfect matching counts via the
tetrahedral spider reduction:

* `SimpleGraph.IsTetracellularDecomposition` and
  `SimpleGraph.isTetracellularDecomposition_def`: edge-disjoint decomposition of a simple graph
  `G` into `4`-clique cells `cells : Finset (Finset V)`.
* `SimpleGraph.pow_three_dvd_perfectMatchingCount_of_tetracellular`: if `cells` is a
  tetracellular decomposition of a finite simple graph `G` on `V` with
  `2 * #cells ≤ Fintype.card V`, then
  `3 ^ ((Fintype.card V - 2 * #cells) / 2) ∣ G.perfectMatchingCount`.
* `SimpleGraph.pow_three_dvd_perfectMatchingCount_top_fin_four`: concrete evaluation witness on
  `K₄` (`3 ∣ (⊤ : SimpleGraph (Fin 4)).perfectMatchingCount`).

## References

* M. Ciucu, *Enumeration of perfect matchings in graphs with reflective symmetry*,
  J. Combin. Theory Ser. A 77 (1997), 67–97.
* J. Propp, *Enumeration of matchings: problems and progress*, New Perspectives in Algebraic
  Combinatorics, MSRI Publ. 38 (1999), 255–291.
* J. Propp, *Generalized domino-shuffling*, Theoret. Comput. Sci. 303 (2003), 267–301.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section Tetracellular

/-- A finset `cells` of subsets of `V` is a **tetracellular decomposition** of a simple graph
`G` on `V` if every `T ∈ cells` induces a `4`-clique in `G` (`(T : Set V).Pairwise G.Adj` and
`#T = 4`) and every edge of `G` belongs to a unique cell `T ∈ cells`. -/
def IsTetracellularDecomposition {V : Type*} (G : SimpleGraph V) (cells : Finset (Finset V)) :
    Prop :=
  (∀ T ∈ cells, (T : Set V).Pairwise G.Adj) ∧
  (∀ T ∈ cells, #T = 4) ∧
  (∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T)

/-- Unfolding characterization of `SimpleGraph.IsTetracellularDecomposition`. -/
theorem isTetracellularDecomposition_def {V : Type*} (G : SimpleGraph V)
    (cells : Finset (Finset V)) :
    G.IsTetracellularDecomposition cells ↔
      (∀ T ∈ cells, (T : Set V).Pairwise G.Adj) ∧
      (∀ T ∈ cells, #T = 4) ∧
      (∀ u v, G.Adj u v → ∃! T, T ∈ cells ∧ u ∈ T ∧ v ∈ T) :=
  Iff.rfl

private lemma dite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : P) : dite P t e = t h := by
  split_ifs
  rfl

private lemma dite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : ¬P) : dite P t e = e h := by
  split_ifs
  rfl

private lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = if Q then a else b := by
  split_ifs with hP hQ hQ
  · rfl
  · exact False.elim (hQ (h.mp hP))
  · exact False.elim (hP (h.mpr hQ))
  · rfl

private abbrev CellInc {V : Type*} (cells : Finset (Finset V)) :=
  {p : cells × V // p.2 ∈ p.1.1}

private instance instDecidableEqCellInc {V : Type*} [DecidableEq V]
    (cells : Finset (Finset V)) : DecidableEq (CellInc cells) :=
  inferInstance

private abbrev SpiderVert {V : Type*} (cells : Finset (Finset V)) (S : Finset cells) :=
  {p : CellInc cells // p.1.1 ∉ S} ⊕ (CellInc cells ⊕ V)

private instance instDecidableEqSpiderVert {V : Type*} [DecidableEq V]
    (cells : Finset (Finset V)) (S : Finset cells) : DecidableEq (SpiderVert cells S) :=
  inferInstance

private abbrev SpiderRem {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (S : Finset cells) (T : cells) :=
  {p : CellInc cells // p.1.1 ∉ insert T S} ⊕ ({p : CellInc cells // p.1.1 ≠ T} ⊕ V)

private instance instDecidableEqSpiderRem {V : Type*} [DecidableEq V]
    (cells : Finset (Finset V)) (S : Finset cells) (T : cells) :
    DecidableEq (SpiderRem cells S T) :=
  inferInstance

private theorem cellMemOfEq {V : Type*} {cells : Finset (Finset V)} {C T : cells} {v : V}
    (h : C = T) (hv : v ∈ C.1) : v ∈ T.1 := h ▸ hv

private def spiderStateWeight {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (S : Finset cells) : WeightedGraph.EdgeWeight (SpiderVert cells S) ℚ where
  weight
    | .inl p, .inl q => if p.1.1.1 = q.1.1.1 ∧ p.1.1.2 ≠ q.1.1.2 then 1 else 0
    | .inl p, .inr (.inl q) => if p.1 = q then 1 else 0
    | .inr (.inl q), .inl p => if p.1 = q then 1 else 0
    | .inr (.inl p), .inr (.inl q) =>
        if p.1.1 ∈ S ∧ p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 then (1 : ℚ) / 3 else 0
    | .inr (.inl p), .inr (.inr v) => if p.1.2 = v then 1 else 0
    | .inr (.inr v), .inr (.inl p) => if p.1.2 = v then 1 else 0
    | _, _ => 0
  symm u v := by
    rcases u with p | (p | u) <;> rcases v with q | (q | v)
    · exact ite_eq_ite_of_iff
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩ _ _
    · rfl
    · rfl
    · rfl
    · exact ite_eq_ite_of_iff
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2 ▸ h1, h2.symm, h3.symm⟩,
         fun ⟨h1, h2, h3⟩ ↦ ⟨h2 ▸ h1, h2.symm, h3.symm⟩⟩ _ _
    · rfl
    · rfl
    · rfl
    · rfl
  diag u := by rcases u with p | (p | u) <;> simp

private lemma spiderStateWeight_empty_matchingGenFun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cells : Finset (Finset V))
    (hcells : G.IsTetracellularDecomposition cells) :
    (spiderStateWeight cells ∅).matchingGenFun = (G.perfectMatchingCount : ℚ) := by
  let e0 : SpiderVert cells ∅ ≃ CellInc cells ⊕ (CellInc cells ⊕ V) :=
    { toFun := fun | .inl p => .inl p.1 | .inr x => .inr x
      invFun := fun | .inl p => .inl ⟨p, Finset.notMem_empty _⟩ | .inr x => .inr x
      left_inv := fun x ↦ by rcases x with ⟨p, _⟩ | (p | v) <;> rfl
      right_inv := fun x ↦ by rcases x with p | (p | v) <;> rfl }
  have hw : (spiderStateWeight cells ∅).comap e0.symm =
      (WeightedGraph.splitCellGraph G cells).toEdgeWeight ℚ := by
    classical
    ext u v
    rw [SimpleGraph.toEdgeWeight_weight]
    rcases u with p | (p | u) <;> rcases v with q | (q | v) <;>
      simp only [WeightedGraph.EdgeWeight.comap_weight, e0, Equiv.coe_fn_symm_mk,
        spiderStateWeight, WeightedGraph.splitCellGraph_adj_inl_inl,
        WeightedGraph.splitCellGraph_adj_inl_sub, WeightedGraph.splitCellGraph_adj_sub_inl,
        WeightedGraph.splitCellGraph_adj_sub_center, WeightedGraph.splitCellGraph_adj_center_sub,
        WeightedGraph.not_splitCellGraph_adj_inl_center,
        WeightedGraph.not_splitCellGraph_adj_center_inl,
        WeightedGraph.not_splitCellGraph_adj_sub_sub,
        WeightedGraph.not_splitCellGraph_adj_center_center,
        ite_false, Finset.notMem_empty, false_and]
    · exact ite_eq_ite_of_iff eq_comm _ _
    · exact ite_eq_ite_of_iff eq_comm _ _
  rw [← WeightedGraph.EdgeWeight.matchingGenFun_congr e0 (spiderStateWeight cells ∅), hw,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    WeightedGraph.perfectMatchingCount_splitCellGraph G cells hcells.1 hcells.2.2]

private lemma tetraSpiderReplace_one_inl_inl {W : Type*}
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) ℚ) (i j : Fin 4)
    (hNN : w.weight (.inr (.inl i)) (.inr (.inl j)) = 0) :
    (WeightedGraph.EdgeWeight.tetraSpiderReplace
      (WeightedGraph.EdgeWeight.tetraWeight (1 : ℚ) 1 1 1 1 1) 3 w).weight (.inl i) (.inl j) =
      if i = j then 0 else (1 : ℚ) / 3 := by
  rw [WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inl_inl,
    WeightedGraph.EdgeWeight.tetraWeight_const, hNN, zero_add]
  by_cases hij : i = j <;> simp [hij, one_div]

private def mkCellInc {V : Type*} {cells : Finset (Finset V)} (T : cells) (eT : Fin 4 ≃ T.1)
    (i : Fin 4) : CellInc cells :=
  ⟨(T, (eT i).1), (eT i).2⟩

private lemma mkCellInc_injective {V : Type*} {cells : Finset (Finset V)} (T : cells)
    (eT : Fin 4 ≃ T.1) : Function.Injective (mkCellInc T eT) := fun _ _ hij ↦
  eT.injective (Subtype.ext (congrArg (fun p : CellInc cells ↦ p.1.2) hij))

private def spiderSplitEquiv {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (S : Finset cells) (T : cells) (hT : T ∉ S) (eT : Fin 4 ≃ T.1) :
    Fin 4 ⊕ Fin 4 ⊕ SpiderRem cells S T ≃ SpiderVert cells S where
  toFun := fun
    | .inl i => .inl ⟨mkCellInc T eT i, hT⟩
    | .inr (.inl i) => .inr (.inl (mkCellInc T eT i))
    | .inr (.inr (.inl p)) => .inl ⟨p.1, fun hm ↦ p.2 (Finset.mem_insert_of_mem hm)⟩
    | .inr (.inr (.inr (.inl p))) => .inr (.inl p.1)
    | .inr (.inr (.inr (.inr v))) => .inr (.inr v)
  invFun := fun
    | .inl p =>
        if hp : p.1.1.1 = T then .inl (eT.symm ⟨p.1.1.2, cellMemOfEq hp p.1.2⟩)
        else .inr (.inr (.inl ⟨p.1, fun hm ↦ (Finset.mem_insert.mp hm).elim hp p.2⟩))
    | .inr (.inl p) =>
        if hp : p.1.1 = T then .inr (.inl (eT.symm ⟨p.1.2, cellMemOfEq hp p.2⟩))
        else .inr (.inr (.inr (.inl ⟨p, hp⟩)))
    | .inr (.inr v) => .inr (.inr (.inr (.inr v)))
  left_inv x := by
    rcases x with i | (i | (⟨⟨⟨C, v⟩, hv⟩, hp⟩ | (⟨⟨⟨C, v⟩, hv⟩, hp⟩ | v)))
    · simp [mkCellInc]
    · simp [mkCellInc]
    · have hne : C ≠ T := fun h ↦ hp (h ▸ Finset.mem_insert_self T S)
      simp [hne]
    · simp [hp]
    · rfl
  right_inv x := by
    rcases x with ⟨⟨⟨C, v⟩, hv⟩, _⟩ | (⟨⟨C, v⟩, hv⟩ | v)
    · dsimp only
      by_cases hC : C = T
      · subst hC; rw [dite_eq_left_of rfl]
        simp only [mkCellInc, Equiv.apply_symm_apply]
      · rw [dite_eq_right_of hC]
    · dsimp only
      by_cases hC : C = T
      · subst hC; rw [dite_eq_left_of rfl]
        simp only [mkCellInc, Equiv.apply_symm_apply]
      · rw [dite_eq_right_of hC]
    · rfl

private def spiderNextEquiv {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (S : Finset cells) (T : cells) (eT : Fin 4 ≃ T.1) :
    Fin 4 ⊕ SpiderRem cells S T ≃ SpiderVert cells (insert T S) where
  toFun := fun
    | .inl i => .inr (.inl (mkCellInc T eT i))
    | .inr (.inl p) => .inl p
    | .inr (.inr (.inl p)) => .inr (.inl p.1)
    | .inr (.inr (.inr v)) => .inr (.inr v)
  invFun := fun
    | .inl p => .inr (.inl p)
    | .inr (.inl p) =>
        if hp : p.1.1 = T then .inl (eT.symm ⟨p.1.2, cellMemOfEq hp p.2⟩)
        else .inr (.inr (.inl ⟨p, hp⟩))
    | .inr (.inr v) => .inr (.inr (.inr v))
  left_inv x := by
    rcases x with i | (⟨p, _⟩ | (⟨⟨⟨C, v⟩, hv⟩, hp⟩ | v))
    · simp [mkCellInc]
    · rfl
    · dsimp only; rw [dite_eq_right_of hp]
    · rfl
  right_inv x := by
    rcases x with ⟨p, _⟩ | (⟨⟨C, v⟩, hv⟩ | v)
    · rfl
    · dsimp only
      by_cases hC : C = T
      · subst hC; rw [dite_eq_left_of rfl]
        simp only [mkCellInc, Equiv.apply_symm_apply]
      · rw [dite_eq_right_of hC]
    · rfl

private lemma spiderNextEquiv_weight {V : Type*} [DecidableEq V] (cells : Finset (Finset V))
    (S : Finset cells) (T : cells) (hT : T ∉ S) (eT : Fin 4 ≃ T.1) :
    (WeightedGraph.EdgeWeight.tetraSpiderReplace
      (WeightedGraph.EdgeWeight.tetraWeight (1 : ℚ) 1 1 1 1 1) 3
      ((spiderStateWeight cells S).comap (spiderSplitEquiv cells S T hT eT))).comap
        (spiderNextEquiv cells S T eT).symm = spiderStateWeight cells (insert T S) := by
  let wLHS := (WeightedGraph.EdgeWeight.tetraSpiderReplace
    (WeightedGraph.EdgeWeight.tetraWeight (1 : ℚ) 1 1 1 1 1) 3
    ((spiderStateWeight cells S).comap (spiderSplitEquiv cells S T hT eT))).comap
      (spiderNextEquiv cells S T eT).symm
  have h01 : ∀ (p : {p : CellInc cells // p.1.1 ∉ insert T S}) (q : CellInc cells),
      wLHS.weight (.inl p) (.inr (.inl q)) =
        (spiderStateWeight cells (insert T S)).weight (.inl p) (.inr (.inl q)) := by
    rintro ⟨⟨⟨C₁, u₁⟩, hu₁⟩, hS₁⟩ ⟨⟨C₂, u₂⟩, hu₂⟩
    dsimp only [wLHS, WeightedGraph.EdgeWeight.comap_weight, spiderNextEquiv, Equiv.coe_fn_symm_mk]
    by_cases h2 : C₂ = T
    · subst h2; rw [dite_eq_left_of rfl]
      have hne : C₁ ≠ C₂ := fun h ↦ hS₁ (h ▸ Finset.mem_insert_self C₂ S)
      simp [spiderSplitEquiv, mkCellInc, spiderStateWeight, hne]
    · rw [dite_eq_right_of h2]; rfl
  have h12 : ∀ (p : CellInc cells) (v : V),
      wLHS.weight (.inr (.inl p)) (.inr (.inr v)) =
        (spiderStateWeight cells (insert T S)).weight (.inr (.inl p)) (.inr (.inr v)) := by
    rintro ⟨⟨C₁, u₁⟩, hu₁⟩ v
    dsimp only [wLHS, WeightedGraph.EdgeWeight.comap_weight, spiderNextEquiv, Equiv.coe_fn_symm_mk]
    by_cases h1 : C₁ = T
    · subst h1
      simp [spiderSplitEquiv, mkCellInc, spiderStateWeight]
    · rw [dite_eq_right_of h1]; rfl
  ext u v
  rcases u with p | (⟨⟨C₁, u₁⟩, hu₁⟩ | u₁) <;> rcases v with q | (⟨⟨C₂, u₂⟩, hu₂⟩ | u₂)
  · rfl
  · exact h01 p _
  · rfl
  · rw [wLHS.weight_symm, (spiderStateWeight cells (insert T S)).weight_symm]; exact h01 q _
  · dsimp only [wLHS, WeightedGraph.EdgeWeight.comap_weight, spiderNextEquiv, Equiv.coe_fn_symm_mk]
    by_cases h1 : C₁ = T <;> by_cases h2 : C₂ = T
    · subst h1; subst h2
      rw [dite_eq_left_of rfl, dite_eq_left_of rfl, tetraSpiderReplace_one_inl_inl]
      · dsimp only [spiderStateWeight]
        by_cases hu : u₁ = u₂
        · subst hu; simp
        · have hne : eT.symm ⟨u₁, hu₁⟩ ≠ eT.symm ⟨u₂, hu₂⟩ :=
            fun h ↦ hu (congrArg Subtype.val (eT.symm.injective h))
          simp [hne, hu]
      · dsimp only [WeightedGraph.EdgeWeight.comap_weight, spiderSplitEquiv, spiderStateWeight]
        simp [mkCellInc, hT]
    · rw [dite_eq_left_of h1, dite_eq_right_of h2]
      dsimp only [WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inl_inr,
        WeightedGraph.EdgeWeight.comap_weight, spiderSplitEquiv, spiderStateWeight]
      simp [mkCellInc, h1, Ne.symm h2]
    · rw [dite_eq_right_of h1, dite_eq_left_of h2]
      dsimp only [WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inr_inl,
        WeightedGraph.EdgeWeight.comap_weight, spiderSplitEquiv, spiderStateWeight]
      simp [mkCellInc, h1, h2]
    · rw [dite_eq_right_of h1, dite_eq_right_of h2]
      dsimp only [WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inr_inr,
        WeightedGraph.EdgeWeight.comap_weight, spiderSplitEquiv, spiderStateWeight]
      simp [h1]
  · exact h12 _ u₂
  · dsimp only [wLHS, WeightedGraph.EdgeWeight.comap_weight, spiderNextEquiv,
      Equiv.coe_fn_symm_mk]; rfl
  · rw [wLHS.weight_symm, (spiderStateWeight cells (insert T S)).weight_symm]; exact h12 _ u₁
  · dsimp only [wLHS, WeightedGraph.EdgeWeight.comap_weight, spiderNextEquiv,
      Equiv.coe_fn_symm_mk]; rfl

private lemma spiderStateWeight_insert_matchingGenFun {V : Type*} [Fintype V] [DecidableEq V]
    (cells : Finset (Finset V)) (hcard : ∀ T ∈ cells, #T = 4)
    (S : Finset cells) (T : cells) (hT : T ∉ S) :
    (spiderStateWeight cells (insert T S)).matchingGenFun =
      (1 / 3 : ℚ) * (spiderStateWeight cells S).matchingGenFun := by
  obtain ⟨eT⟩ := Fintype.truncEquivFinOfCardEq (by simp [hcard T.1 T.2] : Fintype.card T.1 = 4)
  let eT' : Fin 4 ≃ T.1 := eT.symm
  let wStep := (spiderStateWeight cells S).comap (spiderSplitEquiv cells S T hT eT')
  have hΔ : (1 : ℚ) * 1 + 1 * 1 + 1 * 1 ≠ 0 := by norm_num
  have hSpider := WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six_inv
    (1 : ℚ) 1 1 1 1 1 hΔ wStep
    (fun i j ↦ by
      have hinj : Function.Injective (fun k : Fin 4 ↦ (eT' k).1) :=
        Subtype.coe_injective.comp eT'.injective
      rw [WeightedGraph.EdgeWeight.tetraWeight_const]
      simp [wStep, spiderSplitEquiv, mkCellInc, spiderStateWeight, hinj.eq_iff])
    (fun i j ↦ by
      simp [wStep, spiderSplitEquiv, spiderStateWeight, (mkCellInc_injective T eT').eq_iff])
    (fun i x ↦ by
      rcases x with ⟨p, hp⟩ | (⟨p, hp⟩ | v)
      · have hne : T ≠ p.1.1 := fun h ↦ hp (h ▸ Finset.mem_insert_self T S)
        simp [wStep, spiderSplitEquiv, mkCellInc, spiderStateWeight, hne]
      · have hne : mkCellInc T eT' i ≠ p :=
          fun h ↦ hp (congrArg (fun q : CellInc cells ↦ q.1.1) h).symm
        simp [wStep, spiderSplitEquiv, spiderStateWeight, hne]
      · rfl)
  dsimp only at hSpider
  have hsum3 : (1 : ℚ) * 1 + 1 * 1 + 1 * 1 = 3 := by norm_num
  rw [hsum3] at hSpider
  let wNext := WeightedGraph.EdgeWeight.tetraSpiderReplace
    (WeightedGraph.EdgeWeight.tetraWeight (1 : ℚ) 1 1 1 1 1) 3 wStep
  have hL : (spiderStateWeight cells (insert T S)).matchingGenFun = wNext.matchingGenFun := by
    rw [← WeightedGraph.EdgeWeight.matchingGenFun_congr (spiderNextEquiv cells S T eT') wNext]
    congr 1
    exact (spiderNextEquiv_weight cells S T hT eT').symm
  have hR : wStep.matchingGenFun = (spiderStateWeight cells S).matchingGenFun := by
    simpa only [Equiv.symm_symm] using
      WeightedGraph.EdgeWeight.matchingGenFun_congr
        (spiderSplitEquiv cells S T hT eT').symm (spiderStateWeight cells S)
  rw [hL, hSpider, hR]

private def reducedCellWeight {V : Type*} [DecidableEq V] (cells : Finset (Finset V)) :
    WeightedGraph.EdgeWeight (CellInc cells ⊕ V) ℚ where
  weight
    | .inl p, .inl q => if p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 then (1 : ℚ) / 3 else 0
    | .inl p, .inr v => if p.1.2 = v then 1 else 0
    | .inr v, .inl p => if p.1.2 = v then 1 else 0
    | .inr _, .inr _ => 0
  symm u v := by
    rcases u with p | u <;> rcases v with q | v
    · exact ite_eq_ite_of_iff
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩ _ _
    · rfl
    · rfl
    · rfl
  diag u := by rcases u with p | u <;> simp

private lemma reducedCellWeight_matchingGenFun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cells : Finset (Finset V))
    (hcells : G.IsTetracellularDecomposition cells) :
    (reducedCellWeight cells).matchingGenFun =
      (1 / 3 : ℚ) ^ #cells * (G.perfectMatchingCount : ℚ) := by
  have hind : ∀ S : Finset cells,
      (spiderStateWeight cells S).matchingGenFun =
        (1 / 3 : ℚ) ^ #S * (G.perfectMatchingCount : ℚ) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.card_empty, pow_zero, one_mul]
      exact spiderStateWeight_empty_matchingGenFun G cells hcells
    | insert T S hT ih =>
      rw [Finset.card_insert_of_notMem hT, pow_succ', mul_assoc,
        spiderStateWeight_insert_matchingGenFun cells hcells.2.1 S T hT, ih]
  have huniv := hind Finset.univ
  have hcard : #(Finset.univ : Finset cells) = #cells := by simp
  rw [hcard] at huniv
  let eUniv : SpiderVert cells Finset.univ ≃ CellInc cells ⊕ V :=
    { toFun := fun | .inl p => False.elim (p.2 (Finset.mem_univ p.1.1.1)) | .inr x => x
      invFun := fun x ↦ .inr x
      left_inv := fun x ↦ by
        rcases x with p | x
        · exact False.elim (p.2 (Finset.mem_univ p.1.1.1))
        · rfl
      right_inv := fun _ ↦ rfl }
  have hw : (spiderStateWeight cells Finset.univ).comap eUniv.symm =
      reducedCellWeight cells := by
    ext u v
    rcases u with p | u <;> rcases v with q | v
    · simp [WeightedGraph.EdgeWeight.comap_weight, eUniv, spiderStateWeight, reducedCellWeight]
    · rfl
    · rfl
    · rfl
  rwa [← WeightedGraph.EdgeWeight.matchingGenFun_congr eUniv (spiderStateWeight cells Finset.univ),
    hw] at huniv

private lemma card_cellInc {V : Type*} [Fintype V] [DecidableEq V] (cells : Finset (Finset V))
    (hcard : ∀ T ∈ cells, #T = 4) : Fintype.card (CellInc cells) = 4 * #cells := by
  let e : CellInc cells ≃ Σ T : cells, T.1 :=
    { toFun := fun ⟨⟨T, v⟩, hv⟩ ↦ ⟨T, ⟨v, hv⟩⟩
      invFun := fun ⟨T, ⟨v, hv⟩⟩ ↦ ⟨⟨T, v⟩, hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.sum_congr rfl (fun T _ ↦ hcard T.1 T.2), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma reducedCellWeight_evalSym2_ne_zero {V : Type*} [DecidableEq V]
    (cells : Finset (Finset V)) {e : Sym2 (CellInc cells ⊕ V)}
    (he : (reducedCellWeight cells).evalSym2 e ≠ 0) :
    (e ∈ Set.range (Sym2.map Sum.inl) ∧ (reducedCellWeight cells).evalSym2 e = (1 : ℚ) / 3) ∨
    ((∃ v : V, Sum.inr v ∈ e) ∧ (reducedCellWeight cells).evalSym2 e = 1) := by
  induction e using Sym2.ind with | _ u v =>
  rcases u with p | u <;> rcases v with q | v <;>
    dsimp only [WeightedGraph.EdgeWeight.evalSym2_mk, reducedCellWeight] at he ⊢
  · split_ifs at he with h
    · exact Or.inl ⟨⟨s(p, q), rfl⟩, ite_eq_left h⟩
    · exact False.elim (he rfl)
  · split_ifs at he with h
    · exact Or.inr ⟨⟨v, Sym2.mem_mk_right _ _⟩, ite_eq_left h⟩
    · exact False.elim (he rfl)
  · split_ifs at he with h
    · exact Or.inr ⟨⟨u, Sym2.mem_mk_left _ _⟩, ite_eq_left h⟩
    · exact False.elim (he rfl)
  · exact False.elim (he rfl)

private lemma starEdges_of_isValid {V : Type*} [Fintype V] [DecidableEq V]
    (cells : Finset (Finset V)) (μ : TauCeti.PerfectMatching (CellInc cells ⊕ V))
    (hμ : ∀ e ∈ μ.edgeFinset, (reducedCellWeight cells).evalSym2 e ≠ 0) :
    ∃ starEdges : Finset (Sym2 (CellInc cells ⊕ V)),
      starEdges ⊆ μ.edgeFinset ∧ #starEdges = Fintype.card V ∧
      (∀ e ∈ starEdges, (reducedCellWeight cells).evalSym2 e = 1) ∧
      (∀ e ∈ μ.edgeFinset, e ∉ starEdges →
        (reducedCellWeight cells).evalSym2 e = (1 : ℚ) / 3) := by
  classical
  let fStar : V → Sym2 (CellInc cells ⊕ V) := fun v ↦ s(.inr v, μ.val (.inr v))
  have hfStar_inj : Function.Injective fStar := by
    intro u v huv
    rcases hx : μ.val (.inr u) with p | u'
    · rcases Sym2.eq_iff.mp huv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Sum.inr.inj h1
      · rw [hx] at h2; exact False.elim (Sum.inl_ne_inr h2)
    · have heu := hμ _ (μ.self_mem_edgeFinset (.inr u))
      rw [WeightedGraph.EdgeWeight.evalSym2_mk, hx] at heu
      exact False.elim (heu rfl)
  let starEdges : Finset (Sym2 (CellInc cells ⊕ V)) := Finset.univ.image fStar
  refine ⟨starEdges, fun e he ↦ ?_, ?_, fun e he ↦ ?_, fun e he henot ↦ ?_⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact μ.self_mem_edgeFinset (.inr v)
  · rw [Finset.card_image_of_injective _ hfStar_inj, Finset.card_univ]
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    rcases reducedCellWeight_evalSym2_ne_zero cells
        (hμ _ (μ.self_mem_edgeFinset (.inr v))) with ⟨⟨e', he'⟩, _⟩ | ⟨_, hw1⟩
    · induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at he'
      rcases Sym2.eq_iff.mp he'.symm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact False.elim (Sum.inr_ne_inl h1)
    · exact hw1
  · rcases reducedCellWeight_evalSym2_ne_zero cells (hμ e he) with ⟨_, hw3⟩ | ⟨⟨v, hv⟩, _⟩
    · exact hw3
    · exfalso
      have hmem : s(.inr v, μ.val (.inr v)) ∈ μ.edgeFinset := μ.self_mem_edgeFinset (.inr v)
      have hveq : e = fStar v := by
        by_contra hne
        exact Finset.disjoint_left.mp (μ.pairwiseDisjoint_edgeFinset he hmem hne)
          (Sym2.mem_toFinset.mpr hv) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
      exact henot (hveq ▸ Finset.mem_image_of_mem fStar (Finset.mem_univ v))

/-- **Tetracellular Divisibility Theorem**: if `cells` is a tetracellular decomposition of a
finite simple graph `G` into `4`-cliques with `2 * #cells ≤ Fintype.card V`, then
`3 ^ ((Fintype.card V - 2 * #cells) / 2)` divides `G.perfectMatchingCount`. -/
theorem pow_three_dvd_perfectMatchingCount_of_tetracellular
    {V : Type*} [Fintype V] (G : SimpleGraph V) (cells : Finset (Finset V))
    (hcells : G.IsTetracellularDecomposition cells) (hle : 2 * #cells ≤ Fintype.card V) :
    3 ^ ((Fintype.card V - 2 * #cells) / 2) ∣ G.perfectMatchingCount := by
  classical
  let IsValid : TauCeti.PerfectMatching (CellInc cells ⊕ V) → Prop :=
    fun μ ↦ ∀ e ∈ μ.edgeFinset, (reducedCellWeight cells).evalSym2 e ≠ 0
  let M : ℕ := Fintype.card {μ : TauCeti.PerfectMatching (CellInc cells ⊕ V) // IsValid μ}
  have hgen : (reducedCellWeight cells).matchingGenFun =
      (M : ℚ) * (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2) := by
    rw [WeightedGraph.EdgeWeight.matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype IsValid]
    have hzero : ∑ μ : {μ : TauCeti.PerfectMatching (CellInc cells ⊕ V) // ¬ IsValid μ},
        (reducedCellWeight cells).matchingWeight μ.1 = 0 := by
      refine Fintype.sum_eq_zero _ fun ⟨μ, hnot⟩ ↦ ?_
      simp only [IsValid, not_forall, not_not] at hnot
      obtain ⟨e, heM, he0⟩ := hnot
      exact Finset.prod_eq_zero heM he0
    rw [hzero, add_zero]
    have hconst : ∀ μ : {μ : TauCeti.PerfectMatching (CellInc cells ⊕ V) // IsValid μ},
        (reducedCellWeight cells).matchingWeight μ.1 =
          (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2) := by
      rintro ⟨μ, hμ⟩
      obtain ⟨starEdges, hsub, hcard, hw1, hw3⟩ := starEdges_of_isValid cells μ hμ
      have htot : 2 * #μ.edgeFinset = 4 * #cells + Fintype.card V := by
        rw [μ.two_mul_card_edgeFinset, Fintype.card_sum, card_cellInc cells hcells.2.1]
      have hdiff : #(μ.edgeFinset \ starEdges) = (4 * #cells - Fintype.card V) / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]; omega
      rw [WeightedGraph.EdgeWeight.matchingWeight_def, ← Finset.prod_sdiff hsub,
        Finset.prod_congr rfl
          (fun e he ↦ hw3 e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2),
        Finset.prod_congr rfl hw1, Finset.prod_const, Finset.prod_const, one_pow, mul_one, hdiff]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]
  rw [reducedCellWeight_matchingGenFun G cells hcells] at hgen
  by_cases hM : M = 0
  · rw [hM, Nat.cast_zero, zero_mul, mul_eq_zero] at hgen
    rcases hgen with h3 | hcnt
    · norm_num at h3
    · have h0 : G.perfectMatchingCount = 0 := Nat.cast_injective hcnt
      rw [h0]; exact dvd_zero _
  · obtain ⟨⟨μ₀, hμ₀⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hM)
    obtain ⟨starEdges, hsub, hcard, _, _⟩ := starEdges_of_isValid cells μ₀ hμ₀
    have hstar_card : Fintype.card V ≤ #μ₀.edgeFinset :=
      hcard ▸ Finset.card_le_card hsub
    have htot : 2 * #μ₀.edgeFinset = 4 * #cells + Fintype.card V := by
      rw [μ₀.two_mul_card_edgeFinset, Fintype.card_sum, card_cellInc cells hcells.2.1]
    have hle4 : Fintype.card V ≤ 4 * #cells := by omega
    have hnat : (G.perfectMatchingCount : ℚ) =
        ((3 ^ ((Fintype.card V - 2 * #cells) / 2) * M : ℕ) : ℚ) := by
      have h3pow : (3 : ℚ) ^ #cells * (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2) =
          (3 : ℚ) ^ ((Fintype.card V - 2 * #cells) / 2) := by
        calc (3 : ℚ) ^ #cells * (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2)
            = (3 : ℚ) ^ ((Fintype.card V - 2 * #cells) / 2 +
                (4 * #cells - Fintype.card V) / 2) *
                (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2) := by
                congr 2; omega
          _ = (3 : ℚ) ^ ((Fintype.card V - 2 * #cells) / 2) *
                ((3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2) *
                  (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2)) := by
                rw [pow_add, mul_assoc]
          _ = (3 : ℚ) ^ ((Fintype.card V - 2 * #cells) / 2) := by
                rw [← mul_pow, mul_one_div_cancel (by norm_num), one_pow, mul_one]
      calc (G.perfectMatchingCount : ℚ)
          = (3 : ℚ) ^ #cells * ((1 / 3 : ℚ) ^ #cells * (G.perfectMatchingCount : ℚ)) := by
              rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, one_mul]
        _ = (3 : ℚ) ^ #cells * ((M : ℚ) * (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2)) := by
              rw [hgen]
        _ = ((3 : ℚ) ^ #cells * (1 / 3 : ℚ) ^ ((4 * #cells - Fintype.card V) / 2)) * (M : ℚ) := by
              ring
        _ = (3 : ℚ) ^ ((Fintype.card V - 2 * #cells) / 2) * (M : ℚ) := by rw [h3pow]
        _ = ((3 ^ ((Fintype.card V - 2 * #cells) / 2) * M : ℕ) : ℚ) := by push_cast; rfl
    exact ⟨M, Nat.cast_injective hnat⟩

end Tetracellular

section Witnesses

/-- Concrete evaluation witness: `K₄` with its single `4`-clique cell satisfies
`IsTetracellularDecomposition`, and `pow_three_dvd_perfectMatchingCount_of_tetracellular`
yields `3 ∣ (⊤ : SimpleGraph (Fin 4)).perfectMatchingCount`. -/
theorem pow_three_dvd_perfectMatchingCount_top_fin_four :
    3 ∣ (⊤ : SimpleGraph (Fin 4)).perfectMatchingCount := by
  have hcells : (⊤ : SimpleGraph (Fin 4)).IsTetracellularDecomposition {Finset.univ} := by
    refine ⟨fun T hT u _ v _ huv ↦ ?_, fun T hT ↦ ?_, fun u v _ ↦ ?_⟩
    · exact huv
    · rw [Finset.mem_singleton.mp hT]; rfl
    · exact ⟨Finset.univ, ⟨Finset.mem_singleton_self _, Finset.mem_univ u, Finset.mem_univ v⟩,
        fun T ⟨hT, _⟩ ↦ Finset.mem_singleton.mp hT⟩
  have hdvd := pow_three_dvd_perfectMatchingCount_of_tetracellular
    (⊤ : SimpleGraph (Fin 4)) {Finset.univ} hcells (by decide)
  simpa using hdvd

end Witnesses

end SimpleGraph
