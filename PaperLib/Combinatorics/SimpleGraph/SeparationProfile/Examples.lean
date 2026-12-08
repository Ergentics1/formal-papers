/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Profiles of Integer Lattices and Bounded-Degree Expanders

This module constructs and analyzes the two flagship families of bounded-degree graphs for the
combinatorial separation profile: integer lattice graphs `ℤ^k` (`PaperLib.SimpleGraph.intGridGraph`)
and `3`-regular expanders built via cycle replacement (`PaperLib.SimpleGraph.cycleReplacement`).

## Main declarations

- **Integer lattices**: `PaperLib.SimpleGraph.intGridGraph`, `intGridGraph_adj_iff`,
  `intGridGraph_adj_iff_sum_abs_eq_one`, `intGridGraph_connected`, `intGridGraph_degree`,
  `intGridGraph_isRegularOfDegree`, `intGridBox`, `intGridBoxHom`.
- **Loomis–Whitney & grid isoperimetry**: `PaperLib.SimpleGraph.coordDrop`,
  `loomis_whitney_succ`, `loomis_whitney`, `card_vertexBoundary_intGridBox_ge`,
  `vertexCheegerConstant_intGridBox_ge`, `cutNumber_intGridBox_ge`.
- **Grid separation profiles**: `PaperLib.SimpleGraph.cutNumber_subgraph_intGridGraph_le`,
  `separationProfile_intGridGraph_le`, `separationProfile_intGridGraph_ge`,
  `asympEquiv_separationProfile_intGridGraph_one`, `asympEquiv_separationProfile_intGridGraph`.
- **Cycle replacement & bounded-degree expanders**:
  `PaperLib.SimpleGraph.IsSpectralExpander.card_interedges_compl_ge`, `cycleReplacement`,
  `cycleReplacement_isRegularOfDegree`, `cycleReplacement_degree_le`,
  `vertexCheegerConstant_cycleReplacement_ge`, `sigma_degree`,
  `separationProfile_sigma_asympEquiv_id`, `separationProfile_sigma_asympEquiv_id_of_ratio`,
  `exists_boundedDegree_expander_family`, `exists_boundedDegree_linear_separationProfile`.
-/

public section

open Finset
open _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Integer Lattice Graphs `ℤ^k` and Finite Grid Boxes -/

section IntGrid

/-- The `k`-dimensional integer lattice graph `ℤ^k`: two vertices are adjacent iff they differ by
`±1` in a single coordinate and agree on all other coordinates. -/
def intGridGraph (k : ℕ) : SimpleGraph (Fin k → ℤ) where
  Adj x y := ∃ i : Fin k, |x i - y i| = 1 ∧ ∀ j : Fin k, j ≠ i → x j = y j
  symm := ⟨by
    rintro x y ⟨i, hi, hrest⟩
    exact ⟨i, by rw [abs_sub_comm]; exact hi, fun j hj ↦ (hrest j hj).symm⟩⟩
  loopless := ⟨by rintro x ⟨i, hi, _⟩; simp at hi⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.intGridGraph`. -/
theorem intGridGraph_adj_iff {k : ℕ} (x y : Fin k → ℤ) :
    (intGridGraph k).Adj x y ↔
      ∃ i : Fin k, |x i - y i| = 1 ∧ ∀ j : Fin k, j ≠ i → x j = y j := by
  rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.intGridGraph`. -/
instance instDecidableRelIntGridGraphAdj (k : ℕ) : DecidableRel (intGridGraph k).Adj :=
  fun x y ↦ decidable_of_iff _ (intGridGraph_adj_iff x y).symm

/-- Equivalent `ℓ¹`-distance characterization of adjacency in `intGridGraph`. -/
theorem intGridGraph_adj_iff_sum_abs_eq_one {k : ℕ} (x y : Fin k → ℤ) :
    (intGridGraph k).Adj x y ↔ ∑ i : Fin k, |x i - y i| = 1 := by
  constructor
  · rintro ⟨i, hi, hrest⟩
    rw [Finset.sum_eq_single i]
    · exact hi
    · intro j _ hji; rw [hrest j hji, sub_self, abs_zero]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · intro hsum
    have hex : ∃ i : Fin k, |x i - y i| ≠ 0 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ i : Fin k, |x i - y i| = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
      omega
    obtain ⟨i, hi_ne⟩ := hex
    have hi_pos : 1 ≤ |x i - y i| := by have := abs_nonneg (x i - y i); omega
    have hsplit : ∑ j : Fin k, |x j - y j| =
        |x i - y i| + ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)).symm
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrest_zero : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by omega
    refine ⟨i, by omega, fun j hji ↦ ?_⟩
    have hj0 : |x j - y j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hrest_zero j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj0)

/-- Explicit finite neighbor set of `x` in `PaperLib.SimpleGraph.intGridGraph k`. -/
def intGridNeighbors (k : ℕ) (x : Fin k → ℤ) : Finset (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin k × Bool)).image fun ib ↦
    Function.update x ib.1 (x ib.1 + if ib.2 then 1 else -1)

/-- Membership in `PaperLib.SimpleGraph.intGridNeighbors` matches adjacency in `intGridGraph`. -/
theorem mem_intGridNeighbors_iff {k : ℕ} (x y : Fin k → ℤ) :
    y ∈ intGridNeighbors k x ↔ (intGridGraph k).Adj x y := by
  constructor
  · intro hy
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, by cases b <;> simp, fun j hji ↦ (Function.update_of_ne hji _ x).symm⟩
  · rintro ⟨i, hi, hrest⟩
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hi
    refine Finset.mem_image.mpr ⟨(i, decide (x i - y i = -1)), Finset.mem_univ _, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; rcases hi with h1 | h1 <;> simp [h1] <;> omega
    · simp [Function.update_of_ne hj, hrest j hj]

/-- Every vertex of `PaperLib.SimpleGraph.intGridGraph k` has exactly `2 * k` neighbors. -/
@[simp]
theorem card_intGridNeighbors (k : ℕ) (x : Fin k → ℤ) :
    (intGridNeighbors k x).card = 2 * k := by
  have hinj : Function.Injective fun ib : Fin k × Bool ↦
      Function.update x ib.1 (x ib.1 + if ib.2 then 1 else -1) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    by_cases hi : i₁ = i₂
    · subst hi; have hev := congrFun h i₁; simp only [Function.update_self] at hev
      cases b₁ <;> cases b₂ <;> simp_all
    · have hev := congrFun h i₁
      simp only [Function.update_self, Function.update_of_ne hi] at hev; cases b₁ <;> simp at hev
  rw [intGridNeighbors, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Local finiteness of `PaperLib.SimpleGraph.intGridGraph k`. -/
instance instLocallyFiniteIntGridGraph (k : ℕ) : (intGridGraph k).LocallyFinite :=
  fun x ↦ Fintype.ofFinset (intGridNeighbors k x) (fun y ↦ mem_intGridNeighbors_iff x y)

/-- The neighbor finset of `x` in `intGridGraph k` equals `intGridNeighbors k x`. -/
@[simp]
theorem intGridGraph_neighborFinset_eq (k : ℕ) (x : Fin k → ℤ) :
    (intGridGraph k).neighborFinset x = intGridNeighbors k x := by
  ext y; rw [mem_neighborFinset, mem_intGridNeighbors_iff]

/-- Every vertex in `PaperLib.SimpleGraph.intGridGraph k` has degree `2 * k`. -/
@[simp]
theorem intGridGraph_degree (k : ℕ) (x : Fin k → ℤ) :
    (intGridGraph k).degree x = 2 * k := by
  rw [← card_neighborFinset_eq_degree, intGridGraph_neighborFinset_eq, card_intGridNeighbors]

/-- `PaperLib.SimpleGraph.intGridGraph k` is `2 * k`-regular. -/
theorem intGridGraph_isRegularOfDegree (k : ℕ) :
    (intGridGraph k).IsRegularOfDegree (2 * k) :=
  fun x ↦ intGridGraph_degree k x

/-- `PaperLib.SimpleGraph.intGridGraph k` is connected for every dimension `k : ℕ`. -/
theorem intGridGraph_connected (k : ℕ) : (intGridGraph k).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h : ∀ d : ℕ, ∀ x y : Fin k → ℤ, (∑ i : Fin k, (x i - y i).natAbs) = d →
      (intGridGraph k).Reachable x y from h _ x y rfl
  intro d; induction d with
  | zero =>
    intro x y hd
    rw [show x = y from funext fun i ↦ sub_eq_zero.mp (Int.natAbs_eq_zero.mp
      ((Finset.sum_eq_zero_iff.mp hd) i (Finset.mem_univ i)))]
  | succ d ih =>
    intro x y hd
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k, (x i - y i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, sub_self]; rfl
      omega
    obtain ⟨i, hi⟩ := hex
    let x' : Fin k → ℤ := Function.update x i (x i + if x i < y i then 1 else -1)
    have hadj : (intGridGraph k).Adj x x' :=
      ⟨i, by dsimp only [x']; rw [Function.update_self]; split_ifs <;> simp,
        fun j hj ↦ (Function.update_of_ne hj _ x).symm⟩
    have hi_drop : (x' i - y i).natAbs + 1 = (x i - y i).natAbs := by
      dsimp only [x']; rw [Function.update_self]; split_ifs <;> omega
    have hsum_drop : ∑ j : Fin k, (x' j - y j).natAbs = d := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ (x' j - y j).natAbs) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ (x j - y j).natAbs) (Finset.mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i, (x' j - y j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [show x' j = x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ x]
      omega
    exact hadj.reachable.trans (ih x' y hsum_drop)

/-- The finite `k`-dimensional grid box `{0, ..., m - 1}^k` as a simple graph on `Fin k → Fin m`,
induced from `PaperLib.SimpleGraph.intGridGraph k`. -/
def intGridBox (k m : ℕ) : SimpleGraph (Fin k → Fin m) :=
  (intGridGraph k).comap fun x i ↦ (x i : ℤ)

/-- Adjacency characterization for `PaperLib.SimpleGraph.intGridBox`. -/
theorem intGridBox_adj_iff {k m : ℕ} (x y : Fin k → Fin m) :
    (intGridBox k m).Adj x y ↔
      ∃ i : Fin k, |(x i : ℤ) - (y i : ℤ)| = 1 ∧ ∀ j : Fin k, j ≠ i → x j = y j := by
  simp only [intGridBox, comap_adj, intGridGraph_adj_iff]
  exact ⟨fun ⟨i, hi, hr⟩ ↦ ⟨i, hi, fun j hj ↦ Fin.ext (by exact_mod_cast hr j hj)⟩,
    fun ⟨i, hi, hr⟩ ↦ ⟨i, hi, fun j hj ↦ by rw [hr j hj]⟩⟩

/-- Canonical injective graph homomorphism embedding `intGridBox k m` into `intGridGraph k`. -/
def intGridBoxHom (k m : ℕ) : intGridBox k m →g intGridGraph k where
  toFun x i := (x i : ℤ)
  map_rel' h := h

/-- Coordinate action of `PaperLib.SimpleGraph.intGridBoxHom`. -/
@[simp]
theorem intGridBoxHom_apply (k m : ℕ) (x : Fin k → Fin m) (i : Fin k) :
    intGridBoxHom k m x i = (x i : ℤ) := by rfl

/-- `PaperLib.SimpleGraph.intGridBoxHom` is injective. -/
theorem intGridBoxHom_injective (k m : ℕ) : Function.Injective (intGridBoxHom k m) :=
  fun x y hxy ↦ funext fun i ↦ Fin.ext <| by
    have hi : ((x i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) := congrFun hxy i; exact_mod_cast hi

end IntGrid

/-! ### 2. Discrete Loomis–Whitney Inequality and Vertex Isoperimetry on Grid Boxes -/

section LoomisWhitney

/-- Coordinate projection dropping coordinate `i : Fin k` from a tuple `x : Fin k → α`. -/
def coordDrop {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) : {j : Fin k // j ≠ i} → α :=
  fun j ↦ x j.1

/-- Real power distributes over finite products of nonnegative reals. -/
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (y : ℝ) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Multi-factor Hölder inequality with equal exponents `n`, proved directly from weighted AM-GM. -/
private lemma sum_prod_rpow_inv_le {n : ℕ} (hn : 0 < n) {β : Type*} (T : Finset β)
    (a : Fin n → β → ℝ) (ha : ∀ j t, 0 ≤ a j t) :
    ∑ t ∈ T, ∏ j : Fin n, (a j t) ^ (1 / (n : ℝ)) ≤
      ∏ j : Fin n, (∑ t ∈ T, a j t) ^ (1 / (n : ℝ)) := by
  let A : Fin n → ℝ := fun j ↦ ∑ t ∈ T, a j t
  have hA_nn : ∀ j, 0 ≤ A j := fun j ↦ Finset.sum_nonneg fun t _ ↦ ha j t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
  by_cases hzero : ∃ j₀ : Fin n, A j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have ha0 : ∀ t ∈ T, a j₀ t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ ha j₀ t).mp hj₀
    rw [Finset.sum_eq_zero fun t ht ↦
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [ha0 t ht, Real.zero_rpow hexp_pos.ne']),
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        change (A j₀) ^ (1 / (n : ℝ)) = 0; rw [hj₀, Real.zero_rpow hexp_pos.ne'])]
  · push Not at hzero
    have hA_pos : ∀ j, 0 < A j := fun j ↦ lt_of_le_of_ne (hA_nn j) (Ne.symm (hzero j))
    have hprod_pos : 0 < ∏ j : Fin n, (A j) ^ (1 / (n : ℝ)) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hA_pos j) _
    have hw_sum : ∑ _j : Fin n, (1 / (n : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have hsum_norm : ∑ t ∈ T, ∏ j : Fin n, (a j t / A j) ^ (1 / (n : ℝ)) ≤ 1 := by
      calc ∑ t ∈ T, ∏ j : Fin n, (a j t / A j) ^ (1 / (n : ℝ))
          ≤ ∑ t ∈ T, ∑ j : Fin n, (1 / (n : ℝ)) * (a j t / A j) :=
            Finset.sum_le_sum fun t _ ↦ Real.geom_mean_le_arith_mean_weighted Finset.univ
              (fun _ ↦ 1 / (n : ℝ)) (fun j ↦ a j t / A j) (fun _ _ ↦ hexp_pos.le) hw_sum
              (fun j _ ↦ div_nonneg (ha j t) (hA_nn j))
        _ = ∑ j : Fin n, ∑ t ∈ T, (1 / (n : ℝ)) * (a j t / A j) := Finset.sum_comm
        _ = ∑ j : Fin n, (1 / (n : ℝ)) * (A j / A j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ _j : Fin n, (1 / (n : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [div_self (hA_pos j).ne', mul_one]
        _ = 1 := hw_sum
    have hmul := mul_le_mul_of_nonneg_right hsum_norm hprod_pos.le
    rw [one_mul, Finset.sum_mul] at hmul
    refine (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)).trans hmul
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.div_rpow (ha j t) (hA_nn j),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hA_pos j) _).ne']

/-- **Discrete Loomis–Whitney inequality** (indexed on `Fin (n + 1)` via `Fin.succAbove`):
for every `n ≥ 1` and finite subset `S ⊆ α^{n + 1}`,
`(#S)^n ≤ ∏ i : Fin (n + 1), #(S.image (· ∘ i.succAbove))`. -/
theorem loomis_whitney_succ {n : ℕ} (hn : 1 ≤ n) {α : Type*} [DecidableEq α]
    (S : Finset (Fin (n + 1) → α)) :
    S.card ^ n ≤ ∏ i : Fin (n + 1), (S.image fun x ↦ x ∘ i.succAbove).card := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, Fin.prod_univ_two]
    let f : (Fin 2 → α) → (Fin 1 → α) × (Fin 1 → α) :=
      fun x ↦ (x ∘ (0 : Fin 2).succAbove, x ∘ (1 : Fin 2).succAbove)
    have hf : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
      fin_cases i
      · simpa [f] using congrFun (congrArg Prod.snd hxy) 0
      · simpa [f] using congrFun (congrArg Prod.fst hxy) 0
    have hsub : S.image f ⊆
        (S.image fun x ↦ x ∘ (0 : Fin 2).succAbove) ×ˢ
          (S.image fun x ↦ x ∘ (1 : Fin 2).succAbove) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    calc S.card = (S.image f).card := (Finset.card_image_of_injective S hf).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ = _ := Finset.card_product _ _
  | succ n hn ih =>
    let T : Finset α := S.image fun x ↦ x 0
    let slice : α → Finset (Fin (n + 1) → α) :=
      fun t ↦ (S.filter fun x ↦ x 0 = t).image fun x ↦ x ∘ Fin.succ
    let P0 : Finset (Fin (n + 1) → α) := S.image fun x ↦ x ∘ (0 : Fin (n + 2)).succAbove
    let P : Fin (n + 1) → Finset (Fin (n + 1) → α) :=
      fun j ↦ S.image fun x ↦ x ∘ j.succ.succAbove
    have hslice_card : ∀ t : α, (slice t).card = (S.filter fun x ↦ x 0 = t).card := fun t ↦
      Finset.card_image_of_injOn fun x hx y hy hxy ↦ funext fun i ↦
        Fin.cases ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          (fun k ↦ congrFun hxy k) i
    have hsum_slice : ∑ t ∈ T, (slice t).card = S.card := by
      simp_rw [hslice_card]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (n + 2) → α ↦ x 0)
        fun x hx ↦ Finset.mem_image_of_mem _ hx).symm
    have hslice_le_P0 : ∀ t : α, (slice t).card ≤ P0.card := fun t ↦
      Finset.card_le_card fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, funext fun k ↦ by
          simp [Fin.succAbove_zero]⟩
    have hsum_proj : ∀ j : Fin (n + 1),
        ∑ t ∈ T, ((slice t).image fun y ↦ y ∘ j.succAbove).card = (P j).card := by
      intro j
      have h0_eq : ∀ x : Fin (n + 2) → α, (x ∘ j.succ.succAbove) 0 = x 0 := fun x ↦ by
        simp [Function.comp_apply]
      have hfib : ∀ t : α, ((slice t).image fun y ↦ y ∘ j.succAbove).card =
          ((P j).filter fun z ↦ z 0 = t).card := by
        intro t
        have himg : ((P j).filter fun z ↦ z 0 = t).image (fun z ↦ z ∘ Fin.succ) =
            (slice t).image fun y ↦ y ∘ j.succAbove := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, P, slice]
          constructor
          · rintro ⟨z, ⟨⟨x, hxS, rfl⟩, hz0⟩, rfl⟩
            exact ⟨x ∘ Fin.succ, ⟨x, ⟨hxS, by simpa [h0_eq] using hz0⟩, rfl⟩,
              funext fun k ↦ by simp [Function.comp_apply, Fin.succ_succAbove_succ]⟩
          · rintro ⟨y, ⟨x, ⟨hxS, hx0⟩, rfl⟩, rfl⟩
            exact ⟨x ∘ j.succ.succAbove, ⟨⟨x, hxS, rfl⟩, by rw [h0_eq, hx0]⟩,
              funext fun k ↦ by simp [Function.comp_apply, Fin.succ_succAbove_succ]⟩
        rw [← himg]
        exact Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ hEq ↦ funext fun i ↦
          Fin.cases ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
            (fun k ↦ congrFun hEq k) i
      simp_rw [hfib]
      refine (Finset.card_eq_sum_card_fiberwise (f := fun z : Fin (n + 1) → α ↦ z 0) ?_).symm
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      dsimp only
      rw [h0_eq]
      exact Finset.mem_image_of_mem _ hx
    let a : Fin (n + 1) → α → ℝ :=
      fun j t ↦ (((slice t).image fun y ↦ y ∘ j.succAbove).card : ℝ)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep_t : ∀ t ∈ T, ((slice t).card : ℝ) ≤
        (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
          ∏ j : Fin (n + 1), (a j t) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
      intro t _
      have hpow_nat : (slice t).card ^ (n + 1) ≤
          P0.card * ∏ j : Fin (n + 1), ((slice t).image fun y ↦ y ∘ j.succAbove).card := by
        rw [pow_succ']; exact Nat.mul_le_mul (hslice_le_P0 t) (ih (slice t))
      have hpow_real : ((slice t).card : ℝ) ^ (n + 1) ≤
          (P0.card : ℝ) * ∏ j : Fin (n + 1), a j t := by
        dsimp only [a]; exact_mod_cast hpow_nat
      have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hpow_real
        (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
      rw [← Real.rpow_natCast ((slice t).card : ℝ) (n + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hn1_pos.ne', Real.rpow_one,
        Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
        finset_prod_rpow Finset.univ (fun j ↦ a j t) (fun _ _ ↦ Nat.cast_nonneg _)] at hrpow
      exact hrpow
    have hS_real : (S.card : ℝ) ≤
        (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
          ∏ j : Fin (n + 1), ((P j).card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
      calc (S.card : ℝ) = ∑ t ∈ T, ((slice t).card : ℝ) := by exact_mod_cast hsum_slice.symm
        _ ≤ ∑ t ∈ T, (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
              ∏ j : Fin (n + 1), (a j t) ^ (1 / ((n + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep_t
        _ = (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ t ∈ T, ∏ j : Fin (n + 1), (a j t) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
              ∏ j : Fin (n + 1), (∑ t ∈ T, a j t) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_prod_rpow_inv_le (Nat.succ_pos n) T a fun _ _ ↦ Nat.cast_nonneg _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (P0.card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
              ∏ j : Fin (n + 1), ((P j).card : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            congr 1; dsimp only [a]; exact_mod_cast hsum_proj j
    have hpow_final : (S.card : ℝ) ^ (n + 1) ≤
        (P0.card : ℝ) * ∏ j : Fin (n + 1), ((P j).card : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS_real (n + 1)
      have hrpow_cancel : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = x :=
        fun x hx ↦ by
          rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hx, one_div_mul_cancel hn1_pos.ne',
            Real.rpow_one]
      rw [mul_pow, hrpow_cancel _ (Nat.cast_nonneg _), ← Finset.prod_pow] at h1
      exact h1.trans_eq (congrArg _ (Finset.prod_congr rfl fun _ _ ↦
        hrpow_cancel _ (Nat.cast_nonneg _)))
    have hnat_final : S.card ^ (n + 1) ≤ P0.card * ∏ j : Fin (n + 1), (P j).card := by
      exact_mod_cast hpow_final
    simpa only [Fin.prod_univ_succ, P0, P] using hnat_final

/-- **Discrete Loomis–Whitney inequality**: for every `k ≥ 2` and finite subset `S ⊆ α^k`,
`(#S)^(k - 1) ≤ ∏ i : Fin k, #(S.image (coordDrop i))`. -/
theorem loomis_whitney {k : ℕ} (hk : 2 ≤ k) {α : Type*} [DecidableEq α]
    (S : Finset (Fin k → α)) :
    S.card ^ (k - 1) ≤ ∏ i : Fin k, (S.image (coordDrop i)).card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hcard_eq : ∀ i : Fin (n + 1),
      (S.image fun x ↦ x ∘ i.succAbove).card = (S.image (coordDrop i)).card := by
    intro i
    let g : ({j : Fin (n + 1) // j ≠ i} → α) → (Fin n → α) :=
      fun y j ↦ y ⟨i.succAbove j, i.succAbove_ne j⟩
    have hg : Function.Injective g := fun y₁ y₂ h ↦ funext fun ⟨j, hj⟩ ↦ by
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hj
      have h' := congrFun h k'
      simpa [g, hk'] using h'
    have himg : (S.image (coordDrop i)).image g = S.image fun x ↦ x ∘ i.succAbove := by
      rw [Finset.image_image]; rfl
    rw [← himg, Finset.card_image_of_injective _ hg]
  simpa only [Nat.add_sub_cancel, hcard_eq] using loomis_whitney_succ (by omega : 1 ≤ n) S

/-- Along a 1D axis-parallel fiber of `intGridBox k m`, any pair of vertices `u ∈ A` and
`v ∉ A` is separated by at least one vertex of `vertexBoundary A`. -/
private lemma exists_vertexBoundary_on_fiber {k m : ℕ} (A : Finset (Fin k → Fin m)) (i : Fin k)
    {u v : Fin k → Fin m} (hu : u ∈ A) (hv : v ∉ A) (hdrop : coordDrop i u = coordDrop i v) :
    ∃ w ∈ vertexBoundary (intGridBox k m) A, coordDrop i w = coordDrop i u := by
  suffices h : ∀ d : ℕ, ∀ u v : Fin k → Fin m,
      u ∈ A → v ∉ A → coordDrop i u = coordDrop i v →
      ((u i : ℤ) - (v i : ℤ)).natAbs = d →
      ∃ w ∈ vertexBoundary (intGridBox k m) A, coordDrop i w = coordDrop i u from
    h _ u v hu hv hdrop rfl
  intro d
  induction d with
  | zero =>
    intro u v hu hv hdrop hd
    have huv : u = v := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact Fin.ext (by have := Int.natAbs_eq_zero.mp hd; omega)
      · exact congrFun hdrop ⟨j, hji⟩
    exact absurd (huv ▸ hu) hv
  | succ d ih =>
    intro u v hu hv hdrop hd
    let nextVal : ℕ := if (u i : ℕ) < (v i : ℕ) then (u i : ℕ) + 1 else (u i : ℕ) - 1
    have hnext_lt : nextVal < m := by
      dsimp only [nextVal]
      split_ifs with hlt
      · exact lt_of_le_of_lt (Nat.succ_le_of_lt hlt) (v i).2
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (u i).2
    let u' : Fin k → Fin m := Function.update u i ⟨nextVal, hnext_lt⟩
    have hu'i : (u' i : ℕ) = nextVal := by simp [u']
    have hadj : (intGridBox k m).Adj u u' := by
      rw [intGridBox_adj_iff]
      refine ⟨i, ?_, fun j hj ↦ (Function.update_of_ne hj _ u).symm⟩
      rw [hu'i]; dsimp only [nextVal]
      split_ifs with hlt
      · rw [Nat.cast_add, Nat.cast_one, show ((u i : ℕ) : ℤ) - (((u i : ℕ) : ℤ) + 1) = -1 by ring]
        norm_num
      · have hpos : 1 ≤ (u i : ℕ) := by omega
        rw [Nat.cast_sub hpos, Nat.cast_one,
          show ((u i : ℕ) : ℤ) - (((u i : ℕ) : ℤ) - 1) = 1 by ring]
        norm_num
    have hdrop' : coordDrop i u' = coordDrop i u :=
      funext fun ⟨j, hj⟩ ↦ Function.update_of_ne hj _ u
    by_cases hu' : u' ∈ A
    · have hd' : ((u' i : ℤ) - (v i : ℤ)).natAbs = d := by
        rw [hu'i]; dsimp only [nextVal]; split_ifs with hlt <;> omega
      obtain ⟨w, hwB, hwdrop⟩ := ih u' v hu' hv (hdrop'.trans hdrop) hd'
      exact ⟨w, hwB, hwdrop.trans hdrop'⟩
    · exact ⟨u', mem_vertexBoundary_iff.mpr ⟨hu', u, hu, hadj⟩, hdrop'⟩

/-- **Discrete vertex isoperimetric inequality on `intGridBox k m`** (deduced from Loomis–Whitney):
for every `k ≥ 2`, `m ≥ 1`, and `A ⊆ (Fin k → Fin m)` with `2 * #A ≤ m^k`,
`|∂ A| ≥ (1 / (4 * k)) * |A|^{1 - 1/k}`. -/
theorem card_vertexBoundary_intGridBox_ge {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {A : Finset (Fin k → Fin m)} (hA : 2 * A.card ≤ m ^ k) :
    (1 / (4 * (k : ℝ))) * (A.card : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
      ((vertexBoundary (intGridBox k m) A).card : ℝ) := by
  classical
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, Real.zero_rpow hθ_pos.ne', mul_zero]; positivity
  · let S : Finset (Fin k → Fin m) := vertexBoundary (intGridBox k m) A
    let C : Finset (Fin k → Fin m) := (A ∪ S)ᶜ
    have hcard_total : A.card + S.card + C.card = m ^ k := by
      have h1 := Finset.card_add_card_compl (A ∪ S)
      rwa [Finset.card_union_of_disjoint (disjoint_vertexBoundary (intGridBox k m) A),
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    have hcard_drop : ∀ i : Fin k, Fintype.card ({j : Fin k // j ≠ i} → Fin m) = m ^ (k - 1) :=
      fun i ↦ by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
    have hcoord_bound : ∀ i : Fin k, ((A.image (coordDrop i)).card : ℝ) +
        ((C.image (coordDrop i)).card : ℝ) - (m : ℝ) ^ (k - 1) ≤ (S.card : ℝ) := fun i ↦ by
      have hinter_sub : (A.image (coordDrop i)) ∩ (C.image (coordDrop i)) ⊆
          S.image (coordDrop i) := fun y hy ↦ by
        rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hy
        obtain ⟨⟨u, huA, rfl⟩, ⟨v, hvC, hvu⟩⟩ := hy
        obtain ⟨w, hwS, hwdrop⟩ := exists_vertexBoundary_on_fiber A i huA
          (fun h ↦ (Finset.mem_compl.mp hvC) (Finset.mem_union_left S h)) hvu.symm
        exact Finset.mem_image.mpr ⟨w, hwS, hwdrop⟩
      have hunion_le : ((A.image (coordDrop i)) ∪ (C.image (coordDrop i))).card ≤ m ^ (k - 1) :=
        (Finset.card_le_univ _).trans_eq (hcard_drop i)
      have hinc := Finset.card_union_add_card_inter (A.image (coordDrop i)) (C.image (coordDrop i))
      have hinter_le_S : ((A.image (coordDrop i)) ∩ (C.image (coordDrop i))).card ≤ S.card :=
        (Finset.card_le_card hinter_sub).trans Finset.card_image_le
      have hreal : ((A.image (coordDrop i)).card : ℝ) + ((C.image (coordDrop i)).card : ℝ) ≤
          (m : ℝ) ^ (k - 1) + (S.card : ℝ) := by
        exact_mod_cast (by omega : _ ≤ m ^ (k - 1) + S.card)
      linarith
    have hmean_ge : ∀ X : Finset (Fin k → Fin m),
        ((X.card : ℝ) / (m : ℝ) ^ k) ^ (1 - 1 / (k : ℝ)) ≤
          (1 / (k : ℝ)) * ∑ i : Fin k, ((X.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1) := by
      intro X
      let p : Fin k → ℝ := fun i ↦ ((X.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)
      have hamgm : ∏ i : Fin k, (p i) ^ (1 / (k : ℝ)) ≤ (1 / (k : ℝ)) * ∑ i : Fin k, p i := by
        rw [Finset.mul_sum]
        exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (k : ℝ)) p
          (fun _ _ ↦ by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
          (fun _ _ ↦ by positivity)
      refine le_trans ?_ hamgm
      rw [← finset_prod_rpow Finset.univ p (fun _ _ ↦ by positivity)]
      have hlw_real : (X.card : ℝ) ^ (k - 1) ≤ ∏ i : Fin k, ((X.image (coordDrop i)).card : ℝ) := by
        exact_mod_cast loomis_whitney hk X
      have hdiv_ge : ((X.card : ℝ) / (m : ℝ) ^ k) ^ (k - 1) ≤ ∏ i : Fin k, p i := by
        rw [show ∏ i : Fin k, p i = (∏ i : Fin k, ((X.image (coordDrop i)).card : ℝ)) /
            ((m : ℝ) ^ (k - 1)) ^ k by
          simp only [p, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin], ← pow_mul, mul_comm (k - 1) k, pow_mul, div_pow]
        exact div_le_div_of_nonneg_right hlw_real (by positivity)
      have hrpow := Real.rpow_le_rpow (by positivity) hdiv_ge
        (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rwa [← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul (by positivity),
        show ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 - 1 / (k : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp] at hrpow
    let a : ℝ := (A.card : ℝ) / (m : ℝ) ^ k
    let s : ℝ := (S.card : ℝ) / (m : ℝ) ^ k
    let c : ℝ := (C.card : ℝ) / (m : ℝ) ^ k
    have ha_nn : 0 ≤ a := by positivity
    have hs_nn : 0 ≤ s := by positivity
    have hc_nn : 0 ≤ c := by positivity
    have hac_sum : a + s + c = 1 := by
      dsimp only [a, s, c]
      have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
      have htot_r : (A.card : ℝ) + (S.card : ℝ) + (C.card : ℝ) = (m : ℝ) ^ k := by
        exact_mod_cast hcard_total
      field_simp [hmk_pos.ne']; linarith
    have hc_rpow : c ≤ c ^ (1 - 1 / (k : ℝ)) := by
      have h1 : c ^ (1 : ℝ) ≤ c ^ (1 - 1 / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge' hc_nn (by linarith) hθ_pos.le
          (sub_le_self 1 (by positivity))
      simpa using h1
    have havg : a ^ (1 - 1 / (k : ℝ)) + c ^ (1 - 1 / (k : ℝ)) - 1 ≤
        (S.card : ℝ) / (m : ℝ) ^ (k - 1) := by
      have hmk1_pos : (0 : ℝ) < (m : ℝ) ^ (k - 1) := by positivity
      have hsum_le : (∑ i : Fin k, ((A.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) +
          (∑ i : Fin k, ((C.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) - (k : ℝ) ≤
          (k : ℝ) * ((S.card : ℝ) / (m : ℝ) ^ (k - 1)) := by
        have hs : ∑ i : Fin k, (((A.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1) +
            ((C.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1) - 1) ≤
            ∑ _i : Fin k, (S.card : ℝ) / (m : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [le_div_iff₀ hmk1_pos]
            have hci := hcoord_bound i
            have hlin : (((A.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1) +
                ((C.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1) - 1) * (m : ℝ) ^ (k - 1) =
                ((A.image (coordDrop i)).card : ℝ) + ((C.image (coordDrop i)).card : ℝ) -
                  (m : ℝ) ^ (k - 1) := by field_simp [hmk1_pos.ne']
            linarith
        simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hs
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      have hA_mean := hmean_ge A; have hC_mean := hmean_ge C
      have hsimp : (1 / (k : ℝ)) * ((k : ℝ) * ((S.card : ℝ) / (m : ℝ) ^ (k - 1))) =
          (S.card : ℝ) / (m : ℝ) ^ (k - 1) := by field_simp [hk_pos.ne']
      have hsimp2 : (1 / (k : ℝ)) *
          ((∑ i : Fin k, ((A.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) +
            (∑ i : Fin k, ((C.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) - (k : ℝ)) =
          (1 / (k : ℝ)) * (∑ i : Fin k, ((A.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) +
            (1 / (k : ℝ)) * (∑ i : Fin k, ((C.image (coordDrop i)).card : ℝ) / (m : ℝ) ^ (k - 1)) -
            1 := by field_simp [hk_pos.ne']
      linarith
    have hs_le : s ≤ (S.card : ℝ) / (m : ℝ) ^ (k - 1) := by
      dsimp only [s]
      rw [show (m : ℝ) ^ k = (m : ℝ) ^ (k - 1) * (m : ℝ) by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm))
    have ha_le_half : a ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ k)]
      have hA_r : 2 * (A.card : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast hA
      linarith
    have hhalf_rpow : (1 / 2 : ℝ) ^ (1 / (k : ℝ)) ≤ 1 - 1 / (2 * (k : ℝ)) := by
      have hinv_le1 : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ k := by
        have h1 := one_add_mul_le_pow (a := -(1 / (2 * (k : ℝ)))) (by linarith) k
        rw [show 1 + (k : ℝ) * -(1 / (2 * (k : ℝ))) = 1 / 2 by field_simp [hk_pos.ne']; ring,
          show 1 + -(1 / (2 * (k : ℝ))) = 1 - 1 / (2 * (k : ℝ)) by ring] at h1
        exact h1
      have hr := Real.rpow_le_rpow (by norm_num) hbern (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hr
    have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)) (by positivity)
    have ha_diff : (1 / (2 * (k : ℝ))) * a ^ (1 - 1 / (k : ℝ)) ≤ a ^ (1 - 1 / (k : ℝ)) - a := by
      have h1 := (Real.rpow_le_rpow ha_nn ha_le_half (by positivity)).trans hhalf_rpow
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha_nn (1 - 1 / (k : ℝ)))
      rw [← show a = a ^ (1 / (k : ℝ)) * a ^ (1 - 1 / (k : ℝ)) by
        rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]] at h2
      linarith
    have hS_div : (1 / (4 * (k : ℝ))) * a ^ (1 - 1 / (k : ℝ)) ≤
        (S.card : ℝ) / (m : ℝ) ^ (k - 1) := by
      rw [show 1 / (4 * (k : ℝ)) = (1 / (2 * (k : ℝ))) / 2 by ring]; linarith
    have hmul_mk1 := mul_le_mul_of_nonneg_right hS_div (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (k - 1))
    rw [div_mul_cancel₀ _ (by positivity : (m : ℝ) ^ (k - 1) ≠ 0)] at hmul_mk1
    have hscale : a ^ (1 - 1 / (k : ℝ)) * (m : ℝ) ^ (k - 1) = (A.card : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      dsimp only [a]
      rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast (m : ℝ) k,
        ← Real.rpow_mul hm_pos.le, show (k : ℝ) * (1 - 1 / (k : ℝ)) = ((k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp [hk_pos.ne'],
        Real.rpow_natCast, div_mul_cancel₀ _ (by positivity)]
    rwa [mul_assoc, hscale] at hmul_mk1

/-- Lower bound on the vertex Cheeger constant of the `k`-dimensional grid box `intGridBox k m`
for `k ≥ 2` and `m ≥ 2`. -/
theorem vertexCheegerConstant_intGridBox_ge {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    1 / (4 * (k : ℝ) * (m : ℝ)) ≤ vertexCheegerConstant (intGridBox k m) := by
  have hcardV : Fintype.card (Fin k → Fin m) = m ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : 2 ≤ Fintype.card (Fin k → Fin m) := by
    rw [hcardV]
    exact hm.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega : 1 ≤ k))
  refine le_vertexCheegerConstant_of_forall h2 fun A hA_ne hA_half ↦ ?_
  have hiso := card_vertexBoundary_intGridBox_ge hk (by omega : 1 ≤ m) (hcardV ▸ hA_half)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [le_div_iff₀ hA_pos]
  have hA_le_mk : (A.card : ℝ) ≤ (m : ℝ) ^ k := by
    rw [hcardV] at hA_half; exact_mod_cast (by omega : A.card ≤ m ^ k)
  have hA_rpow : (A.card : ℝ) ^ (1 / (k : ℝ)) ≤ (m : ℝ) := by
    have h1 := Real.rpow_le_rpow hA_pos.le hA_le_mk (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rwa [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul hm_pos.le,
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
  have hA_split : (A.card : ℝ) =
      (A.card : ℝ) ^ (1 / (k : ℝ)) * (A.card : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [← Real.rpow_add hA_pos, add_sub_cancel, Real.rpow_one]
  have hcoeff : 1 / (4 * (k : ℝ) * (m : ℝ)) * (m : ℝ) = 1 / (4 * (k : ℝ)) := by
    field_simp [hk_pos.ne', hm_pos.ne']
  refine le_trans ?_ hiso
  calc (1 / (4 * (k : ℝ) * (m : ℝ))) * (A.card : ℝ)
      = (1 / (4 * (k : ℝ) * (m : ℝ))) *
          ((A.card : ℝ) ^ (1 / (k : ℝ)) * (A.card : ℝ) ^ (1 - 1 / (k : ℝ))) := by
        conv_lhs => rw [hA_split]
    _ ≤ (1 / (4 * (k : ℝ) * (m : ℝ))) * ((m : ℝ) * (A.card : ℝ) ^ (1 - 1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hA_rpow (Real.rpow_nonneg hA_pos.le _)) (by positivity)
    _ = (1 / (4 * (k : ℝ))) * (A.card : ℝ) ^ (1 - 1 / (k : ℝ)) := by rw [← mul_assoc, hcoeff]

/-- Lower bound on the cut number of `intGridBox k m`: for `k ≥ 2` and `m ≥ 2`,
`cutNumber (intGridBox k m) ≥ (1 / (16 * k)) * m^(k - 1)`. -/
theorem cutNumber_intGridBox_ge {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (1 / (16 * (k : ℝ))) * (m : ℝ) ^ (k - 1) ≤ (cutNumber (intGridBox k m) : ℝ) := by
  have hcardV : Fintype.card (Fin k → Fin m) = m ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : 2 ≤ Fintype.card (Fin k → Fin m) := by
    rw [hcardV]
    exact hm.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega : 1 ≤ k))
  have hcut := cutNumber_ge_of_vertexCheegerConstant (intGridBox k m) h2 (by positivity)
    (vertexCheegerConstant_intGridBox_ge hk hm)
  rw [hcardV] at hcut
  have hmin : min (1 / 3 : ℝ) ((1 / (4 * (k : ℝ) * (m : ℝ))) / 4) =
      1 / (16 * (k : ℝ) * (m : ℝ)) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [show (1 / (4 * (k : ℝ) * (m : ℝ))) / 4 = 1 / (16 * (k : ℝ) * (m : ℝ)) by ring,
      min_eq_right (one_div_le_one_div_of_le (by norm_num) (by nlinarith))]
  rw [hmin, show ((m ^ k : ℕ) : ℝ) = (m : ℝ) ^ (k - 1) * (m : ℝ) by
    rw [Nat.cast_pow]; conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]] at hcut
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rwa [show 1 / (16 * (k : ℝ) * (m : ℝ)) * ((m : ℝ) ^ (k - 1) * (m : ℝ)) =
      (1 / (16 * (k : ℝ))) * (m : ℝ) ^ (k - 1) by field_simp [hk_ne, hm_ne]] at hcut

end LoomisWhitney

/-! ### 3. Separation Profile of Integer Lattices `ℤ^k` -/

section GridSeparationProfile

/-- Every finite subgraph `H` of `intGridGraph k` (`k ≥ 1`) has cut number at most
`4 * k * |V(H)|^{1 - 1/k}`. -/
theorem cutNumber_subgraph_intGridGraph_le {k : ℕ} (hk : 1 ≤ k)
    (H : (intGridGraph k).Subgraph) [Fintype H.verts] :
    (cutNumber H.coe : ℝ) ≤ 4 * (k : ℝ) * (Fintype.card H.verts : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  classical
  set n : ℕ := Fintype.card H.verts
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hn0 : n = 0
  · have hcut0 : cutNumber H.coe = 0 := by have := cutNumber_le_card H.coe; omega
    rw [hcut0, Nat.cast_zero]; positivity
  · by_cases hsmall : n < 2 ^ k
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn_rpow : (n : ℝ) ^ (1 / (k : ℝ)) ≤ 2 := by
        have h1 := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hsmall.le : (n : ℝ) ≤ (2 : ℝ) ^ k)
          (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rwa [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
      have hcut_le : (cutNumber H.coe : ℝ) ≤ (n : ℝ) := by exact_mod_cast cutNumber_le_card H.coe
      have hn_split : (n : ℝ) = (n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hnn : 0 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg hn_pos.le _
      calc (cutNumber H.coe : ℝ) ≤ (n : ℝ) := hcut_le
        _ = (n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := hn_split
        _ ≤ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hn_rpow hnn
        _ ≤ 4 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by nlinarith
    · have hn_ge : 2 ^ k ≤ n := not_lt.mp hsmall
      have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
      have hn2 : 2 ≤ n := h2k.trans hn_ge
      let cands : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ 2 * m ^ k ≤ n
      have h1_mem : 1 ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩
      let L : ℕ := cands.max' ⟨1, h1_mem⟩
      have hL_ge1 : 1 ≤ L := Finset.le_max' cands 1 h1_mem
      have hL_pow : 2 * L ^ k ≤ n := (Finset.mem_filter.mp (Finset.max'_mem cands ⟨1, h1_mem⟩)).2
      have hL_pos : 0 < L := by omega
      have hL_lt_n : L < n := by have := le_self_pow₀ hL_ge1 (by omega : k ≠ 0); omega
      have hL_succ : n < 2 * (L + 1) ^ k := by
        by_contra hle; push Not at hle
        have := Finset.le_max' cands (L + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
        omega
      let W : (Fin k → Fin L) → Finset H.verts := fun a ↦
        Finset.univ.filter fun v : H.verts ↦ ∃ i : Fin k, v.1 i % (L : ℤ) = (a i : ℤ)
      have hsum_W : ∑ a : Fin k → Fin L, (W a).card ≤ k * L ^ (k - 1) * n := by
        rw [show ∑ a : Fin k → Fin L, (W a).card = ∑ v : H.verts, (Finset.univ.filter fun
            a : Fin k → Fin L ↦ ∃ i : Fin k, v.1 i % (L : ℤ) = (a i : ℤ)).card by
          simp_rw [W, Finset.card_filter]; exact Finset.sum_comm]
        have hv_le : ∀ v : H.verts, (Finset.univ.filter fun a : Fin k → Fin L ↦
              ∃ i : Fin k, v.1 i % (L : ℤ) = (a i : ℤ)).card ≤ k * L ^ (k - 1) := fun v ↦ by
          let F : Fin k → Finset (Fin k → Fin L) := fun i ↦
            Finset.univ.filter fun a : Fin k → Fin L ↦ v.1 i % (L : ℤ) = (a i : ℤ)
          have hsub : (Finset.univ.filter fun a : Fin k → Fin L ↦
              ∃ i : Fin k, v.1 i % (L : ℤ) = (a i : ℤ)) ⊆ Finset.univ.biUnion F := fun a ha ↦ by
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi⟩⟩
          have hFi : ∀ i : Fin k, (F i).card ≤ L ^ (k - 1) := fun i ↦ by
            have hinj : Set.InjOn (coordDrop i) (F i : Set (Fin k → Fin L)) :=
              fun a ha b hb hab ↦ funext fun j ↦ by
                by_cases hji : j = i
                · subst hji
                  exact Fin.ext (by
                    have : (a j : ℤ) = (b j : ℤ) :=
                      (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
                    exact_mod_cast this)
                · exact congrFun hab ⟨j, hji⟩
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_univ _).trans_eq (by
              rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
                Fintype.card_subtype_eq, Fintype.card_fin])
          calc _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
            _ ≤ ∑ i : Fin k, (F i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin k, L ^ (k - 1) := Finset.sum_le_sum fun i _ ↦ hFi i
            _ = k * L ^ (k - 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (Finset.sum_le_sum fun v _ ↦ hv_le v).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring)
      obtain ⟨a, -, ha_min⟩ := Finset.exists_min_image Finset.univ (fun a ↦ (W a).card)
        ⟨fun _ ↦ ⟨0, hL_pos⟩, Finset.mem_univ _⟩
      have hL_Wa : L * (W a).card ≤ k * n := by
        have hconst : ∑ _b : Fin k → Fin L, (W a).card = L ^ k * (W a).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
        have hLk : L ^ k * (W a).card ≤ k * L ^ (k - 1) * n :=
          hconst ▸ (Finset.sum_le_sum fun b _ ↦ ha_min b (Finset.mem_univ b)).trans hsum_W
        have hpow_split : L ^ k = L ^ (k - 1) * L := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        exact Nat.le_of_mul_le_mul_left (by rw [hpow_split] at hLk; nlinarith) (Nat.pow_pos hL_pos)
      have hcut_Wa : IsCutSet H.coe (W a) := by
        rw [isCutSet_iff]
        intro c
        obtain ⟨⟨v₀, hv₀⟩, hv₀_mem⟩ := c.exists_rep
        let cell : (Fin k → ℤ) → (Fin k → ℤ) := fun x i ↦ (x i - (a i : ℤ)) / (L : ℤ)
        have hLz : (0 : ℤ) < (L : ℤ) := by omega
        have hmod_ne : ∀ (z : H.verts) (j : Fin k), z ∉ W a →
            (z.1 j - (a j : ℤ)) % (L : ℤ) ≠ 0 := fun z j hz h0 ↦ hz <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, j, by
            have hdvd : (L : ℤ) ∣ z.1 j - (a j : ℤ) := Int.dvd_of_emod_eq_zero h0
            have hmeq : z.1 j % (L : ℤ) = (a j : ℤ) % (L : ℤ) :=
              Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa using hdvd.neg_right))
            rwa [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (a j).2)] at hmeq⟩
        have hcell_adj : ∀ {x y : H.verts}, x ∉ W a → y ∉ W a → H.coe.Adj x y →
            cell x.1 = cell y.1 := by
          intro x y hx hy hadj
          obtain ⟨i, hi, hrest⟩ := (intGridGraph_adj_iff x.1 y.1).mp (H.adj_sub hadj)
          funext j
          by_cases hji : j = i
          · subst hji
            have hx_mod := hmod_ne x j hx; have hy_mod := hmod_ne y j hy
            have h1 := Int.mul_ediv_add_emod (x.1 j - (a j : ℤ)) (L : ℤ)
            have h2 := Int.mul_ediv_add_emod (y.1 j - (a j : ℤ)) (L : ℤ)
            have hrx1 : 1 ≤ (x.1 j - (a j : ℤ)) % (L : ℤ) := by
              have := Int.emod_nonneg (x.1 j - (a j : ℤ)) hLz.ne'; omega
            have hrx2 := Int.emod_lt_of_pos (x.1 j - (a j : ℤ)) hLz
            have hry1 : 1 ≤ (y.1 j - (a j : ℤ)) % (L : ℤ) := by
              have := Int.emod_nonneg (y.1 j - (a j : ℤ)) hLz.ne'; omega
            have hry2 := Int.emod_lt_of_pos (y.1 j - (a j : ℤ)) hLz
            rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hi
            dsimp only [cell]
            rcases hi with hdiff | hdiff <;> nlinarith
          · dsimp only [cell]; rw [hrest j hji]
        have hcell_eq : ∀ z ∈ c.supp, cell z.1.1 = cell v₀.1 := fun z hz ↦ by
          obtain ⟨w⟩ := c.reachable_of_mem_supp hv₀_mem hz
          have hwalk : ∀ {p q : {v : H.verts | v ∉ W a}},
              (H.coe.induce {v : H.verts | v ∉ W a}).Walk p q → cell p.1.1 = cell q.1.1 := by
            intro p q path
            induction path with
            | nil => rfl
            | @cons p₁ p₂ _ hadj _ ih => exact (hcell_adj p₁.2 p₂.2 hadj).trans ih
          exact (hwalk w).symm
        let f : c.supp → (Fin k → Fin L) := fun z i ↦
          ⟨((z.1.1.1 i - (a i : ℤ)) % (L : ℤ)).toNat, by
            have := Int.emod_nonneg (z.1.1.1 i - (a i : ℤ)) hLz.ne'
            have := Int.emod_lt_of_pos (z.1.1.1 i - (a i : ℤ)) hLz; omega⟩
        have hf_inj : Function.Injective f := fun z₁ z₂ hfz ↦ by
          have hceq := (hcell_eq z₁.1 z₁.2).trans (hcell_eq z₂.1 z₂.2).symm
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i
          have hq := congrFun hceq i
          have hmod_nat := congrArg Fin.val (congrFun hfz i)
          dsimp only [f, cell] at hq hmod_nat
          have hr1 := Int.emod_nonneg (z₁.1.1.1 i - (a i : ℤ)) hLz.ne'
          have hr2 := Int.emod_nonneg (z₂.1.1.1 i - (a i : ℤ)) hLz.ne'
          have hmod : (z₁.1.1.1 i - (a i : ℤ)) % (L : ℤ) = (z₂.1.1.1 i - (a i : ℤ)) % (L : ℤ) := by
            omega
          have hd1 := Int.mul_ediv_add_emod (z₁.1.1.1 i - (a i : ℤ)) (L : ℤ)
          have hd2 := Int.mul_ediv_add_emod (z₂.1.1.1 i - (a i : ℤ)) (L : ℤ)
          rw [hq, hmod] at hd1; linarith
        have hcard_c : Nat.card c.supp ≤ L ^ k :=
          (Nat.card_le_card_of_injective f hf_inj).trans_eq (by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
        omega
      have hn_le_4Lk : (n : ℝ) ≤ (4 * (L : ℝ)) ^ k := by
        have h2 : (L + 1) ^ k ≤ (2 * L) ^ k := Nat.pow_le_pow_left (by omega) k
        have h3 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
        have h4 : 2 * (2 * L) ^ k ≤ 2 ^ k * (2 * L) ^ k := Nat.mul_le_mul_right _ h3
        have h5 : 2 ^ k * (2 * L) ^ k = (4 * L) ^ k := by rw [← mul_pow]; ring_nf
        exact_mod_cast (by omega : n ≤ (4 * L) ^ k)
      have hn_rpow_le : (n : ℝ) ^ (1 / (k : ℝ)) ≤ 4 * (L : ℝ) := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_4Lk
          (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rwa [← Real.rpow_natCast (4 * (L : ℝ)) k, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
      have hWa_real : ((W a).card : ℝ) ≤ (k : ℝ) * (n : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hL_pos), mul_comm]; exact_mod_cast hL_Wa
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (cutNumber H.coe : ℝ) ≤ ((W a).card : ℝ) :=
            by exact_mod_cast cutNumber_le_of_isCutSet hcut_Wa
        _ ≤ (k : ℝ) * (n : ℝ) / (L : ℝ) := hWa_real
        _ ≤ (k : ℝ) * (n : ℝ) / ((n : ℝ) ^ (1 / (k : ℝ)) / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = 4 * (k : ℝ) * ((n : ℝ) / (n : ℝ) ^ (1 / (k : ℝ))) := by ring
        _ = 4 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            congr 1; rw [Real.rpow_sub hn_pos, Real.rpow_one]

/-- Upper bound on the separation profile of `intGridGraph k`: for every `k ≥ 1` and `r ≥ 0`,
`separationProfile (intGridGraph k) r ≤ 4 * k * r^{1 - 1/k}`. -/
theorem separationProfile_intGridGraph_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    separationProfile (intGridGraph k) r ≤ 4 * (k : ℝ) * r ^ (1 - 1 / (k : ℝ)) := by
  by_cases hr1 : r < 1
  · rw [separationProfile_of_lt_one _ hr1]; positivity
  · obtain ⟨H, _, hcard, hcut⟩ :=
      exists_subgraph_cutNumber_eq_separationProfile (intGridGraph k) (not_lt.mp hr1)
    rw [← hcut]
    have hexp_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hk
      linarith
    exact (cutNumber_subgraph_intGridGraph_le hk H).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn)
        (by positivity))

/-- Lower bound on the separation profile of `intGridGraph k` for `k ≥ 2` and `r ≥ 2^k`. -/
theorem separationProfile_intGridGraph_ge {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : (2 : ℝ) ^ k ≤ r) :
    (1 / (16 * (k : ℝ) * (2 : ℝ) ^ (k - 1))) * r ^ (1 - 1 / (k : ℝ)) ≤
      separationProfile (intGridGraph k) r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let m : ℕ := Nat.floor (r ^ (1 / (k : ℝ)))
  have hm2 : 2 ≤ m := Nat.le_floor <| by
    have h1 := Real.rpow_le_rpow (by positivity) hr (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rwa [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
  have hmk_le : (Fintype.card (Fin k → Fin m) : ℝ) ≤ r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hfl : (m : ℝ) ≤ r ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hfl k).trans_eq
      (by rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one])
  have h2m_ge : r ^ (1 / (k : ℝ)) ≤ 2 * (m : ℝ) := by
    have := Nat.lt_floor_add_one (r ^ (1 / (k : ℝ)))
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hm_pow_ge : r ^ (1 - 1 / (k : ℝ)) / (2 : ℝ) ^ (k - 1) ≤ (m : ℝ) ^ (k - 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) h2m_ge (k - 1)
    rw [show (r ^ (1 / (k : ℝ))) ^ (k - 1) = r ^ (1 - 1 / (k : ℝ)) by
      rw [← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul hr_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp [hk_pos.ne'],
      mul_pow] at h1
    exact (div_le_iff₀' (by positivity)).mpr h1
  calc (1 / (16 * (k : ℝ) * (2 : ℝ) ^ (k - 1))) * r ^ (1 - 1 / (k : ℝ))
      = (1 / (16 * (k : ℝ))) * (r ^ (1 - 1 / (k : ℝ)) / (2 : ℝ) ^ (k - 1)) := by ring
    _ ≤ (1 / (16 * (k : ℝ))) * (m : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hm_pow_ge (by positivity)
    _ ≤ (cutNumber (intGridBox k m) : ℝ) := cutNumber_intGridBox_ge hk hm2
    _ ≤ separationProfile (intGridGraph k) r :=
        separationProfile_le_of_subgraph_embed (intGridBoxHom k m) (intGridBoxHom_injective k m)
          hmk_le

/-- The separation profile of the `1`-dimensional integer line `ℤ` is asymptotically constant:
`sep_ℤ(r) ≃ 1`. -/
theorem asympEquiv_separationProfile_intGridGraph_one :
    AsympEquiv (separationProfile (intGridGraph 1)) (fun _ ↦ 1) := by
  rw [asympEquiv_def]
  constructor
  · rw [asympLE_def]
    refine ⟨4, by norm_num, fun x hx ↦ ?_⟩
    have hle := separationProfile_intGridGraph_le (k := 1) le_rfl hx
    simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one] at hle; linarith
  · rw [asympLE_def]
    exact ⟨1, zero_lt_one, fun x _ ↦ by
      linarith [separationProfile_nonneg (intGridGraph 1) (1 * x)]⟩

/-- **Separation profile of integer lattices**: for every `k ≥ 2`,
`sep_{ℤ^k}(r) ≃ r^{1 - 1/k}`. -/
theorem asympEquiv_separationProfile_intGridGraph {k : ℕ} (hk : 2 ≤ k) :
    AsympEquiv (separationProfile (intGridGraph k)) (fun n : ℝ ↦ n ^ (1 - 1 / (k : ℝ))) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  rw [asympEquiv_def]
  constructor
  · rw [asympLE_def]
    refine ⟨4 * (k : ℝ), by positivity, fun x hx ↦ ?_⟩
    have hpow := Real.rpow_le_rpow hx (le_mul_of_one_le_left hx (by linarith : 1 ≤ 4 * (k : ℝ)))
      hexp_nn
    linarith [(separationProfile_intGridGraph_le (by omega) hx).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))]
  · let c : ℝ := 1 / (16 * (k : ℝ) * (2 : ℝ) ^ (k - 1))
    have hc_pos : 0 < c := by positivity
    let C : ℝ := max (max (1 / c) ((2 : ℝ) ^ k)) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC_ge1 : 1 ≤ C := le_max_right _ _
    have hC_ge_inv : 1 / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC_ge_2k : (2 : ℝ) ^ k ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    rw [asympLE_def]
    refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
    by_cases hx_small : x ≤ (2 : ℝ) ^ k
    · have h2k_pow : ((2 : ℝ) ^ k) ^ (1 - 1 / (k : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          (sub_le_self 1 (by positivity))
      have hpow_le : x ^ (1 - 1 / (k : ℝ)) ≤ (2 : ℝ) ^ k :=
        (Real.rpow_le_rpow hx hx_small hexp_nn).trans (by simpa using h2k_pow)
      linarith [mul_nonneg hC_pos.le (separationProfile_nonneg (intGridGraph k) (C * x))]
    · have hsep := (separationProfile_intGridGraph_ge hk (not_le.mp hx_small).le).trans
        (separationProfile_mono (intGridGraph k) (le_mul_of_one_le_left hx hC_ge1))
      have hCc : 1 ≤ C * c := (div_le_iff₀ hc_pos).mp hC_ge_inv
      have hmul : x ^ (1 - 1 / (k : ℝ)) ≤ C * separationProfile (intGridGraph k) (C * x) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hx _) hCc).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsep hC_pos.le))
      linarith

end GridSeparationProfile

/-! ### 4. Spectral Edge Expansion and Cycle Replacement Expanders -/

section CycleReplacement

/-- **Spectral edge-expansion lower bound** (easy direction of discrete Cheeger): in any
`(d, μ)`-spectral expander `G` with `μ ≤ d`, every vertex subset `S` with `2 * #S ≤ |V|` has at
least `((d - μ) / 2) * #S` outgoing edges to `Sᶜ`. -/
theorem IsSpectralExpander.card_interedges_compl_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hμd : μ ≤ (d : ℝ)) {S : Finset V}
    (hS : 2 * S.card ≤ Fintype.card V) :
    ((d : ℝ) - μ) / 2 * (S.card : ℝ) ≤ ((Rel.interedges G.Adj S Sᶜ).card : ℝ) := by
  classical
  have : Nonempty V := hG.nonempty
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSc_card : (Sᶜ.card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  let g : V → ℝ := fun v ↦ if v ∈ S then (n : ℝ) - (S.card : ℝ) else -(S.card : ℝ)
  have hg_sum : ∑ v : V, g v = 0 := by
    rw [← Finset.sum_add_sum_compl S,
      Finset.sum_congr (s₁ := S) rfl (g := fun _ ↦ (n : ℝ) - (S.card : ℝ))
        fun v hv ↦ by simp [g, hv],
      Finset.sum_congr (s₁ := Sᶜ) rfl (g := fun _ ↦ -(S.card : ℝ))
        fun v hv ↦ by simp [g, Finset.mem_compl.mp hv],
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hSc_card]
    ring
  have hg_norm : g ⬝ᵥ g = (n : ℝ) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) := by
    change ∑ v : V, g v * g v = _
    rw [← Finset.sum_add_sum_compl S,
      Finset.sum_congr (s₁ := S) rfl (g := fun _ ↦ ((n : ℝ) - (S.card : ℝ)) ^ 2)
        fun v hv ↦ by simp [g, hv, sq],
      Finset.sum_congr (s₁ := Sᶜ) rfl (g := fun _ ↦ (S.card : ℝ) ^ 2)
        fun v hv ↦ by simp [g, Finset.mem_compl.mp hv, sq],
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hSc_card]
    ring
  have hcontr : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ μ ^ 2 * (g ⬝ᵥ g) := by
    have hdir := (Digraph.isSpectralExpander_iff_transpose_mulVec.mp
      hG.toDigraph_isSpectralExpander).2.2 g hg_sum
    have htr : (PaperLib.Digraph.adjMatrix G.toDigraph ℝ)ᵀ = G.adjMatrix ℝ := by
      ext u v; simp [adjMatrix_apply, G.adj_comm]
    rwa [htr] at hdir
  have hquad_le : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ μ * (g ⬝ᵥ g) := by
    have hgg_nn : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (g v)
    have h1 : (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) ^ 2 ≤
        (g ⬝ᵥ g) * ((G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) g (G.adjMatrix ℝ *ᵥ g)
    have hsq : (g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) ^ 2 ≤ (μ * (g ⬝ᵥ g)) ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_left hcontr hgg_nn).trans_eq (by ring))
    exact le_of_sq_le_sq hsq (mul_nonneg hG.nonneg hgg_nn)
  have hcount : ∀ T : Finset V, (Rel.interedges G.Adj S T).card =
      ∑ u ∈ S, (T.filter fun v ↦ G.Adj u v).card := fun T ↦ by
    have heq : Rel.interedges G.Adj S T = (S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩; simp [Rel.mem_interedges_iff, and_assoc]
    rw [heq, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm
  have hedge_sum : (Rel.interedges G.Adj S S).card + (Rel.interedges G.Adj S Sᶜ).card =
      d * S.card := by
    rw [hcount S, hcount Sᶜ, ← Finset.sum_add_distrib]
    have hdeg : ∀ u ∈ S, (S.filter fun v ↦ G.Adj u v).card +
        (Sᶜ.filter fun v ↦ G.Adj u v).card = d := fun u _ ↦ by
      have hdisj : Disjoint (S.filter fun v ↦ G.Adj u v) (Sᶜ.filter fun v ↦ G.Adj u v) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (S.filter fun v ↦ G.Adj u v) ∪ (Sᶜ.filter fun v ↦ G.Adj u v) =
          G.neighborFinset u := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
          G.mem_neighborFinset]; tauto
      rw [hunion, G.card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq u]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
  have hquad_eq : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
      (n : ℝ) ^ 2 * ((Rel.interedges G.Adj S S).card : ℝ) -
        (d : ℝ) * (n : ℝ) * (S.card : ℝ) ^ 2 := by
    let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    have hg_eq : g = (n : ℝ) • indS - (S.card : ℝ) • Function.const V (1 : ℝ) := funext fun v ↦ by
      by_cases hv : v ∈ S <;> simp [g, indS, hv]
    have hA1 : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) = (d : ℝ) • Function.const V (1 : ℝ) :=
      funext fun v ↦ by simp [hG.isRegularOfDegree.degree_eq v]
    have hdot_SS : indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) = ((Rel.interedges G.Adj S S).card : ℝ) := by
      rw [hcount S, Nat.cast_sum]
      change ∑ u : V, indS u * (G.adjMatrix ℝ *ᵥ indS) u = _
      have hcompl : ∑ u ∈ Sᶜ, indS u * (G.adjMatrix ℝ *ᵥ indS) u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by simp [indS, Finset.mem_compl.mp hu]
      rw [← Finset.sum_add_sum_compl S, hcompl, add_zero]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [indS, hu, ↓reduceIte, one_mul, adjMatrix_mulVec_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by
        ext v; simp [G.mem_neighborFinset, and_comm]))
    have hdot_S1 : indS ⬝ᵥ Function.const V (1 : ℝ) = (S.card : ℝ) := by
      change ∑ v : V, indS v * 1 = _; simp [indS]
    have hdot_1S : Function.const V (1 : ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
        (d : ℝ) * (S.card : ℝ) := by
      have hsymm : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := by
        ext u v; simp [adjMatrix_apply, G.adj_comm]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hA1, smul_dotProduct,
        smul_eq_mul, dotProduct_comm, hdot_S1]
    have hdot_11 : Function.const V (1 : ℝ) ⬝ᵥ Function.const V (1 : ℝ) = (n : ℝ) := by
      change ∑ _v : V, (1 : ℝ) * 1 = _; simp [n]
    rw [hg_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA1]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hdot_SS, hdot_S1, hdot_1S, hdot_11]
    ring
  have hedge_sum_r : ((Rel.interedges G.Adj S S).card : ℝ) +
      ((Rel.interedges G.Adj S Sᶜ).card : ℝ) = (d : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hedge_sum
  have hmain : ((d : ℝ) - μ) * (n : ℝ) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) ≤
      (n : ℝ) ^ 2 * ((Rel.interedges G.Adj S Sᶜ).card : ℝ) := by
    rw [hg_norm, hquad_eq] at hquad_le; nlinarith
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - (S.card : ℝ) := by
    have : 2 * (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
    linarith
  have hstep : (n : ℝ) ^ 2 * (((d : ℝ) - μ) / 2 * (S.card : ℝ)) ≤
      (n : ℝ) ^ 2 * ((Rel.interedges G.Adj S Sᶜ).card : ℝ) :=
    (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hhalf
      (mul_nonneg (mul_nonneg (by linarith) hn_pos.le) (Nat.cast_nonneg _))).trans hmain)
  exact le_of_mul_le_mul_left hstep (sq_pos_of_pos hn_pos)

/-- Port bijection assigning each neighbor of `v` in a `d`-regular graph `G` to a distinct slot
in `ZMod d`. -/
noncomputable def cycleReplacementPort {V : Type*} (G : SimpleGraph V)
    [LocallyFinite G] {d : ℕ} [NeZero d] (hreg : G.IsRegularOfDegree d) (v : V) :
    G.neighborFinset v ≃ ZMod d :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq v, ZMod.card])

/-- In `ZMod d` with `3 ≤ d`, `1 ≠ 0`. -/
private lemma zmod_one_ne_zero {d : ℕ} (hd : 3 ≤ d) : (1 : ZMod d) ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val (by simpa using h : ((1 : ℕ) : ZMod d) = 0)
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < d)] at hv; omega

/-- In `ZMod d` with `3 ≤ d`, `1 ≠ -1`. -/
private lemma zmod_one_ne_neg_one {d : ℕ} (hd : 3 ≤ d) : (1 : ZMod d) ≠ -1 := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod d) = 0 by
    rw [show ((2 : ℕ) : ZMod d) = (1 : ZMod d) + 1 by norm_num]; linear_combination h)
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < d)] at hv; omega

/-- **Cycle replacement graph** of a `d`-regular graph `G` (`d ≥ 3`): each vertex `v` is replaced
by a `d`-cycle `{v} × ZMod d`, and each edge `{u, v}` of `G` connects the unique assigned port
`(u, cycleReplacementPort u v)` to `(v, cycleReplacementPort v u)`. -/
noncomputable def cycleReplacement {V : Type*} (G : SimpleGraph V) [LocallyFinite G]
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d) :
    SimpleGraph (V × ZMod d) where
  Adj x y :=
    (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨
    (∃ h : G.Adj x.1 y.1,
      cycleReplacementPort G hreg x.1 ⟨y.1, (G.mem_neighborFinset x.1 y.1).mpr h⟩ = x.2 ∧
      cycleReplacementPort G hreg y.1 ⟨x.1, (G.mem_neighborFinset y.1 x.1).mpr h.symm⟩ = y.2)
  symm := ⟨by
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨rfl, h | h⟩ | ⟨hadj, hu, hv⟩)
    · exact Or.inl ⟨rfl, Or.inr h⟩
    · exact Or.inl ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨hadj.symm, hv, hu⟩⟩
  loopless := ⟨by
    rintro ⟨u, i⟩ (⟨_, h | h⟩ | ⟨hadj, _, _⟩)
    · exact zmod_one_ne_zero hd (add_left_cancel (by simpa using h.symm : i + 1 = i + 0))
    · exact zmod_one_ne_zero hd (add_left_cancel (by simpa using h : i + 1 = i + 0))
    · exact G.loopless.irrefl u hadj⟩

/-- Every cycle replacement graph `cycleReplacement G hd hreg` is `3`-regular. -/
theorem cycleReplacement_isRegularOfDegree {V : Type*} (G : SimpleGraph V)
    [LocallyFinite G] {d : ℕ} [NeZero d] (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    [LocallyFinite (cycleReplacement G hd hreg)] :
    (cycleReplacement G hd hreg).IsRegularOfDegree 3 := by
  classical
  rintro ⟨u, i⟩
  rw [← (cycleReplacement G hd hreg).card_neighborFinset_eq_degree]
  let wPair : G.neighborFinset u := (cycleReplacementPort G hreg u).symm i
  let w : V := wPair.1
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp wPair.2
  let jw : ZMod d := cycleReplacementPort G hreg w ⟨u, (G.mem_neighborFinset w u).mpr huw.symm⟩
  have hneigh : (cycleReplacement G hd hreg).neighborFinset (u, i) =
      {(u, i + 1), (u, i - 1), (w, jw)} := by
    ext ⟨v, j⟩
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨huv, h1 | h2⟩ | ⟨hadj, hu_eq, hv_eq⟩)
      · dsimp only at huv h1; subst huv; exact Or.inl (Prod.ext rfl h1)
      · dsimp only at huv h2; subst huv
        exact Or.inr (Or.inl (Prod.ext rfl (by linear_combination -h2)))
      · dsimp only at hadj hu_eq hv_eq
        have hpair : (⟨v, (G.mem_neighborFinset u v).mpr hadj⟩ : G.neighborFinset u) = wPair :=
          (cycleReplacementPort G hreg u).injective (by simpa [wPair] using hu_eq)
        have hvw : v = w := congrArg Subtype.val hpair
        subst hvw; exact Or.inr (Or.inr (Prod.ext rfl hv_eq.symm))
    · rintro (h1 | h2 | h3)
      · cases h1; exact Or.inl ⟨rfl, Or.inl rfl⟩
      · cases h2; exact Or.inl ⟨rfl, Or.inr (by ring)⟩
      · cases h3
        exact Or.inr ⟨huw, (cycleReplacementPort G hreg u).apply_symm_apply i, rfl⟩
  rw [hneigh]
  have hne1 : (u, i + 1) ≠ (u, i - 1) := fun h ↦
    zmod_one_ne_neg_one hd (by linear_combination congrArg Prod.snd h)
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hne2 : (u, i + 1) ≠ (w, jw) := fun h ↦ huw_ne (congrArg Prod.fst h)
  have hne3 : (u, i - 1) ≠ (w, jw) := fun h ↦ huw_ne (congrArg Prod.fst h)
  rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
    Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]

/-- Every vertex of `cycleReplacement G hd hreg` has degree at most `3`. -/
theorem cycleReplacement_degree_le {V : Type*} (G : SimpleGraph V) [LocallyFinite G]
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    [LocallyFinite (cycleReplacement G hd hreg)] (x : V × ZMod d) :
    (cycleReplacement G hd hreg).degree x ≤ 3 :=
  (cycleReplacement_isRegularOfDegree G hd hreg x).le

/-- **Vertex Cheeger constant lower bound for cycle replacement**: if `G` is a `(d, μ)`-spectral
expander with `3 ≤ d` and `μ ≤ d`, then
`vertexCheegerConstant (cycleReplacement G hd hreg) ≥ (d - μ) / (4 * d^2)`. -/
theorem vertexCheegerConstant_cycleReplacement_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LocallyFinite G] {d : ℕ} [NeZero d] {μ : ℝ} (hd : 3 ≤ d) (hG : G.IsSpectralExpander d μ)
    (hμd : μ ≤ (d : ℝ)) (hreg : G.IsRegularOfDegree d) :
    ((d : ℝ) - μ) / (4 * (d : ℝ) ^ 2) ≤ vertexCheegerConstant (cycleReplacement G hd hreg) := by
  classical
  have : Nonempty V := hG.nonempty
  have hcard_prod : Fintype.card (V × ZMod d) = Fintype.card V * d := by
    rw [Fintype.card_prod, ZMod.card]
  have hcard_ge2 : 2 ≤ Fintype.card (V × ZMod d) := by
    rw [hcard_prod]; have : 1 ≤ Fintype.card V := Fintype.card_pos; nlinarith
  refine le_vertexCheegerConstant_of_forall hcard_ge2 fun A hA_ne hA_half ↦ ?_
  let B : Finset (V × ZMod d) := vertexBoundary (cycleReplacement G hd hreg) A
  let Vfull : Finset V := Finset.univ.filter fun v : V ↦ ∀ i : ZMod d, (v, i) ∈ A
  let Vpart : Finset V := Finset.univ.filter fun v : V ↦
    (∃ i : ZMod d, (v, i) ∈ A) ∧ (∃ i : ZMod d, (v, i) ∉ A)
  have hVpart_le_B : Vpart.card ≤ B.card := by
    have hsub : Vpart ⊆ B.image Prod.fst := fun v hv ↦ by
      obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := (Finset.mem_filter.mp hv).2
      have hwalk : ∀ t : ℕ, ∀ i : ZMod d, (v, i) ∈ A → (v, i + (t : ZMod d)) ∉ A →
          ∃ j : ZMod d, (v, j) ∈ B := by
        intro t
        induction t with
        | zero => intro i hi hnot; exact absurd (by simpa using hi) hnot
        | succ t ih =>
          intro i hi hnot
          by_cases h1 : (v, i + 1) ∈ A
          · exact ih (i + 1) h1 (by
              rwa [show i + 1 + (t : ZMod d) = i + ((t + 1 : ℕ) : ZMod d) by push_cast; ring])
          · exact ⟨i + 1, mem_vertexBoundary_iff.mpr ⟨h1, (v, i), hi, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
      obtain ⟨j, hjB⟩ := hwalk (i₁ - i₀).val i₀ hi₀ (by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hi₁)
      exact Finset.mem_image.mpr ⟨(v, j), hjB, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hA_le_clouds : A.card ≤ d * Vfull.card + d * Vpart.card := by
    have hsub : A ⊆ (Vfull ∪ Vpart) ×ˢ (Finset.univ : Finset (ZMod d)) := by
      rintro ⟨v, i⟩ hvi
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ i⟩
      by_cases hall : ∀ j : ZMod d, (v, j) ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall⟩)
      · push Not at hall
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨i, hvi⟩, hall⟩)
    calc A.card ≤ ((Vfull ∪ Vpart) ×ˢ (Finset.univ : Finset (ZMod d))).card :=
          Finset.card_le_card hsub
      _ = (Vfull ∪ Vpart).card * d := by rw [Finset.card_product, Finset.card_univ, ZMod.card]
      _ ≤ (Vfull.card + Vpart.card) * d := Nat.mul_le_mul_right d (Finset.card_union_le _ _)
      _ = d * Vfull.card + d * Vpart.card := by ring
  have hVfull_half : 2 * Vfull.card ≤ Fintype.card V := by
    have h1 : Vfull.card * d ≤ A.card := by
      calc Vfull.card * d = (Vfull ×ˢ (Finset.univ : Finset (ZMod d))).card := by
            rw [Finset.card_product, Finset.card_univ, ZMod.card]
        _ ≤ A.card := Finset.card_le_card fun ⟨v, i⟩ hvi ↦
            (Finset.mem_filter.mp (Finset.mem_product.mp hvi).1).2 i
    rw [hcard_prod] at hA_half; nlinarith
  have hinter_le : (Rel.interedges G.Adj Vfull Vfullᶜ).card ≤ B.card + d * Vpart.card := by
    let target : Finset (V × ZMod d) := B ∪ (Vpart ×ˢ (Finset.univ : Finset (ZMod d)))
    let f : ↥(Rel.interedges G.Adj Vfull Vfullᶜ) → ↥target := fun e ↦
      have he := Rel.mem_interedges_iff.mp e.2
      let j : ZMod d :=
        cycleReplacementPort G hreg e.1.2 ⟨e.1.1, (G.mem_neighborFinset _ _).mpr he.2.2.symm⟩
      ⟨(e.1.2, j), by
        by_cases hmem : (e.1.2, j) ∈ A
        · refine Finset.mem_union_right B (Finset.mem_product.mpr ⟨?_, Finset.mem_univ j⟩)
          have hnot_full : ¬ ∀ k : ZMod d, (e.1.2, k) ∈ A := fun hall ↦
            (Finset.mem_compl.mp he.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
          push Not at hnot_full
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hmem⟩, hnot_full⟩
        · refine Finset.mem_union_left _ (mem_vertexBoundary_iff.mpr ⟨hmem, ?_⟩)
          let i : ZMod d :=
            cycleReplacementPort G hreg e.1.1 ⟨e.1.2, (G.mem_neighborFinset _ _).mpr he.2.2⟩
          exact ⟨(e.1.1, i), (Finset.mem_filter.mp he.1).2 i, Or.inr ⟨he.2.2, rfl, rfl⟩⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ heq
      have hval := congrArg Subtype.val heq
      have hv : v₁ = v₂ := congrArg Prod.fst hval; subst hv
      have hu : u₁ = u₂ := congrArg Subtype.val ((cycleReplacementPort G hreg v₁).injective
        (congrArg Prod.snd hval))
      subst hu; rfl
    calc (Rel.interedges G.Adj Vfull Vfullᶜ).card ≤ target.card := by
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      _ ≤ B.card + (Vpart ×ˢ (Finset.univ : Finset (ZMod d))).card := Finset.card_union_le _ _
      _ = B.card + d * Vpart.card := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
  have hinter_r : ((Rel.interedges G.Adj Vfull Vfullᶜ).card : ℝ) ≤
      (B.card : ℝ) + (d : ℝ) * (Vpart.card : ℝ) := by exact_mod_cast hinter_le
  have hexp :=
    (IsSpectralExpander.card_interedges_compl_ge hG hμd hVfull_half).trans hinter_r
  have hVpart_r : (Vpart.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hVpart_le_B
  have hA_r : (A.card : ℝ) ≤ (d : ℝ) * (Vfull.card : ℝ) + (d : ℝ) * (Vpart.card : ℝ) := by
    exact_mod_cast hA_le_clouds
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hμ_nn : 0 ≤ μ := hG.nonneg
  have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have h1 : ((d : ℝ) - μ) * ((d : ℝ) * (Vfull.card : ℝ)) ≤
      2 * (d : ℝ) * (B.card : ℝ) + 2 * (d : ℝ) ^ 2 * (Vpart.card : ℝ) := by nlinarith
  have h2 : ((d : ℝ) - μ) * (A.card : ℝ) ≤ ((d : ℝ) - μ) * ((d : ℝ) * (Vfull.card : ℝ)) +
      ((d : ℝ) - μ) * ((d : ℝ) * (Vpart.card : ℝ)) := by nlinarith
  have h3 : (d : ℝ) ^ 2 * (Vpart.card : ℝ) ≤ (d : ℝ) ^ 2 * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_left hVpart_r (sq_nonneg _)
  have h4 : ((d : ℝ) - μ) * ((d : ℝ) * (Vpart.card : ℝ)) ≤ (d : ℝ) ^ 2 * (Vpart.card : ℝ) := by
    have : 0 ≤ (d : ℝ) * (Vpart.card : ℝ) := by positivity
    nlinarith
  have h5 : 2 * (d : ℝ) * (B.card : ℝ) ≤ (d : ℝ) ^ 2 * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hB_nn
  have hscaled : ((d : ℝ) - μ) * (A.card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (B.card : ℝ) := by linarith
  rw [le_div_iff₀ hA_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end CycleReplacement

/-! ### 5. Disjoint Union Expander Separation Profiles and Max-Degree-`≤ 3` Expanders -/

section BoundedDegreeExpanders

/-- Local finiteness of a disjoint union `PaperLib.SimpleGraph.sigma G` of locally finite
graphs. -/
instance instLocallyFiniteSigma {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] : (sigma G).LocallyFinite := fun ⟨i, v⟩ ↦
  Fintype.ofFinset (((G i).neighborFinset v).map ⟨fun w ↦ ⟨i, w⟩, fun _ _ h ↦ by cases h; rfl⟩)
    fun ⟨_, w⟩ ↦ by
      simp only [Finset.mem_map, mem_neighborFinset, mem_neighborSet]
      refine ⟨fun ⟨w', hw', h⟩ ↦ by cases h; exact (sigma_adj G v w').mpr hw', fun hadj ↦ ?_⟩
      have hji := sigma_adj_fst_eq hadj; dsimp only at hji; subst hji
      exact ⟨w, (sigma_adj G v w).mp hadj, rfl⟩

/-- The degree of `⟨i, v⟩` in `PaperLib.SimpleGraph.sigma G` equals the degree of `v` in `G i`. -/
@[simp]
theorem sigma_degree {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    [∀ i, (G i).LocallyFinite] (x : Σ i, V i) : (sigma G).degree x = (G x.1).degree x.2 := by
  rcases x with ⟨i, v⟩
  rw [← (sigma G).card_neighborFinset_eq_degree, ← (G i).card_neighborFinset_eq_degree]
  let emb : V i ↪ Σ j, V j := ⟨fun w ↦ ⟨i, w⟩, fun _ _ h ↦ by cases h; rfl⟩
  rw [show (sigma G).neighborFinset ⟨i, v⟩ = ((G i).neighborFinset v).map emb by
    ext ⟨_, w⟩; simp only [mem_neighborFinset, Finset.mem_map, emb]
    refine ⟨fun hadj ↦ ?_, fun ⟨w', hw', h⟩ ↦ by cases h; exact (sigma_adj G v w').mpr hw'⟩
    have hji := sigma_adj_fst_eq hadj; dsimp only at hji; subst hji
    exact ⟨w, (sigma_adj G v w).mp hadj, rfl⟩, Finset.card_map]

/-- **General linear separation profile criterion**: if `(G i)` is a family of finite graphs of
order `≥ 2` with uniform positive Cheeger constant `≥ δ > 0` and bounded size gaps (every `r ≥ n₀`
admits some `i` with `c * r ≤ |V i| ≤ r`), then `sep_{sigma G}(r) ≃ r`. -/
theorem separationProfile_sigma_asympEquiv_id {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) {δ c n₀ : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hcard : ∀ i, 2 ≤ Fintype.card (V i))
    (hch : ∀ i, δ ≤ vertexCheegerConstant (G i))
    (hdense : ∀ r : ℝ, n₀ ≤ r →
      ∃ i : ι, c * r ≤ (Fintype.card (V i) : ℝ) ∧ (Fintype.card (V i) : ℝ) ≤ r) :
    AsympEquiv (separationProfile (sigma G)) id := by
  rw [asympEquiv_def]; constructor
  · rw [asympLE_def]; exact ⟨1, zero_lt_one, fun x hx ↦ by
      simp only [id_eq, one_mul]; linarith [separationProfile_le_self (sigma G) hx]⟩
  · let α : ℝ := min (1 / 3 : ℝ) (δ / 4)
    have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
    let C : ℝ := max (max (1 / (α * c)) n₀) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [asympLE_def]; refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
    simp only [id_eq]
    by_cases hxs : x ≤ n₀
    · have : 0 ≤ C * separationProfile (sigma G) (C * x) :=
        mul_nonneg hC_pos.le (separationProfile_nonneg _ _)
      have : n₀ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    · obtain ⟨i, hci, hir⟩ := hdense x (not_le.mp hxs).le
      have hsep_lb : (α * c) * x ≤ separationProfile (sigma G) (C * x) :=
        calc (α * c) * x = α * (c * x) := by ring
          _ ≤ α * (Fintype.card (V i) : ℝ) := mul_le_mul_of_nonneg_left hci hα_pos.le
          _ ≤ (cutNumber (G i) : ℝ) :=
              cutNumber_ge_of_vertexCheegerConstant (G i) (hcard i) hδ (hch i)
          _ ≤ separationProfile (sigma G) x :=
              (cutNumber_le_separationProfile (G i) hir).trans (separationProfile_sigma_ge G i x)
          _ ≤ separationProfile (sigma G) (C * x) :=
              separationProfile_mono (sigma G) (le_mul_of_one_le_left hx (le_max_right _ _))
      have hCac : 1 ≤ C * (α * c) :=
        (div_le_iff₀ (mul_pos hα_pos hc)).mp ((le_max_left _ _).trans (le_max_left _ _))
      have h1 : x ≤ C * separationProfile (sigma G) (C * x) := by
        calc x ≤ (C * (α * c)) * x := le_mul_of_one_le_left hx hCac
          _ = C * ((α * c) * x) := by ring
          _ ≤ C * separationProfile (sigma G) (C * x) := mul_le_mul_of_nonneg_left hsep_lb hC_pos.le
      linarith

/-- **Sequential expander separation profile theorem**: if `(G i)_{i : ℕ}` is a sequence of finite
graphs of order `≥ 2` with uniform Cheeger constant `≥ δ > 0`, unbounded sizes, and consecutive
size ratio `|V (i + 1)| ≤ K * |V i|` (`K ≥ 1`), then `sep_{sigma G}(r) ≃ r`. -/
theorem separationProfile_sigma_asympEquiv_id_of_ratio {V : ℕ → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) {δ K : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hcard : ∀ i, 2 ≤ Fintype.card (V i))
    (hch : ∀ i, δ ≤ vertexCheegerConstant (G i))
    (hunb : ∀ M : ℕ, ∃ i : ℕ, M ≤ Fintype.card (V i))
    (hratio : ∀ i : ℕ, (Fintype.card (V (i + 1)) : ℝ) ≤ K * (Fintype.card (V i) : ℝ)) :
    AsympEquiv (separationProfile (sigma G)) id := by
  classical
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine separationProfile_sigma_asympEquiv_id G hδ (div_pos one_pos hK_pos) hcard hch
    (n₀ := (Fintype.card (V 0) : ℝ)) fun r hr ↦ ?_
  have hex : ∃ j : ℕ, r < (Fintype.card (V j) : ℝ) := by
    obtain ⟨j, hj⟩ := hunb (Nat.floor r + 1)
    exact ⟨j, (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast hj)⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_gt : r < (Fintype.card (V j₀) : ℝ) := Nat.find_spec hex
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero
    (fun h0 ↦ by rw [h0] at hj₀_gt; linarith : j₀ ≠ 0))
  have hi_le : (Fintype.card (V i) : ℝ) ≤ r := not_lt.mp (Nat.find_min hex (by omega))
  have hratio_i : (Fintype.card (V j₀) : ℝ) ≤ K * (Fintype.card (V i) : ℝ) := hi ▸ hratio i
  exact ⟨i, by rw [one_div_mul_eq_div, div_le_iff₀ hK_pos]; linarith, hi_le⟩

/-- **Unconditional existence of a max-degree-`≤ 3` expander family** (in Lean with standard
axioms): there exist `δ > 0`, sizes `N : ℕ → ℕ` growing to `∞` with `2 ≤ N m` and
`N (m + 1) ≤ 4 * N m`, and a family of finite graphs `G m : SimpleGraph (Fin (N m))` of max degree
`≤ 3` and vertex Cheeger constant `≥ δ`. -/
theorem exists_boundedDegree_expander_family :
    ∃ (δ : ℝ) (N : ℕ → ℕ) (G : ∀ m, SimpleGraph (Fin (N m))) (_ : ∀ m, (G m).LocallyFinite),
      0 < δ ∧ (∀ m, 2 ≤ N m) ∧ (∀ M : ℕ, ∃ m, M ≤ N m) ∧ (∀ m, N (m + 1) ≤ 4 * N m) ∧
      (∀ m (v : Fin (N m)), (G m).degree v ≤ 3) ∧
      (∀ m, δ ≤ vertexCheegerConstant (G m)) := by
  classical
  obtain ⟨d, _, hd3, N₀, hfam⟩ := exists_isSpectralExpander_family_ge 3 (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have : NeZero d := ⟨by omega⟩
  let M : ℕ → ℕ := fun m ↦ max 2 N₀ * 2 ^ m
  choose n hn H hH_exp using fun m ↦ hfam (M m)
    ((le_max_right 2 N₀).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))))
  have hn_lo : ∀ m, (1 / 2 : ℝ) * (M m : ℝ) ≤ (n m : ℝ) := fun m ↦ by linarith [(hn m).1]
  have hn_hi : ∀ m, (n m : ℝ) ≤ (M m : ℝ) := fun m ↦ (hn m).2
  let N : ℕ → ℕ := fun m ↦ n m * d
  let e : ∀ m, Fin (n m) × ZMod d ≃ Fin (N m) := fun m ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card])
  let C : ∀ m, SimpleGraph (Fin (n m) × ZMod d) := fun m ↦
    cycleReplacement (H m) hd3 (hH_exp m).isRegularOfDegree
  let G : ∀ m, SimpleGraph (Fin (N m)) := fun m ↦ (C m).map (e m).toEmbedding
  let hiso : ∀ m, C m ≃g G m := fun m ↦
    { toEquiv := e m
      map_rel_iff' := fun {u v} ↦ by
        change ((C m).map (e m).toEmbedding).Adj (e m u) (e m v) ↔ (C m).Adj u v
        rw [map_adj]
        exact ⟨fun ⟨_, _, huv', hu', hv'⟩ ↦ by
          rw [← (e m).injective hu', ← (e m).injective hv']; exact huv',
          fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩ }
  refine ⟨1 / (8 * (d : ℝ)), N, G, fun _ ↦ inferInstance, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have hM2 : (2 : ℝ) ≤ (M m : ℝ) := by
      exact_mod_cast (le_max_left 2 N₀).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num : 0 < 2)))
    have hn1 : 1 ≤ n m := by exact_mod_cast (by linarith [hn_lo m] : (1 : ℝ) ≤ (n m : ℝ))
    dsimp only [N]; nlinarith
  · intro K
    refine ⟨K, ?_⟩
    have h1 : (2 * K : ℝ) ≤ (M K : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans
        (Nat.mul_le_mul_right _ (le_max_left 2 N₀))
    have hK_le_n : K ≤ n K := by exact_mod_cast (by linarith [hn_lo K] : (K : ℝ) ≤ (n K : ℝ))
    exact hK_le_n.trans (Nat.le_mul_of_pos_right _ (by omega))
  · intro m
    have hM_succ : (M (m + 1) : ℝ) = 2 * (M m : ℝ) := by
      dsimp only [M]; rw [pow_succ]; push_cast; ring
    have hn_ratio : (n (m + 1) : ℝ) ≤ 4 * (n m : ℝ) := by linarith [hn_hi (m + 1), hn_lo m]
    have hN_ratio : (N (m + 1) : ℝ) ≤ 4 * (N m : ℝ) := by
      dsimp only [N]; push_cast; have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
    exact_mod_cast hN_ratio
  · intro m v
    rw [← (hiso m).apply_symm_apply v, (hiso m).degree_eq]
    exact cycleReplacement_degree_le (H m) hd3 (hH_exp m).isRegularOfDegree _
  · intro m
    rw [← vertexCheegerConstant_eq_of_iso (hiso m)]
    have hch := vertexCheegerConstant_cycleReplacement_ge (H m) hd3 (hH_exp m)
      (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith) (hH_exp m).isRegularOfDegree
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rwa [show ((d : ℝ) - (1 / 2 : ℝ) * (d : ℝ)) / (4 * (d : ℝ) ^ 2) = 1 / (8 * (d : ℝ)) by
      field_simp [hd_ne]; ring] at hch

/-- **Existence of a bounded-degree graph with linear separation profile**: there exists a simple
graph `X` of maximum degree at most `3` satisfying `AsympEquiv (separationProfile X) id`. -/
theorem exists_boundedDegree_linear_separationProfile :
    ∃ (V : Type) (X : SimpleGraph V) (_ : X.LocallyFinite),
      (∀ v : V, X.degree v ≤ 3) ∧ AsympEquiv (separationProfile X) id := by
  obtain ⟨δ, N, G, hLF, hδ, hN2, hunb, hratio, hdeg, hch⟩ := exists_boundedDegree_expander_family
  refine ⟨Σ m : ℕ, Fin (N m), sigma G, inferInstance, fun x ↦ ?_, ?_⟩
  · rw [sigma_degree G x]; exact hdeg x.1 x.2
  · exact separationProfile_sigma_asympEquiv_id_of_ratio G hδ (K := 4) (by norm_num)
      (fun m ↦ by simpa using hN2 m) hch
      (fun M ↦ by obtain ⟨m, hm⟩ := hunb M; exact ⟨m, by simpa using hm⟩)
      (fun m ↦ by simp only [Fintype.card_fin]; exact_mod_cast hratio m)

end BoundedDegreeExpanders

end PaperLib.SimpleGraph
