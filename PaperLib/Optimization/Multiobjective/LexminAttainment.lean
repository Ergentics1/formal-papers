/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.LexminOrder
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Real

/-!
# Order-Statistic Characterization and Unique Lexmin Attainment

Reusable optimization theory in `namespace PaperLib.Optimization` for the `(k + 1)`-st largest
normalized ratio functional, weighted lexicographic minimax ("lexmin") minimizers, unique
attainment on nonempty closed convex nonnegative subsets of finite-dimensional real coordinate
spaces `ι → ℝ`, and sharpness counterexamples. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.kthLargestRatio`: the `(k + 1)`-st largest weighted coordinate ratio,
  expressed as a finite supremum of finite infima over `(k + 1)`-element subsets.
* `PaperLib.Optimization.IsLexminMin`: weighted lexicographic minimax ("lexmin") minimizer of a
  feasible set `K : Set (ι → ℝ)` with respect to weights `lam : ι → ℝ`.

## Main results

* `PaperLib.Optimization.le_kthLargestRatio_iff`,
  `PaperLib.Optimization.kthLargestRatio_antitone`,
  `PaperLib.Optimization.continuous_kthLargestRatio`,
  `PaperLib.Optimization.forall_levelSetSize_eq_iff_forall_kthLargestRatio_eq`,
  `PaperLib.Optimization.lexminLt_iff_exists_kthLargestRatio_lt`: superlevel characterization,
  antitonicity, continuity, and exact equivalence with `Optimization.LexminLt`.
* `PaperLib.Optimization.IsLexminMin.unique`,
  `PaperLib.Optimization.existsUnique_isLexminMin`: uniqueness on arbitrary feasible sets and
  existence and uniqueness on nonempty closed convex nonnegative subsets `K ⊆ ι → ℝ` when
  `∀ i, 0 < lam i`.
* `PaperLib.Optimization.not_exists_isLexminMin_fin1_Ioo`,
  `PaperLib.Optimization.not_exists_isLexminMin_fin2_nonconvex`,
  `PaperLib.Optimization.not_exists_isLexminMin_fin1_nonpos`,
  `PaperLib.Optimization.not_exists_isLexminMin_fin1_neg_weight`: sharpness
  counterexamples demonstrating the necessity of closedness, convexity, nonnegativity, and
  strictly positive weights.

## References

* [R. T. Rockafellar, *Convex Analysis*][rockafellar1970] (1970), Princeton University Press,
  DOI `10.1515/9781400873173`.
* [K. Miettinen, *Nonlinear Multiobjective Optimization*][miettinen1998] (1998), Springer,
  DOI `10.1007/978-1-4615-5563-6`.
* A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal.
  Appl. **22** (1968), 618–630, DOI `10.1016/0022-247x(68)90201-1`.
* P. L. Yu, *Cone convexity, cone extreme points, and nondominated solutions in decision problems
  with multiobjectives*, J. Optim. Theory Appl. **14** (1974), 319–377,
  DOI `10.1007/bf00932614`.

## Tags

lexmin, lexicographic minimax, order statistic, multiobjective optimization, unique attainment
-/

public section

namespace PaperLib.Optimization

open Finset Set
open _root_.Optimization (LexminLt levelSetSize levelSetSize_def levelSetSize_eq_zero_of_lt
  levelSetSize_le_card levelSetSize_pos_iff lexminLt_asymm
  lexminLt_midpoint_of_not_lexminLt_midpoint ratioVec ratioVec_apply)

/-! ### Order-Statistic Representation and Unique Lexmin Attainment -/

section KthLargestAndMin

variable {ι : Type*} [Fintype ι]

/-- The `(k + 1)`-st largest weighted ratio of `x` with respect to `lam`, expressed as a finite
supremum over `(k + 1)`-element subsets `A ⊆ Finset.univ` of the minimum of `ratioVec lam x` on
`A`. -/
noncomputable def kthLargestRatio (lam x : ι → ℝ) (k : Fin (Fintype.card ι)) : ℝ :=
  let p : Finset (Finset ι) := Finset.univ.powersetCard (k.1 + 1)
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr (by simp [Nat.succ_le_of_lt k.isLt])
  p.attach.sup' (Finset.attach_nonempty_iff.mpr hp) fun s ↦
    s.1.inf' (Finset.card_pos.mp <| by
      rw [(Finset.mem_powersetCard.mp s.2).2]
      exact Nat.succ_pos _) (ratioVec lam x)

/-- **Superlevel characterization of `kthLargestRatio`**: `z ≤ kthLargestRatio lam x k` if and
only if at least `k + 1` coordinates have `z ≤ ratioVec lam x i`. -/
theorem le_kthLargestRatio_iff (lam x : ι → ℝ) (k : Fin (Fintype.card ι)) (z : ℝ) :
    z ≤ kthLargestRatio lam x k ↔ k.1 + 1 ≤ levelSetSize lam x z := by
  classical
  rw [kthLargestRatio, Finset.le_sup'_iff]
  constructor
  · rintro ⟨⟨A, hA⟩, -, hzA⟩
    rw [Finset.le_inf'_iff] at hzA
    have hA_card : A.card = k.1 + 1 := (Finset.mem_powersetCard.mp hA).2
    rw [← hA_card, levelSetSize_def]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzA i hi⟩
  · intro hcard
    rw [levelSetSize_def] at hcard
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcard
    have hA_mem : A ∈ Finset.univ.powersetCard (k.1 + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA_card⟩
    refine ⟨⟨A, hA_mem⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.le_inf'_iff]
    intro i hi
    exact (Finset.mem_filter.mp (hA_sub hi)).2

/-- `kthLargestRatio lam x` is antitone in the rank index `k`. -/
theorem kthLargestRatio_antitone (lam x : ι → ℝ) :
    Antitone (kthLargestRatio lam x) := by
  intro k₁ k₂ hk
  rw [le_kthLargestRatio_iff]
  exact (Nat.add_le_add_right hk 1).trans ((le_kthLargestRatio_iff lam x k₂ _).mp le_rfl)

/-- `x ↦ kthLargestRatio lam x k` is continuous on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_kthLargestRatio (lam : ι → ℝ) (k : Fin (Fintype.card ι)) :
    Continuous (fun x ↦ kthLargestRatio lam x k) := by
  have hcont_i : ∀ i : ι, Continuous (fun x : ι → ℝ ↦ ratioVec lam x i) := fun i ↦ by
    change Continuous fun x : ι → ℝ ↦ x i / lam i
    exact (continuous_apply i : Continuous fun x : ι → ℝ ↦ x i).div_const (lam i)
  simp_rw [kthLargestRatio]
  refine Continuous.finset_sup'_apply _ fun s _ ↦ ?_
  refine Continuous.finset_inf'_apply _ fun i _ ↦ hcont_i i

/-- Two vectors have equal `levelSetSize` everywhere if and only if all `kthLargestRatio` entries
agree. -/
theorem forall_levelSetSize_eq_iff_forall_kthLargestRatio_eq (lam x y : ι → ℝ) :
    (∀ z, levelSetSize lam x z = levelSetSize lam y z) ↔
      ∀ k : Fin (Fintype.card ι), kthLargestRatio lam x k = kthLargestRatio lam y k := by
  constructor
  · intro h k
    refine le_antisymm ?_ ?_
    · rw [le_kthLargestRatio_iff, ← h]
      exact (le_kthLargestRatio_iff lam x k _).mp le_rfl
    · rw [le_kthLargestRatio_iff, h]
      exact (le_kthLargestRatio_iff lam y k _).mp le_rfl
  · intro h z
    by_contra hne
    wlog hlt : levelSetSize lam x z < levelSetSize lam y z generalizing x y
    · exact this y x (fun k ↦ (h k).symm) (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hle_card : levelSetSize lam y z ≤ Fintype.card ι := levelSetSize_le_card lam y z
    let k : Fin (Fintype.card ι) := ⟨levelSetSize lam y z - 1, by omega⟩
    have hk_y : k.1 + 1 ≤ levelSetSize lam y z := by
      simp only [k]
      omega
    have hk_x : ¬ (k.1 + 1 ≤ levelSetSize lam x z) := by
      simp only [k]
      omega
    have hzy : z ≤ kthLargestRatio lam y k := (le_kthLargestRatio_iff lam y k z).mpr hk_y
    rw [← h k] at hzy
    exact hk_x ((le_kthLargestRatio_iff lam x k z).mp hzy)

private lemma exists_first_kthLargestRatio_ne {lam x y : ι → ℝ}
    (hne : ¬ ∀ k : Fin (Fintype.card ι), kthLargestRatio lam x k = kthLargestRatio lam y k) :
    ∃ k : Fin (Fintype.card ι),
      kthLargestRatio lam x k ≠ kthLargestRatio lam y k ∧
        ∀ j : Fin (Fintype.card ι), j < k →
          kthLargestRatio lam x j = kthLargestRatio lam y j := by
  have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card ι,
      kthLargestRatio lam x ⟨k, hk⟩ ≠ kthLargestRatio lam y ⟨k, hk⟩ := by
    push Not at hne
    rcases hne with ⟨k, hk⟩
    exact ⟨k.1, k.isLt, hk⟩
  classical
  let k₀ : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk₀_lt, hk₀_ne⟩
  let k : Fin (Fintype.card ι) := ⟨k₀, hk₀_lt⟩
  refine ⟨k, hk₀_ne, fun j hj ↦ ?_⟩
  by_contra hjne
  exact Nat.find_min hex hj ⟨j.isLt, hjne⟩

private lemma levelSetSize_le_of_kthLargestRatio_lt {lam x : ι → ℝ} {k : Fin (Fintype.card ι)}
    {w : ℝ} (hw : kthLargestRatio lam x k < w) :
    levelSetSize lam x w ≤ k.1 := by
  by_contra hle
  have h1 : k.1 + 1 ≤ levelSetSize lam x w := Nat.lt_of_not_ge hle
  have h2 : w ≤ kthLargestRatio lam x k := (le_kthLargestRatio_iff lam x k w).mpr h1
  exact (not_le_of_gt hw) h2

private lemma levelSetSize_le_of_kthLargestRatio_eq_lt {lam x y : ι → ℝ}
    {k : Fin (Fintype.card ι)}
    (hprev : ∀ j : Fin (Fintype.card ι), j < k → kthLargestRatio lam x j = kthLargestRatio lam y j)
    {w : ℝ} (hx : kthLargestRatio lam x k < w) :
    levelSetSize lam x w ≤ levelSetSize lam y w := by
  by_contra hlt
  have hgt : levelSetSize lam y w < levelSetSize lam x w := Nat.lt_of_not_ge hlt
  have hle_k : levelSetSize lam x w ≤ k.1 := levelSetSize_le_of_kthLargestRatio_lt hx
  have hy_lt_k : levelSetSize lam y w < k.1 := lt_of_lt_of_le hgt hle_k
  let j : Fin (Fintype.card ι) := ⟨levelSetSize lam y w, lt_trans hy_lt_k k.isLt⟩
  have hj_lt : j < k := hy_lt_k
  have hj_x : w ≤ kthLargestRatio lam x j := by
    rw [le_kthLargestRatio_iff]
    exact hgt
  rw [hprev j hj_lt, le_kthLargestRatio_iff] at hj_x
  exact Nat.not_succ_le_self _ hj_x

private lemma levelSetSize_eq_of_kthLargestRatio_lt {lam x y : ι → ℝ}
    {k : Fin (Fintype.card ι)}
    (hprev : ∀ j : Fin (Fintype.card ι), j < k → kthLargestRatio lam x j = kthLargestRatio lam y j)
    {w : ℝ} (hx : kthLargestRatio lam x k < w) (hy : kthLargestRatio lam y k < w) :
    levelSetSize lam x w = levelSetSize lam y w :=
  le_antisymm
    (levelSetSize_le_of_kthLargestRatio_eq_lt hprev hx)
    (levelSetSize_le_of_kthLargestRatio_eq_lt (fun j hj ↦ (hprev j hj).symm) hy)

/-- **Order-statistic characterization of `LexminLt`**: `LexminLt lam x y` holds if and only if
`kthLargestRatio lam x` is lexicographically strictly smaller than `kthLargestRatio lam y`. -/
theorem lexminLt_iff_exists_kthLargestRatio_lt (lam x y : ι → ℝ) :
    LexminLt lam x y ↔
      ∃ k : Fin (Fintype.card ι),
        kthLargestRatio lam x k < kthLargestRatio lam y k ∧
          ∀ j : Fin (Fintype.card ι), j < k →
            kthLargestRatio lam x j = kthLargestRatio lam y j := by
  constructor
  · intro hlex
    have hnot : ¬ ∀ k, kthLargestRatio lam x k = kthLargestRatio lam y k := by
      intro heq
      have hlev := (forall_levelSetSize_eq_iff_forall_kthLargestRatio_eq lam x y).mpr heq
      rcases hlex with ⟨z, hz, _⟩
      have hxz := hlev z
      omega
    obtain ⟨k, hk_ne, hprev⟩ := exists_first_kthLargestRatio_ne hnot
    refine ⟨k, ?_, hprev⟩
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact hlt
    · exfalso
      set u := kthLargestRatio lam x k
      rcases hlex with ⟨z, hz_lt, hz_eq⟩
      have hux : k.1 + 1 ≤ levelSetSize lam x u := (le_kthLargestRatio_iff lam x k u).mp le_rfl
      have huy : levelSetSize lam y u < k.1 + 1 := by
        rw [← not_le, ← le_kthLargestRatio_iff]
        exact not_le_of_gt hgt
      have hu_lt : levelSetSize lam y u < levelSetSize lam x u := huy.trans_le hux
      rcases lt_trichotomy z u with hzu | rfl | huz
      · have heq := hz_eq u hzu
        omega
      · omega
      · have heq := levelSetSize_eq_of_kthLargestRatio_lt hprev huz (hgt.trans huz)
        omega
  · rintro ⟨k, hlt, hprev⟩
    set v := kthLargestRatio lam y k
    refine ⟨v, ?_, fun z' hz' ↦
      levelSetSize_eq_of_kthLargestRatio_lt hprev (hlt.trans hz') hz'⟩
    have hvy : k.1 + 1 ≤ levelSetSize lam y v := (le_kthLargestRatio_iff lam y k v).mp le_rfl
    have hvx : levelSetSize lam x v < k.1 + 1 := by
      rw [← not_le, ← le_kthLargestRatio_iff]
      exact not_le_of_gt hlt
    exact hvx.trans_le hvy

/-- A point `x : ι → ℝ` is a **weighted lexicographic minimax (lexmin) minimizer** of a feasible
set `K : Set (ι → ℝ)` with respect to weights `lam : ι → ℝ` if `x ∈ K` and `LexminLt lam x y`
for every other feasible point `y ∈ K` with `y ≠ x`. -/
@[expose] def IsLexminMin (lam : ι → ℝ) (K : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, y ≠ x → LexminLt lam x y

/-- Characterization of `PaperLib.Optimization.IsLexminMin`. -/
theorem isLexminMin_iff (lam : ι → ℝ) (K : Set (ι → ℝ)) (x : ι → ℝ) :
    IsLexminMin lam K x ↔ x ∈ K ∧ ∀ y ∈ K, y ≠ x → LexminLt lam x y :=
  Iff.rfl

/-- Membership of a lexmin minimizer in the feasible set `K`. -/
theorem IsLexminMin.mem {lam : ι → ℝ} {K : Set (ι → ℝ)} {x : ι → ℝ}
    (hx : IsLexminMin lam K x) : x ∈ K :=
  hx.1

/-- Strict lexmin comparison against every other feasible point. -/
theorem IsLexminMin.lexminLt_of_ne {lam : ι → ℝ} {K : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx : IsLexminMin lam K x) (hy : y ∈ K) (hne : y ≠ x) : LexminLt lam x y :=
  hx.2 y hy hne

/-- Uniqueness of lexmin minimizers on any feasible set `K`. -/
theorem IsLexminMin.unique {lam : ι → ℝ} {K : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx : IsLexminMin lam K x) (hy : IsLexminMin lam K y) : x = y := by
  by_contra hne
  exact lexminLt_asymm (hx.2 y hy.1 (Ne.symm hne)) (hy.2 x hx.1 hne)

private noncomputable def lexminRefine (lam : ι → ℝ) (K₀ : Set (ι → ℝ)) :
    ℕ → Set (ι → ℝ)
  | 0 => K₀
  | k + 1 =>
    if hk : k < Fintype.card ι then
      {x ∈ lexminRefine lam K₀ k |
        ∀ y ∈ lexminRefine lam K₀ k,
          kthLargestRatio lam x ⟨k, hk⟩ ≤ kthLargestRatio lam y ⟨k, hk⟩}
    else
      lexminRefine lam K₀ k

private lemma lexminRefine_compact_nonempty {lam : ι → ℝ} {K₀ : Set (ι → ℝ)}
    (hcomp : IsCompact K₀) (hne : K₀.Nonempty) (k : ℕ) :
    IsCompact (lexminRefine lam K₀ k) ∧ (lexminRefine lam K₀ k).Nonempty := by
  induction k with
  | zero => exact ⟨hcomp, hne⟩
  | succ k ih =>
    rcases ih with ⟨hk_comp, hk_ne⟩
    by_cases hk : k < Fintype.card ι
    · simp only [lexminRefine, hk, ↓reduceDIte]
      have hcont : ContinuousOn (fun x ↦ kthLargestRatio lam x ⟨k, hk⟩) (lexminRefine lam K₀ k) :=
        (continuous_kthLargestRatio lam ⟨k, hk⟩).continuousOn
      obtain ⟨x₀, hx₀, hmin⟩ := hk_comp.exists_isMinOn hk_ne hcont
      have hsub_eq :
          {x ∈ lexminRefine lam K₀ k |
            ∀ y ∈ lexminRefine lam K₀ k,
              kthLargestRatio lam x ⟨k, hk⟩ ≤ kthLargestRatio lam y ⟨k, hk⟩} =
            lexminRefine lam K₀ k ∩
              (fun x ↦ kthLargestRatio lam x ⟨k, hk⟩) ⁻¹'
                Set.Iic (kthLargestRatio lam x₀ ⟨k, hk⟩) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
        refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, hle x₀ hx₀⟩,
          fun ⟨hx, hle⟩ ↦ ⟨hx, fun y hy ↦ hle.trans (hmin hy)⟩⟩
      rw [hsub_eq]
      have hclosed : IsClosed ((fun x ↦ kthLargestRatio lam x ⟨k, hk⟩) ⁻¹'
          Set.Iic (kthLargestRatio lam x₀ ⟨k, hk⟩)) :=
        isClosed_Iic.preimage (continuous_kthLargestRatio lam ⟨k, hk⟩)
      exact ⟨hk_comp.inter_right hclosed, ⟨x₀, hx₀, le_rfl⟩⟩
    · simp only [lexminRefine, hk, ↓reduceDIte]
      exact ⟨hk_comp, hk_ne⟩

private lemma lexminRefine_subset {lam : ι → ℝ} {K₀ : Set (ι → ℝ)} (k : ℕ) :
    lexminRefine lam K₀ (k + 1) ⊆ lexminRefine lam K₀ k := by
  by_cases hk : k < Fintype.card ι
  · simp only [lexminRefine, hk, ↓reduceDIte]
    exact fun _ hx ↦ hx.1
  · simp only [lexminRefine, hk, ↓reduceDIte]
    exact Subset.rfl

private lemma lexminRefine_antitone {lam : ι → ℝ} {K₀ : Set (ι → ℝ)} :
    Antitone (lexminRefine lam K₀) :=
  antitone_nat_of_succ_le fun k ↦ lexminRefine_subset k

private lemma mem_lexminRefine_of_eq {lam : ι → ℝ} {K₀ : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx_all : x ∈ lexminRefine lam K₀ (Fintype.card ι)) (hy₀ : y ∈ K₀) {k : ℕ}
    (hk : k ≤ Fintype.card ι)
    (heq : ∀ j : Fin (Fintype.card ι), j.1 < k →
      kthLargestRatio lam y j = kthLargestRatio lam x j) :
    y ∈ lexminRefine lam K₀ k := by
  induction k with
  | zero => exact hy₀
  | succ m ih =>
    have hm_lt : m < Fintype.card ι := hk
    have hy_m : y ∈ lexminRefine lam K₀ m :=
      ih (Nat.le_of_succ_le hk) fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)
    have hx_m1 : x ∈ lexminRefine lam K₀ (m + 1) :=
      lexminRefine_antitone hk hx_all
    simp only [lexminRefine, hm_lt, ↓reduceDIte, Set.mem_ofPred_eq] at hx_m1 ⊢
    refine ⟨hy_m, fun z hz ↦ ?_⟩
    rw [heq ⟨m, hm_lt⟩ (Nat.lt_succ_self m)]
    exact hx_m1.2 z hz

/-- **Existence and uniqueness of weighted lexmin minimizers**: if `[Fintype ι]`, all weights
`lam i` are strictly positive, and `K ⊆ ι → ℝ` is nonempty, closed, convex, and contained in the
nonnegative orthant, then `K` admits a unique lexmin minimizer with respect to `lam`. -/
theorem existsUnique_isLexminMin {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {K : Set (ι → ℝ)} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hK_nonneg : ∀ x ∈ K, ∀ i, 0 ≤ x i) :
    ∃! xStar : ι → ℝ, IsLexminMin lam K xStar := by
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ hx hy ↦ hx.unique hy)
  by_cases hEmpty : IsEmpty ι
  · obtain ⟨x₀, hx₀⟩ := hK_ne
    refine ⟨x₀, hx₀, fun y _ hne ↦ (hne (Subsingleton.elim y x₀)).elim⟩
  have hNonempty : Nonempty ι := not_isEmpty_iff.mp hEmpty
  -- Step 1: intersect `K` with a compact convex coordinate box `box` bounded by `x₀ ∈ K`.
  obtain ⟨x₀, hx₀⟩ := hK_ne
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (ratioVec lam x₀)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc 0 (M * lam i)
  let K₀ : Set (ι → ℝ) := K ∩ box
  have hx₀_box : x₀ ∈ box := fun i _ ↦ by
    refine ⟨hK_nonneg x₀ hx₀ i, ?_⟩
    have hle : ratioVec lam x₀ i ≤ M := Finset.le_sup' (ratioVec lam x₀) (Finset.mem_univ i)
    rw [ratioVec_apply] at hle
    exact (div_le_iff₀ (hlam i)).mp hle
  have hx₀_K₀ : x₀ ∈ K₀ := ⟨hx₀, hx₀_box⟩
  have hK₀_ne : K₀.Nonempty := ⟨x₀, hx₀_K₀⟩
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK₀_comp : IsCompact K₀ := hbox_comp.inter_left hK_closed
  have hbox_conv : Convex ℝ box := convex_pi fun _ _ ↦ convex_Icc _ _
  have hK₀_conv : Convex ℝ K₀ := hK_conv.inter hbox_conv
  -- Step 2: sequentially minimize `kthLargestRatio` on `K₀` to obtain `xStar`.
  obtain ⟨xStar, hxStar⟩ :=
    (lexminRefine_compact_nonempty (lam := lam) hK₀_comp hK₀_ne (Fintype.card ι)).2
  have hxStar_K₀ : xStar ∈ K₀ :=
    lexminRefine_antitone (Nat.zero_le (Fintype.card ι)) hxStar
  refine ⟨xStar, hxStar_K₀.1, fun y hyK hne ↦ ?_⟩
  -- Step 3: compare `xStar` against `y ∈ K \ {xStar}` inside vs. outside `K₀`.
  by_cases hyK₀ : y ∈ K₀
  · by_cases hall : ∀ k : Fin (Fintype.card ι),
        kthLargestRatio lam xStar k = kthLargestRatio lam y k
    · exfalso
      have hlev : ∀ z, levelSetSize lam xStar z = levelSetSize lam y z :=
        (forall_levelSetSize_eq_iff_forall_kthLargestRatio_eq lam xStar y).mpr hall
      have hn1 : ¬ LexminLt lam xStar y := by
        rintro ⟨z, hz, _⟩
        have := hlev z
        omega
      have hn2 : ¬ LexminLt lam y xStar := by
        rintro ⟨z, hz, _⟩
        have := hlev z
        omega
      have hm_lex : LexminLt lam (midpoint ℝ xStar y) xStar :=
        (lexminLt_midpoint_of_not_lexminLt_midpoint hne.symm hlam hn1 hn2).1
      have hm_K₀ : midpoint ℝ xStar y ∈ K₀ := hK₀_conv.midpoint_mem hxStar_K₀ hyK₀
      obtain ⟨k, hlt, hprev⟩ :=
        (lexminLt_iff_exists_kthLargestRatio_lt lam (midpoint ℝ xStar y) xStar).mp hm_lex
      have hm_ref : midpoint ℝ xStar y ∈ lexminRefine lam K₀ k.1 :=
        mem_lexminRefine_of_eq hxStar hm_K₀ (Nat.le_of_lt k.isLt)
          (fun j hj ↦ hprev j hj)
      have hxStar_ref : xStar ∈ lexminRefine lam K₀ (k.1 + 1) :=
        lexminRefine_antitone (Nat.succ_le_of_lt k.isLt) hxStar
      simp only [lexminRefine, k.isLt, ↓reduceDIte, Set.mem_ofPred_eq] at hxStar_ref
      have hle := hxStar_ref.2 (midpoint ℝ xStar y) hm_ref
      linarith
    · obtain ⟨k, hk_ne, hprev⟩ := exists_first_kthLargestRatio_ne hall
      have hy_ref : y ∈ lexminRefine lam K₀ k.1 :=
        mem_lexminRefine_of_eq hxStar hyK₀ (Nat.le_of_lt k.isLt)
          (fun j hj ↦ (hprev j hj).symm)
      have hxStar_ref : xStar ∈ lexminRefine lam K₀ (k.1 + 1) :=
        lexminRefine_antitone (Nat.succ_le_of_lt k.isLt) hxStar
      simp only [lexminRefine, k.isLt, ↓reduceDIte, Set.mem_ofPred_eq] at hxStar_ref
      have hle : kthLargestRatio lam xStar k ≤ kthLargestRatio lam y k := hxStar_ref.2 y hy_ref
      have hlt : kthLargestRatio lam xStar k < kthLargestRatio lam y k :=
        lt_of_le_of_ne hle hk_ne
      exact (lexminLt_iff_exists_kthLargestRatio_lt lam xStar y).mpr ⟨k, hlt, hprev⟩
  · have hnot_box : ¬ (y ∈ box) := fun hyb ↦ hyK₀ ⟨hyK, hyb⟩
    simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall,
      not_and, not_le] at hnot_box
    obtain ⟨i₀, hi₀⟩ := hnot_box
    have hi₀_gt : M < ratioVec lam y i₀ := by
      have hy_nn : 0 ≤ y i₀ := hK_nonneg y hyK i₀
      have hlt_mul : M * lam i₀ < y i₀ := hi₀ hy_nn
      exact (lt_div_iff₀ (hlam i₀)).mpr hlt_mul
    let My : ℝ := Finset.univ.sup' Finset.univ_nonempty (ratioVec lam y)
    have hM_lt_My : M < My := hi₀_gt.trans_le (Finset.le_sup' (ratioVec lam y) (Finset.mem_univ i₀))
    have hxStar_le_M : ∀ i : ι, ratioVec lam xStar i ≤ M := fun i ↦ by
      have hmem := hxStar_K₀.2 i (Set.mem_univ i)
      exact (div_le_iff₀ (hlam i)).mpr hmem.2
    refine ⟨My, ?_, fun z' hz' ↦ ?_⟩
    · have hx0 : levelSetSize lam xStar My = 0 :=
        levelSetSize_eq_zero_of_lt fun i ↦ (hxStar_le_M i).trans_lt hM_lt_My
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ratioVec lam y)
      have hy_pos : 0 < levelSetSize lam y My :=
        (levelSetSize_pos_iff lam y My).mpr ⟨j, le_of_eq hj⟩
      omega
    · have hx0 : levelSetSize lam xStar z' = 0 :=
        levelSetSize_eq_zero_of_lt fun i ↦ (hxStar_le_M i).trans_lt (hM_lt_My.trans hz')
      have hy0 : levelSetSize lam y z' = 0 :=
        levelSetSize_eq_zero_of_lt fun i ↦
          (Finset.le_sup' (ratioVec lam y) (Finset.mem_univ i)).trans_lt hz'
      rw [hx0, hy0]

end KthLargestAndMin

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma levelSetSize_fin2_eval (lam x : Fin 2 → ℝ) (z : ℝ) :
    levelSetSize lam x z =
      (if z ≤ x 0 / lam 0 then 1 else 0) + (if z ≤ x 1 / lam 1 then 1 else 0) := by
  rw [levelSetSize_def, Finset.card_filter, Fin.sum_univ_two]
  simp only [ratioVec_apply]
  by_cases h0 : z ≤ x 0 / lam 0 <;> by_cases h1 : z ≤ x 1 / lam 1 <;> simp [h0, h1]

private lemma levelSetSize_fin1_eval (lam x : Fin 1 → ℝ) (z : ℝ) :
    levelSetSize lam x z = if z ≤ x 0 / lam 0 then 1 else 0 := by
  rw [levelSetSize_def, Finset.card_filter, Fin.sum_univ_one]
  simp only [ratioVec_apply]
  by_cases h0 : z ≤ x 0 / lam 0 <;> simp [h0]

-- Positive comparison witnesses on `Fin 2 → ℝ`: `(2, 2)` strictly beats `(3, 1)` at threshold `3`,
-- and `(1, 3)` strictly beats `(2, 3)` at threshold `2` after tying at `3`.
example :
    LexminLt (![1, 1] : Fin 2 → ℝ) ![2, 2] ![3, 1] ∧
      LexminLt (![1, 1] : Fin 2 → ℝ) ![1, 3] ![2, 3] := by
  constructor
  · refine ⟨3, ?_, fun z' hz' ↦ ?_⟩
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      norm_num
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
      split_ifs <;> linarith
  · refine ⟨2, ?_, fun z' hz' ↦ ?_⟩
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      norm_num
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
      split_ifs <;> linarith

-- Positive weighted existence-uniqueness witness on `Fin 2 → ℝ`: on the unbounded closed convex
-- nonnegative polyhedron `{x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 3 ≤ x 0 + x 1}` with weights `lam = ![1, 2]`,
-- `![1, 2]` is the unique lexmin minimizer.
example :
    let lam : Fin 2 → ℝ := ![1, 2]
    let K : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 3 ≤ x 0 + x 1}
    IsLexminMin lam K ![1, 2] ∧ ∃! xStar : Fin 2 → ℝ, IsLexminMin lam K xStar := by
  intro lam K
  have hmin : IsLexminMin lam K ![1, 2] := by
    refine ⟨by norm_num [K], fun y hy hne ↦ ?_⟩
    have hgt : 1 < y 0 / 1 ∨ 1 < y 1 / 2 := by
      by_contra hle
      push Not at hle
      have h0 : y 0 ≤ 1 := by linarith [hle.1]
      have h1 : y 1 ≤ 2 := by linarith [hle.2]
      have hsum : y 0 + y 1 = 3 := le_antisymm (by linarith [h0, h1]) hy.2.2
      have heq0 : y 0 = 1 := by linarith [h0, h1, hsum]
      have heq1 : y 1 = 2 := by linarith [h0, h1, hsum]
      apply hne
      ext i
      fin_cases i <;> simp [heq0, heq1]
    let M := max (y 0 / 1) (y 1 / 2)
    have hM_gt : 1 < M := by
      rcases hgt with h0 | h1
      · exact h0.trans_le (le_max_left _ _)
      · exact h1.trans_le (le_max_right _ _)
    refine ⟨M, ?_, fun z' hz' ↦ ?_⟩
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
      have hn0 : ¬ (M ≤ 1) := not_le_of_gt hM_gt
      have hn1 : ¬ (M ≤ (2 : ℝ) / 2) := by norm_num; exact hM_gt
      simp only [hn0, hn1, ↓reduceIte, add_zero]
      rcases le_total (y 0 / 1) (y 1 / 2) with hle | hle
      · have hM1 : M ≤ y 1 / 2 := by simp [M, max_eq_right hle]
        simp [hM1]
      · have hM0 : M ≤ y 0 := by simp [M, max_eq_left hle]
        simp [hM0]
    · rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
      have hy0 : ¬ (z' ≤ y 0 / lam 0) :=
        not_le_of_gt ((le_max_left (y 0 / 1) (y 1 / 2)).trans_lt hz')
      have hy1 : ¬ (z' ≤ y 1 / lam 1) :=
        not_le_of_gt ((le_max_right (y 0 / 1) (y 1 / 2)).trans_lt hz')
      simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at hy0 hy1 ⊢
      have hn0 : ¬ (z' ≤ 1) := not_le_of_gt (hM_gt.trans hz')
      simp [hn0, hy0, hy1]
  exact ⟨hmin, existsUnique_of_exists_of_unique ⟨![1, 2], hmin⟩ (fun _ _ ha hb ↦ ha.unique hb)⟩

/-- **Sharpness of closedness in `existsUnique_isLexminMin`**: the bounded convex non-closed
interval `{x : Fin 1 → ℝ | 1 < x 0 ∧ x 0 < 2}` has no lexmin minimizer. -/
theorem not_exists_isLexminMin_fin1_Ioo :
    ¬ ∃ x : Fin 1 → ℝ, IsLexminMin (![1] : Fin 1 → ℝ) {y | 1 < y 0 ∧ y 0 < 2} x := by
  rintro ⟨x, hxK, hmin⟩
  let y : Fin 1 → ℝ := fun _ ↦ (1 + x 0) / 2
  have hyK : y ∈ {y : Fin 1 → ℝ | 1 < y 0 ∧ y 0 < 2} := by
    rw [Set.mem_ofPred_eq]
    simp only [y]
    exact ⟨by linarith [hxK.1], by linarith [hxK.2]⟩
  have hne : y ≠ x := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [y] at h0
    linarith [hxK.1]
  obtain ⟨z, hz_lt, _⟩ := hmin y hyK hne
  rw [levelSetSize_fin1_eval, levelSetSize_fin1_eval] at hz_lt
  simp only [Matrix.cons_val_zero, div_one, y] at hz_lt
  split_ifs at hz_lt with h1 h2 h3 <;> linarith [hxK.1]

/-- **Sharpness of convexity in `existsUnique_isLexminMin`**: the closed bounded non-convex set
`{![1, 3], ![3, 1]}` on `Fin 2 → ℝ` admits no lexmin minimizer. -/
theorem not_exists_isLexminMin_fin2_nonconvex :
    ¬ ∃ x : Fin 2 → ℝ, IsLexminMin (![1, 1] : Fin 2 → ℝ) {![1, 3], ![3, 1]} x := by
  rintro ⟨x, hxK, hmin⟩
  have heq : ∀ z : ℝ, levelSetSize (![1, 1] : Fin 2 → ℝ) ![1, 3] z =
      levelSetSize (![1, 1] : Fin 2 → ℝ) ![3, 1] z := fun z ↦ by
    rw [levelSetSize_fin2_eval, levelSetSize_fin2_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
    ring
  have hne : (![1, 3] : Fin 2 → ℝ) ≠ ![3, 1] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  rcases hxK with rfl | rfl
  · obtain ⟨z, hz, _⟩ := hmin ![3, 1] (Or.inr rfl) hne.symm
    rw [heq z] at hz
    exact lt_irrefl _ hz
  · obtain ⟨z, hz, _⟩ := hmin ![1, 3] (Or.inl rfl) hne
    rw [heq z] at hz
    exact lt_irrefl _ hz

/-- **Sharpness of nonnegativity in `existsUnique_isLexminMin`**: the closed convex set
`{x : Fin 1 → ℝ | x 0 ≤ 0}` failing `hK_nonneg` has no lexmin minimizer. -/
theorem not_exists_isLexminMin_fin1_nonpos :
    ¬ ∃ x : Fin 1 → ℝ, IsLexminMin (![1] : Fin 1 → ℝ) {y | y 0 ≤ 0} x := by
  rintro ⟨x, hxK, hmin⟩
  let y : Fin 1 → ℝ := fun _ ↦ x 0 - 1
  have hyK : y ∈ {y : Fin 1 → ℝ | y 0 ≤ 0} := by
    change x 0 - 1 ≤ 0
    linarith [show x 0 ≤ 0 from hxK]
  have hne : y ≠ x := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [y] at h0
    linarith
  obtain ⟨z, hz_lt, _⟩ := hmin y hyK hne
  rw [levelSetSize_fin1_eval, levelSetSize_fin1_eval] at hz_lt
  simp only [Matrix.cons_val_zero, div_one, y] at hz_lt
  split_ifs at hz_lt <;> linarith

/-- **Sharpness of strictly positive weights in `existsUnique_isLexminMin`**: when `lam = ![-1]`
on `Fin 1 → ℝ`, the closed convex nonnegative half-line `{x | 0 ≤ x 0}` has no lexmin
minimizer. -/
theorem not_exists_isLexminMin_fin1_neg_weight :
    ¬ ∃ x : Fin 1 → ℝ, IsLexminMin (![-1] : Fin 1 → ℝ) {y | 0 ≤ y 0} x := by
  rintro ⟨x, hxK, hmin⟩
  let y : Fin 1 → ℝ := fun _ ↦ x 0 + 1
  have hyK : y ∈ {y : Fin 1 → ℝ | 0 ≤ y 0} := by
    change 0 ≤ x 0 + 1
    linarith [show 0 ≤ x 0 from hxK]
  have hne : y ≠ x := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [y] at h0
    linarith
  obtain ⟨z, hz_lt, _⟩ := hmin y hyK hne
  rw [levelSetSize_fin1_eval, levelSetSize_fin1_eval] at hz_lt
  simp only [Matrix.cons_val_zero, div_neg, div_one, y] at hz_lt
  split_ifs at hz_lt <;> linarith

end Witnesses

end PaperLib.Optimization

end
