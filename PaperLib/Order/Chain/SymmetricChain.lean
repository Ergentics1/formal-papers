module

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.SetFamily.Sperner
public import PaperLib.Order.Monotone.UnimodalSequence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Symmetric Chain Decompositions of Graded Posets and Chain Products

This module develops symmetric rank-saturated chains and symmetric chain decompositions
(`IsRankSaturatedChain`, `IsSymmetricChain`, `IsSymmetricChainDecomp`) on arbitrary finite partial
orders equipped with a rank function `ρ : α → ℕ` and top rank `N : ℕ`, together with the
inductive nested-hook construction of de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk (1951) on
finite products of chains `(i : ι) → Fin (s i + 1)`:

1. **Rank layers, saturated chains, and symmetric chain decompositions**: `Order.rankLayer`,
   `Order.isAntichain_rankLayer`, `Order.IsRankSaturatedChain`, `Order.IsSymmetricChain`,
   `Order.chainMinRank`, and `Order.IsSymmetricChainDecomp`, plus the bijection
   `Order.rankLayerChainProdEquivBoundedWeakCompositions` to
   `Combinatorics.boundedWeakCompositions`.
2. **Universal consequences of any symmetric chain decomposition**: rank symmetry
   (`card_rankLayer_symm`), unimodality (`card_rankLayer_mono_le_half`,
   `card_rankLayer_anti_ge_half`, `card_rankLayer_le_middle`, `isModeOfFin_card_rankLayer`,
   `isUnimodalFin_card_rankLayer`), chain count (`card_eq_card_rankLayer_half`),
   first-difference chain-start counts (`card_chains_starting_at`), unique chain-length
   multiplicities (`count_chain_lengths`, `map_card_eq_of_isSymmetricChainDecomp`), Sperner
   (`card_antichain_le`), and strong $r$-Sperner (`card_le_of_isChainFree`) with sharpness on
   `centralRankUnion`.
3. **Nested-hook construction**: `Order.nestedHookStep` decomposes `C ×ˢ Finset.univ` in
   `α × Fin (s + 1)` into `min #C (s + 1)` disjoint symmetric chains of lengths
   `#C + s, #C + s - 2, ..., |#C - (s + 1)| + 1`; `Order.IsSymmetricChainDecomp.prod_fin` lifts
   SCDs inductively with explicit `Multiset` length-split identity; and
   `Order.exists_isSymmetricChainDecomp_chainProd` proves SCD existence, rank unimodality,
   Sperner, and strong $r$-Sperner for every finite product of chains.
4. **Non-vacuity witnesses**: positive and negative witnesses on `Fin 2 → Fin 3`.

## Main declarations

- `Order.chainProdRank`, `Order.rankLayer`,
  `Order.rankLayerChainProdEquivBoundedWeakCompositions`,
  `Order.card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions`,
  `Order.IsRankSaturatedChain`, `Order.IsSymmetricChain`, `Order.chainMinRank`,
  `Order.IsSymmetricChainDecomp`.
- `Order.IsSymmetricChainDecomp.card_rankLayer_symm`,
  `Order.IsSymmetricChainDecomp.card_rankLayer_mono_le_half`,
  `Order.IsSymmetricChainDecomp.card_rankLayer_anti_ge_half`,
  `Order.IsSymmetricChainDecomp.card_rankLayer_le_middle`,
  `Order.IsSymmetricChainDecomp.isModeOfFin_card_rankLayer`,
  `Order.IsSymmetricChainDecomp.isUnimodalFin_card_rankLayer`,
  `Order.IsSymmetricChainDecomp.card_eq_card_rankLayer_half`,
  `Order.IsSymmetricChainDecomp.card_chains_starting_at_zero`,
  `Order.IsSymmetricChainDecomp.card_chains_starting_at`,
  `Order.IsSymmetricChainDecomp.count_chain_lengths`,
  `Order.IsSymmetricChainDecomp.map_card_eq_of_isSymmetricChainDecomp`,
  `Order.IsSymmetricChainDecomp.card_antichain_le`, `Order.isAntichain_rankLayer`,
  `Order.centralRankIndices`, `Order.centralRankUnion`, `Order.isChainFree_centralRankUnion`,
  `Order.IsSymmetricChainDecomp.card_le_of_isChainFree`.
- `Order.nestedHookChain`, `Order.nestedHookStep`, `Order.nestedHookProd`,
  `Order.IsSymmetricChainDecomp.prod_fin`, `Order.IsSymmetricChainDecomp.map_card_prod_fin`,
  `Order.exists_isSymmetricChainDecomp_chainProd`, `Order.isUnimodalFin_card_rankLayer_chainProd`,
  `Order.card_antichain_le_chainProd`, `Order.card_le_of_isChainFree_chainProd`.
- `Order.exists_isSaturatedChain_and_not_fin_two_three`,
  `Order.exists_isSymmetricChain_and_not_fin_two_three`,
  `Order.exists_isSymmetricChainDecomp_and_not_fin_two_three`.
-/

@[expose] public section

open scoped Finset

namespace Order

/-! ### Finite chain products and coordinate-sum rank -/

section ChainProd

variable {ι : Type*} [Fintype ι]

/-- Coordinate-sum rank on a finite product of finite chains `(i : ι) → Fin (s i + 1)`. -/
def chainProdRank (s : ι → ℕ) (x : (i : ι) → Fin (s i + 1)) : ℕ := ∑ i, (x i : ℕ)

/-- Definitional unfolding of `Order.chainProdRank`. -/
theorem chainProdRank_def (s : ι → ℕ) (x : (i : ι) → Fin (s i + 1)) :
    chainProdRank s x = ∑ i, (x i : ℕ) := rfl

/-- Every element of `(i : ι) → Fin (s i + 1)` has rank at most `∑ i, s i`. -/
theorem chainProdRank_le_sum (s : ι → ℕ) (x : (i : ι) → Fin (s i + 1)) :
    chainProdRank s x ≤ ∑ i, s i :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).isLt

/-- `Order.chainProdRank s` is monotone under the coordinatewise order. -/
theorem chainProdRank_mono (s : ι → ℕ) : Monotone (chainProdRank s) := fun _ _ hxy ↦
  Finset.sum_le_sum fun i _ ↦ Fin.val_le_of_le (hxy i)

/-- `Order.chainProdRank s` is strictly monotone under the coordinatewise order. -/
theorem chainProdRank_strictMono (s : ι → ℕ) : StrictMono (chainProdRank s) := fun _ _ hxy ↦ by
  rw [Pi.lt_def] at hxy; rcases hxy with ⟨hle, i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ Fin.val_le_of_le (hle i)) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- An element of `(i : ι) → Fin (s i + 1)` has rank `0` if and only if it is `0`. -/
@[simp, grind =]
theorem chainProdRank_eq_zero_iff (s : ι → ℕ) (x : (i : ι) → Fin (s i + 1)) :
    chainProdRank s x = 0 ↔ x = 0 := by
  rw [chainProdRank_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i (Finset.mem_univ i)), fun h i _ ↦ by simp [h]⟩

/-- An element of `(i : ι) → Fin (s i + 1)` has top rank `∑ i, s i` if and only if every
coordinate equals `s i`. -/
@[simp, grind =]
theorem chainProdRank_eq_sum_iff (s : ι → ℕ) (x : (i : ι) → Fin (s i + 1)) :
    chainProdRank s x = ∑ i, s i ↔ ∀ i, (x i : ℕ) = s i := by
  rw [chainProdRank_def]
  refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i _ ↦ h i⟩
  by_contra hne
  have hsum := Finset.sum_lt_sum (fun j _ ↦ Nat.le_of_lt_succ (x j).isLt)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (Nat.le_of_lt_succ (x i).isLt) hne⟩
  omega

end ChainProd

/-! ### Rank layers, saturated chains, symmetric chains, and decompositions -/

section RankLayer

variable {α : Type*} [Fintype α]

/-- The $k$-th rank layer of `α` with respect to a rank function `ρ : α → ℕ`. -/
def rankLayer (ρ : α → ℕ) (k : ℕ) : Finset α := Finset.univ.filter fun x ↦ ρ x = k

/-- Definitional unfolding of `Order.rankLayer`. -/
theorem rankLayer_def (ρ : α → ℕ) (k : ℕ) :
    rankLayer ρ k = Finset.univ.filter fun x ↦ ρ x = k := rfl

/-- Membership characterization for `Order.rankLayer`. -/
@[simp, grind =]
theorem mem_rankLayer_iff {ρ : α → ℕ} {k : ℕ} {x : α} : x ∈ rankLayer ρ k ↔ ρ x = k := by
  simp [rankLayer]

/-- When `ρ` is strictly monotone on a partial order `α`, every rank layer is an antichain. -/
theorem isAntichain_rankLayer [PartialOrder α] {ρ : α → ℕ} (hρ : ∀ x y, x < y → ρ x < ρ y)
    (k : ℕ) : IsAntichain (· ≤ ·) (rankLayer ρ k : Set α) := by
  intro x hx y hy hne hle
  rw [Finset.mem_coe, mem_rankLayer_iff] at hx hy
  have := hρ x y (lt_of_le_of_ne hle hne); omega

end RankLayer

section ChainProdLayer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit bijection between the `k`-th rank layer `rankLayer (chainProdRank s) k` of a finite
chain product and `Combinatorics.boundedWeakCompositions s k`. -/
noncomputable def rankLayerChainProdEquivBoundedWeakCompositions (s : ι → ℕ) (k : ℕ) :
    rankLayer (chainProdRank s) k ≃ Combinatorics.boundedWeakCompositions s k where
  toFun x :=
    ⟨fun i ↦ (x.1 i : ℕ), Combinatorics.mem_boundedWeakCompositions_iff.mpr
      ⟨fun i ↦ Nat.le_of_lt_succ (x.1 i).isLt,
        (chainProdRank_def s x.1).symm.trans (mem_rankLayer_iff.mp x.2)⟩⟩
  invFun y :=
    ⟨fun i ↦
        ⟨y.1 i, Nat.lt_succ_of_le ((Combinatorics.mem_boundedWeakCompositions_iff.mp y.2).1 i)⟩,
      mem_rankLayer_iff.mpr ((chainProdRank_def s _).trans
        (Combinatorics.mem_boundedWeakCompositions_iff.mp y.2).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rankLayerChainProdEquivBoundedWeakCompositions_apply (s : ι → ℕ) (k : ℕ)
    (x : rankLayer (chainProdRank s) k) (i : ι) :
    (rankLayerChainProdEquivBoundedWeakCompositions s k x).1 i = (x.1 i : ℕ) :=
  rfl

@[simp]
theorem rankLayerChainProdEquivBoundedWeakCompositions_symm_apply (s : ι → ℕ) (k : ℕ)
    (y : Combinatorics.boundedWeakCompositions s k) (i : ι) :
    ((rankLayerChainProdEquivBoundedWeakCompositions s k).symm y).1 i =
      ⟨y.1 i, Nat.lt_succ_of_le ((Combinatorics.mem_boundedWeakCompositions_iff.mp y.2).1 i)⟩ :=
  rfl

/-- Exact cardinality equality between the `k`-th rank layer of `(i : ι) → Fin (s i + 1)` and
the capacity-bounded weak compositions `Combinatorics.boundedWeakCompositions s k`. -/
theorem card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions (s : ι → ℕ) (k : ℕ) :
    #(rankLayer (chainProdRank s) k) = #(Combinatorics.boundedWeakCompositions s k) := by
  have h := Fintype.card_congr (rankLayerChainProdEquivBoundedWeakCompositions s k)
  simpa only [Fintype.card_coe] using h

end ChainProdLayer

section ChainMinRank

/-- The minimum rank attained on a finite set `C`, defaulting to `0` when `C` is empty. -/
def chainMinRank {α : Type*} (ρ : α → ℕ) (C : Finset α) : ℕ :=
  if h : (C.image ρ).Nonempty then (C.image ρ).min' h else 0

/-- Definitional unfolding of `Order.chainMinRank`. -/
theorem chainMinRank_def {α : Type*} (ρ : α → ℕ) (C : Finset α) :
    chainMinRank ρ C = if h : (C.image ρ).Nonempty then (C.image ρ).min' h else 0 := rfl

/-- If `C.image ρ = Finset.Icc lo hi` with `lo ≤ hi`, then `chainMinRank ρ C = lo`. -/
theorem chainMinRank_eq_of_image_eq {α : Type*} {ρ : α → ℕ} {C : Finset α} {lo hi : ℕ}
    (hlo : lo ≤ hi) (himg : C.image ρ = Finset.Icc lo hi) : chainMinRank ρ C = lo := by
  have hne : (C.image ρ).Nonempty := by rw [himg]; exact ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩⟩
  simp only [chainMinRank_def, hne, ↓reduceDIte]
  refine le_antisymm (Finset.min'_le _ lo ?_) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  · rw [himg]; exact Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩
  · rw [himg, Finset.mem_Icc] at hy; exact hy.1

end ChainMinRank

section SymmetricChainDefs

variable {α : Type*} [PartialOrder α]

/-- A finite subset `C` of a partial order `α` is a rank-saturated chain with respect to
`ρ : α → ℕ` if it is a chain on which `ρ` is strictly monotone and whose rank image is an integer
interval `Finset.Icc lo hi` (including `∅ = Finset.Icc 1 0` when `C = ∅`). -/
def IsRankSaturatedChain (ρ : α → ℕ) (C : Finset α) : Prop :=
  IsChain (· ≤ ·) (C : Set α) ∧ (∀ x ∈ C, ∀ y ∈ C, x < y → ρ x < ρ y) ∧
    ∃ lo hi : ℕ, C.image ρ = Finset.Icc lo hi

/-- Definitional unfolding of `Order.IsRankSaturatedChain`. -/
theorem isRankSaturatedChain_def (ρ : α → ℕ) (C : Finset α) :
    IsRankSaturatedChain ρ C = (IsChain (· ≤ ·) (C : Set α) ∧
      (∀ x ∈ C, ∀ y ∈ C, x < y → ρ x < ρ y) ∧
      ∃ lo hi : ℕ, C.image ρ = Finset.Icc lo hi) := rfl

/-- Characterization of `Order.IsRankSaturatedChain`. -/
@[simp, grind =]
theorem isRankSaturatedChain_iff {ρ : α → ℕ} {C : Finset α} :
    IsRankSaturatedChain ρ C ↔ IsChain (· ≤ ·) (C : Set α) ∧
      (∀ x ∈ C, ∀ y ∈ C, x < y → ρ x < ρ y) ∧
      ∃ lo hi : ℕ, C.image ρ = Finset.Icc lo hi := Iff.rfl

/-- Every rank-saturated chain is a chain. -/
theorem IsRankSaturatedChain.isChain {ρ : α → ℕ} {C : Finset α}
    (hC : IsRankSaturatedChain ρ C) : IsChain (· ≤ ·) (C : Set α) := hC.1

/-- On a rank-saturated chain, `ρ` is strictly monotone. -/
theorem IsRankSaturatedChain.lt_of_lt {ρ : α → ℕ} {C : Finset α}
    (hC : IsRankSaturatedChain ρ C) {x y : α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x < y) :
    ρ x < ρ y := hC.2.1 x hx y hy hxy

/-- The rank function `ρ` is injective on any rank-saturated chain `C`. -/
theorem IsRankSaturatedChain.injOn {ρ : α → ℕ} {C : Finset α}
    (hC : IsRankSaturatedChain ρ C) : (C : Set α).InjOn ρ := by
  intro x hx y hy hxy
  rcases hC.isChain.total hx hy with hle | hle <;> rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact False.elim ((hC.lt_of_lt hx hy hlt).ne hxy)
  · rfl
  · exact False.elim ((hC.lt_of_lt hy hx hlt).ne hxy.symm)

/-- A finite subset `C` of `α` is a symmetric chain with respect to `(ρ, N)` if it is nonempty,
rank-saturated, and has rank image `Finset.Icc lo (N - lo)` for some `lo` with `2 * lo ≤ N`. -/
def IsSymmetricChain (ρ : α → ℕ) (N : ℕ) (C : Finset α) : Prop :=
  C.Nonempty ∧ IsRankSaturatedChain ρ C ∧
    ∃ lo : ℕ, 2 * lo ≤ N ∧ C.image ρ = Finset.Icc lo (N - lo)

/-- Definitional unfolding of `Order.IsSymmetricChain`. -/
theorem isSymmetricChain_def (ρ : α → ℕ) (N : ℕ) (C : Finset α) :
    IsSymmetricChain ρ N C = (C.Nonempty ∧ IsRankSaturatedChain ρ C ∧
      ∃ lo : ℕ, 2 * lo ≤ N ∧ C.image ρ = Finset.Icc lo (N - lo)) := rfl

/-- Characterization of `Order.IsSymmetricChain`. -/
@[simp, grind =]
theorem isSymmetricChain_iff {ρ : α → ℕ} {N : ℕ} {C : Finset α} :
    IsSymmetricChain ρ N C ↔ C.Nonempty ∧ IsRankSaturatedChain ρ C ∧
      ∃ lo : ℕ, 2 * lo ≤ N ∧ C.image ρ = Finset.Icc lo (N - lo) := Iff.rfl

/-- Every symmetric chain is nonempty. -/
theorem IsSymmetricChain.nonempty {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : C.Nonempty := hC.1

/-- Every symmetric chain is a rank-saturated chain. -/
theorem IsSymmetricChain.isSaturatedChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : IsRankSaturatedChain ρ C := hC.2.1

/-- Every symmetric chain is a chain. -/
theorem IsSymmetricChain.isChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : IsChain (· ≤ ·) (C : Set α) := hC.isSaturatedChain.isChain

/-- The rank function `ρ` is injective on any symmetric chain. -/
theorem IsSymmetricChain.injOn {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : (C : Set α).InjOn ρ := hC.isSaturatedChain.injOn

/-- The minimum rank `lo = chainMinRank ρ C` of a symmetric chain satisfies `2 * lo ≤ N`. -/
theorem IsSymmetricChain.two_mul_chainMinRank_le {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : 2 * chainMinRank ρ C ≤ N := by
  rcases hC.2.2 with ⟨lo, h2, himg⟩; rwa [chainMinRank_eq_of_image_eq (by omega) himg]

/-- The rank image of a symmetric chain `C` is
`Finset.Icc (chainMinRank ρ C) (N - chainMinRank ρ C)`. -/
theorem IsSymmetricChain.image_rank_eq {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) :
    C.image ρ = Finset.Icc (chainMinRank ρ C) (N - chainMinRank ρ C) := by
  rcases hC.2.2 with ⟨lo, h2, himg⟩; rwa [chainMinRank_eq_of_image_eq (by omega) himg]

/-- Membership characterization for the rank image of a symmetric chain. -/
theorem IsSymmetricChain.mem_image_rank_iff {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {k : ℕ} :
    k ∈ C.image ρ ↔ chainMinRank ρ C ≤ k ∧ k ≤ N - chainMinRank ρ C := by
  rw [hC.image_rank_eq, Finset.mem_Icc]

/-- Exact cardinality of a symmetric chain: `#C = N - 2 * chainMinRank ρ C + 1`. -/
theorem IsSymmetricChain.card_eq {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) : #C = N - 2 * chainMinRank ρ C + 1 := by
  have h2 := hC.two_mul_chainMinRank_le
  rw [← Finset.card_image_of_injOn hC.injOn, hC.image_rank_eq, Nat.card_Icc]; omega

/-- Every rank `k` between `chainMinRank ρ C` and `N - chainMinRank ρ C` is attained by a unique
element of the symmetric chain `C`. -/
theorem IsSymmetricChain.existsUnique_mem_rank {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {k : ℕ} (hk₁ : chainMinRank ρ C ≤ k)
    (hk₂ : k ≤ N - chainMinRank ρ C) : ∃! x, x ∈ C ∧ ρ x = k := by
  obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp (hC.mem_image_rank_iff.mpr ⟨hk₁, hk₂⟩)
  exact ⟨x, ⟨hx, hxk⟩, fun y ⟨hy, hyk⟩ ↦ hC.injOn hy hx (hyk.trans hxk.symm)⟩

/-- A symmetric chain decomposition of `(α, ρ, N)` is a pairwise-disjoint family `𝒞` of symmetric
chains covering `Finset.univ`. -/
def IsSymmetricChainDecomp [Fintype α] (ρ : α → ℕ) (N : ℕ)
    (𝒞 : Finset (Finset α)) : Prop := by
  classical
  exact (∀ C ∈ 𝒞, IsSymmetricChain ρ N C) ∧
    (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ

/-- Definitional unfolding of `Order.IsSymmetricChainDecomp`. -/
theorem isSymmetricChainDecomp_def [Fintype α] (ρ : α → ℕ) (N : ℕ)
    (𝒞 : Finset (Finset α)) :
    IsSymmetricChainDecomp ρ N 𝒞 = by
      classical
      exact ((∀ C ∈ 𝒞, IsSymmetricChain ρ N C) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ) := rfl

/-- Characterization of `Order.IsSymmetricChainDecomp` using an explicit `DecidableEq α`. -/
@[simp, grind =]
theorem isSymmetricChainDecomp_iff [Fintype α] [DecidableEq α] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} :
    IsSymmetricChainDecomp ρ N 𝒞 ↔ (∀ C ∈ 𝒞, IsSymmetricChain ρ N C) ∧
      (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ := by
  classical
  rw [isSymmetricChainDecomp_def]
  simp only [Finset.ext_iff, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]

section DecompBasic

variable [Fintype α] {ρ : α → ℕ} {N : ℕ} {𝒞 : Finset (Finset α)}

/-- Every member of a symmetric chain decomposition is a symmetric chain. -/
theorem IsSymmetricChainDecomp.isSymmetricChain (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {C : Finset α} (hC : C ∈ 𝒞) : IsSymmetricChain ρ N C := h𝒞.1 C hC

/-- The chains of a symmetric chain decomposition are pairwise disjoint. -/
theorem IsSymmetricChainDecomp.pairwiseDisjoint (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) :
    (𝒞 : Set (Finset α)).PairwiseDisjoint id := h𝒞.2.1

/-- The union of the chains in a symmetric chain decomposition is `Finset.univ`. -/
theorem IsSymmetricChainDecomp.biUnion_eq_univ [DecidableEq α]
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) : 𝒞.biUnion id = Finset.univ :=
  (isSymmetricChainDecomp_iff.mp h𝒞).2.2

/-- Every element `x : α` belongs to a unique chain `C ∈ 𝒞` of a symmetric chain decomposition. -/
theorem IsSymmetricChainDecomp.existsUnique_mem (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (x : α) :
    ∃! C, C ∈ 𝒞 ∧ x ∈ C := by
  classical
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h𝒞.biUnion_eq_univ.symm ▸ Finset.mem_univ x)
  exact ⟨C, ⟨hC, hxC⟩, fun D ⟨hD, hxD⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hD hC hne) hxD hxC⟩

end DecompBasic

end SymmetricChainDefs

/-! ### Order-isomorphism transport -/

section OrderIsoTransport

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

private lemma map_image_rank_eq (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) (C : Finset α) :
    (C.map e.toEquiv.toEmbedding).image ρβ = C.image ρα := by
  ext k; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a, ha, (hρ a).symm.trans hy⟩,
    fun ⟨a, ha, ha_eq⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, (hρ a).trans ha_eq⟩⟩

/-- Transporting a rank-saturated chain along an order isomorphism `e : α ≃o β`. -/
theorem OrderIso.isSaturatedChain_map (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) {C : Finset α} (hC : IsRankSaturatedChain ρα C) :
    IsRankSaturatedChain ρβ (C.map e.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hne; rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact (hC.isChain ha hb fun h ↦ hne (congrArg e h)).imp (e.monotone ·) (e.monotone ·)
  · intro x hx y hy hxy; rw [Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    change ρβ (e a) < ρβ (e b); rw [hρ a, hρ b]
    exact hC.lt_of_lt ha hb (e.lt_iff_lt.mp hxy)
  · rcases hC.2.2 with ⟨lo, hi, himg⟩
    exact ⟨lo, hi, (map_image_rank_eq e hρ C).trans himg⟩

/-- Transporting a symmetric chain along an order isomorphism `e : α ≃o β`. -/
theorem OrderIso.isSymmetricChain_map (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) {N : ℕ} {C : Finset α} (hC : IsSymmetricChain ρα N C) :
    IsSymmetricChain ρβ N (C.map e.toEquiv.toEmbedding) := by
  refine ⟨hC.nonempty.map (f := e.toEquiv.toEmbedding),
    OrderIso.isSaturatedChain_map e hρ hC.isSaturatedChain, ?_⟩
  rcases hC.2.2 with ⟨lo, h2, himg⟩
  exact ⟨lo, h2, (map_image_rank_eq e hρ C).trans himg⟩

/-- Transporting a symmetric chain decomposition along an order isomorphism `e : α ≃o β`. -/
theorem OrderIso.isSymmetricChainDecomp_map [Fintype α] [Fintype β] (e : α ≃o β)
    {ρα : α → ℕ} {ρβ : β → ℕ} (hρ : ∀ x, ρβ (e x) = ρα x) {N : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsSymmetricChainDecomp ρα N 𝒞) :
    IsSymmetricChainDecomp ρβ N
      (𝒞.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding) := by
  classical
  rw [isSymmetricChainDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro D hD; rw [Finset.mem_map] at hD; rcases hD with ⟨C, hC, rfl⟩
    exact OrderIso.isSymmetricChain_map e hρ (h𝒞.isSymmetricChain hC)
  · intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_map] at hD₁ hD₂
    rcases hD₁ with ⟨C₁, hC₁, rfl⟩; rcases hD₂ with ⟨C₂, hC₂, rfl⟩
    exact (Finset.disjoint_map e.toEquiv.toEmbedding).mpr
      (h𝒞.pairwiseDisjoint hC₁ hC₂ fun h ↦ hne (congrArg _ h))
  · ext y; simp only [Finset.mem_biUnion, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem (e.symm y)
    exact ⟨C.map e.toEquiv.toEmbedding, ⟨C, hC, rfl⟩,
      Finset.mem_map.mpr ⟨e.symm y, hxC, e.apply_symm_apply y⟩⟩

end OrderIsoTransport

/-! ### Consequences of any symmetric chain decomposition -/

section CentralRanks

/-- Central interval of `r` rank indices in `[0, N]`:
`Finset.Ico ((N + 1 - r) / 2) ((N + 1 - r) / 2 + r)`. -/
def centralRankIndices (N r : ℕ) : Finset ℕ :=
  Finset.Ico ((N + 1 - r) / 2) ((N + 1 - r) / 2 + r)

/-- Definitional unfolding of `Order.centralRankIndices`. -/
theorem centralRankIndices_def (N r : ℕ) :
    centralRankIndices N r = Finset.Ico ((N + 1 - r) / 2) ((N + 1 - r) / 2 + r) := rfl

/-- Membership characterization for `Order.centralRankIndices`. -/
@[simp, grind =]
theorem mem_centralRankIndices_iff {N r k : ℕ} :
    k ∈ centralRankIndices N r ↔ (N + 1 - r) / 2 ≤ k ∧ k < (N + 1 - r) / 2 + r := by
  rw [centralRankIndices_def, Finset.mem_Ico]

/-- Cardinality of `Order.centralRankIndices N r`. -/
@[simp]
theorem card_centralRankIndices (N r : ℕ) : #(centralRankIndices N r) = r := by
  rw [centralRankIndices_def, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Union of the `r` central rank layers in `(α, ρ, N)`. -/
def centralRankUnion {α : Type*} [Fintype α] (ρ : α → ℕ) (N r : ℕ) : Finset α :=
  Finset.univ.filter fun x ↦ ρ x ∈ centralRankIndices N r

/-- Definitional unfolding of `Order.centralRankUnion`. -/
theorem centralRankUnion_def {α : Type*} [Fintype α] (ρ : α → ℕ) (N r : ℕ) :
    centralRankUnion ρ N r = Finset.univ.filter fun x ↦ ρ x ∈ centralRankIndices N r := rfl

/-- Membership characterization for `Order.centralRankUnion`. -/
@[simp, grind =]
theorem mem_centralRankUnion_iff {α : Type*} [Fintype α] {ρ : α → ℕ} {N r : ℕ} {x : α} :
    x ∈ centralRankUnion ρ N r ↔ ρ x ∈ centralRankIndices N r := by simp [centralRankUnion]

/-- Exact cardinality of `Order.centralRankUnion` as the sum of central rank-layer sizes. -/
theorem card_centralRankUnion {α : Type*} [Fintype α] (ρ : α → ℕ) (N r : ℕ) :
    #(centralRankUnion ρ N r) = ∑ k ∈ centralRankIndices N r, #(rankLayer ρ k) := by
  classical
  have hunion : centralRankUnion ρ N r = (centralRankIndices N r).biUnion (rankLayer ρ) := by
    ext x; simp
  have hdisj : (centralRankIndices N r : Set ℕ).PairwiseDisjoint (rankLayer ρ) := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hxi hxj; rw [mem_rankLayer_iff] at hxi hxj; exact hij (hxi.symm.trans hxj)
  rw [hunion, Finset.card_biUnion hdisj]

/-- When `ρ` is strictly monotone, `centralRankUnion ρ N r` is `r`-chain-free. -/
theorem isChainFree_centralRankUnion {α : Type*} [Fintype α] [PartialOrder α] {ρ : α → ℕ}
    (hρ : ∀ x y, x < y → ρ x < ρ y) (N r : ℕ) :
    (centralRankUnion ρ N r : Set α).IsChainFree r := by
  rw [Set.isChainFree_iff]; intro f hmono
  by_contra hmem
  push Not at hmem
  have hstrict : StrictMono (ρ ∘ f) := fun _ _ hij ↦ hρ _ _ (hmono hij)
  let emb : Fin (r + 1) ↪ ℕ := ⟨ρ ∘ f, hstrict.injective⟩
  have hsub : Finset.univ.map emb ⊆ centralRankIndices N r := fun k hk ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact (mem_centralRankUnion_iff (ρ := ρ)).mp (Finset.mem_coe.mp (hmem i))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, card_centralRankIndices] at hcard
  omega

end CentralRanks

section ChainInter

private lemma card_inter_le_of_isChain_isChainFree {α : Type*} [PartialOrder α] [DecidableEq α]
    {r : ℕ} {A C : Finset α} (hA : (A : Set α).IsChainFree r)
    (hC : IsChain (· ≤ ·) (C : Set α)) : #(A ∩ C) ≤ r := by
  by_contra hgt
  have hle : r + 1 ≤ #(A ∩ C) := by omega
  let S := A ∩ C
  have hS_chain : IsChain (· ≤ ·) (S : Set α) := hC.mono fun _ hx ↦ (Finset.mem_inter.mp hx).2
  let instLin : LinearOrder S :=
    { le := fun x y ↦ x.1 ≤ y.1, lt := fun x y ↦ x.1 < y.1
      le_refl := fun _ ↦ le_rfl, le_trans := fun _ _ _ ↦ le_trans
      le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2)
      le_total := fun x y ↦ (eq_or_ne x.1 y.1).elim (fun h ↦ Or.inl h.le) (hS_chain x.2 y.2)
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
      toDecidableLE := fun _ _ ↦ Classical.propDecidable _
      toDecidableEq := fun _ _ ↦ Classical.propDecidable _
      toDecidableLT := fun _ _ ↦ Classical.propDecidable _ }
  let S' : Finset S := S.attach
  have hcardS' : #S' = #(A ∩ C) := Finset.card_attach (s := S)
  let iso : Fin #S' ≃o { x : S // x ∈ S' } := Finset.orderIsoOfFin S' rfl
  let emb : Fin (r + 1) → α := fun i ↦ (iso ⟨i.val, by omega⟩).1.1
  have hmono : StrictMono emb := fun i j hij ↦
    iso.strictMono (show (⟨i.val, _⟩ : Fin #S') < ⟨j.val, _⟩ from hij)
  obtain ⟨i, hi⟩ := Set.isChainFree_iff.mp hA emb hmono
  exact hi (Finset.mem_coe.mpr (Finset.mem_inter.mp (iso ⟨i.val, by omega⟩).1.2).1)

end ChainInter

section Consequences

variable {α : Type*} [Fintype α] [PartialOrder α] {ρ : α → ℕ} {N : ℕ}
  {𝒞 : Finset (Finset α)}

/-- Bijective counting identity: `#(rankLayer ρ k)` equals the number of chains in `𝒞` whose
rank image contains `k`. -/
theorem IsSymmetricChainDecomp.card_rankLayer_eq_card_filter
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (k : ℕ) :
    #(rankLayer ρ k) = #(𝒞.filter fun C ↦ k ∈ C.image ρ) := by
  classical
  refine Finset.card_bij (fun x _ ↦ Classical.choose (h𝒞.existsUnique_mem x)) ?_ ?_ ?_
  · intro x hx
    have hspec := (Classical.choose_spec (h𝒞.existsUnique_mem x)).1
    exact Finset.mem_filter.mpr
      ⟨hspec.1, Finset.mem_image.mpr ⟨x, hspec.2, mem_rankLayer_iff.mp hx⟩⟩
  · intro x hx y hy heq
    have hxspec := (Classical.choose_spec (h𝒞.existsUnique_mem x)).1
    have hyspec := (Classical.choose_spec (h𝒞.existsUnique_mem y)).1
    exact (h𝒞.isSymmetricChain hxspec.1).injOn hxspec.2 (heq ▸ hyspec.2)
      ((mem_rankLayer_iff.mp hx).trans (mem_rankLayer_iff.mp hy).symm)
  · intro C hC; rw [Finset.mem_filter] at hC
    obtain ⟨x, hxC, hxk⟩ := Finset.mem_image.mp hC.2
    exact ⟨x, mem_rankLayer_iff.mpr hxk,
      ((Classical.choose_spec (h𝒞.existsUnique_mem x)).2 C ⟨hC.1, hxC⟩).symm⟩

/-- Rank-layer symmetry: for `k ≤ N`, `#(rankLayer ρ k) = #(rankLayer ρ (N - k))`. -/
theorem IsSymmetricChainDecomp.card_rankLayer_symm (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {k : ℕ} (hk : k ≤ N) : #(rankLayer ρ k) = #(rankLayer ρ (N - k)) := by
  rw [h𝒞.card_rankLayer_eq_card_filter, h𝒞.card_rankLayer_eq_card_filter]
  congr 1; ext C; simp only [Finset.mem_filter, and_congr_right_iff]; intro hC
  have hsym := h𝒞.isSymmetricChain hC
  have h2 := hsym.two_mul_chainMinRank_le
  rw [hsym.mem_image_rank_iff, hsym.mem_image_rank_iff]; omega

/-- Monotonicity of rank-layer sizes up to the middle rank `N / 2`. -/
theorem IsSymmetricChainDecomp.card_rankLayer_mono_le_half (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N / 2) : #(rankLayer ρ j) ≤ #(rankLayer ρ k) := by
  rw [h𝒞.card_rankLayer_eq_card_filter, h𝒞.card_rankLayer_eq_card_filter]
  refine Finset.card_le_card fun C hC ↦ ?_; rw [Finset.mem_filter] at hC ⊢
  have hsym := h𝒞.isSymmetricChain hC.1
  have h2 := hsym.two_mul_chainMinRank_le
  have hj := hsym.mem_image_rank_iff.mp hC.2
  exact ⟨hC.1, hsym.mem_image_rank_iff.mpr ⟨hj.1.trans hjk, by omega⟩⟩

/-- Antitonicity of rank-layer sizes from `N / 2` up to `N`. -/
theorem IsSymmetricChainDecomp.card_rankLayer_anti_ge_half (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {j k : ℕ} (hj : N / 2 ≤ j) (hjk : j ≤ k) (hk : k ≤ N) :
    #(rankLayer ρ k) ≤ #(rankLayer ρ j) := by
  rcases eq_or_lt_of_le hj with rfl | hj_gt
  · by_cases hlt : N - k ≤ N / 2
    · rw [h𝒞.card_rankLayer_symm hk]; exact h𝒞.card_rankLayer_mono_le_half hlt le_rfl
    · rcases show k = N / 2 ∨ k = N - N / 2 by omega with rfl | rfl
      · exact le_rfl
      · rw [← h𝒞.card_rankLayer_symm (Nat.div_le_self N 2)]
  · rw [h𝒞.card_rankLayer_symm hk, h𝒞.card_rankLayer_symm (hjk.trans hk)]
    exact h𝒞.card_rankLayer_mono_le_half (by omega) (by omega)

/-- Every rank layer has cardinality at most that of the middle rank layer `N / 2`. -/
theorem IsSymmetricChainDecomp.card_rankLayer_le_middle (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    (k : ℕ) : #(rankLayer ρ k) ≤ #(rankLayer ρ (N / 2)) := by
  rcases le_or_gt k N with hk | hk
  · rcases le_or_gt k (N / 2) with hhalf | hhalf
    · exact h𝒞.card_rankLayer_mono_le_half hhalf le_rfl
    · exact h𝒞.card_rankLayer_anti_ge_half le_rfl hhalf.le hk
  · have hempty : rankLayer ρ k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x
      have := (h𝒞.isSymmetricChain hC).mem_image_rank_iff.mp
        (Finset.mem_image.mpr ⟨x, hxC, mem_rankLayer_iff.mp hx⟩)
      omega
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Both `N / 2` and `(N + 1) / 2` are modes of the rank-layer cardinality sequence
`k ↦ #(rankLayer ρ k)` on `Fin (N + 1)`. -/
theorem IsSymmetricChainDecomp.isModeOfFin_card_rankLayer (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) :
    IsModeOfFin (fun k : Fin (N + 1) ↦ #(rankLayer ρ k.1)) ⟨N / 2, by omega⟩ ∧
      IsModeOfFin (fun k : Fin (N + 1) ↦ #(rankLayer ρ k.1)) ⟨(N + 1) / 2, by omega⟩ := by
  refine ⟨⟨fun i j hij hjk ↦ h𝒞.card_rankLayer_mono_le_half hij hjk,
      fun i j hki hij ↦ h𝒞.card_rankLayer_anti_ge_half hki hij (Nat.le_of_lt_succ j.isLt)⟩,
    ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩⟩
  · dsimp only
    have hij' : i.1 ≤ j.1 := Fin.val_le_of_le hij
    have hjk' : j.1 ≤ (N + 1) / 2 := Fin.val_le_of_le hjk
    rcases le_or_gt j.1 (N / 2) with hj_le | hj_gt
    · exact h𝒞.card_rankLayer_mono_le_half hij' hj_le
    · have hj_leN : j.1 ≤ N := Nat.le_of_lt_succ j.isLt
      have hj_eq : j.1 = (N + 1) / 2 := by omega
      rcases show i.1 ≤ N / 2 ∨ i.1 = (N + 1) / 2 by omega with hi_half | hi_eq
      · rw [h𝒞.card_rankLayer_symm hj_leN]
        exact h𝒞.card_rankLayer_mono_le_half (by omega) (by omega)
      · rw [hi_eq, hj_eq]
  · have hki' : (N + 1) / 2 ≤ i.1 := Fin.val_le_of_le hki
    exact h𝒞.card_rankLayer_anti_ge_half (by omega) hij (Nat.le_of_lt_succ j.isLt)

/-- Any symmetric chain decomposition witnesses unimodality (`IsUnimodalFin`) of the rank-layer
cardinality sequence `k ↦ #(rankLayer ρ k)` on `Fin (N + 1)`. -/
theorem IsSymmetricChainDecomp.isUnimodalFin_card_rankLayer (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) :
    IsUnimodalFin (fun k : Fin (N + 1) ↦ #(rankLayer ρ k.1)) :=
  ⟨⟨N / 2, by omega⟩, h𝒞.isModeOfFin_card_rankLayer.1⟩

/-- The number of chains in any symmetric chain decomposition equals `#(rankLayer ρ (N / 2))`. -/
theorem IsSymmetricChainDecomp.card_eq_card_rankLayer_half
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) : #𝒞 = #(rankLayer ρ (N / 2)) := by
  rw [h𝒞.card_rankLayer_eq_card_filter]; congr 1; ext C; simp only [Finset.mem_filter]
  refine ⟨fun hC ↦ ⟨hC, ?_⟩, And.left⟩
  have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
  exact hsym.mem_image_rank_iff.mpr ⟨by omega, by omega⟩

/-- The number of chains in `𝒞` with minimum rank `0` equals `#(rankLayer ρ 0)`. -/
theorem IsSymmetricChainDecomp.card_chains_starting_at_zero
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) :
    #(𝒞.filter fun C ↦ chainMinRank ρ C = 0) = #(rankLayer ρ 0) := by
  rw [h𝒞.card_rankLayer_eq_card_filter]; congr 1; ext C
  simp only [Finset.mem_filter, and_congr_right_iff]; intro hC
  have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
  rw [hsym.mem_image_rank_iff]; omega

/-- First-difference identity for chain starts: for `k ≤ N / 2`, the number of chains in `𝒞`
starting at rank `k` equals `#(rankLayer ρ 0)` when `k = 0`, and
`#(rankLayer ρ k) - #(rankLayer ρ (k - 1))` when `1 ≤ k`. -/
theorem IsSymmetricChainDecomp.card_chains_starting_at (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {k : ℕ} (hk : k ≤ N / 2) :
    #(𝒞.filter fun C ↦ chainMinRank ρ C = k) =
      if k = 0 then #(rankLayer ρ 0) else #(rankLayer ρ k) - #(rankLayer ρ (k - 1)) := by
  classical
  split_ifs with hk0
  · subst hk0; exact h𝒞.card_chains_starting_at_zero
  · have hmono : #(rankLayer ρ (k - 1)) ≤ #(rankLayer ρ k) :=
      h𝒞.card_rankLayer_mono_le_half (Nat.sub_le k 1) hk
    have hsplit : (𝒞.filter fun C ↦ k ∈ C.image ρ) =
        (𝒞.filter fun C ↦ (k - 1) ∈ C.image ρ) ∪ (𝒞.filter fun C ↦ chainMinRank ρ C = k) := by
      ext C; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ⟨hC, hk_mem⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
        rw [hsym.mem_image_rank_iff] at hk_mem
        rcases eq_or_lt_of_le hk_mem.1 with hmin | hmin
        · exact Or.inr ⟨hC, hmin⟩
        · exact Or.inl ⟨hC, hsym.mem_image_rank_iff.mpr ⟨by omega, by omega⟩⟩
      · rcases h with ⟨hC, hprev⟩ | ⟨hC, hmin⟩
        · have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
          rw [hsym.mem_image_rank_iff] at hprev
          exact ⟨hC, hsym.mem_image_rank_iff.mpr ⟨by omega, by omega⟩⟩
        · have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
          exact ⟨hC, hsym.mem_image_rank_iff.mpr ⟨hmin.le, by omega⟩⟩
    have hdisj : Disjoint (𝒞.filter fun C ↦ (k - 1) ∈ C.image ρ)
        (𝒞.filter fun C ↦ chainMinRank ρ C = k) := by
      rw [Finset.disjoint_left]; intro C h1 h2; rw [Finset.mem_filter] at h1 h2
      have := (h𝒞.isSymmetricChain h1.1).mem_image_rank_iff.mp h1.2; omega
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, ← h𝒞.card_rankLayer_eq_card_filter,
      ← h𝒞.card_rankLayer_eq_card_filter] at hcard
    omega

/-- For `k ≤ N / 2`, the number of chains in `𝒞` of cardinality `N - 2 * k + 1` equals the number
of chains in `𝒞` starting at rank `k`. -/
theorem IsSymmetricChainDecomp.count_chain_lengths (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {k : ℕ} (hk : k ≤ N / 2) :
    #(𝒞.filter fun C ↦ #C = N - 2 * k + 1) = #(𝒞.filter fun C ↦ chainMinRank ρ C = k) := by
  congr 1; ext C; simp only [Finset.mem_filter, and_congr_right_iff]; intro hC
  have hsym := h𝒞.isSymmetricChain hC; have h2 := hsym.two_mul_chainMinRank_le
  rw [hsym.card_eq]; omega

/-- Uniqueness of chain-length multiplicities: any two symmetric chain decompositions `𝒞₁, 𝒞₂` of
`(α, ρ, N)` have the same multiset of chain cardinalities. -/
theorem IsSymmetricChainDecomp.map_card_eq_of_isSymmetricChainDecomp
    {𝒞₁ 𝒞₂ : Finset (Finset α)} (h𝒞₁ : IsSymmetricChainDecomp ρ N 𝒞₁)
    (h𝒞₂ : IsSymmetricChainDecomp ρ N 𝒞₂) :
    𝒞₁.val.map Finset.card = 𝒞₂.val.map Finset.card := by
  classical
  ext m
  have hcnt : ∀ 𝒟 : Finset (Finset α),
      (𝒟.val.map Finset.card).count m = #(𝒟.filter fun C ↦ #C = m) := fun 𝒟 ↦ by
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]; congr 1; ext C; simp [eq_comm]
  rw [hcnt 𝒞₁, hcnt 𝒞₂]
  by_cases hm : ∃ k ≤ N / 2, m = N - 2 * k + 1
  · rcases hm with ⟨k, hk, rfl⟩
    rw [h𝒞₁.count_chain_lengths hk, h𝒞₂.count_chain_lengths hk,
      h𝒞₁.card_chains_starting_at hk, h𝒞₂.card_chains_starting_at hk]
  · have hzero : ∀ 𝒟, IsSymmetricChainDecomp ρ N 𝒟 → (𝒟.filter fun C ↦ #C = m) = ∅ :=
      fun 𝒟 h𝒟 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦ by
        rw [Finset.mem_filter] at hC; have hsym := h𝒟.isSymmetricChain hC.1
        exact hm ⟨chainMinRank ρ C, by have := hsym.two_mul_chainMinRank_le; omega,
          hC.2.symm.trans hsym.card_eq⟩
    rw [hzero 𝒞₁ h𝒞₁, hzero 𝒞₂ h𝒞₂]

private lemma card_eq_sum_card_inter [DecidableEq α]
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (A : Finset α) : #A = ∑ C ∈ 𝒞, #(A ∩ C) := by
  have hpart : A = 𝒞.biUnion fun C ↦ A ∩ C := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x; exact ⟨C, hC, hx, hxC⟩
  have hdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint fun C ↦ A ∩ C := fun C₁ hC₁ C₂ hC₂ hne ↦
    (h𝒞.pairwiseDisjoint hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion hdisj

/-- Sperner property from any symmetric chain decomposition: every antichain `A` has cardinality at
most `#(rankLayer ρ (N / 2))`. -/
theorem IsSymmetricChainDecomp.card_antichain_le (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {A : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α)) :
    #A ≤ #(rankLayer ρ (N / 2)) := by
  classical
  have hle : ∀ C ∈ 𝒞, #(A ∩ C) ≤ 1 := fun C hC ↦ Finset.card_le_one.mpr fun x hx y hy ↦ by
    rw [Finset.mem_inter] at hx hy; by_contra hne
    rcases (h𝒞.isSymmetricChain hC).isChain hx.2 hy.2 hne with hxy | hyx
    · exact hA hx.1 hy.1 hne hxy
    · exact hA hy.1 hx.1 (Ne.symm hne) hyx
  calc #A = ∑ C ∈ 𝒞, #(A ∩ C) := card_eq_sum_card_inter h𝒞 A
    _ ≤ ∑ _C ∈ 𝒞, 1 := Finset.sum_le_sum hle
    _ = #𝒞 := by simp
    _ = #(rankLayer ρ (N / 2)) := h𝒞.card_eq_card_rankLayer_half

private lemma min_card_eq_card_inter_centralRankIndices {r lo N : ℕ}
    (hr₂ : r ≤ N + 1) (h2 : 2 * lo ≤ N) :
    min r (N - 2 * lo + 1) = #(Finset.Icc lo (N - lo) ∩ centralRankIndices N r) := by
  have hIcc : Finset.Icc lo (N - lo) = Finset.Ico lo (N - lo + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, centralRankIndices_def]
  set a := (N + 1 - r) / 2
  by_cases hlo : lo ≤ a
  · have hsub : Finset.Ico a (a + r) ⊆ Finset.Ico lo (N - lo + 1) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx ⊢; omega
    rw [Finset.inter_eq_right.mpr hsub, Nat.card_Ico, Nat.add_sub_cancel_left]
    exact min_eq_left (by omega)
  · have hsub : Finset.Ico lo (N - lo + 1) ⊆ Finset.Ico a (a + r) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx ⊢; omega
    rw [Finset.inter_eq_left.mpr hsub, Nat.card_Ico,
      show N - lo + 1 - lo = N - 2 * lo + 1 by omega]
    exact min_eq_right (by omega)

/-- Strong $r$-Sperner property from any symmetric chain decomposition: for `r ≤ N + 1`, any
`r`-chain-free finite set `A` has size at most the sum of the `r` central rank-layer sizes. -/
theorem IsSymmetricChainDecomp.card_le_of_isChainFree (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞)
    {r : ℕ} (hr₂ : r ≤ N + 1) {A : Finset α}
    (hA : (A : Set α).IsChainFree r) :
    #A ≤ ∑ k ∈ centralRankIndices N r, #(rankLayer ρ k) := by
  classical
  have hbound : ∀ C ∈ 𝒞, #(A ∩ C) ≤ #(C.image ρ ∩ centralRankIndices N r) := fun C hC ↦ by
    have hsym := h𝒞.isSymmetricChain hC
    have h1 : #(A ∩ C) ≤ min r #C :=
      le_min (card_inter_le_of_isChain_isChainFree hA hsym.isChain)
        (Finset.card_le_card Finset.inter_subset_right)
    rwa [hsym.card_eq, min_card_eq_card_inter_centralRankIndices hr₂ hsym.two_mul_chainMinRank_le,
      ← hsym.image_rank_eq] at h1
  calc #A = ∑ C ∈ 𝒞, #(A ∩ C) := card_eq_sum_card_inter h𝒞 A
    _ ≤ ∑ C ∈ 𝒞, #(C.image ρ ∩ centralRankIndices N r) := Finset.sum_le_sum hbound
    _ = ∑ C ∈ 𝒞, ∑ k ∈ centralRankIndices N r, if k ∈ C.image ρ then 1 else 0 :=
        Finset.sum_congr rfl fun C _ ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ k ∈ centralRankIndices N r, ∑ C ∈ 𝒞, if k ∈ C.image ρ then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ k ∈ centralRankIndices N r, #(rankLayer ρ k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.card_filter, h𝒞.card_rankLayer_eq_card_filter]

end Consequences

/-! ### The nested-hook construction and finite products of chains -/

section NestedHookDef

variable {α : Type*}

/-- The $j$-th nested hook in `C ×ˢ Finset.univ` (`Fin (s + 1)`), defined as the fiber where
`min y.val (N - chainMinRank ρ C - ρ x) = j`. -/
def nestedHookChain (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s j : ℕ) :
    Finset (α × Fin (s + 1)) :=
  (C ×ˢ (Finset.univ : Finset (Fin (s + 1)))).filter
    fun p ↦ min p.2.val (N - chainMinRank ρ C - ρ p.1) = j

/-- Definitional unfolding of `Order.nestedHookChain`. -/
theorem nestedHookChain_def (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s j : ℕ) :
    nestedHookChain ρ N C s j = (C ×ˢ (Finset.univ : Finset (Fin (s + 1)))).filter
      fun p ↦ min p.2.val (N - chainMinRank ρ C - ρ p.1) = j := rfl

/-- Membership characterization for `Order.nestedHookChain`. -/
@[simp, grind =]
theorem mem_nestedHookChain_iff {ρ : α → ℕ} {N : ℕ} {C : Finset α} {s j : ℕ}
    {p : α × Fin (s + 1)} :
    p ∈ nestedHookChain ρ N C s j ↔
      p.1 ∈ C ∧ min p.2.val (N - chainMinRank ρ C - ρ p.1) = j := by simp [nestedHookChain]

/-- The collection of `min #C (s + 1)` nested hooks decomposing `C ×ˢ Finset.univ` in
`α × Fin (s + 1)`. -/
noncomputable def nestedHookStep (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s : ℕ) :
    Finset (Finset (α × Fin (s + 1))) := by
  classical
  exact (Finset.range (min #C (s + 1))).image fun j ↦ nestedHookChain ρ N C s j

/-- Definitional unfolding of `Order.nestedHookStep`. -/
theorem nestedHookStep_def (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s : ℕ) :
    nestedHookStep ρ N C s = by
      classical
      exact (Finset.range (min #C (s + 1))).image fun j ↦ nestedHookChain ρ N C s j := rfl

/-- Lifting a symmetric chain decomposition `𝒞` of `(α, ρ, N)` to `α × Fin (s + 1)` via
`nestedHookStep`. -/
noncomputable def nestedHookProd (ρ : α → ℕ) (N : ℕ) (𝒞 : Finset (Finset α)) (s : ℕ) :
    Finset (Finset (α × Fin (s + 1))) := by
  classical
  exact 𝒞.biUnion fun C ↦ nestedHookStep ρ N C s

/-- Definitional unfolding of `Order.nestedHookProd`. -/
theorem nestedHookProd_def (ρ : α → ℕ) (N : ℕ) (𝒞 : Finset (Finset α)) (s : ℕ) :
    nestedHookProd ρ N 𝒞 s = by
      classical
      exact 𝒞.biUnion fun C ↦ nestedHookStep ρ N C s := rfl

/-- Distinct indices `j₁, j₂` yield disjoint nested hooks. -/
theorem disjoint_nestedHookChain (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s : ℕ)
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (nestedHookChain ρ N C s j₁) (nestedHookChain ρ N C s j₂) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_nestedHookChain_iff] at h1 h2; exact hne (h1.2.symm.trans h2.2)

/-- Pairwise disjointness of `nestedHookStep ρ N C s`. -/
theorem pairwiseDisjoint_nestedHookStep (ρ : α → ℕ) (N : ℕ) (C : Finset α) (s : ℕ) :
    (nestedHookStep ρ N C s : Set (Finset (α × Fin (s + 1)))).PairwiseDisjoint id := by
  classical
  intro D₁ hD₁ D₂ hD₂ hne
  rw [Finset.mem_coe, nestedHookStep_def, Finset.mem_image] at hD₁ hD₂
  rcases hD₁ with ⟨j₁, _, rfl⟩; rcases hD₂ with ⟨j₂, _, rfl⟩
  exact disjoint_nestedHookChain ρ N C s fun h ↦ hne (congrArg _ h)

end NestedHookDef

section NestedHook

variable {α : Type*} [PartialOrder α]

private lemma image_rank_nestedHookChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {s j : ℕ} (hj : j < min #C (s + 1)) :
    (nestedHookChain ρ N C s j).image (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) =
      Finset.Icc (chainMinRank ρ C + j) (N + s - (chainMinRank ρ C + j)) := by
  let lo := chainMinRank ρ C
  have h2 : 2 * lo ≤ N := hC.two_mul_chainMinRank_le
  have hcard : #C = N - 2 * lo + 1 := hC.card_eq
  have hjC : j < #C := lt_of_lt_of_le hj (min_le_left _ _)
  have hjs : j < s + 1 := lt_of_lt_of_le hj (min_le_right _ _)
  have hmem_rank : ∀ m, lo ≤ m → m ≤ N - lo → ∃ x ∈ C, ρ x = m := fun m hm₁ hm₂ ↦
    Finset.mem_image.mp (hC.mem_image_rank_iff.mpr ⟨hm₁, hm₂⟩)
  ext k; simp only [Finset.mem_image, mem_nestedHookChain_iff, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, ⟨hxC, hmin⟩, rfl⟩
    dsimp only at hmin ⊢
    have hxk : lo ≤ ρ x ∧ ρ x ≤ N - lo :=
      hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hxC)
    have hmin_le : j ≤ y.val ∧ j ≤ N - lo - ρ x :=
      ⟨hmin ▸ min_le_left _ _, hmin ▸ min_le_right _ _⟩
    have hy_le : y.val ≤ s := Nat.le_of_lt_succ y.isLt
    omega
  · rintro ⟨hk₁, hk₂⟩
    by_cases hk_split : k ≤ N - lo
    · obtain ⟨x, hxC, hxk⟩ := hmem_rank (k - j) (by omega) (by omega)
      refine ⟨(x, ⟨j, hjs⟩), ⟨hxC, ?_⟩, by dsimp only; omega⟩
      change min j (N - lo - ρ x) = j; rw [hxk]; exact min_eq_left (by omega)
    · obtain ⟨x, hxC, hxk⟩ := hmem_rank (N - lo - j) (by omega) (by omega)
      refine ⟨(x, ⟨k - (N - lo - j), by omega⟩), ⟨hxC, ?_⟩, by dsimp only; omega⟩
      change min (k - (N - lo - j)) (N - lo - ρ x) = j
      rw [hxk, show N - lo - (N - lo - j) = j by omega]; exact min_eq_right (by omega)

/-- Each nested hook `nestedHookChain ρ N C s j` with `j < min #C (s + 1)` is a symmetric chain in
`α × Fin (s + 1)` with respect to `fun p ↦ ρ p.1 + p.2.val` and top rank `N + s`. -/
theorem isSymmetricChain_nestedHookChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {s j : ℕ} (hj : j < min #C (s + 1)) :
    IsSymmetricChain (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) (N + s)
      (nestedHookChain ρ N C s j) := by
  let lo := chainMinRank ρ C
  have h2 : 2 * lo ≤ N := hC.two_mul_chainMinRank_le
  have hcard : #C = N - 2 * lo + 1 := hC.card_eq
  have hjC : j < #C := lt_of_lt_of_le hj (min_le_left _ _)
  have hjs : j < s + 1 := lt_of_lt_of_le hj (min_le_right _ _)
  have h2lo_j : 2 * (lo + j) ≤ N + s := by omega
  have himg := image_rank_nestedHookChain hC hj
  have hne : (nestedHookChain ρ N C s j).Nonempty := Finset.image_nonempty.mp
    ⟨lo + j, himg ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hchain : IsChain (· ≤ ·) (nestedHookChain ρ N C s j : Set (α × Fin (s + 1))) := by
    intro p₁ hp₁ p₂ hp₂ _
    rw [Finset.mem_coe, mem_nestedHookChain_iff] at hp₁ hp₂
    have hr₁ : lo ≤ ρ p₁.1 ∧ ρ p₁.1 ≤ N - lo :=
      hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hp₁.1)
    have hr₂ : lo ≤ ρ p₂.1 ∧ ρ p₂.1 ≤ N - lo :=
      hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hp₂.1)
    have hp₁m : min p₁.2.val (N - lo - ρ p₁.1) = j := hp₁.2
    have hp₂m : min p₂.2.val (N - lo - ρ p₂.1) = j := hp₂.2
    have step : ∀ a b : α × Fin (s + 1), a.1 ∈ C → b.1 ∈ C →
        a.2.val = j → j ≤ N - lo - ρ a.1 → N - lo - ρ b.1 = j → j ≤ b.2.val → a ≤ b := by
      intro a b ha hb hya hxa hxb hyb
      obtain ⟨_, ha_hi⟩ := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ ha)
      obtain ⟨_, hb_hi⟩ := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hb)
      have hle_y : a.2 ≤ b.2 := by change a.2.val ≤ b.2.val; omega
      rcases eq_or_ne a.1 b.1 with hx_eq | hx_ne
      · exact ⟨hx_eq.le, hle_y⟩
      · rcases hC.isChain ha hb hx_ne with hle | hlt_rev
        · exact ⟨hle, hle_y⟩
        · have := hC.isSaturatedChain.lt_of_lt hb ha (lt_of_le_of_ne hlt_rev hx_ne.symm)
          omega
    rcases min_cases p₁.2.val (N - lo - ρ p₁.1) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
      rcases min_cases p₂.2.val (N - lo - ρ p₂.1) with ⟨h2a, _⟩ | ⟨h2a, _⟩
    · have hy_eq : p₁.2 = p₂.2 := Fin.ext ((h1a.symm.trans hp₁m).trans (h2a.symm.trans hp₂m).symm)
      rcases eq_or_ne p₁.1 p₂.1 with hx_eq | hx_ne
      · exact Or.inl ⟨hx_eq.le, hy_eq.le⟩
      · exact (hC.isChain hp₁.1 hp₂.1 hx_ne).imp (⟨·, hy_eq.le⟩) (⟨·, hy_eq.symm.le⟩)
    · exact Or.inl (step p₁ p₂ hp₁.1 hp₂.1 (h1a.symm.trans hp₁m)
        (le_of_eq_of_le hp₁m.symm (min_le_right _ _)) (h2a.symm.trans hp₂m)
        (le_of_eq_of_le hp₂m.symm (min_le_left _ _)))
    · exact Or.inr (step p₂ p₁ hp₂.1 hp₁.1 (h2a.symm.trans hp₂m)
        (le_of_eq_of_le hp₂m.symm (min_le_right _ _)) (h1a.symm.trans hp₁m)
        (le_of_eq_of_le hp₁m.symm (min_le_left _ _)))
    · have hx_eq : p₁.1 = p₂.1 := hC.injOn hp₁.1 hp₂.1 (by omega)
      exact (le_total p₁.2 p₂.2).imp (⟨hx_eq.le, ·⟩) (⟨hx_eq.symm.le, ·⟩)
  have hstrict : ∀ p₁ ∈ nestedHookChain ρ N C s j, ∀ p₂ ∈ nestedHookChain ρ N C s j,
      p₁ < p₂ → ρ p₁.1 + p₁.2.val < ρ p₂.1 + p₂.2.val := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
    rw [mem_nestedHookChain_iff] at hp₁ hp₂
    rcases Prod.lt_iff.mp hp₁₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hC.isSaturatedChain.lt_of_lt hp₁.1 hp₂.1 h1
      have : p₁.2.val ≤ p₂.2.val := Fin.val_le_of_le h2; omega
    · rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [heq]; exact Nat.add_lt_add_left h2 _
      · have := hC.isSaturatedChain.lt_of_lt hp₁.1 hp₂.1 hlt
        have : p₁.2.val < p₂.2.val := h2; omega
  exact ⟨hne, ⟨hchain, hstrict, lo + j, N + s - (lo + j), himg⟩, lo + j, h2lo_j, himg⟩

/-- Exact cardinality of `nestedHookChain ρ N C s j` for `j < min #C (s + 1)`. -/
theorem card_nestedHookChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {s j : ℕ} (hj : j < min #C (s + 1)) :
    #(nestedHookChain ρ N C s j) = #C + s - 2 * j := by
  have hsym := isSymmetricChain_nestedHookChain hC hj
  have h2 := hC.two_mul_chainMinRank_le; have hcard := hC.card_eq
  have hjC : j < #C := lt_of_lt_of_le hj (min_le_left _ _)
  have hjs : j < s + 1 := lt_of_lt_of_le hj (min_le_right _ _)
  have hmin :
      chainMinRank (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) (nestedHookChain ρ N C s j) =
        chainMinRank ρ C + j :=
    chainMinRank_eq_of_image_eq (by omega) (image_rank_nestedHookChain hC hj)
  rw [hsym.card_eq, hmin, hcard]; omega

/-- Every hook in `nestedHookStep ρ N C s` is a symmetric chain of top rank `N + s`. -/
theorem isSymmetricChain_of_mem_nestedHookStep {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) {s : ℕ} {D : Finset (α × Fin (s + 1))}
    (hD : D ∈ nestedHookStep ρ N C s) :
    IsSymmetricChain (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) (N + s) D := by
  classical
  rw [nestedHookStep_def, Finset.mem_image] at hD; rcases hD with ⟨j, hj, rfl⟩
  exact isSymmetricChain_nestedHookChain hC (Finset.mem_range.mp hj)

/-- The nested hooks in `nestedHookStep ρ N C s` partition `C ×ˢ Finset.univ`. -/
theorem biUnion_nestedHookStep [DecidableEq α] {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) (s : ℕ) :
    (nestedHookStep ρ N C s).biUnion id = C ×ˢ (Finset.univ : Finset (Fin (s + 1))) := by
  classical
  ext ⟨x, y⟩
  simp only [Finset.mem_biUnion, nestedHookStep_def, Finset.mem_image, Finset.mem_range,
    id_eq, Finset.mem_product, Finset.mem_univ, and_true]
  refine ⟨fun ⟨_, ⟨_, _, rfl⟩, hmem⟩ ↦ (mem_nestedHookChain_iff.mp hmem).1, fun hxC ↦ ?_⟩
  have hxk := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hxC)
  have hcard := hC.card_eq; have h2 := hC.two_mul_chainMinRank_le; have hy : y.val < s + 1 := y.isLt
  exact ⟨nestedHookChain ρ N C s (min y.val (N - chainMinRank ρ C - ρ x)),
    ⟨min y.val (N - chainMinRank ρ C - ρ x), by omega, rfl⟩,
    mem_nestedHookChain_iff.mpr ⟨hxC, rfl⟩⟩

private lemma injOn_nestedHookChain {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) (s : ℕ) :
    (Finset.range (min #C (s + 1)) : Set ℕ).InjOn (nestedHookChain ρ N C s) := by
  intro j₁ _ j₂ hj₂ heq; by_contra hne
  have hdisj := disjoint_nestedHookChain ρ N C s hne
  rw [heq, Finset.disjoint_self_iff_empty] at hdisj
  exact (isSymmetricChain_nestedHookChain hC (Finset.mem_range.mp hj₂)).nonempty.ne_empty hdisj

/-- Exact number of chains produced by `nestedHookStep`: `min #C (s + 1)`. -/
theorem card_nestedHookStep {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) (s : ℕ) :
    #(nestedHookStep ρ N C s) = min #C (s + 1) := by
  classical
  rw [nestedHookStep_def, Finset.card_image_of_injOn (injOn_nestedHookChain hC s),
    Finset.card_range]

/-- Exact multiset of chain lengths produced by `nestedHookStep`: `#C + s, #C + s - 2, ...` down
to `|#C - (s + 1)| + 1`. -/
theorem map_card_nestedHookStep {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) (s : ℕ) :
    (nestedHookStep ρ N C s).val.map Finset.card =
      (Finset.range (min #C (s + 1))).val.map fun j ↦ #C + s - 2 * j := by
  classical
  have hnodup : ((Finset.range (min #C (s + 1))).val.map (nestedHookChain ρ N C s)).Nodup :=
    Multiset.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ ↦ injOn_nestedHookChain hC s hj₁ hj₂)
      (Finset.range (min #C (s + 1))).nodup
  rw [nestedHookStep_def, Finset.image_val, Multiset.dedup_eq_self.mpr hnodup, Multiset.map_map]
  exact Multiset.map_congr rfl fun j hj ↦ card_nestedHookChain hC (Finset.mem_range.mp hj)

/-- The first and last lengths in `nestedHookStep ρ N C s` are `#C + s` and `|#C - (s + 1)| + 1`. -/
theorem nestedHookStep_endpoints {ρ : α → ℕ} {N : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ N C) (s : ℕ) :
    #C + s - 2 * 0 = #C + s ∧
      #C + s - 2 * (min #C (s + 1) - 1) = Int.natAbs ((#C : ℤ) - (s + 1)) + 1 := by
  have hpos : 1 ≤ #C := Finset.card_pos.mpr hC.nonempty
  refine ⟨by omega, ?_⟩
  rcases le_or_gt #C (s + 1) with hle | hgt
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right hgt.le]; omega

private lemma disjoint_of_mem_nestedHookStep [Fintype α] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) {s : ℕ}
    {C₁ C₂ : Finset α} (hC₁ : C₁ ∈ 𝒞) (hC₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂)
    {D₁ D₂ : Finset (α × Fin (s + 1))}
    (hD₁ : D₁ ∈ nestedHookStep ρ N C₁ s) (hD₂ : D₂ ∈ nestedHookStep ρ N C₂ s) :
    Disjoint D₁ D₂ := by
  classical
  have hsub₁ : D₁ ⊆ C₁ ×ˢ (Finset.univ : Finset (Fin (s + 1))) := by
    rw [← biUnion_nestedHookStep (h𝒞.isSymmetricChain hC₁) s]
    exact Finset.subset_biUnion_of_mem id hD₁
  have hsub₂ : D₂ ⊆ C₂ ×ˢ (Finset.univ : Finset (Fin (s + 1))) := by
    rw [← biUnion_nestedHookStep (h𝒞.isSymmetricChain hC₂) s]
    exact Finset.subset_biUnion_of_mem id hD₂
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  exact Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hC₁ hC₂ hne)
    (Finset.mem_product.mp (hsub₁ hp₁)).1 (Finset.mem_product.mp (hsub₂ hp₂)).1

/-- Inductive lifting theorem: any symmetric chain decomposition `𝒞` of `(α, ρ, N)` lifts via
`nestedHookProd` to a symmetric chain decomposition of `α × Fin (s + 1)` with rank
`fun p ↦ ρ p.1 + p.2.val` and top rank `N + s`. -/
theorem IsSymmetricChainDecomp.prod_fin [Fintype α] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (s : ℕ) :
    IsSymmetricChainDecomp (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) (N + s)
      (nestedHookProd ρ N 𝒞 s) := by
  classical
  rw [isSymmetricChainDecomp_iff, nestedHookProd_def]
  refine ⟨?_, ?_, ?_⟩
  · intro D hD; rw [Finset.mem_biUnion] at hD; rcases hD with ⟨C, hC, hDC⟩
    exact isSymmetricChain_of_mem_nestedHookStep (h𝒞.isSymmetricChain hC) hDC
  · intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_biUnion] at hD₁ hD₂
    rcases hD₁ with ⟨C₁, hC₁, hD₁⟩; rcases hD₂ with ⟨C₂, hC₂, hD₂⟩
    rcases eq_or_ne C₁ C₂ with rfl | hCne
    · exact pairwiseDisjoint_nestedHookStep ρ N C₁ s hD₁ hD₂ hne
    · exact disjoint_of_mem_nestedHookStep h𝒞 hC₁ hC₂ hCne hD₁ hD₂
  · ext ⟨x, y⟩; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x
    have hmem : (x, y) ∈ C ×ˢ (Finset.univ : Finset (Fin (s + 1))) :=
      Finset.mem_product.mpr ⟨hxC, Finset.mem_univ y⟩
    rw [← biUnion_nestedHookStep (h𝒞.isSymmetricChain hC) s, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨D, hD, hxyD⟩; exact ⟨D, ⟨C, hC, hD⟩, hxyD⟩

/-- Multiset length-split identity for `nestedHookProd`: each chain `C ∈ 𝒞` splits into the
multiset of lengths `#C + s - 2 * j` for `j ∈ Finset.range (min #C (s + 1))`. -/
theorem IsSymmetricChainDecomp.map_card_prod_fin [Fintype α] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (s : ℕ) :
    (nestedHookProd ρ N 𝒞 s).val.map Finset.card =
      𝒞.val.bind fun C ↦ (Finset.range (min #C (s + 1))).val.map fun j ↦ #C + s - 2 * j := by
  classical
  have hdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint fun C ↦ nestedHookStep ρ N C s := by
    intro C₁ hC₁ C₂ hC₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    obtain ⟨p, hp⟩ :=
      (isSymmetricChain_of_mem_nestedHookStep (h𝒞.isSymmetricChain hC₁) hD₁).nonempty
    exact Finset.disjoint_left.mp (disjoint_of_mem_nestedHookStep h𝒞 hC₁ hC₂ hne hD₁ hD₂) hp hp
  have hnodup : (𝒞.val.bind fun C ↦ (nestedHookStep ρ N C s).val).Nodup :=
    Multiset.nodup_bind.mpr ⟨fun C _ ↦ Finset.nodup _,
      𝒞.nodup.pairwise fun C₁ hC₁ C₂ hC₂ hne ↦ by
        simp only [Multiset.disjoint_left, Finset.mem_val]
        intro D hD₁ hD₂; exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) hD₁ hD₂⟩
  have hval : (nestedHookProd ρ N 𝒞 s).val = 𝒞.val.bind fun C ↦ (nestedHookStep ρ N C s).val := by
    rw [nestedHookProd_def, Finset.biUnion_val]; exact Multiset.dedup_eq_self.mpr hnodup
  rw [hval, Multiset.map_bind]
  exact Multiset.bind_congr fun C hC ↦ map_card_nestedHookStep (h𝒞.isSymmetricChain hC) s

end NestedHook

/-! ### Existence of symmetric chain decompositions for finite products of chains -/

section ChainProdExistence

private def snocChainProdOrderIso {n : ℕ} (s : Fin (n + 1) → ℕ) :
    (((i : Fin n) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last n) + 1)) ≃o
      ((i : Fin (n + 1)) → Fin (s i + 1)) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := by ext i <;> simp
  right_inv z := by
    ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  map_rel_iff' {p q} :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩,
      fun h i ↦ Fin.lastCases (by simpa using h.2) (fun j ↦ by simpa using h.1 j) i⟩

private lemma chainProdRank_snoc {n : ℕ} (s : Fin (n + 1) → ℕ)
    (p : ((i : Fin n) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last n) + 1)) :
    chainProdRank s (snocChainProdOrderIso s p) =
      chainProdRank (fun i : Fin n ↦ s i.castSucc) p.1 + p.2.val := by
  rw [chainProdRank_def, chainProdRank_def, Fin.sum_univ_castSucc]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [snocChainProdOrderIso]
  · simp [snocChainProdOrderIso]

private lemma exists_isSymmetricChainDecomp_chainProd_fin (n : ℕ) (s : Fin n → ℕ) :
    ∃ 𝒞 : Finset (Finset ((i : Fin n) → Fin (s i + 1))),
      IsSymmetricChainDecomp (chainProdRank s) (∑ i, s i) 𝒞 := by
  induction n with
  | zero =>
    refine ⟨{Finset.univ}, ?_⟩; rw [isSymmetricChainDecomp_iff]
    refine ⟨?_, by simp, by simp⟩
    intro C hC; rw [Finset.mem_singleton] at hC; subst hC
    refine ⟨Finset.univ_nonempty, ⟨?_, ?_, 0, 0, ?_⟩, 0, by simp, ?_⟩
    · intro x _ y _ _; exact Or.inl (Subsingleton.elim x y).le
    · intro x _ y _ hxy; exact absurd (Subsingleton.elim x y) hxy.ne
    · ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.Icc_self,
        Finset.mem_singleton, chainProdRank_def, Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
    · ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.univ_eq_empty,
        Finset.sum_empty, Nat.sub_zero, Finset.Icc_self, Finset.mem_singleton, chainProdRank_def]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
  | succ n ih =>
    obtain ⟨𝒞₀, h𝒞₀⟩ := ih (fun i : Fin n ↦ s i.castSucc)
    have hprod := h𝒞₀.prod_fin (s (Fin.last n))
    rw [show (∑ i : Fin n, s i.castSucc) + s (Fin.last n) = ∑ i : Fin (n + 1), s i from
      (Fin.sum_univ_castSucc s).symm] at hprod
    exact ⟨_, OrderIso.isSymmetricChainDecomp_map (snocChainProdOrderIso s)
      (chainProdRank_snoc s) hprod⟩

private def piCongrOrderIso {ι κ : Type*} (e : ι ≃ κ) (s : κ → ℕ) :
    ((i : ι) → Fin (s (e i) + 1)) ≃o ((j : κ) → Fin (s j + 1)) where
  toFun x j := Fin.cast (congrArg (· + 1) (congrArg s (e.apply_symm_apply j))) (x (e.symm j))
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ Fin.ext (congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i))
  right_inv y := funext fun j ↦ Fin.ext (congrArg (fun k ↦ (y k : ℕ)) (e.apply_symm_apply j))
  map_rel_iff' {x y} := by
    refine ⟨fun h i ↦ ?_, fun h j ↦ Fin.val_le_of_le (h (e.symm j))⟩
    have hi : (x (e.symm (e i)) : ℕ) ≤ (y (e.symm (e i)) : ℕ) := Fin.val_le_of_le (h (e i))
    change (x i : ℕ) ≤ (y i : ℕ)
    rwa [congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i),
      congrArg (fun k ↦ (y k : ℕ)) (e.symm_apply_apply i)] at hi

/-- Existence of a symmetric chain decomposition (de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk):
every finite product of finite chains `(i : ι) → Fin (s i + 1)` admits a symmetric chain
decomposition with respect to `chainProdRank s` and top rank `∑ i, s i`. -/
theorem exists_isSymmetricChainDecomp_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) :
    ∃ 𝒞 : Finset (Finset ((i : ι) → Fin (s i + 1))),
      IsSymmetricChainDecomp (chainProdRank s) (∑ i, s i) 𝒞 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨𝒞₀, h𝒞₀⟩ :=
    exists_isSymmetricChainDecomp_chainProd_fin (Fintype.card ι) (fun i ↦ s (e i))
  have hrank : ∀ x, chainProdRank s (piCongrOrderIso e s x) =
      chainProdRank (fun i ↦ s (e i)) x := fun x ↦ by
    rw [chainProdRank_def, chainProdRank_def]; symm
    refine Fintype.sum_equiv e _ (fun j ↦ ((piCongrOrderIso e s x j : Fin (s j + 1)) : ℕ))
      fun i ↦ ?_
    simp only [piCongrOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast]
    exact congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i).symm
  rw [e.sum_comp s] at h𝒞₀
  exact ⟨_, OrderIso.isSymmetricChainDecomp_map (piCongrOrderIso e s) hrank h𝒞₀⟩

/-- Rank unimodality (`IsUnimodalFin`) for every finite product of finite chains
`(i : ι) → Fin (s i + 1)`. -/
theorem isUnimodalFin_card_rankLayer_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) :
    IsUnimodalFin (fun k : Fin ((∑ i, s i) + 1) ↦ #(rankLayer (chainProdRank s) k.1)) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_chainProd s
  exact h𝒞.isUnimodalFin_card_rankLayer

/-- Sperner's theorem for finite products of finite chains: any antichain in
`(i : ι) → Fin (s i + 1)` has cardinality at most
`#(rankLayer (chainProdRank s) ((∑ i, s i) / 2))`. -/
theorem card_antichain_le_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    {A : Finset ((i : ι) → Fin (s i + 1))}
    (hA : IsAntichain (· ≤ ·) (A : Set ((i : ι) → Fin (s i + 1)))) :
    #A ≤ #(rankLayer (chainProdRank s) ((∑ i, s i) / 2)) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_chainProd s; exact h𝒞.card_antichain_le hA

/-- Strong $r$-Sperner theorem for finite products of finite chains: for `r ≤ (∑ i, s i) + 1`,
any `r`-chain-free finite subset `A` of `(i : ι) → Fin (s i + 1)` has cardinality at most the sum
of the `r` central rank-layer sizes. -/
theorem card_le_of_isChainFree_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    {r : ℕ} (hr₂ : r ≤ (∑ i, s i) + 1)
    {A : Finset ((i : ι) → Fin (s i + 1))}
    (hA : (A : Set ((i : ι) → Fin (s i + 1))).IsChainFree r) :
    #A ≤ ∑ k ∈ centralRankIndices (∑ i, s i) r, #(rankLayer (chainProdRank s) k) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_chainProd s
  exact h𝒞.card_le_of_isChainFree hr₂ hA

end ChainProdExistence

/-! ### Non-vacuity and separation witnesses on `Fin 2 → Fin 3` -/

section Witnesses

private def g00 : Fin 2 → Fin 3 := ![0, 0]

private def g10 : Fin 2 → Fin 3 := ![1, 0]

private def g20 : Fin 2 → Fin 3 := ![2, 0]

private def g01 : Fin 2 → Fin 3 := ![0, 1]

private def g11 : Fin 2 → Fin 3 := ![1, 1]

private def g12 : Fin 2 → Fin 3 := ![1, 2]

private lemma isSaturatedChain_g00_g10 :
    IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) {g00, g10} := by
  refine ⟨?_, fun x _ y _ hxy ↦ chainProdRank_strictMono _ hxy, 0, 1, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)
  · ext k; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp [g00, g10, chainProdRank_def, Fin.sum_univ_two]
    · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · exact ⟨g00, Or.inl rfl, by decide⟩
      · exact ⟨g10, Or.inr rfl, by decide⟩

/-- Positive and negative witnesses for `Order.IsRankSaturatedChain` on `Fin 2 → Fin 3`:
`{![0, 0], ![1, 0]}` is rank-saturated, whereas `{![0, 0], ![2, 0]}` has a rank gap and is not
rank-saturated. -/
theorem exists_isSaturatedChain_and_not_fin_two_three :
    (∃ C : Finset (Fin 2 → Fin 3),
        C.Nonempty ∧ IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) C) ∧
      ∃ D : Finset (Fin 2 → Fin 3),
        D.Nonempty ∧ ¬ IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) D := by
  refine ⟨⟨{g00, g10}, ⟨g00, by simp⟩, isSaturatedChain_g00_g10⟩,
    ⟨{g00, g20}, ⟨g00, by simp⟩, ?_⟩⟩
  rintro ⟨_, _, lo, hi, himg⟩
  have h0 : 0 ∈ Finset.Icc lo hi := himg ▸ Finset.mem_image.mpr ⟨g00, by simp, by decide⟩
  have h2 : 2 ∈ Finset.Icc lo hi := himg ▸ Finset.mem_image.mpr ⟨g20, by simp, by decide⟩
  rw [Finset.mem_Icc] at h0 h2
  have h1 : 1 ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← himg, Finset.mem_image] at h1
  rcases h1 with ⟨x, hx, hxk⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [g00, g20, chainProdRank_def, Fin.sum_univ_two] at hxk

/-- Positive and negative witnesses for `Order.IsSymmetricChain` on `Fin 2 → Fin 3` with top
rank `4`: `{![0, 1], ![1, 1], ![1, 2]}` is symmetric, whereas `{![0, 0], ![1, 0]}` is
rank-saturated but not symmetric. -/
theorem exists_isSymmetricChain_and_not_fin_two_three :
    (∃ C : Finset (Fin 2 → Fin 3),
        IsSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 C) ∧
      ∃ D : Finset (Fin 2 → Fin 3),
        IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) D ∧
          ¬ IsSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 D := by
  have himg : ({g01, g11, g12} : Finset (Fin 2 → Fin 3)).image
      (chainProdRank (fun _ : Fin 2 ↦ 2)) = Finset.Icc 1 3 := by
    ext k; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨?_, fun ⟨h1, h3⟩ ↦ ?_⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;>
        simp [g01, g11, g12, chainProdRank_def, Fin.sum_univ_two]
    · rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl
      · exact ⟨g01, Or.inl rfl, by decide⟩
      · exact ⟨g11, Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨g12, Or.inr (Or.inr rfl), by decide⟩
  have hC₁ : IsSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 {g01, g11, g12} := by
    refine ⟨⟨g01, by simp⟩, ⟨?_, fun x _ y _ hxy ↦ chainProdRank_strictMono _ hxy, 1, 3, himg⟩,
      1, by omega, himg⟩
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)
  refine ⟨⟨{g01, g11, g12}, hC₁⟩, ⟨{g00, g10}, isSaturatedChain_g00_g10, ?_⟩⟩
  rintro ⟨_, _, lo, h2, himg'⟩
  have h0 : 0 ∈ Finset.Icc lo (4 - lo) :=
    himg' ▸ Finset.mem_image.mpr ⟨g00, by simp, by decide⟩
  rw [Finset.mem_Icc] at h0
  have h4 : 4 ∈ Finset.Icc lo (4 - lo) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← himg', Finset.mem_image] at h4
  rcases h4 with ⟨x, hx, hxk⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [g00, g10, chainProdRank_def, Fin.sum_univ_two] at hxk

/-- Positive and negative witnesses for `Order.IsSymmetricChainDecomp` on `Fin 2 → Fin 3`: the
$3 \times 3$ grid admits a symmetric chain decomposition of top rank `4`, whereas `∅` does not. -/
theorem exists_isSymmetricChainDecomp_and_not_fin_two_three :
    (∃ 𝒞 : Finset (Finset (Fin 2 → Fin 3)),
        IsSymmetricChainDecomp (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 𝒞) ∧
      ∃ 𝒞' : Finset (Finset (Fin 2 → Fin 3)),
        ¬ IsSymmetricChainDecomp (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 𝒞' := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_chainProd (fun _ : Fin 2 ↦ 2)
  rw [show ∑ _i : Fin 2, (2 : ℕ) = 4 by decide] at h𝒞
  refine ⟨⟨𝒞, h𝒞⟩, ⟨∅, fun h ↦ ?_⟩⟩
  have huniv := h.biUnion_eq_univ
  rw [Finset.biUnion_empty] at huniv
  exact Finset.notMem_empty g00 (huniv.symm ▸ Finset.mem_univ g00)

end Witnesses

end Order
