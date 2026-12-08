module

public import PaperLib.Order.Chain.SymmetricChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Bounded-Length Symmetric Chain Decompositions and Katona's Extremal Theorem

This module develops bounded-length symmetric chains and bounded-length symmetric chain
decompositions (`IsBoundedSymmetricChain`, `IsBoundedSymmetricChainDecomp`) on finite partial
orders equipped with a rank function `ρ : α → ℕ`, following G. O. H. Katona, *Nieuw Archief
voor Wiskunde* (3) **20** (1972), 54–67:

1. **Bounded-length symmetric chains and decompositions**: `Order.IsBoundedSymmetricChain` and
   `Order.IsBoundedSymmetricChainDecomp` for length bound `l : ℕ` and symmetry sum `s : ℕ`,
   bridges to `Order.IsSymmetricChain`, and transport along order isomorphisms and rank-shifted
   order embeddings.
2. **Modular rank layers and extremal bounds**: `Order.modRankLayer ρ l r`, unique intersection
   of every `(l, s)`-bounded symmetric chain (`1 ≤ l`) with the modular rank layer `s / 2` (and
   `(s + 1) / 2` when `Odd s`), exact chain count `#𝒞 = #(modRankLayer ρ l (s / 2))`, and the
   sharp bound `#A ≤ #(modRankLayer ρ l (s / 2))` for `l`-rank-spaced subsets `A`.
3. **Katona's L-border construction and finite products of chains**: `Order.katonaBorderPt`,
   `Order.katonaBorderChain`, 2D rectangle decompositions on `Fin u × Fin v`, inductive lifting
   `Order.IsBoundedSymmetricChainDecomp.prod_fin`, and constructive existence
   `Order.exists_isBoundedSymmetricChainDecomp_chainProd` on `(i : ι) → Fin (d i + 1)`.
4. **Boolean hypercube and $k$-difference set families**: exact symmetry sum `Fintype.card β`
   on `Finset β` (`Order.exists_isBoundedSymmetricChainDecomp_finset`) and Katona's sharp
   modular binomial sum bound `Order.card_le_sum_choose_mod_of_sdiff_gt`.
5. **Witnesses and parity sharpness**: concrete witnesses on `Fin 2 → Fin 3` (`l = 4`) and
   parity sharpness on `Fin 1 → Fin 2` (`l = 3`), where `s = 1` succeeds and every even `s`
   fails.

## Main declarations

- `Order.IsBoundedSymmetricChain`, `Order.IsBoundedSymmetricChainDecomp`,
  `Order.OrderIso.isBoundedSymmetricChain_map`,
  `Order.OrderIso.isBoundedSymmetricChainDecomp_map`,
  `Order.OrderEmbedding.isBoundedSymmetricChain_map_add`.
- `Order.modRankLayer`, `Order.card_modRankLayer_eq_sum_card_rankLayer`,
  `Order.le_sub_rank_of_mem_modRankLayer`,
  `Order.IsBoundedSymmetricChain.existsUnique_mem_modRankLayer`,
  `Order.IsBoundedSymmetricChain.existsUnique_mem_modRankLayer_succ`,
  `Order.IsBoundedSymmetricChainDecomp.card_eq_card_modRankLayer`,
  `Order.IsBoundedSymmetricChainDecomp.card_eq_card_modRankLayer_succ`,
  `Order.IsBoundedSymmetricChainDecomp.card_inter_le_one`,
  `Order.IsBoundedSymmetricChainDecomp.card_le_of_le_sub_rank`,
  `Order.IsBoundedSymmetricChainDecomp.card_le_succ_of_le_sub_rank`.
- `Order.katonaBorderPt`, `Order.katonaBorderChain`,
  `Order.isBoundedSymmetricChain_katonaBorderChain`,
  `Order.exists_isBoundedSymmetricChainDecomp_fin_prod`,
  `Order.boundedProdSymmSum`, `Order.IsBoundedSymmetricChainDecomp.prod_fin`,
  `Order.exists_isBoundedSymmetricChainDecomp_chainProd`,
  `Order.card_le_of_le_sub_chainProdRank`.
- `Order.exists_isBoundedSymmetricChainDecomp_chainProd_two`,
  `Order.exists_isBoundedSymmetricChainDecomp_finset`,
  `Order.card_le_sum_choose_mod_of_sdiff_gt`,
  `Order.exists_mod_card_le_sum_choose_of_sdiff_gt`.
- `Order.exists_isBoundedSymmetricChain_and_not_fin_two_three`,
  `Order.exists_isBoundedSymmetricChainDecomp_and_not_fin_two_three`,
  `Order.exists_odd_not_even_boundedSymmetricChainDecomp`.
-/

public section

open scoped Finset

namespace Order

/-! ### Bounded-length symmetric chains and decompositions -/

section BoundedSymmetricChainDefs

variable {α : Type*} [PartialOrder α]

/-- A finite subset `C` of a partial order `α` is an `(l, s)`-bounded symmetric chain with
respect to `ρ : α → ℕ` if `C` is a rank-saturated chain and either `#C = l` or `C` is nonempty
with `#C < l` and `2 * chainMinRank ρ C + #C - 1 = s`. -/
def IsBoundedSymmetricChain (ρ : α → ℕ) (l s : ℕ) (C : Finset α) : Prop :=
  IsRankSaturatedChain ρ C ∧
    (#C = l ∨ (C.Nonempty ∧ #C < l ∧ 2 * chainMinRank ρ C + #C - 1 = s))

/-- Definitional unfolding of `Order.IsBoundedSymmetricChain`. -/
theorem isBoundedSymmetricChain_def (ρ : α → ℕ) (l s : ℕ) (C : Finset α) :
    IsBoundedSymmetricChain ρ l s C =
      (IsRankSaturatedChain ρ C ∧
        (#C = l ∨ (C.Nonempty ∧ #C < l ∧ 2 * chainMinRank ρ C + #C - 1 = s))) := by rfl

/-- Propositional characterization of `Order.IsBoundedSymmetricChain`. -/
theorem isBoundedSymmetricChain_iff {ρ : α → ℕ} {l s : ℕ} {C : Finset α} :
    IsBoundedSymmetricChain ρ l s C ↔
      IsRankSaturatedChain ρ C ∧
        (#C = l ∨ (C.Nonempty ∧ #C < l ∧ 2 * chainMinRank ρ C + #C - 1 = s)) := by rfl

/-- Every bounded-length symmetric chain is a rank-saturated chain. -/
theorem IsBoundedSymmetricChain.isSaturatedChain {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) : IsRankSaturatedChain ρ C := by exact hC.1

/-- Every bounded-length symmetric chain is a chain. -/
theorem IsBoundedSymmetricChain.isChain {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) : IsChain (· ≤ ·) (C : Set α) := by
  exact hC.isSaturatedChain.isChain

/-- The rank function `ρ` is injective on any bounded-length symmetric chain. -/
theorem IsBoundedSymmetricChain.injOn {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) : (C : Set α).InjOn ρ := by
  exact hC.isSaturatedChain.injOn

/-- Every `(l, s)`-bounded symmetric chain has cardinality at most `l`. -/
theorem IsBoundedSymmetricChain.card_le {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) : #C ≤ l := by
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨_, hlt, _⟩ <;> omega

/-- When `1 ≤ l`, every `(l, s)`-bounded symmetric chain is nonempty. -/
theorem IsBoundedSymmetricChain.nonempty {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) (hl : 1 ≤ l) : C.Nonempty := by
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨hne, _, _⟩
  · exact Finset.card_pos.mp (by omega)
  · exact hne

private lemma image_rank_eq_of_sat_nonempty {ρ : α → ℕ} {C : Finset α}
    (hC : IsRankSaturatedChain ρ C) (hne : C.Nonempty) :
    C.image ρ = Finset.Icc (chainMinRank ρ C) (chainMinRank ρ C + #C - 1) := by
  obtain ⟨lo, hi, himg⟩ := (isRankSaturatedChain_iff.mp hC).2.2
  obtain ⟨x, hx⟩ := hne
  have hmem : ρ x ∈ Finset.Icc lo hi := himg ▸ Finset.mem_image_of_mem ρ hx
  have hlo : lo ≤ hi := (Finset.mem_Icc.mp hmem).1.trans (Finset.mem_Icc.mp hmem).2
  have hmin : chainMinRank ρ C = lo := chainMinRank_eq_of_image_eq hlo himg
  have hcard : #C = hi + 1 - lo := by
    rw [← Finset.card_image_of_injOn hC.injOn, himg, Nat.card_Icc]
  have hpos : 1 ≤ #C := Finset.card_pos.mpr ⟨x, hx⟩
  rw [himg, hmin, show lo + #C - 1 = hi by omega]

/-- Any `(l, s)`-bounded symmetric chain of cardinality strictly less than `l` is a classical
symmetric chain with top rank `s`. -/
theorem IsBoundedSymmetricChain.isSymmetricChain_of_card_lt {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρ l s C) (hlt : #C < l) : IsSymmetricChain ρ s C := by
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨hne, _, hsum⟩
  · omega
  · have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
    have himg := image_rank_eq_of_sat_nonempty hC.isSaturatedChain hne
    rw [isSymmetricChain_iff]
    refine ⟨hne, hC.isSaturatedChain, chainMinRank ρ C, by omega, ?_⟩
    rwa [show chainMinRank ρ C + #C - 1 = s - chainMinRank ρ C by omega] at himg

/-- Any classical symmetric chain of top rank `s` and cardinality at most `l` is an
`(l, s)`-bounded symmetric chain. -/
theorem IsSymmetricChain.isBoundedSymmetricChain_of_card_le {ρ : α → ℕ} {l s : ℕ} {C : Finset α}
    (hC : IsSymmetricChain ρ s C) (hle : #C ≤ l) : IsBoundedSymmetricChain ρ l s C := by
  rw [isBoundedSymmetricChain_iff]
  refine ⟨hC.isSaturatedChain, ?_⟩
  rcases eq_or_lt_of_le hle with hlen | hlt
  · exact Or.inl hlen
  · have h2 := hC.two_mul_chainMinRank_le; have hcard := hC.card_eq
    exact Or.inr ⟨hC.nonempty, hlt, by omega⟩

/-- An `(l, s)`-bounded symmetric chain decomposition of `(α, ρ)` is a pairwise-disjoint family
`𝒞` of `(l, s)`-bounded symmetric chains covering `Finset.univ`. -/
def IsBoundedSymmetricChainDecomp [Fintype α] (ρ : α → ℕ) (l s : ℕ)
    (𝒞 : Finset (Finset α)) : Prop := by
  classical
  exact (∀ C ∈ 𝒞, IsBoundedSymmetricChain ρ l s C) ∧
    (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ

/-- Definitional unfolding of `Order.IsBoundedSymmetricChainDecomp`. -/
theorem isBoundedSymmetricChainDecomp_def [Fintype α] (ρ : α → ℕ) (l s : ℕ)
    (𝒞 : Finset (Finset α)) :
    IsBoundedSymmetricChainDecomp ρ l s 𝒞 = by
      classical
      exact ((∀ C ∈ 𝒞, IsBoundedSymmetricChain ρ l s C) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ) := by rfl

/-- Propositional characterization of `Order.IsBoundedSymmetricChainDecomp`. -/
@[simp, grind =]
theorem isBoundedSymmetricChainDecomp_iff [Fintype α] [DecidableEq α] {ρ : α → ℕ} {l s : ℕ}
    {𝒞 : Finset (Finset α)} :
    IsBoundedSymmetricChainDecomp ρ l s 𝒞 ↔
      (∀ C ∈ 𝒞, IsBoundedSymmetricChain ρ l s C) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ := by
  classical
  rw [isBoundedSymmetricChainDecomp_def]
  simp only [Finset.ext_iff, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]

section DecompBasic

variable [Fintype α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}

/-- Every member of an `(l, s)`-bounded symmetric chain decomposition is an `(l, s)`-bounded
symmetric chain. -/
theorem IsBoundedSymmetricChainDecomp.isBoundedSymmetricChain
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) {C : Finset α} (hC : C ∈ 𝒞) :
    IsBoundedSymmetricChain ρ l s C := by
  rw [isBoundedSymmetricChainDecomp_def] at h𝒞; exact h𝒞.1 C hC

/-- The chains in a bounded-length symmetric chain decomposition are pairwise disjoint. -/
theorem IsBoundedSymmetricChainDecomp.pairwiseDisjoint
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) :
    (𝒞 : Set (Finset α)).PairwiseDisjoint id := by
  rw [isBoundedSymmetricChainDecomp_def] at h𝒞; exact h𝒞.2.1

/-- The union of the chains in a bounded-length symmetric chain decomposition equals
`Finset.univ`. -/
theorem IsBoundedSymmetricChainDecomp.biUnion_eq_univ [DecidableEq α]
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) : 𝒞.biUnion id = Finset.univ := by
  exact (isBoundedSymmetricChainDecomp_iff.mp h𝒞).2.2

/-- Every element `x : α` belongs to a unique chain `C ∈ 𝒞` of an `(l, s)`-bounded symmetric
chain decomposition. -/
theorem IsBoundedSymmetricChainDecomp.existsUnique_mem
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (x : α) : ∃! C, C ∈ 𝒞 ∧ x ∈ C := by
  classical
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h𝒞.biUnion_eq_univ.symm ▸ Finset.mem_univ x)
  exact ⟨C, ⟨hC, hxC⟩, fun D ⟨hD, hxD⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hD hC hne) hxD hxC⟩

/-- Any classical symmetric chain decomposition of `(α, ρ, s)` whose chains all have cardinality
at most `l` is an `(l, s)`-bounded symmetric chain decomposition. -/
theorem IsSymmetricChainDecomp.isBoundedSymmetricChainDecomp_of_card_le
    (h𝒞 : IsSymmetricChainDecomp ρ s 𝒞) (hle : ∀ C ∈ 𝒞, #C ≤ l) :
    IsBoundedSymmetricChainDecomp ρ l s 𝒞 := by
  classical
  exact isBoundedSymmetricChainDecomp_iff.mpr
    ⟨fun C hC ↦ (h𝒞.isSymmetricChain hC).isBoundedSymmetricChain_of_card_le (hle C hC),
      h𝒞.pairwiseDisjoint, h𝒞.biUnion_eq_univ⟩

end DecompBasic

end BoundedSymmetricChainDefs

/-! ### Order-isomorphism and rank-shifted order-embedding transport -/

section OrderTransport

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

private lemma map_image_rank_add_eq (f : α ↪o β) {ρα : α → ℕ} {ρβ : β → ℕ} {d : ℕ}
    (hρ : ∀ x, ρβ (f x) = ρα x + d) (C : Finset α) :
    (C.map f.toEmbedding).image ρβ = (C.image ρα).image (· + d) := by
  ext k; simp only [Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨ρα x, ⟨x, hx, rfl⟩, (hρ x).symm.trans hy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, (hρ x).trans hy⟩⟩

private lemma isSaturatedChain_map_add (f : α ↪o β) {ρα : α → ℕ} {ρβ : β → ℕ} {d : ℕ}
    (hρ : ∀ x, ρβ (f x) = ρα x + d) {C : Finset α} (hC : IsRankSaturatedChain ρα C) :
    IsRankSaturatedChain ρβ (C.map f.toEmbedding) := by
  rw [isRankSaturatedChain_iff]; refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hne; rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact (hC.isChain ha hb fun h ↦ hne (congrArg f h)).imp
      (fun h ↦ f.map_rel_iff.mpr h) (fun h ↦ f.map_rel_iff.mpr h)
  · intro x hx y hy hxy; rw [Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    change ρβ (f a) < ρβ (f b); rw [hρ a, hρ b]
    exact Nat.add_lt_add_right (hC.lt_of_lt ha hb (f.lt_iff_lt.mp hxy)) d
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 0, by simp⟩
    · have himg := image_rank_eq_of_sat_nonempty hC hne
      have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
      refine ⟨chainMinRank ρα C + d, chainMinRank ρα C + #C - 1 + d, ?_⟩
      rw [map_image_rank_add_eq f hρ C, himg]
      ext k; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨m, hm, hk⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨k - d, by omega, by omega⟩⟩

/-- Transporting an `(l, s)`-bounded symmetric chain along an order embedding `f : α ↪o β` that
shifts rank by `+ d` produces an `(l, s + 2 * d)`-bounded symmetric chain. -/
theorem OrderEmbedding.isBoundedSymmetricChain_map_add (f : α ↪o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    {d : ℕ} (hρ : ∀ x, ρβ (f x) = ρα x + d) {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρα l s C) :
    IsBoundedSymmetricChain ρβ l (s + 2 * d) (C.map f.toEmbedding) := by
  rw [isBoundedSymmetricChain_iff]
  refine ⟨isSaturatedChain_map_add f hρ hC.isSaturatedChain, ?_⟩
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨hne, hlt, hsum⟩
  · exact Or.inl ((Finset.card_map f.toEmbedding).trans hlen)
  · refine Or.inr ⟨hne.map, (Finset.card_map f.toEmbedding).trans_lt hlt, ?_⟩
    have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
    have himg := image_rank_eq_of_sat_nonempty hC.isSaturatedChain hne
    have himg' : (C.map f.toEmbedding).image ρβ =
        Finset.Icc (chainMinRank ρα C + d) (chainMinRank ρα C + #C - 1 + d) := by
      rw [map_image_rank_add_eq f hρ C, himg]
      ext k; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨m, hm, hk⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨k - d, by omega, by omega⟩⟩
    rw [chainMinRank_eq_of_image_eq (by omega) himg', Finset.card_map]; omega

/-- Transporting an `(l, s)`-bounded symmetric chain along a rank-preserving order isomorphism
`e : α ≃o β`. -/
theorem OrderIso.isBoundedSymmetricChain_map (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) {l s : ℕ} {C : Finset α}
    (hC : IsBoundedSymmetricChain ρα l s C) :
    IsBoundedSymmetricChain ρβ l s (C.map e.toEquiv.toEmbedding) := by
  have h := OrderEmbedding.isBoundedSymmetricChain_map_add e.toOrderEmbedding
    (d := 0) (fun x ↦ (hρ x).trans (Nat.add_zero _).symm) hC
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- Transporting an `(l, s)`-bounded symmetric chain decomposition along a rank-preserving order
isomorphism `e : α ≃o β`. -/
theorem OrderIso.isBoundedSymmetricChainDecomp_map [Fintype α] [Fintype β] (e : α ≃o β)
    {ρα : α → ℕ} {ρβ : β → ℕ} (hρ : ∀ x, ρβ (e x) = ρα x) {l s : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsBoundedSymmetricChainDecomp ρα l s 𝒞) :
    IsBoundedSymmetricChainDecomp ρβ l s
      (𝒞.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding) := by
  classical
  rw [isBoundedSymmetricChainDecomp_iff]; refine ⟨?_, ?_, ?_⟩
  · intro D hD; obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hD
    exact OrderIso.isBoundedSymmetricChain_map e hρ (h𝒞.isBoundedSymmetricChain hC)
  · intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_map] at hD₁ hD₂
    rcases hD₁ with ⟨C₁, hC₁, rfl⟩; rcases hD₂ with ⟨C₂, hC₂, rfl⟩
    exact (Finset.disjoint_map e.toEquiv.toEmbedding).mpr
      (h𝒞.pairwiseDisjoint hC₁ hC₂ fun h ↦ hne (congrArg _ h))
  · ext y; simp only [Finset.mem_biUnion, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem (e.symm y)
    exact ⟨C.map e.toEquiv.toEmbedding, ⟨C, hC, rfl⟩,
      Finset.mem_map.mpr ⟨e.symm y, hxC, e.apply_symm_apply y⟩⟩

end OrderTransport

/-! ### Modular rank layers and universal extremal consequences -/

section ExtremalConsequences

/-- The modular rank layer of `α` consisting of all elements with `ρ x % l = r % l`. -/
def modRankLayer {α : Type*} [Fintype α] (ρ : α → ℕ) (l r : ℕ) : Finset α :=
  Finset.univ.filter fun x ↦ ρ x % l = r % l

/-- Definitional unfolding of `Order.modRankLayer`. -/
theorem modRankLayer_def {α : Type*} [Fintype α] (ρ : α → ℕ) (l r : ℕ) :
    modRankLayer ρ l r = Finset.univ.filter fun x ↦ ρ x % l = r % l := by rfl

/-- Membership characterization for `Order.modRankLayer`. -/
@[simp, grind =]
theorem mem_modRankLayer_iff {α : Type*} [Fintype α] {ρ : α → ℕ} {l r : ℕ} {x : α} :
    x ∈ modRankLayer ρ l r ↔ ρ x % l = r % l := by simp [modRankLayer]

/-- When all ranks in `α` are bounded by `N`, `#(modRankLayer ρ l r)` equals the sum of
`#(rankLayer ρ k)` over all `k ≤ N` congruent to `r` modulo `l`. -/
theorem card_modRankLayer_eq_sum_card_rankLayer {α : Type*} [Fintype α] {ρ : α → ℕ} {N : ℕ}
    (hN : ∀ x : α, ρ x ≤ N) (l r : ℕ) :
    #(modRankLayer ρ l r) =
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ k % l = r % l), #(rankLayer ρ k) := by
  classical
  let idx := (Finset.range (N + 1)).filter fun k ↦ k % l = r % l
  have hunion : modRankLayer ρ l r = idx.biUnion (rankLayer ρ) := by
    ext x; simp only [mem_modRankLayer_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, mem_rankLayer_iff, idx]
    exact ⟨fun hm ↦ ⟨ρ x, ⟨Nat.lt_succ_of_le (hN x), hm⟩, rfl⟩, fun ⟨_, ⟨_, hm⟩, hx⟩ ↦ hx ▸ hm⟩
  have hdisj : (idx : Set ℕ).PairwiseDisjoint (rankLayer ρ) := fun _ _ _ _ hij ↦
    Finset.disjoint_left.mpr fun _ hxi hxj ↦
      hij ((mem_rankLayer_iff.mp hxi).symm.trans (mem_rankLayer_iff.mp hxj))
  rw [hunion, Finset.card_biUnion hdisj]

private lemma eq_of_mod_eq_of_le_of_lt_add {l a b : ℕ} (hab : a ≤ b)
    (hlt : b < a + l) (hmod : a % l = b % l) : a = b := by
  have ha := Nat.div_add_mod a l; have hb := Nat.div_add_mod b l
  rcases lt_trichotomy (a / l) (b / l) with hq | hq | hq
  · have hmul := Nat.mul_le_mul_left l hq; rw [Nat.mul_succ] at hmul; omega
  · rw [hq] at ha; omega
  · have hmul := Nat.mul_le_mul_left l hq; rw [Nat.mul_succ] at hmul; omega

private lemma exists_mem_Icc_mod_eq (lo : ℕ) {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    ∃ k ∈ Finset.Icc lo (lo + l - 1), k % l = r % l := by
  have hdiv := Nat.div_add_mod lo l
  have hlo_mod : lo % l < l := Nat.mod_lt lo hl
  have hr_mod : r % l < l := Nat.mod_lt r hl
  by_cases hle : lo % l ≤ r % l
  · exact ⟨l * (lo / l) + r % l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
      rw [Nat.mul_add_mod, Nat.mod_mod_of_dvd _ (dvd_refl l)]⟩
  · refine ⟨l * (lo / l + 1) + r % l, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · rw [Nat.mul_add_mod, Nat.mod_mod_of_dvd _ (dvd_refl l)]

/-- If `ρ` is strictly monotone on comparable elements of `α`, then any two distinct comparable
elements of `modRankLayer ρ l r` differ in rank by at least `l`. -/
theorem le_sub_rank_of_mem_modRankLayer {α : Type*} [Fintype α] [PartialOrder α] {ρ : α → ℕ}
    (hρ : ∀ x y : α, x < y → ρ x < ρ y) (l r : ℕ)
    {x y : α} (hx : x ∈ modRankLayer ρ l r) (hy : y ∈ modRankLayer ρ l r)
    (hne : x ≠ y) (hle : x ≤ y) : l ≤ ρ y - ρ x := by
  rcases Nat.eq_zero_or_pos l with rfl | _hl
  · exact Nat.zero_le _
  · have hlt := hρ x y (lt_of_le_of_ne hle hne)
    have hmod := (mem_modRankLayer_iff.mp hx).trans (mem_modRankLayer_iff.mp hy).symm
    by_contra hnot
    exact absurd (eq_of_mod_eq_of_le_of_lt_add hlt.le (by omega) hmod) hlt.ne

private lemma existsUnique_mem_of_exists_Icc {α : Type*} [PartialOrder α] {ρ : α → ℕ}
    {C : Finset α} (hC : IsRankSaturatedChain ρ C) (hne : C.Nonempty) {l r : ℕ}
    (hcard : #C ≤ l)
    (hex : ∃ k ∈ Finset.Icc (chainMinRank ρ C) (chainMinRank ρ C + #C - 1), k % l = r % l) :
    ∃! x, x ∈ C ∧ ρ x % l = r % l := by
  have himg := image_rank_eq_of_sat_nonempty hC hne
  have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
  obtain ⟨k, hkIcc, hkmod⟩ := hex
  obtain ⟨x, hxC, hxk⟩ := Finset.mem_image.mp (himg ▸ hkIcc)
  refine ⟨x, ⟨hxC, hxk.symm ▸ hkmod⟩, fun y ⟨hyC, hymod⟩ ↦ ?_⟩
  have hyIcc : ρ y ∈ Finset.Icc (chainMinRank ρ C) (chainMinRank ρ C + #C - 1) :=
    himg ▸ Finset.mem_image_of_mem ρ hyC
  rw [Finset.mem_Icc] at hkIcc hyIcc
  have hrk_eq : ρ y = k := by
    rcases le_total (ρ y) k with hle | hle
    · exact eq_of_mod_eq_of_le_of_lt_add hle (by omega) (hymod.trans hkmod.symm)
    · exact (eq_of_mod_eq_of_le_of_lt_add hle (by omega) (hkmod.trans hymod.symm)).symm
  exact hC.injOn hyC hxC (hrk_eq.trans hxk.symm)

/-- When `1 ≤ l`, every `(l, s)`-bounded symmetric chain `C` contains a unique element whose
rank is congruent to `s / 2` modulo `l`. -/
theorem IsBoundedSymmetricChain.existsUnique_mem_modRankLayer {α : Type*} [PartialOrder α]
    {ρ : α → ℕ} {l s : ℕ} {C : Finset α} (hC : IsBoundedSymmetricChain ρ l s C) (hl : 1 ≤ l) :
    ∃! x, x ∈ C ∧ ρ x % l = (s / 2) % l := by
  refine existsUnique_mem_of_exists_Icc hC.isSaturatedChain (hC.nonempty hl) hC.card_le ?_
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨hne, _, hsum⟩
  · exact hlen ▸ exists_mem_Icc_mod_eq (chainMinRank ρ C) hl (s / 2)
  · have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
    exact ⟨s / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- When `1 ≤ l` and `Odd s`, every `(l, s)`-bounded symmetric chain `C` also contains a unique
element whose rank is congruent to `(s + 1) / 2` modulo `l`. -/
theorem IsBoundedSymmetricChain.existsUnique_mem_modRankLayer_succ {α : Type*} [PartialOrder α]
    {ρ : α → ℕ} {l s : ℕ} {C : Finset α} (hC : IsBoundedSymmetricChain ρ l s C)
    (hl : 1 ≤ l) (hodd : Odd s) :
    ∃! x, x ∈ C ∧ ρ x % l = ((s + 1) / 2) % l := by
  refine existsUnique_mem_of_exists_Icc hC.isSaturatedChain (hC.nonempty hl) hC.card_le ?_
  rcases (isBoundedSymmetricChain_iff.mp hC).2 with hlen | ⟨hne, _, hsum⟩
  · exact hlen ▸ exists_mem_Icc_mod_eq (chainMinRank ρ C) hl ((s + 1) / 2)
  · obtain ⟨m, rfl⟩ := hodd; have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
    exact ⟨(2 * m + 1 + 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

private lemma card_eq_card_modRankLayer_of_uniq {α : Type*} [Fintype α] [PartialOrder α]
    {ρ : α → ℕ} {l s r : ℕ} {𝒞 : Finset (Finset α)} (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞)
    (huniq : ∀ C ∈ 𝒞, ∃! x, x ∈ C ∧ ρ x % l = r % l) : #𝒞 = #(modRankLayer ρ l r) := by
  classical
  symm
  refine Finset.card_bij (fun x _ ↦ Classical.choose (h𝒞.existsUnique_mem x))
    (fun x _ ↦ (Classical.choose_spec (h𝒞.existsUnique_mem x)).1.1) ?_ ?_
  · intro x hx y hy heq
    have hxC := (Classical.choose_spec (h𝒞.existsUnique_mem x)).1
    have hyC := (Classical.choose_spec (h𝒞.existsUnique_mem y)).1
    obtain ⟨z, _, hz_uniq⟩ := huniq _ hxC.1
    exact (hz_uniq x ⟨hxC.2, mem_modRankLayer_iff.mp hx⟩).trans
      (hz_uniq y ⟨heq ▸ hyC.2, mem_modRankLayer_iff.mp hy⟩).symm
  · intro C hC; obtain ⟨x, ⟨hxC, hxmod⟩, _⟩ := huniq C hC
    exact ⟨x, mem_modRankLayer_iff.mpr hxmod,
      ((Classical.choose_spec (h𝒞.existsUnique_mem x)).2 C ⟨hC, hxC⟩).symm⟩

/-- For `1 ≤ l`, the number of chains in any `(l, s)`-bounded symmetric chain decomposition
equals `#(modRankLayer ρ l (s / 2))`. -/
theorem IsBoundedSymmetricChainDecomp.card_eq_card_modRankLayer {α : Type*} [Fintype α]
    [PartialOrder α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (hl : 1 ≤ l) :
    #𝒞 = #(modRankLayer ρ l (s / 2)) := by
  exact card_eq_card_modRankLayer_of_uniq h𝒞 fun C hC ↦
    (h𝒞.isBoundedSymmetricChain hC).existsUnique_mem_modRankLayer hl

/-- When `1 ≤ l` and `Odd s`, `#𝒞 = #(modRankLayer ρ l ((s + 1) / 2))` also holds. -/
theorem IsBoundedSymmetricChainDecomp.card_eq_card_modRankLayer_succ {α : Type*} [Fintype α]
    [PartialOrder α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (hl : 1 ≤ l) (hodd : Odd s) :
    #𝒞 = #(modRankLayer ρ l ((s + 1) / 2)) := by
  exact card_eq_card_modRankLayer_of_uniq h𝒞 fun C hC ↦
    (h𝒞.isBoundedSymmetricChain hC).existsUnique_mem_modRankLayer_succ hl hodd

/-- Any subset `A` whose distinct comparable elements differ in rank by at least `l` meets every
`(l, s)`-bounded symmetric chain `C ∈ 𝒞` in at most one element. -/
theorem IsBoundedSymmetricChainDecomp.card_inter_le_one {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableEq α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) {A : Finset α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → l ≤ ρ y - ρ x)
    {C : Finset α} (hC : C ∈ 𝒞) : #(A ∩ C) ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hne
  rw [Finset.mem_inter] at hx hy
  have hchain := h𝒞.isBoundedSymmetricChain hC
  have hpos : 1 ≤ #C := Finset.card_pos.mpr ⟨x, hx.2⟩
  have himg := image_rank_eq_of_sat_nonempty hchain.isSaturatedChain ⟨x, hx.2⟩
  have hx_rk := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem ρ hx.2)
  have hy_rk := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem ρ hy.2)
  have hcard_le := hchain.card_le
  rcases hchain.isChain hx.2 hy.2 hne with hxy | hyx
  · have := hchain.isSaturatedChain.lt_of_lt hx.2 hy.2 (lt_of_le_of_ne hxy hne)
    have := hA x hx.1 y hy.1 hne hxy; omega
  · have := hchain.isSaturatedChain.lt_of_lt hy.2 hx.2 (lt_of_le_of_ne hyx (Ne.symm hne))
    have := hA y hy.1 x hx.1 (Ne.symm hne) hyx; omega

private lemma card_le_card_decomp {α : Type*} [Fintype α] [PartialOrder α]
    {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)} (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞)
    {A : Finset α} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → l ≤ ρ y - ρ x) : #A ≤ #𝒞 := by
  classical
  have hpart : A = 𝒞.biUnion fun C ↦ A ∩ C := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hx ↦ let ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x; ⟨C, hC, hx, hxC⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint fun C ↦ A ∩ C := fun C₁ hC₁ C₂ hC₂ hne ↦
    (h𝒞.pairwiseDisjoint hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc #A = ∑ C ∈ 𝒞, #(A ∩ C) := (congrArg Finset.card hpart).trans (Finset.card_biUnion hdisj)
    _ ≤ ∑ _C ∈ 𝒞, 1 := Finset.sum_le_sum fun C hC ↦ h𝒞.card_inter_le_one hA hC
    _ = #𝒞 := by simp

/-- Katona's extremal bound (`1 ≤ l`): every subset `A` whose distinct comparable elements
differ in rank by at least `l` satisfies `#A ≤ #(modRankLayer ρ l (s / 2))`. -/
theorem IsBoundedSymmetricChainDecomp.card_le_of_le_sub_rank {α : Type*} [Fintype α]
    [PartialOrder α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (hl : 1 ≤ l) {A : Finset α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → l ≤ ρ y - ρ x) :
    #A ≤ #(modRankLayer ρ l (s / 2)) := by
  exact h𝒞.card_eq_card_modRankLayer hl ▸ card_le_card_decomp h𝒞 hA

/-- Odd-parity companion bound: when `1 ≤ l` and `Odd s`,
`#A ≤ #(modRankLayer ρ l ((s + 1) / 2))` also holds for every `l`-rank-spaced subset `A`. -/
theorem IsBoundedSymmetricChainDecomp.card_le_succ_of_le_sub_rank {α : Type*} [Fintype α]
    [PartialOrder α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (hl : 1 ≤ l) (hodd : Odd s) {A : Finset α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → l ≤ ρ y - ρ x) :
    #A ≤ #(modRankLayer ρ l ((s + 1) / 2)) := by
  exact h𝒞.card_eq_card_modRankLayer_succ hl hodd ▸ card_le_card_decomp h𝒞 hA

end ExtremalConsequences

/-! ### Katona's L-border construction and finite products of chains -/

section ProductConstruction

private def IsBoundedChainPart {α : Type*} [PartialOrder α] [DecidableEq α]
    (ρ : α → ℕ) (l s : ℕ) (S : Finset α) (𝒞 : Finset (Finset α)) : Prop :=
  (∀ C ∈ 𝒞, IsBoundedSymmetricChain ρ l s C) ∧
    (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = S

private lemma IsBoundedChainPart.toDecomp {α : Type*} [PartialOrder α] [Fintype α]
    [DecidableEq α] {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h : IsBoundedChainPart ρ l s Finset.univ 𝒞) : IsBoundedSymmetricChainDecomp ρ l s 𝒞 :=
  isBoundedSymmetricChainDecomp_iff.mpr ⟨h.1, h.2.1, h.2.2⟩

private lemma IsBoundedChainPart.of_card_eq {α : Type*} [PartialOrder α] [DecidableEq α]
    {ρ : α → ℕ} {l : ℕ} {C : Finset α} (hC : IsRankSaturatedChain ρ C) (hlen : #C = l) (s : ℕ) :
    IsBoundedChainPart ρ l s C {C} :=
  ⟨fun _ hD ↦ (Finset.mem_singleton.mp hD) ▸ isBoundedSymmetricChain_iff.mpr ⟨hC, Or.inl hlen⟩,
    by simp, by simp⟩

private lemma IsBoundedChainPart.union {α : Type*} [PartialOrder α] [DecidableEq α]
    {ρ : α → ℕ} {l s : ℕ} {S₁ S₂ : Finset α} {𝒞₁ 𝒞₂ : Finset (Finset α)}
    (h₁ : IsBoundedChainPart ρ l s S₁ 𝒞₁) (h₂ : IsBoundedChainPart ρ l s S₂ 𝒞₂)
    (hdisj : Disjoint S₁ S₂) : IsBoundedChainPart ρ l s (S₁ ∪ S₂) (𝒞₁ ∪ 𝒞₂) := by
  refine ⟨fun C hC ↦ (Finset.mem_union.mp hC).elim (h₁.1 C) (h₂.1 C), ?_,
    by rw [Finset.union_biUnion, h₁.2.2, h₂.2.2]⟩
  intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_union] at hD₁ hD₂
  have hs₁ : ∀ D ∈ 𝒞₁, D ⊆ S₁ := fun D hD ↦ h₁.2.2 ▸ Finset.subset_biUnion_of_mem id hD
  have hs₂ : ∀ D ∈ 𝒞₂, D ⊆ S₂ := fun D hD ↦ h₂.2.2 ▸ Finset.subset_biUnion_of_mem id hD
  rcases hD₁ with hD₁ | hD₁ <;> rcases hD₂ with hD₂ | hD₂
  · exact h₁.2.1 hD₁ hD₂ hne
  · exact hdisj.mono (hs₁ D₁ hD₁) (hs₂ D₂ hD₂)
  · exact hdisj.symm.mono (hs₂ D₁ hD₁) (hs₁ D₂ hD₂)
  · exact h₂.2.1 hD₁ hD₂ hne

private lemma IsBoundedChainPart.biUnion {ι α : Type*} [PartialOrder α] [DecidableEq α]
    {ρ : α → ℕ} {l s : ℕ} (I : Finset ι) (S : ι → Finset α)
    (ℱ : ι → Finset (Finset α)) (hS : (I : Set ι).PairwiseDisjoint S)
    (hℱ : ∀ i ∈ I, IsBoundedChainPart ρ l s (S i) (ℱ i)) :
    IsBoundedChainPart ρ l s (I.biUnion S) (I.biUnion ℱ) := by
  refine ⟨fun D hD ↦ let ⟨i, hi, hDi⟩ := Finset.mem_biUnion.mp hD; (hℱ i hi).1 D hDi, ?_,
    by rw [Finset.biUnion_biUnion]; exact Finset.biUnion_congr rfl fun i hi ↦ (hℱ i hi).2.2⟩
  intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_biUnion] at hD₁ hD₂
  rcases hD₁ with ⟨i₁, hi₁, hD₁⟩; rcases hD₂ with ⟨i₂, hi₂, hD₂⟩
  rcases eq_or_ne i₁ i₂ with rfl | hine
  · exact (hℱ i₁ hi₁).2.1 hD₁ hD₂ hne
  · exact (hS hi₁ hi₂ hine).mono
      ((hℱ i₁ hi₁).2.2 ▸ Finset.subset_biUnion_of_mem id hD₁)
      ((hℱ i₂ hi₂).2.2 ▸ Finset.subset_biUnion_of_mem id hD₂)

private lemma IsBoundedChainPart.map_add {α β : Type*} [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β] (f : α ↪o β) {ρα : α → ℕ} {ρβ : β → ℕ} {d : ℕ}
    (hρ : ∀ x, ρβ (f x) = ρα x + d) {l s : ℕ} {S : Finset α} {𝒞 : Finset (Finset α)}
    (h : IsBoundedChainPart ρα l s S 𝒞) :
    IsBoundedChainPart ρβ l (s + 2 * d) (S.map f.toEmbedding)
      (𝒞.map (Finset.mapEmbedding f.toEmbedding).toEmbedding) := by
  refine ⟨fun D hD ↦ ?_, ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hD
    exact OrderEmbedding.isBoundedSymmetricChain_map_add f hρ (h.1 C hC)
  · intro D₁ hD₁ D₂ hD₂ hne; rw [Finset.mem_coe, Finset.mem_map] at hD₁ hD₂
    rcases hD₁ with ⟨C₁, hC₁, rfl⟩; rcases hD₂ with ⟨C₂, hC₂, rfl⟩
    exact (Finset.disjoint_map f.toEmbedding).mpr
      (h.2.1 hC₁ hC₂ fun heq ↦ hne (congrArg _ heq))
  · ext y; simp only [Finset.mem_biUnion, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, id_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, hyC⟩
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_map.mp hyC
      exact ⟨x, h.2.2 ▸ Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h.2.2 ▸ hxS)
      exact ⟨C.map f.toEmbedding, ⟨C, hC, rfl⟩, Finset.mem_map.mpr ⟨x, hxC, rfl⟩⟩

private lemma isSaturatedChain_univ_fin (n : ℕ) :
    IsRankSaturatedChain (fun i : Fin n ↦ i.val) (Finset.univ : Finset (Fin n)) := by
  rw [isRankSaturatedChain_iff]
  refine ⟨fun x _ y _ _ ↦ le_total x y, fun _ _ _ _ hxy ↦ hxy, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, by simp⟩
  · refine ⟨0, n - 1, ?_⟩; ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, Nat.zero_le]
    exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun hk ↦ ⟨⟨k, by omega⟩, rfl⟩⟩

private lemma exists_fin_prod_short {u v l : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsum : u + v - 1 ≤ l) :
    ∃ 𝒟 : Finset (Finset (Fin u × Fin v)),
      IsBoundedSymmetricChainDecomp (fun p : Fin u × Fin v ↦ p.1.val + p.2.val) l
        (u + v - 2) 𝒟 := by
  have hCu : IsSymmetricChain (fun i : Fin u ↦ i.val) (u - 1) Finset.univ := by
    rw [isSymmetricChain_iff]
    refine ⟨⟨⟨0, hu⟩, Finset.mem_univ _⟩, isSaturatedChain_univ_fin u, 0, by omega, ?_⟩
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, Nat.zero_le,
      Nat.sub_zero]
    exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun hk ↦ ⟨⟨k, by omega⟩, rfl⟩⟩
  let 𝒟₀ := nestedHookStep (fun i : Fin u ↦ i.val) (u - 1) Finset.univ (v - 1)
  have hpart₀ : IsBoundedChainPart (fun p : Fin u × Fin (v - 1 + 1) ↦ p.1.val + p.2.val)
      l (u + v - 2) Finset.univ 𝒟₀ := by
    refine ⟨fun D hD ↦ ?_, pairwiseDisjoint_nestedHookStep _ _ _ _, ?_⟩
    · have hsym := isSymmetricChain_of_mem_nestedHookStep hCu hD
      have hcard := hsym.card_eq
      rw [show u - 1 + (v - 1) = u + v - 2 by omega] at hsym hcard
      exact hsym.isBoundedSymmetricChain_of_card_le (by omega)
    · rw [biUnion_nestedHookStep hCu (v - 1)]; ext ⟨_, _⟩; simp
  let e : (Fin u × Fin (v - 1 + 1)) ≃o (Fin u × Fin v) :=
    { toFun := fun p ↦ (p.1, Fin.cast (by omega) p.2)
      invFun := fun q ↦ (q.1, Fin.cast (by omega) q.2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      map_rel_iff' := fun {p q} ↦ by
        change (p.1 ≤ q.1 ∧ p.2.val ≤ q.2.val) ↔ (p.1 ≤ q.1 ∧ p.2.val ≤ q.2.val); rfl }
  exact ⟨_, OrderIso.isBoundedSymmetricChainDecomp_map
    (ρβ := fun p : Fin u × Fin v ↦ p.1.val + p.2.val) e (fun _ ↦ rfl) hpart₀.toDecomp⟩

/-- The $k$-th point along Katona's $t$-th L-border chain in `Fin u × Fin v` when
`l < u + v - 1` (`u < l`, `v < l`, `t < u + v - l`, `k < l`). -/
def katonaBorderPt (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) (k : Fin l) : Fin u × Fin v :=
  if h₁ : t.val + k.val ≤ v - 1 then
    (⟨t.val, by omega⟩, ⟨k.val, by omega⟩)
  else if h₂ : t.val + k.val ≤ l - 1 then
    (⟨t.val + k.val - (v - 1 - t.val), by omega⟩, ⟨v - 1 - t.val, by omega⟩)
  else
    (⟨t.val + l - v, by omega⟩, ⟨k.val - (l - v), by omega⟩)

/-- Definitional unfolding of `Order.katonaBorderPt`. -/
theorem katonaBorderPt_def (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) (k : Fin l) :
    katonaBorderPt u v l hu hv t k =
      if h₁ : t.val + k.val ≤ v - 1 then
        (⟨t.val, by omega⟩, ⟨k.val, by omega⟩)
      else if h₂ : t.val + k.val ≤ l - 1 then
        (⟨t.val + k.val - (v - 1 - t.val), by omega⟩, ⟨v - 1 - t.val, by omega⟩)
      else
        (⟨t.val + l - v, by omega⟩, ⟨k.val - (l - v), by omega⟩) := by rfl

private lemma rank_katonaBorderPt {u v l : ℕ} (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) (k : Fin l) :
    (katonaBorderPt u v l hu hv t k).1.val + (katonaBorderPt u v l hu hv t k).2.val =
      t.val + k.val := by
  have := t.isLt; rw [katonaBorderPt_def]; split_ifs <;> dsimp only <;> omega

private def katonaBorderEmb (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) : Fin l ↪o Fin u × Fin v := by
  have ht_lt := t.isLt
  have hmono : Monotone (katonaBorderPt u v l hu hv t) := fun k₁ k₂ hk ↦ by
    have hk' : k₁.val ≤ k₂.val := Fin.val_le_of_le hk
    rw [katonaBorderPt_def, katonaBorderPt_def]
    split_ifs <;> refine ⟨?_, ?_⟩ <;> change (_ : ℕ) ≤ _ <;> dsimp only <;> omega
  have hstrict : StrictMono (katonaBorderPt u v l hu hv t) := fun k₁ k₂ hk ↦
    lt_of_le_of_ne (hmono hk.le) fun heq ↦ by
      have hrk := congrArg (fun p : Fin u × Fin v ↦ p.1.val + p.2.val) heq
      rw [rank_katonaBorderPt hu hv, rank_katonaBorderPt hu hv] at hrk
      have : k₁.val < k₂.val := hk; omega
  exact
    { toFun := katonaBorderPt u v l hu hv t
      inj' := hstrict.injective
      map_rel_iff' := fun {_ _} ↦
        ⟨fun h ↦ not_lt.mp fun hba ↦ not_lt_of_ge h (hstrict hba), fun h ↦ hmono h⟩ }

/-- Katona's $t$-th L-border chain of length `l` in `Fin u × Fin v` (`t < u + v - l`). -/
def katonaBorderChain (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) : Finset (Fin u × Fin v) :=
  Finset.univ.image (katonaBorderPt u v l hu hv t)

/-- Definitional unfolding of `Order.katonaBorderChain`. -/
theorem katonaBorderChain_def (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) :
    katonaBorderChain u v l hu hv t = Finset.univ.image (katonaBorderPt u v l hu hv t) := by rfl

private lemma katonaBorderChain_eq_map (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) :
    katonaBorderChain u v l hu hv t =
      Finset.univ.map (katonaBorderEmb u v l hu hv t).toEmbedding := by
  ext p; simp [katonaBorderChain_def, katonaBorderEmb]

/-- Every Katona L-border chain has cardinality `l`. -/
@[simp]
theorem card_katonaBorderChain (u v l : ℕ) (hu : u < l) (hv : v < l)
    (t : Fin (u + v - l)) : #(katonaBorderChain u v l hu hv t) = l := by
  rw [katonaBorderChain_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Each `katonaBorderChain` is a saturated chain of cardinality `l`, hence an `(l, s)`-bounded
symmetric chain in `Fin u × Fin v` for every `s`. -/
theorem isBoundedSymmetricChain_katonaBorderChain (u v l : ℕ) (hu : u < l) (hv : v < l)
    (s : ℕ) (t : Fin (u + v - l)) :
    IsBoundedSymmetricChain (fun p : Fin u × Fin v ↦ p.1.val + p.2.val) l s
      (katonaBorderChain u v l hu hv t) := by
  rw [isBoundedSymmetricChain_iff, katonaBorderChain_eq_map]
  exact ⟨isSaturatedChain_map_add (katonaBorderEmb u v l hu hv t) (d := t.val)
    (fun k ↦ (rank_katonaBorderPt hu hv t k).trans (Nat.add_comm _ _))
    (isSaturatedChain_univ_fin l),
    Or.inl ((Finset.card_map _).trans ((Finset.card_univ).trans (Fintype.card_fin l)))⟩

private lemma isBoundedChainPart_katonaBorder {u v l : ℕ} (hu : u < l)
    (hv₁ : 1 ≤ v) (hv : v < l) (s : ℕ) :
    ∃ 𝒟 : Finset (Finset (Fin u × Fin v)),
      IsBoundedChainPart (fun p : Fin u × Fin v ↦ p.1.val + p.2.val) l s
        ((Finset.univ : Finset (Fin u × Fin v)).filter
          fun p ↦ p.1.val < u + v - l ∨ v - (u + v - l) ≤ p.2.val) 𝒟 := by
  let C_fn := fun t : Fin (u + v - l) ↦ katonaBorderChain u v l hu hv t
  have hmem_iff : ∀ t p, p ∈ C_fn t ↔ ∃ k : Fin l, katonaBorderPt u v l hu hv t k = p := by
    intro t p; simp [C_fn, katonaBorderChain_def]
  have hinv : ∀ {t k p}, katonaBorderPt u v l hu hv t k = p →
      t.val = (if p.1.val + p.2.val ≤ v - 1 then p.1.val
        else if p.1.val + p.2.val ≤ l - 1 then v - 1 - p.2.val else p.1.val + v - l) := by
    rintro t k _ rfl; have := t.isLt; rw [rank_katonaBorderPt hu hv t k, katonaBorderPt_def]
    split_ifs <;> dsimp only <;> omega
  have hdisj : ((Finset.univ : Finset (Fin (u + v - l))) : Set _).PairwiseDisjoint C_fn := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨k₁, hk₁⟩ := (hmem_iff t₁ p).mp hp₁; obtain ⟨k₂, hk₂⟩ := (hmem_iff t₂ p).mp hp₂
    exact hne (Fin.ext ((hinv hk₁).trans (hinv hk₂).symm))
  have hpart := IsBoundedChainPart.biUnion (Finset.univ : Finset (Fin (u + v - l))) C_fn
    (fun t ↦ {C_fn t}) hdisj fun t _ ↦ IsBoundedChainPart.of_card_eq
      (isBoundedSymmetricChain_katonaBorderChain u v l hu hv s t).isSaturatedChain
      (card_katonaBorderChain u v l hu hv t) s
  have hbi : (Finset.univ : Finset (Fin (u + v - l))).biUnion C_fn =
      (Finset.univ : Finset (Fin u × Fin v)).filter
        fun p ↦ p.1.val < u + v - l ∨ v - (u + v - l) ≤ p.2.val := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hmem_iff]
    refine ⟨fun ⟨t, k, htk⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · subst htk; rw [katonaBorderPt_def]
      split_ifs <;> first | exact Or.inl t.isLt | exact Or.inr (by dsimp only; omega)
    · have hp1 := p.1.isLt; have hp2 := p.2.isLt
      by_cases h₁ : p.1.val + p.2.val ≤ v - 1
      · refine ⟨⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩, ?_⟩
        rw [katonaBorderPt_def]; dsimp only
        split_ifs
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      · by_cases h₂ : p.1.val + p.2.val ≤ l - 1
        · refine ⟨⟨v - 1 - p.2.val, by omega⟩,
            ⟨p.1.val + p.2.val - (v - 1 - p.2.val), by omega⟩, ?_⟩
          rw [katonaBorderPt_def]; dsimp only
          split_ifs
          · omega
          · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          · omega
        · refine ⟨⟨p.1.val + v - l, by omega⟩, ⟨p.2.val + l - v, by omega⟩, ?_⟩
          rw [katonaBorderPt_def]; dsimp only
          split_ifs
          · omega
          · omega
          · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  exact ⟨_, hbi ▸ hpart⟩

/-- Constructive bounded-length symmetric chain decomposition of `Fin u × Fin v` (`1 ≤ u < l`,
`1 ≤ v < l`) with length bound `l` and symmetry sum `u + v - 2`. -/
theorem exists_isBoundedSymmetricChainDecomp_fin_prod {u v l : ℕ}
    (hu₁ : 1 ≤ u) (hu : u < l) (hv₁ : 1 ≤ v) (hv : v < l) :
    ∃ 𝒟 : Finset (Finset (Fin u × Fin v)),
      IsBoundedSymmetricChainDecomp (fun p : Fin u × Fin v ↦ p.1.val + p.2.val) l
        (u + v - 2) 𝒟 := by
  rcases le_or_gt (u + v - 1) l with hle | hgt
  · exact exists_fin_prod_short hu₁ hv₁ hle
  · obtain ⟨𝒟_in, h𝒟_in⟩ := exists_fin_prod_short (u := u - (u + v - l)) (v := v - (u + v - l))
      (l := l) (by omega) (by omega) (by omega)
    let innerEmb : (Fin (u - (u + v - l)) × Fin (v - (u + v - l))) ↪o (Fin u × Fin v) :=
      { toFun := fun q ↦
          (⟨q.1.val + (u + v - l), by have := q.1.isLt; omega⟩,
            ⟨q.2.val, by have := q.2.isLt; omega⟩)
        inj' := fun q₁ q₂ h ↦ by
          have h1 := congrArg (fun p : Fin u × Fin v ↦ p.1.val) h
          have h2 := congrArg (fun p : Fin u × Fin v ↦ p.2.val) h
          dsimp only at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
        map_rel_iff' := fun {q₁ q₂} ↦ by
          change (q₁.1.val + (u + v - l) ≤ q₂.1.val + (u + v - l) ∧ q₁.2.val ≤ q₂.2.val) ↔
            (q₁.1.val ≤ q₂.1.val ∧ q₁.2.val ≤ q₂.2.val); omega }
    have hpart_in := IsBoundedChainPart.map_add
      (ρβ := fun p : Fin u × Fin v ↦ p.1.val + p.2.val) innerEmb
      (d := u + v - l)
      (fun q ↦ by
        change (q.1.val + (u + v - l)) + q.2.val = (q.1.val + q.2.val) + (u + v - l); omega)
      (isBoundedSymmetricChainDecomp_iff.mp h𝒟_in)
    rw [show (u - (u + v - l)) + (v - (u + v - l)) - 2 + 2 * (u + v - l) = u + v - 2 by omega]
      at hpart_in
    let R_in : Finset (Fin u × Fin v) :=
      Finset.univ.filter fun p ↦ u + v - l ≤ p.1.val ∧ p.2.val < v - (u + v - l)
    let L_bd : Finset (Fin u × Fin v) :=
      Finset.univ.filter fun p ↦ p.1.val < u + v - l ∨ v - (u + v - l) ≤ p.2.val
    have hR_eq : (Finset.univ : Finset _).map innerEmb.toEmbedding = R_in := by
      ext ⟨x, y⟩; have hx_lt := x.isLt; have hy_lt := y.isLt
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, R_in]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
      · have hq1 := q.1.isLt; have hq2 := q.2.isLt
        have h1 : q.1.val + (u + v - l) = x.val := congrArg (fun p : Fin u × Fin v ↦ p.1.val) hq
        have h2 : q.2.val = y.val := congrArg (fun p : Fin u × Fin v ↦ p.2.val) hq
        omega
      · refine ⟨(⟨x.val - (u + v - l), by omega⟩, ⟨y.val, hy⟩), Prod.ext (Fin.ext ?_) rfl⟩
        change x.val - (u + v - l) + (u + v - l) = x.val; omega
    rw [hR_eq] at hpart_in
    obtain ⟨𝒟_bd, hpart_bd⟩ := isBoundedChainPart_katonaBorder hu hv₁ hv (u + v - 2)
    have hdisj : Disjoint R_in L_bd := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_in, L_bd] at hp₁ hp₂; omega
    have hunion : R_in ∪ L_bd = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        R_in, L_bd]; omega
    exact ⟨_, (hunion ▸ hpart_in.union hpart_bd hdisj).toDecomp⟩

/-- The inductive symmetry sum produced when multiplying an `(l, s)`-bounded symmetric chain
decomposition by `Fin (b + 1)`: `s + b` when `l ∣ b + 1`, and `s + l * ((b + 1) / l) + b`
otherwise. -/
def boundedProdSymmSum (l s b : ℕ) : ℕ :=
  if (b + 1) % l = 0 then s + b else s + l * ((b + 1) / l) + b

/-- Definitional unfolding of `Order.boundedProdSymmSum`. -/
theorem boundedProdSymmSum_def (l s b : ℕ) :
    boundedProdSymmSum l s b =
      if (b + 1) % l = 0 then s + b else s + l * ((b + 1) / l) + b := by rfl

private noncomputable def satChainOrderEmb {α : Type*} [PartialOrder α] {ρ : α → ℕ}
    {C : Finset α} (hC : IsRankSaturatedChain ρ C) (hne : C.Nonempty) : Fin #C ↪o α := by
  have himg := image_rank_eq_of_sat_nonempty hC hne
  have hex : ∀ i : Fin #C, ∃ x ∈ C, ρ x = chainMinRank ρ C + i.val := fun i ↦
    Finset.mem_image.mp (himg ▸ Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
  let f : Fin #C → α := fun i ↦ Classical.choose (hex i)
  have hf_mem : ∀ i, f i ∈ C := fun i ↦ (Classical.choose_spec (hex i)).1
  have hf_rk : ∀ i, ρ (f i) = chainMinRank ρ C + i.val := fun i ↦
    (Classical.choose_spec (hex i)).2
  have hstrict : StrictMono f := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hne_ij : f i ≠ f j := fun heq ↦ by
      have := congrArg ρ heq; rw [hf_rk, hf_rk] at this; omega
    rcases hC.isChain (hf_mem i) (hf_mem j) hne_ij with hle | hle
    · exact lt_of_le_of_ne hle hne_ij
    · have := hC.lt_of_lt (hf_mem j) (hf_mem i) (lt_of_le_of_ne hle hne_ij.symm)
      rw [hf_rk, hf_rk] at this; omega
  exact
    { toFun := f
      inj' := hstrict.injective
      map_rel_iff' := fun {i j} ↦
        ⟨fun h ↦ not_lt.mp fun hji ↦ not_lt_of_ge h (hstrict hji), fun h ↦
          (eq_or_lt_of_le h).elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ (hstrict hlt).le⟩ }

private lemma satChainOrderEmb_spec {α : Type*} [PartialOrder α] {ρ : α → ℕ} {C : Finset α}
    (hC : IsRankSaturatedChain ρ C) (hne : C.Nonempty) (i : Fin #C) :
    satChainOrderEmb hC hne i ∈ C ∧
      ρ (satChainOrderEmb hC hne i) = chainMinRank ρ C + i.val := by
  have himg := image_rank_eq_of_sat_nonempty hC hne
  exact Classical.choose_spec (Finset.mem_image.mp
    (himg ▸ Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩))

private lemma map_univ_satChainOrderEmb {α : Type*} [PartialOrder α] {ρ : α → ℕ}
    {C : Finset α} (hC : IsRankSaturatedChain ρ C) (hne : C.Nonempty) :
    (Finset.univ : Finset (Fin #C)).map (satChainOrderEmb hC hne).toEmbedding = C := by
  classical
  have himg := image_rank_eq_of_sat_nonempty hC hne
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (satChainOrderEmb_spec hC hne i).1, fun hxC ↦ ?_⟩
  have hxrk := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem ρ hxC)
  have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
  obtain ⟨hiC, hirk⟩ := satChainOrderEmb_spec hC hne ⟨ρ x - chainMinRank ρ C, by omega⟩
  dsimp only at hirk
  exact ⟨⟨ρ x - chainMinRank ρ C, by omega⟩, hC.injOn hiC hxC (by omega)⟩

private lemma exists_bottom_blocks {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    (ρ : α → ℕ) {l : ℕ} (hl : 1 ≤ l) (b s' : ℕ) :
    ∃ 𝒟 : Finset (Finset (α × Fin (b + 1))),
      IsBoundedChainPart (fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val) l s'
        (Finset.univ.filter fun p : α × Fin (b + 1) ↦ p.2.val < l * ((b + 1) / l)) 𝒟 := by
  have hdiv := Nat.div_add_mod (b + 1) l
  let emb : α × Fin ((b + 1) / l) → (Fin l ↪o α × Fin (b + 1)) := fun xt ↦
    { toFun := fun k ↦ (xt.1, ⟨l * xt.2.val + k.val, by
        have hk := k.isLt
        have hm := Nat.mul_le_mul_left l xt.2.isLt
        rw [Nat.mul_succ] at hm; omega⟩)
      inj' := fun k₁ k₂ h ↦ by
        have h2 := congrArg (fun p : α × Fin (b + 1) ↦ p.2.val) h
        dsimp only at h2; exact Fin.ext (by omega)
      map_rel_iff' := fun {k₁ k₂} ↦ by
        change (xt.1 ≤ xt.1 ∧ l * xt.2.val + k₁.val ≤ l * xt.2.val + k₂.val) ↔ k₁.val ≤ k₂.val
        simp only [le_refl, true_and]; omega }
  let S_fn : α × Fin ((b + 1) / l) → Finset (α × Fin (b + 1)) := fun xt ↦
    Finset.univ.map (emb xt).toEmbedding
  have hdisj :
      ((Finset.univ : Finset (α × Fin ((b + 1) / l))) : Set _).PairwiseDisjoint S_fn := by
    intro xt₁ _ xt₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨k₂, _, heq⟩ := Finset.mem_map.mp hp₂
    have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
    have hx : xt₂.1 = xt₁.1 := congrArg (fun z : α × Fin (b + 1) ↦ z.1) heq
    have hy : l * xt₂.2.val + k₂.val = l * xt₁.2.val + k₁.val :=
      congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) heq
    have ht : xt₂.2.val = xt₁.2.val := by
      rcases lt_trichotomy xt₂.2.val xt₁.2.val with hlt | hlt | hlt
      · have hm := Nat.mul_le_mul_left l hlt; rw [Nat.mul_succ] at hm; omega
      · exact hlt
      · have hm := Nat.mul_le_mul_left l hlt; rw [Nat.mul_succ] at hm; omega
    exact hne (Prod.ext hx.symm (Fin.ext ht.symm))
  have hpart := IsBoundedChainPart.biUnion Finset.univ S_fn (fun xt ↦ {S_fn xt}) hdisj
    fun xt _ ↦ IsBoundedChainPart.of_card_eq
      (isSaturatedChain_map_add (ρβ := fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val)
        (emb xt) (d := ρ xt.1 + l * xt.2.val)
        (fun k ↦ by
          change ρ xt.1 + (l * xt.2.val + k.val) = k.val + (ρ xt.1 + l * xt.2.val); omega)
        (isSaturatedChain_univ_fin l))
      ((Finset.card_map _).trans ((Finset.card_univ).trans (Fintype.card_fin l))) s'
  have hbi : (Finset.univ : Finset (α × Fin ((b + 1) / l))).biUnion S_fn =
      Finset.univ.filter fun p : α × Fin (b + 1) ↦ p.2.val < l * ((b + 1) / l) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S_fn,
      Finset.mem_map]
    refine ⟨fun ⟨xt, k, heq⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hk := k.isLt; have hm := Nat.mul_le_mul_left l xt.2.isLt
      have hy_eq : l * xt.2.val + k.val = y.val :=
        congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) heq
      rw [Nat.mul_succ] at hm; omega
    · have hy_div : y.val / l < (b + 1) / l := by
        by_contra hge
        have hm := Nat.mul_le_mul_left l (not_lt.mp hge)
        have hdy := Nat.div_add_mod y.val l; omega
      refine ⟨(x, ⟨y.val / l, hy_div⟩), ⟨y.val % l, Nat.mod_lt y.val hl⟩, ?_⟩
      refine Prod.ext rfl (Fin.ext ?_)
      change l * (y.val / l) + y.val % l = y.val
      exact Nat.div_add_mod y.val l
  exact ⟨_, hbi ▸ hpart⟩

private lemma exists_top_chain_part {α : Type*} [PartialOrder α] [DecidableEq α]
    {ρ : α → ℕ} {l s b : ℕ} (hv₁ : 1 ≤ (b + 1) % l) (hv_lt : (b + 1) % l < l)
    {C : Finset α} (hchain : IsBoundedSymmetricChain ρ l s C) :
    ∃ 𝒟 : Finset (Finset (α × Fin (b + 1))),
      IsBoundedChainPart (fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val) l
        (s + l * ((b + 1) / l) + b)
        (C ×ˢ Finset.univ.filter fun y : Fin (b + 1) ↦ l * ((b + 1) / l) ≤ y.val) 𝒟 := by
  have hdiv := Nat.div_add_mod (b + 1) l
  rcases (isBoundedSymmetricChain_iff.mp hchain).2 with hlen | ⟨hne, hlt, hsum⟩
  · let hEmb : Fin ((b + 1) % l) → (α ↪o α × Fin (b + 1)) := fun j ↦
      { toFun := fun x ↦ (x, ⟨l * ((b + 1) / l) + j.val, by have := j.isLt; omega⟩)
        inj' := fun _ _ h ↦ congrArg Prod.fst h
        map_rel_iff' := fun {x₁ x₂} ↦ by
          change (x₁ ≤ x₂ ∧ l * ((b + 1) / l) + j.val ≤ l * ((b + 1) / l) + j.val) ↔ x₁ ≤ x₂
          simp }
    let H_fn : Fin ((b + 1) % l) → Finset (α × Fin (b + 1)) := fun j ↦
      C.map (hEmb j).toEmbedding
    have hH_disj :
        ((Finset.univ : Finset (Fin ((b + 1) % l))) : Set _).PairwiseDisjoint H_fn := by
      intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨x₂, _, heq⟩ := Finset.mem_map.mp hp₂
      have hj : l * ((b + 1) / l) + j₂.val = l * ((b + 1) / l) + j₁.val :=
        congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) heq
      exact hne (Fin.ext (by omega)).symm
    have hp := IsBoundedChainPart.biUnion Finset.univ H_fn (fun j ↦ {H_fn j}) hH_disj
      fun j _ ↦ IsBoundedChainPart.of_card_eq
        (isSaturatedChain_map_add (ρβ := fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val)
          (hEmb j) (d := l * ((b + 1) / l) + j.val)
          (fun _ ↦ rfl) hchain.isSaturatedChain)
        ((Finset.card_map _).trans hlen) (s + l * ((b + 1) / l) + b)
    have hbi : (Finset.univ : Finset (Fin ((b + 1) % l))).biUnion H_fn =
        C ×ˢ Finset.univ.filter fun y : Fin (b + 1) ↦ l * ((b + 1) / l) ≤ y.val := by
      ext ⟨x, y⟩; have hy_lt := y.isLt
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, H_fn, Finset.mem_map,
        Finset.mem_product, Finset.mem_filter]
      refine ⟨fun ⟨j, x', hx', heq⟩ ↦ ?_, fun ⟨hxC, hy⟩ ↦ ?_⟩
      · have hx_eq : x' = x := congrArg Prod.fst heq
        have hy_eq : l * ((b + 1) / l) + j.val = y.val :=
          congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) heq
        exact ⟨hx_eq ▸ hx', by omega⟩
      · refine ⟨⟨y.val - l * ((b + 1) / l), by omega⟩, x, hxC, ?_⟩
        refine Prod.ext rfl (Fin.ext ?_)
        change l * ((b + 1) / l) + (y.val - l * ((b + 1) / l)) = y.val; omega
    exact ⟨_, hbi ▸ hp⟩
  · have hu₁ : 1 ≤ #C := Finset.card_pos.mpr hne
    obtain ⟨𝒟_rc, h𝒟_rc⟩ := exists_isBoundedSymmetricChainDecomp_fin_prod hu₁ hlt hv₁ hv_lt
    let cEmb := satChainOrderEmb hchain.isSaturatedChain hne
    let rEmb : (Fin #C × Fin ((b + 1) % l)) ↪o (α × Fin (b + 1)) :=
      { toFun := fun ij ↦
          (cEmb ij.1, ⟨l * ((b + 1) / l) + ij.2.val, by have := ij.2.isLt; omega⟩)
        inj' := fun ij₁ ij₂ h ↦ by
          have h1 := cEmb.injective (congrArg Prod.fst h)
          have h2 := congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) h
          dsimp only at h2; exact Prod.ext h1 (Fin.ext (by omega))
        map_rel_iff' := fun {ij₁ ij₂} ↦ by
          change (cEmb ij₁.1 ≤ cEmb ij₂.1 ∧
              l * ((b + 1) / l) + ij₁.2.val ≤ l * ((b + 1) / l) + ij₂.2.val) ↔
            (ij₁.1 ≤ ij₂.1 ∧ ij₁.2.val ≤ ij₂.2.val)
          rw [cEmb.map_rel_iff]; omega }
    have hp := IsBoundedChainPart.map_add
      (ρβ := fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val) rEmb
      (d := chainMinRank ρ C + l * ((b + 1) / l))
      (fun ij ↦ by
        change ρ (cEmb ij.1) + (l * ((b + 1) / l) + ij.2.val) =
          ij.1.val + ij.2.val + (chainMinRank ρ C + l * ((b + 1) / l))
        rw [(satChainOrderEmb_spec hchain.isSaturatedChain hne ij.1).2]; omega)
      (isBoundedSymmetricChainDecomp_iff.mp h𝒟_rc)
    have hs_eq : #C + (b + 1) % l - 2 + 2 * (chainMinRank ρ C + l * ((b + 1) / l)) =
        s + l * ((b + 1) / l) + b := by omega
    have hmap_eq : (Finset.univ : Finset _).map rEmb.toEmbedding =
        C ×ˢ Finset.univ.filter fun y : Fin (b + 1) ↦ l * ((b + 1) / l) ≤ y.val := by
      have hc_univ := map_univ_satChainOrderEmb hchain.isSaturatedChain hne
      ext ⟨x, y⟩; have hy_lt := y.isLt
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter]
      refine ⟨fun ⟨ij, hij⟩ ↦ ?_, fun ⟨hxC, hy⟩ ↦ ?_⟩
      · have hx_eq : cEmb ij.1 = x := congrArg Prod.fst hij
        have hy_eq : l * ((b + 1) / l) + ij.2.val = y.val :=
          congrArg (fun z : α × Fin (b + 1) ↦ z.2.val) hij
        exact ⟨hx_eq ▸ (satChainOrderEmb_spec hchain.isSaturatedChain hne ij.1).1, by omega⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (hc_univ ▸ hxC)
        refine ⟨(i, ⟨y.val - l * ((b + 1) / l), by omega⟩), Prod.ext hi (Fin.ext ?_)⟩
        change l * ((b + 1) / l) + (y.val - l * ((b + 1) / l)) = y.val; omega
    rw [hs_eq, hmap_eq] at hp
    exact ⟨_, hp⟩

/-- Inductive product step for bounded-length symmetric chain decompositions: given an
`(l, s)`-bounded symmetric chain decomposition of `(α, ρ)` with `1 ≤ l` and `b : ℕ`,
`α × Fin (b + 1)` admits an `(l, boundedProdSymmSum l s b)`-bounded symmetric chain
decomposition with respect to `fun p ↦ ρ p.1 + p.2.val`. -/
theorem IsBoundedSymmetricChainDecomp.prod_fin {α : Type*} [PartialOrder α] [Fintype α]
    {ρ : α → ℕ} {l s : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsBoundedSymmetricChainDecomp ρ l s 𝒞) (hl : 1 ≤ l) (b : ℕ) :
    ∃ 𝒞' : Finset (Finset (α × Fin (b + 1))),
      IsBoundedSymmetricChainDecomp (fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val) l
        (boundedProdSymmSum l s b) 𝒞' := by
  classical
  have hdiv := Nat.div_add_mod (b + 1) l
  obtain ⟨𝒟_bot, hbot⟩ := exists_bottom_blocks ρ hl b (boundedProdSymmSum l s b)
  by_cases hv0 : (b + 1) % l = 0
  · rw [hv0, Nat.add_zero] at hdiv
    have huniv : (Finset.univ.filter fun p : α × Fin (b + 1) ↦ p.2.val < l * ((b + 1) / l)) =
        Finset.univ := by
      ext ⟨_, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiv, y.isLt]
    exact ⟨_, (huniv ▸ hbot).toDecomp⟩
  · have hv₁ : 1 ≤ (b + 1) % l := Nat.pos_of_ne_zero hv0
    have hv_lt : (b + 1) % l < l := Nat.mod_lt (b + 1) hl
    have hs' : boundedProdSymmSum l s b = s + l * ((b + 1) / l) + b := by
      simp [boundedProdSymmSum_def, hv0]
    let S_top : Finset α → Finset (α × Fin (b + 1)) := fun C ↦
      C ×ˢ Finset.univ.filter fun y : Fin (b + 1) ↦ l * ((b + 1) / l) ≤ y.val
    have hS_disj : (𝒞 : Set (Finset α)).PairwiseDisjoint S_top := fun C₁ hC₁ C₂ hC₂ hne ↦
      Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
        Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hC₁ hC₂ hne)
          (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
    have hloc : ∀ C ∈ 𝒞, ∃ 𝒟, IsBoundedChainPart (fun p : α × Fin (b + 1) ↦ ρ p.1 + p.2.val)
        l (boundedProdSymmSum l s b) (S_top C) 𝒟 := fun C hC ↦
      hs'.symm ▸ exists_top_chain_part hv₁ hv_lt (h𝒞.isBoundedSymmetricChain hC)
    let ℱ : Finset α → Finset (Finset (α × Fin (b + 1))) := fun C ↦
      if hC : C ∈ 𝒞 then Classical.choose (hloc C hC) else ∅
    have htop := IsBoundedChainPart.biUnion 𝒞 S_top ℱ hS_disj fun C hC ↦ by
      dsimp only [ℱ]; split_ifs
      exact Classical.choose_spec (hloc C hC)
    have htop_set : 𝒞.biUnion S_top =
        Finset.univ.filter fun p : α × Fin (b + 1) ↦ l * ((b + 1) / l) ≤ p.2.val := by
      ext ⟨x, y⟩; simp only [Finset.mem_biUnion, S_top, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, hy⟩ ↦ hy, fun hy ↦
        let ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x; ⟨C, hC, hxC, hy⟩⟩
    rw [htop_set] at htop
    have hbt_disj : Disjoint
        (Finset.univ.filter fun p : α × Fin (b + 1) ↦ p.2.val < l * ((b + 1) / l))
        (Finset.univ.filter fun p : α × Fin (b + 1) ↦ l * ((b + 1) / l) ≤ p.2.val) :=
      Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by rw [Finset.mem_filter] at hp₁ hp₂; omega
    have hbt_union :
        (Finset.univ.filter fun p : α × Fin (b + 1) ↦ p.2.val < l * ((b + 1) / l)) ∪
          (Finset.univ.filter fun p : α × Fin (b + 1) ↦ l * ((b + 1) / l) ≤ p.2.val) =
        Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    exact ⟨_, (hbt_union ▸ hbot.union htop hbt_disj).toDecomp⟩

private def snocOrderIso {n : ℕ} (d : Fin (n + 1) → ℕ) :
    (((i : Fin n) → Fin (d i.castSucc + 1)) × Fin (d (Fin.last n) + 1)) ≃o
      ((i : Fin (n + 1)) → Fin (d i + 1)) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := by ext i <;> simp
  right_inv z := by ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  map_rel_iff' :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩,
      fun h i ↦ Fin.lastCases (by simpa using h.2) (fun j ↦ by simpa using h.1 j) i⟩

private lemma chainProdRank_snocOrderIso {n : ℕ} (d : Fin (n + 1) → ℕ)
    (p : ((i : Fin n) → Fin (d i.castSucc + 1)) × Fin (d (Fin.last n) + 1)) :
    chainProdRank d (snocOrderIso d p) =
      chainProdRank (fun i : Fin n ↦ d i.castSucc) p.1 + p.2.val := by
  rw [chainProdRank_def, chainProdRank_def, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [snocOrderIso])
    (by simp [snocOrderIso])

private lemma isBoundedSymmetricChainDecomp_chainProd_zero (d : Fin 0 → ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    IsBoundedSymmetricChainDecomp (chainProdRank d) l 0 {Finset.univ} := by
  classical
  rw [isBoundedSymmetricChainDecomp_iff]; refine ⟨?_, by simp, by simp⟩
  intro C hC; rw [Finset.mem_singleton] at hC; subst hC
  have hcard : #(Finset.univ : Finset ((i : Fin 0) → Fin (d i + 1))) = 1 := by simp
  have himg : (Finset.univ : Finset ((i : Fin 0) → Fin (d i + 1))).image (chainProdRank d) =
      Finset.Icc 0 0 := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.Icc_self,
      Finset.mem_singleton, chainProdRank_def, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
  have hsat : IsRankSaturatedChain (chainProdRank d) Finset.univ :=
    isRankSaturatedChain_iff.mpr ⟨fun x _ y _ _ ↦ Or.inl (Subsingleton.elim x y).le,
      fun x _ y _ hxy ↦ absurd (Subsingleton.elim x y) hxy.ne, 0, 0, himg⟩
  rcases eq_or_lt_of_le hl with rfl | hlt
  · exact isBoundedSymmetricChain_iff.mpr ⟨hsat, Or.inl hcard⟩
  · have hmin := chainMinRank_eq_of_image_eq le_rfl himg
    exact isBoundedSymmetricChain_iff.mpr
      ⟨hsat, Or.inr ⟨Finset.univ_nonempty, hcard.trans_lt hlt, by rw [hmin, hcard]⟩⟩

private lemma exists_chainProd_fin (n : ℕ) (d : Fin n → ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∃ s : ℕ, ∃ 𝒞 : Finset (Finset ((i : Fin n) → Fin (d i + 1))),
      IsBoundedSymmetricChainDecomp (chainProdRank d) l s 𝒞 := by
  induction n with
  | zero => exact ⟨0, {Finset.univ}, isBoundedSymmetricChainDecomp_chainProd_zero d hl⟩
  | succ n ih =>
    obtain ⟨s₀, 𝒞₀, h𝒞₀⟩ := ih (fun i : Fin n ↦ d i.castSucc)
    obtain ⟨𝒞₁, h𝒞₁⟩ := h𝒞₀.prod_fin hl (d (Fin.last n))
    exact ⟨boundedProdSymmSum l s₀ (d (Fin.last n)), _,
      OrderIso.isBoundedSymmetricChainDecomp_map (snocOrderIso d) (chainProdRank_snocOrderIso d)
        h𝒞₁⟩

private def piEquivOrderIso {ι κ : Type*} (e : ι ≃ κ) (d : κ → ℕ) :
    ((i : ι) → Fin (d (e i) + 1)) ≃o ((j : κ) → Fin (d j + 1)) where
  toFun x j := Fin.cast (congrArg (· + 1) (congrArg d (e.apply_symm_apply j))) (x (e.symm j))
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ Fin.ext (congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i))
  right_inv y := funext fun j ↦ Fin.ext (congrArg (fun k ↦ (y k : ℕ)) (e.apply_symm_apply j))
  map_rel_iff' {x y} := by
    refine ⟨fun h i ↦ ?_, fun h j ↦ Fin.val_le_of_le (h (e.symm j))⟩
    have hi : (x (e.symm (e i)) : ℕ) ≤ (y (e.symm (e i)) : ℕ) := Fin.val_le_of_le (h (e i))
    change (x i : ℕ) ≤ (y i : ℕ)
    rwa [congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i),
      congrArg (fun k ↦ (y k : ℕ)) (e.symm_apply_apply i)] at hi

private lemma chainProdRank_piEquivOrderIso {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (d : κ → ℕ) (x : (i : ι) → Fin (d (e i) + 1)) :
    chainProdRank d (piEquivOrderIso e d x) = chainProdRank (fun i ↦ d (e i)) x := by
  rw [chainProdRank_def, chainProdRank_def]; symm
  refine Fintype.sum_equiv e _
    (fun j ↦ ((piEquivOrderIso e d x j : Fin (d j + 1)) : ℕ)) fun i ↦ ?_
  simp only [piEquivOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast]
  exact congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i).symm

/-- Constructive existence of a bounded-length symmetric chain decomposition on arbitrary finite
products of finite chains (Katona, 1972): for every `1 ≤ l` and `d : ι → ℕ`,
`(i : ι) → Fin (d i + 1)` admits an `(l, s)`-bounded symmetric chain decomposition with respect
to `chainProdRank d`. -/
theorem exists_isBoundedSymmetricChainDecomp_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∃ s : ℕ, ∃ 𝒞 : Finset (Finset ((i : ι) → Fin (d i + 1))),
      IsBoundedSymmetricChainDecomp (chainProdRank d) l s 𝒞 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨s, 𝒞₀, h𝒞₀⟩ := exists_chainProd_fin (Fintype.card ι) (fun i ↦ d (e i)) hl
  exact ⟨s, _, OrderIso.isBoundedSymmetricChainDecomp_map (piEquivOrderIso e d)
    (chainProdRank_piEquivOrderIso e d) h𝒞₀⟩

/-- Extremal modular rank-layer bound on finite products of finite chains (`1 ≤ l`). -/
theorem card_le_of_le_sub_chainProdRank {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {l : ℕ} (hl : 1 ≤ l) {A : Finset ((i : ι) → Fin (d i + 1))}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → l ≤ chainProdRank d y - chainProdRank d x) :
    ∃ r : ℕ, #A ≤ #(modRankLayer (chainProdRank d) l r) := by
  obtain ⟨s, 𝒞, h𝒞⟩ := exists_isBoundedSymmetricChainDecomp_chainProd d hl
  exact ⟨s / 2, h𝒞.card_le_of_le_sub_rank hl hA⟩

end ProductConstruction

/-! ### Boolean hypercube and Katona's $k$-difference set-family theorem -/

section BooleanHypercube

private lemma boundedProdSymmSum_one {l : ℕ} (hl : 1 ≤ l) (s : ℕ) :
    boundedProdSymmSum l s 1 = s + 1 := by
  rw [boundedProdSymmSum_def]
  rcases (show l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | hl3
  · simp
  · simp
  · split_ifs with hmod
    · rfl
    · rw [Nat.div_eq_of_lt (by omega : 2 < l), Nat.mul_zero, Nat.add_zero]

private lemma exists_chainProd_two_fin (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∃ 𝒞 : Finset (Finset (Fin n → Fin 2)),
      IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : Fin n ↦ 1)) l n 𝒞 := by
  induction n with
  | zero => exact ⟨{Finset.univ}, isBoundedSymmetricChainDecomp_chainProd_zero _ hl⟩
  | succ n ih =>
    obtain ⟨𝒞₀, h𝒞₀⟩ := ih
    obtain ⟨𝒞₁, h𝒞₁⟩ := h𝒞₀.prod_fin hl 1
    rw [boundedProdSymmSum_one hl n] at h𝒞₁
    exact ⟨_, OrderIso.isBoundedSymmetricChainDecomp_map
      (snocOrderIso (fun _ : Fin (n + 1) ↦ 1))
      (chainProdRank_snocOrderIso (fun _ : Fin (n + 1) ↦ 1)) h𝒞₁⟩

/-- On the Boolean hypercube `ι → Fin 2`, an `(l, Fintype.card ι)`-bounded symmetric chain
decomposition exists with exact symmetry sum `Fintype.card ι` for every `1 ≤ l`. -/
theorem exists_isBoundedSymmetricChainDecomp_chainProd_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] {l : ℕ} (hl : 1 ≤ l) :
    ∃ 𝒞 : Finset (Finset (ι → Fin 2)),
      IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : ι ↦ 1)) l (Fintype.card ι) 𝒞 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_chainProd_two_fin (Fintype.card ι) hl
  exact ⟨_, OrderIso.isBoundedSymmetricChainDecomp_map (piEquivOrderIso e (fun _ : ι ↦ 1))
    (chainProdRank_piEquivOrderIso e (fun _ : ι ↦ 1)) h𝒞₀⟩

private def finsetOrderIsoPiFinTwo (β : Type*) [Fintype β] [DecidableEq β] :
    Finset β ≃o (β → Fin 2) where
  toFun X b := if b ∈ X then 1 else 0
  invFun f := Finset.univ.filter fun b ↦ f b = 1
  left_inv X := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
  right_inv f := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := (f b).isLt
    rcases (show (f b : ℕ) = 0 ∨ (f b : ℕ) = 1 by omega) with h0 | h1
    · have hf0 : f b = 0 := Fin.ext h0
      simp [hf0]
    · have hf1 : f b = 1 := Fin.ext h1
      simp [hf1]
  map_rel_iff' {X Y} := by
    change (∀ b, (if b ∈ X then (1 : Fin 2) else 0) ≤ if b ∈ Y then 1 else 0) ↔ X ⊆ Y
    refine ⟨fun h b hbX ↦ ?_, fun hXY b ↦ ?_⟩
    · have hb := h b
      simp only [hbX, ↓reduceIte] at hb
      split_ifs at hb with hbY
      · exact hbY
      · exact absurd (Fin.val_le_of_le hb) (by decide)
    · split_ifs with hbX hbY
      · exact le_rfl
      · exact absurd (hXY hbX) hbY
      · exact Fin.zero_le _
      · exact le_rfl

/-- Every Boolean lattice `Finset β` on a finite type `β` admits an
`(l, Fintype.card β)`-bounded symmetric chain decomposition with respect to `Finset.card` for
every `1 ≤ l`. -/
theorem exists_isBoundedSymmetricChainDecomp_finset {β : Type*} [Fintype β]
    {l : ℕ} (hl : 1 ≤ l) :
    ∃ 𝒞 : Finset (Finset (Finset β)),
      IsBoundedSymmetricChainDecomp Finset.card l (Fintype.card β) 𝒞 := by
  classical
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_isBoundedSymmetricChainDecomp_chainProd_two (ι := β) hl
  let e := (finsetOrderIsoPiFinTwo β).symm
  have hrank : ∀ f : β → Fin 2, #(e f) = chainProdRank (fun _ : β ↦ 1) f := fun f ↦ by
    have h : chainProdRank (fun _ : β ↦ 1) (finsetOrderIsoPiFinTwo β (e f)) = #(e f) := by
      rw [chainProdRank_def]
      have hs : (∑ b : β, ((finsetOrderIsoPiFinTwo β (e f) b : Fin 2) : ℕ)) =
          ∑ b : β, if b ∈ e f then 1 else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by
          simp only [finsetOrderIsoPiFinTwo, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
          split_ifs <;> rfl
      rw [hs, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [(finsetOrderIsoPiFinTwo β).apply_symm_apply f] at h; exact h.symm
  exact ⟨_, OrderIso.isBoundedSymmetricChainDecomp_map e hrank h𝒞₀⟩

/-- Katona's $k$-difference Sperner theorem (1972): if `𝒜` is a family of subsets of a finite
type `β` such that no two distinct sets `X ⊆ Y` in `𝒜` satisfy `#(Y \ X) ≤ k`, then `#𝒜` is at
most the sum of `(Fintype.card β).choose i` over `i ≤ Fintype.card β` congruent to
`Fintype.card β / 2` modulo `k + 1`. -/
theorem card_le_sum_choose_mod_of_sdiff_gt {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ)
    {𝒜 : Finset (Finset β)}
    (h𝒜 : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ⊆ Y → k < #(Y \ X)) :
    #𝒜 ≤ ∑ i ∈ (Finset.range (Fintype.card β + 1)).filter
      (fun i ↦ i % (k + 1) = (Fintype.card β / 2) % (k + 1)),
      (Fintype.card β).choose i := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isBoundedSymmetricChainDecomp_finset (β := β) (Nat.succ_pos k)
  have hgap : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ≤ Y → k + 1 ≤ #Y - #X := fun X hX Y hY hne hXY ↦ by
    have hs := Finset.card_sdiff_of_subset hXY; have hgt := h𝒜 X hX Y hY hne hXY; omega
  have hle := h𝒞.card_le_of_le_sub_rank (Nat.succ_pos k) hgap
  rw [card_modRankLayer_eq_sum_card_rankLayer (fun X : Finset β ↦ Finset.card_le_univ X)] at hle
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have heq : rankLayer (Finset.card : Finset β → ℕ) i =
      Finset.powersetCard i (Finset.univ : Finset β) := by
    ext X; simp [mem_rankLayer_iff, Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ]

/-- Existential-residue formulation of Katona's $k$-difference Sperner bound on `Finset β`. -/
theorem exists_mod_card_le_sum_choose_of_sdiff_gt {β : Type*} [Fintype β] [DecidableEq β]
    (k : ℕ) {𝒜 : Finset (Finset β)}
    (h𝒜 : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ⊆ Y → k < #(Y \ X)) :
    ∃ r : ℕ, #𝒜 ≤ ∑ i ∈ (Finset.range (Fintype.card β + 1)).filter
      (fun i ↦ i % (k + 1) = r % (k + 1)), (Fintype.card β).choose i := by
  exact ⟨Fintype.card β / 2, card_le_sum_choose_mod_of_sdiff_gt k h𝒜⟩

end BooleanHypercube

/-! ### Non-vacuity and parity-sharpness witnesses -/

section Witnesses

private def w00 : Fin 2 → Fin 3 := ![0, 0]

private def w10 : Fin 2 → Fin 3 := ![1, 0]

private def w11 : Fin 2 → Fin 3 := ![1, 1]

private def w12 : Fin 2 → Fin 3 := ![1, 2]

/-- Positive and negative witnesses for `Order.IsBoundedSymmetricChain` on `Fin 2 → Fin 3` with
length bound `l = 4` and symmetry sum `s = 4`. -/
theorem exists_isBoundedSymmetricChain_and_not_fin_two_three :
    (∃ C : Finset (Fin 2 → Fin 3),
        IsBoundedSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 4 C ∧
          ¬ IsSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 C) ∧
      ∃ D : Finset (Fin 2 → Fin 3),
        IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) D ∧
          ¬ IsBoundedSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 4 D := by
  have himg₁ : ({w00, w10, w11, w12} : Finset (Fin 2 → Fin 3)).image
      (chainProdRank (fun _ : Fin 2 ↦ 2)) = Finset.Icc 0 3 := by decide
  have hsat₁ :
      IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) {w00, w10, w11, w12} := by
    rw [isRankSaturatedChain_iff]
    refine ⟨?_, fun x _ y _ hxy ↦ chainProdRank_strictMono _ hxy, 0, 3, himg₁⟩
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)
  have hbsc₁ : IsBoundedSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 4
      {w00, w10, w11, w12} :=
    isBoundedSymmetricChain_iff.mpr ⟨hsat₁, Or.inl (by decide)⟩
  have hnsym₁ : ¬ IsSymmetricChain (chainProdRank (fun _ : Fin 2 ↦ 2)) 4
      {w00, w10, w11, w12} := fun hsym ↦ by
    have himg' := hsym.image_rank_eq
    rw [himg₁, chainMinRank_eq_of_image_eq (by omega) himg₁] at himg'
    have h4 : 4 ∈ Finset.Icc 0 (4 - 0) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← himg', Finset.mem_Icc] at h4; omega
  have himg₂ : ({w00, w10} : Finset (Fin 2 → Fin 3)).image
      (chainProdRank (fun _ : Fin 2 ↦ 2)) = Finset.Icc 0 1 := by decide
  have hsat₂ : IsRankSaturatedChain (chainProdRank (fun _ : Fin 2 ↦ 2)) {w00, w10} := by
    rw [isRankSaturatedChain_iff]
    refine ⟨?_, fun x _ y _ hxy ↦ chainProdRank_strictMono _ hxy, 0, 1, himg₂⟩
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)
  refine ⟨⟨{w00, w10, w11, w12}, hbsc₁, hnsym₁⟩, ⟨{w00, w10}, hsat₂, fun hbsc₂ ↦ ?_⟩⟩
  have hmin₂ := chainMinRank_eq_of_image_eq (by omega) himg₂
  have hcard₂ : #({w00, w10} : Finset (Fin 2 → Fin 3)) = 2 := by decide
  rcases (isBoundedSymmetricChain_iff.mp hbsc₂).2 with hlen | ⟨_, _, hsum⟩ <;> omega

/-- Positive and negative witnesses for `Order.IsBoundedSymmetricChainDecomp` on `Fin 2 → Fin 3`
with length bound `l = 4`. -/
theorem exists_isBoundedSymmetricChainDecomp_and_not_fin_two_three :
    (∃ s : ℕ, ∃ 𝒞 : Finset (Finset (Fin 2 → Fin 3)),
        IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 s 𝒞) ∧
      ∀ s : ℕ, ¬ IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 s ∅ := by
  refine ⟨exists_isBoundedSymmetricChainDecomp_chainProd (fun _ : Fin 2 ↦ 2) (l := 4)
    (by decide), fun s h ↦ ?_⟩
  have huniv := h.biUnion_eq_univ; rw [Finset.biUnion_empty] at huniv
  exact Finset.notMem_empty w00 (huniv.symm ▸ Finset.mem_univ w00)

/-- Parity sharpness on `Fin 1 → Fin 2` with length bound `l = 3`: an `(l, s)`-bounded symmetric
chain decomposition exists with odd symmetry sum `s = 1`, whereas no `(3, 2 * m)`-bounded
symmetric chain decomposition exists for any `m : ℕ`. -/
theorem exists_odd_not_even_boundedSymmetricChainDecomp :
    (∃ 𝒞 : Finset (Finset (Fin 1 → Fin 2)),
        IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : Fin 1 ↦ 1)) 3 1 𝒞) ∧
      ∀ m : ℕ, ¬ ∃ 𝒞 : Finset (Finset (Fin 1 → Fin 2)),
        IsBoundedSymmetricChainDecomp (chainProdRank (fun _ : Fin 1 ↦ 1)) 3 (2 * m) 𝒞 := by
  refine ⟨exists_isBoundedSymmetricChainDecomp_chainProd_two (ι := Fin 1) (l := 3) (by decide),
    ?_⟩
  rintro m ⟨𝒞, h𝒞⟩
  let z0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let z1 : Fin 1 → Fin 2 := fun _ ↦ 1
  obtain ⟨C₀, ⟨hC₀, hz₀⟩, _⟩ := h𝒞.existsUnique_mem z0
  obtain ⟨C₁, ⟨hC₁, hz₁⟩, _⟩ := h𝒞.existsUnique_mem z1
  have hcard_univ : #(Finset.univ : Finset (Fin 1 → Fin 2)) = 2 := by decide
  have hle₀ : #C₀ ≤ 2 := (Finset.card_le_univ C₀).trans_eq hcard_univ
  have hle₁ : #C₁ ≤ 2 := (Finset.card_le_univ C₁).trans_eq hcard_univ
  rcases (isBoundedSymmetricChain_iff.mp (h𝒞.isBoundedSymmetricChain hC₀)).2 with
      hlen₀ | ⟨hne₀, _, hsum₀⟩
  · omega
  · rcases (isBoundedSymmetricChain_iff.mp (h𝒞.isBoundedSymmetricChain hC₁)).2 with
        hlen₁ | ⟨hne₁, _, hsum₁⟩
    · omega
    · have hp₀ : 1 ≤ #C₀ := Finset.card_pos.mpr hne₀
      have hp₁ : 1 ≤ #C₁ := Finset.card_pos.mpr hne₁
      have hc₀ : #C₀ = 1 := by omega
      have hc₁ : #C₁ = 1 := by omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hc₀
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hc₁
      have heq₀ : a₀ = z0 := (Finset.mem_singleton.mp (ha₀ ▸ hz₀)).symm
      have heq₁ : a₁ = z1 := (Finset.mem_singleton.mp (ha₁ ▸ hz₁)).symm
      rw [heq₀] at ha₀; rw [heq₁] at ha₁
      have hm₀ : chainMinRank (chainProdRank (fun _ : Fin 1 ↦ 1)) {z0} = 0 :=
        chainMinRank_eq_of_image_eq le_rfl (by decide)
      have hm₁ : chainMinRank (chainProdRank (fun _ : Fin 1 ↦ 1)) {z1} = 1 :=
        chainMinRank_eq_of_image_eq le_rfl (by decide)
      rw [ha₀, hm₀] at hsum₀; rw [ha₁, hm₁] at hsum₁
      have hs0 : #({z0} : Finset (Fin 1 → Fin 2)) = 1 := Finset.card_singleton z0
      have hs1 : #({z1} : Finset (Fin 1 → Fin 2)) = 1 := Finset.card_singleton z1
      omega

end Witnesses

end Order
