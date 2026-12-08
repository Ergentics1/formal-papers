module

public import CslibFrontier.Foundations.Combinatorics.SmallSubsets
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Sups
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear-Algebraic Intersection Bounds and Modular Polynomial Methods

This file develops linear-algebraic and multilinear polynomial methods for bounding set families
under pairwise intersection-size restrictions:
1. **Transfer & Majumdar stars**: `Set.IsModIntersectingOf`, `Finset.majumdarStar`, injective-map
   transfer, and `r`-uniform complementation shifts on `Set.IsIntersectingOf`.
2. **Nonuniform Fisher–Majumdar theorem**: `#𝒜 ≤ Fintype.card α` for `{k}`-intersecting families
   (`1 ≤ k`) on nonempty ground sets via `Finset.indicatorVec` Gram quadratic forms.
3. **Boolean-cube multilinear basis**: `Finset.subsetMonomial`, `Finset.multilinearSubmodule`,
   linear independence, exact `finrank`, and bounded-degree product closure.
4. **Polynomial intersection bounds**: Babai–Frankl nonuniform `L`-intersecting,
   Ray-Chaudhuri–Wilson uniform `L`-intersecting, and Frankl–Wilson prime-modular and
   single-forbidden-intersection bounds.

## Main declarations

* `Set.IsModIntersectingOf`: family of finite sets with distinct intersections modulo `p` in `L`.
* `Finset.majumdarStar`: nonuniform star-extension family `{C} ∪ {insert x C | x ∉ C}`.
* `Finset.indicatorVec`: rational `0`-`1` indicator vector `α → ℚ` of a finite set.
* `Finset.linearIndependent_indicatorVec_of_isIntersectingOf_singleton`,
  `Finset.card_le_of_isIntersectingOf_singleton`: Fisher–Majumdar independence and `#𝒜 ≤ card α`.
* `Finset.subsetMonomial`, `Finset.multilinearSubmodule`, `Finset.finrank_multilinearSubmodule`:
  subset-inclusion monomials, bounded-degree multilinear subspace, and its exact dimension.
* `Finset.card_le_sum_choose_of_isIntersectingOf`: Babai–Frankl nonuniform `L`-intersecting bound.
* `Finset.card_le_choose_of_sized_isIntersectingOf`: Ray-Chaudhuri–Wilson uniform bound.
* `Finset.card_le_sum_choose_of_isModIntersectingOf`,
  `Finset.card_le_sum_choose_of_sized_pairwise_card_inter_ne`,
  `Finset.card_le_sum_choose_of_sized_forall_card_inter_ne`: Frankl–Wilson prime-modular bounds.
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace Set

section IntersectingOf
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Explicit pairwise characterization of `Set.IsIntersectingOf`. -/
theorem isIntersectingOf_iff {L : Set ℕ} {𝒜 : Set (Finset α)} :
    IsIntersectingOf L 𝒜 ↔ ∀ ⦃s⦄, s ∈ 𝒜 → ∀ ⦃t⦄, t ∈ 𝒜 → s ≠ t → #(s ∩ t) ∈ L := Iff.rfl

/-- Any singleton set family is vacuously `L`-intersecting for every `L : Set ℕ`. -/
@[simp]
theorem isIntersectingOf_singleton (L : Set ℕ) (A : Finset α) :
    IsIntersectingOf L ({A} : Set (Finset α)) := pairwise_singleton _ _

/-- Every subsingleton family of finite sets is vacuously `L`-intersecting. -/
protected theorem Subsingleton.isIntersectingOf {L : Set ℕ} {𝒜 : Set (Finset α)}
    (h𝒜 : 𝒜.Subsingleton) : IsIntersectingOf L 𝒜 := h𝒜.pairwise _

/-- `Set.IsIntersectingOf` is preserved under mapping the ground set along an embedding. -/
theorem IsIntersectingOf.image_map {L : Set ℕ} {𝒜 : Set (Finset α)} (f : α ↪ β)
    (h𝒜 : IsIntersectingOf L 𝒜) :
    IsIntersectingOf L ((fun A : Finset α ↦ A.map f) '' 𝒜) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  rw [← Finset.map_inter, Finset.card_map]
  exact h𝒜 hA hB fun h ↦ hne (congr_arg (fun S : Finset α ↦ S.map f) h)

/-- `Set.IsIntersectingOf` is preserved under imaging finite sets along an injective ground map. -/
theorem IsIntersectingOf.image_image_of_injective {L : Set ℕ} {𝒜 : Set (Finset α)} {f : α → β}
    (hf : Function.Injective f) (h𝒜 : IsIntersectingOf L 𝒜) :
    IsIntersectingOf L ((fun A : Finset α ↦ A.image f) '' 𝒜) := by
  have heq : (fun A : Finset α ↦ A.image f) = (fun A : Finset α ↦ A.map ⟨f, hf⟩) := by ext; simp
  exact heq ▸ h𝒜.image_map ⟨f, hf⟩

/-- If `𝒜` is an `r`-uniform `L`-intersecting family on a finite ground set `α`, then the
elementwise complement family `𝒜ᶜˢ` is `L'`-intersecting for
`L' = {k | ∃ l ∈ L, 2 * r ≤ Fintype.card α + l ∧ k = Fintype.card α + l - 2 * r}`. -/
theorem IsIntersectingOf.compls [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ} {L : Set ℕ}
    (hr : (𝒜 : Set (Finset α)).Sized r) (h𝒜 : IsIntersectingOf L (𝒜 : Set (Finset α))) :
    IsIntersectingOf
      {k | ∃ l ∈ L, 2 * r ≤ Fintype.card α + l ∧ k = Fintype.card α + l - 2 * r}
      (𝒜ᶜˢ : Set (Finset α)) := by
  intro S hS T hT hST
  rw [mem_coe, mem_compls] at hS hT
  have hl : #(Sᶜ ∩ Tᶜ) ∈ L := h𝒜 hS hT fun h ↦ hST (compl_injective h)
  have hunion_le : #(Sᶜ ∪ Tᶜ) ≤ Fintype.card α := card_le_univ _
  have hunion_eq : #(Sᶜ ∪ Tᶜ) + #(Sᶜ ∩ Tᶜ) = 2 * r := by
    rw [card_union_add_card_inter, hr hS, hr hT, Nat.two_mul]
  have hST_eq : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by ext x; simp
  exact ⟨#(Sᶜ ∩ Tᶜ), hl, by omega, by rw [hST_eq, card_compl]; omega⟩

/-- Exact equivalence between `L`-intersectingness of an `r`-uniform family `𝒜` and shifted-set
intersectingness of its `(card α - r)`-uniform complement family `𝒜ᶜˢ`. -/
theorem isIntersectingOf_compls_iff [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ} {L : Set ℕ}
    (hr : (𝒜 : Set (Finset α)).Sized r) :
    IsIntersectingOf
      {k | ∃ l ∈ L, 2 * r ≤ Fintype.card α + l ∧ k = Fintype.card α + l - 2 * r}
      (𝒜ᶜˢ : Set (Finset α)) ↔ IsIntersectingOf L (𝒜 : Set (Finset α)) := by
  refine ⟨fun h A hA B hB hAB ↦ ?_, IsIntersectingOf.compls hr⟩
  obtain ⟨l, hlL, h2r, heq⟩ :=
    h (mem_coe.mpr (compl_mem_compls hA)) (mem_coe.mpr (compl_mem_compls hB))
      fun h' ↦ hAB (compl_injective h')
  have hunion_le : #(A ∪ B) ≤ Fintype.card α := card_le_univ _
  have hunion_eq : #(A ∪ B) + #(A ∩ B) = 2 * r := by
    rw [card_union_add_card_inter, hr hA, hr hB, Nat.two_mul]
  have hABc : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by ext x; simp
  have hinter_compl : #(Aᶜ ∩ Bᶜ) = Fintype.card α - #(A ∪ B) := by rw [hABc, card_compl]
  rwa [show #(A ∩ B) = l by omega]

end IntersectingOf

section ModIntersectingOf
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A family `𝒜` of finite subsets of `α` is modular `L`-intersecting modulo `p` if for every pair
of distinct members `s, t ∈ 𝒜`, the cast of `#(s ∩ t)` to `ZMod p` belongs to `L`. -/
def IsModIntersectingOf (p : ℕ) (L : Set (ZMod p)) (𝒜 : Set (Finset α)) : Prop :=
  𝒜.Pairwise fun s t ↦ (#(s ∩ t) : ZMod p) ∈ L

/-- Definitional unfolding of `Set.IsModIntersectingOf`. -/
theorem isModIntersectingOf_def (p : ℕ) (L : Set (ZMod p)) (𝒜 : Set (Finset α)) :
    IsModIntersectingOf p L 𝒜 = 𝒜.Pairwise fun s t ↦ (#(s ∩ t) : ZMod p) ∈ L := rfl

/-- Explicit pairwise characterization of `Set.IsModIntersectingOf`. -/
@[simp, grind =]
theorem isModIntersectingOf_iff {p : ℕ} {L : Set (ZMod p)} {𝒜 : Set (Finset α)} :
    IsModIntersectingOf p L 𝒜 ↔
      ∀ ⦃s⦄, s ∈ 𝒜 → ∀ ⦃t⦄, t ∈ 𝒜 → s ≠ t → (#(s ∩ t) : ZMod p) ∈ L := Iff.rfl

/-- The empty family is vacuously modular `L`-intersecting modulo `p`. -/
protected theorem IsModIntersectingOf.empty {p : ℕ} (L : Set (ZMod p)) :
    IsModIntersectingOf p L (∅ : Set (Finset α)) := pairwise_empty _

/-- Every singleton family is vacuously modular `L`-intersecting modulo `p`. -/
theorem isModIntersectingOf_singleton {p : ℕ} (L : Set (ZMod p)) (A : Finset α) :
    IsModIntersectingOf p L ({A} : Set (Finset α)) := pairwise_singleton _ _

/-- Every subsingleton family is vacuously modular `L`-intersecting modulo `p`. -/
protected theorem Subsingleton.isModIntersectingOf {p : ℕ} {L : Set (ZMod p)}
    {𝒜 : Set (Finset α)} (h𝒜 : 𝒜.Subsingleton) : IsModIntersectingOf p L 𝒜 := h𝒜.pairwise _

/-- Modular `L`-intersectingness is covariant in the residue set `L`. -/
@[gcongr]
theorem IsModIntersectingOf.mono {p : ℕ} {L L' : Set (ZMod p)} {𝒜 : Set (Finset α)}
    (h : L ⊆ L') (h𝒜 : IsModIntersectingOf p L 𝒜) : IsModIntersectingOf p L' 𝒜 :=
  fun _s hs _t ht hst ↦ h (h𝒜 hs ht hst)

/-- Modular `L`-intersectingness is contravariant under taking subfamilies. -/
@[gcongr]
theorem IsModIntersectingOf.anti {p : ℕ} {L : Set (ZMod p)} {𝒜 ℬ : Set (Finset α)}
    (h : ℬ ⊆ 𝒜) (h𝒜 : IsModIntersectingOf p L 𝒜) : IsModIntersectingOf p L ℬ :=
  Pairwise.mono h h𝒜

/-- Modular `L`-intersectingness is preserved under mapping the ground set along an embedding. -/
theorem IsModIntersectingOf.image_map {p : ℕ} {L : Set (ZMod p)} {𝒜 : Set (Finset α)}
    (f : α ↪ β) (h𝒜 : IsModIntersectingOf p L 𝒜) :
    IsModIntersectingOf p L ((fun A : Finset α ↦ A.map f) '' 𝒜) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  rw [← Finset.map_inter, Finset.card_map]
  exact h𝒜 hA hB fun h ↦ hne (congr_arg (fun S : Finset α ↦ S.map f) h)

/-- Modular `L`-intersectingness is preserved under imaging finite sets along an injective map. -/
theorem IsModIntersectingOf.image_image_of_injective {p : ℕ} {L : Set (ZMod p)}
    {𝒜 : Set (Finset α)} {f : α → β} (hf : Function.Injective f)
    (h𝒜 : IsModIntersectingOf p L 𝒜) :
    IsModIntersectingOf p L ((fun A : Finset α ↦ A.image f) '' 𝒜) := by
  have heq : (fun A : Finset α ↦ A.image f) = (fun A : Finset α ↦ A.map ⟨f, hf⟩) := by ext; simp
  exact heq ▸ h𝒜.image_map ⟨f, hf⟩

/-- Every `L`-intersecting family (`L ⊆ ℕ`) is modular `(Nat.cast '' L)`-intersecting modulo `p`. -/
theorem IsIntersectingOf.isModIntersectingOf {L : Set ℕ} {𝒜 : Set (Finset α)}
    (h𝒜 : IsIntersectingOf L 𝒜) (p : ℕ) :
    IsModIntersectingOf p ((Nat.cast : ℕ → ZMod p) '' L) 𝒜 :=
  fun _s hs _t ht hst ↦ ⟨#(_s ∩ _t), h𝒜 hs ht hst, rfl⟩

/-- Non-vacuous positive witness on `Finset (Fin 4)`: a two-member nonuniform family that is
modular `{1}`-intersecting modulo `2`. -/
theorem exists_isModIntersectingOf_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)), 1 < #𝒜 ∧
      IsModIntersectingOf 2 ({1} : Set (ZMod 2)) (𝒜 : Set (Finset (Fin 4))) := by
  refine ⟨{{0}, {0, 1, 2}}, by decide, fun A hA B hB hAB ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  <;> first | exact absurd rfl hAB | simp

/-- Non-tautological negative witness on `Finset (Fin 4)`: disjoint singletons fail to be modular
`{1}`-intersecting modulo `2`. -/
theorem exists_not_isModIntersectingOf_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      ¬ IsModIntersectingOf 2 ({1} : Set (ZMod 2)) (𝒜 : Set (Finset (Fin 4))) := by
  refine ⟨{{0}, {1}}, fun h ↦ ?_⟩
  have hmem := h (by simp) (by simp) (by decide : ({0} : Finset (Fin 4)) ≠ {1})
  simp at hmem

/-- Non-vacuous positive witness on the infinite ground type `ℤ`: a two-member family that is
modular `{1}`-intersecting modulo `3`. -/
theorem exists_isModIntersectingOf_int :
    ∃ 𝒜 : Finset (Finset ℤ), 1 < #𝒜 ∧
      IsModIntersectingOf 3 ({1} : Set (ZMod 3)) (𝒜 : Set (Finset ℤ)) := by
  refine ⟨{{0}, {0, 1}}, by decide, fun A hA B hB hAB ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  <;> first | exact absurd rfl hAB | simp

/-- Non-tautological negative witness on `ℤ`: disjoint singletons fail to be modular
`{1}`-intersecting modulo `3`. -/
theorem exists_not_isModIntersectingOf_int :
    ∃ 𝒜 : Finset (Finset ℤ),
      ¬ IsModIntersectingOf 3 ({1} : Set (ZMod 3)) (𝒜 : Set (Finset ℤ)) := by
  refine ⟨{{0}, {1}}, fun h ↦ ?_⟩
  have hmem := h (by simp) (by simp) (by decide : ({0} : Finset ℤ) ≠ {1})
  simp at hmem

end ModIntersectingOf

end Set

namespace Finset

section MajumdarStar
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The Majumdar nonuniform star-extension family `{C} ∪ {insert x C | x ∈ univ \ C}` with core
`C ⊆ α`. Every pair of distinct members intersects in `C` of cardinality `#C`. -/
def majumdarStar (C : Finset α) : Finset (Finset α) :=
  insert C ((univ \ C).image fun x ↦ insert x C)

/-- Definitional unfolding of `Finset.majumdarStar`. -/
theorem majumdarStar_def (C : Finset α) :
    majumdarStar C = insert C ((univ \ C).image fun x ↦ insert x C) := rfl

/-- Membership characterization for `Finset.majumdarStar`. -/
@[simp, grind =]
theorem mem_majumdarStar {C A : Finset α} :
    A ∈ majumdarStar C ↔ A = C ∨ ∃ x ∉ C, A = insert x C := by
  simp only [majumdarStar, mem_insert, mem_image, mem_sdiff, mem_univ, true_and]
  exact or_congr_right ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩

/-- The Majumdar star-extension family with core `C` has cardinality `Fintype.card α - #C + 1`. -/
@[simp]
theorem card_majumdarStar (C : Finset α) :
    #(majumdarStar C) = Fintype.card α - #C + 1 := by
  rw [majumdarStar, card_insert_of_notMem]
  · rw [card_image_of_injOn]
    · rw [card_sdiff_of_subset (subset_univ C), card_univ, Nat.add_comm]
    · intro x hx y _ (hxy : insert x C = insert y C)
      rw [mem_coe, mem_sdiff] at hx
      exact (mem_insert.mp (hxy ▸ mem_insert_self x C)).resolve_right hx.2
  · rw [mem_image]
    rintro ⟨x, hx, hEq⟩
    exact (mem_sdiff.mp hx).2 (hEq ▸ mem_insert_self x C)

/-- Every Majumdar star-extension family `majumdarStar C` is `{#C}`-intersecting. -/
theorem isIntersectingOf_majumdarStar (C : Finset α) :
    Set.IsIntersectingOf {#C} (majumdarStar C : Set (Finset α)) := by
  intro A hA B hB hAB
  rw [mem_coe, mem_majumdarStar] at hA hB
  rw [Set.mem_singleton_iff]
  suffices A ∩ B = C by rw [this]
  rcases hA with rfl | ⟨x, _, rfl⟩ <;> rcases hB with rfl | ⟨y, _, rfl⟩
  · exact absurd rfl hAB
  · exact inter_eq_left.mpr (subset_insert y A)
  · exact inter_eq_right.mpr (subset_insert x B)
  · have hxy : x ≠ y := fun h ↦ hAB (h ▸ rfl)
    ext z
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzx ↦ h2.resolve_left (hzx ▸ hxy)) id,
      fun hzC ↦ ⟨Or.inr hzC, Or.inr hzC⟩⟩

end MajumdarStar

section MajumdarInequality
variable {α : Type*} [DecidableEq α]

/-- Rational `0`-`1` indicator vector `α → ℚ` of a finite subset `A : Finset α`. -/
def indicatorVec (A : Finset α) : α → ℚ := fun x ↦ if x ∈ A then 1 else 0

/-- Definitional unfolding of `Finset.indicatorVec`. -/
theorem indicatorVec_def (A : Finset α) :
    indicatorVec A = fun x ↦ if x ∈ A then 1 else 0 := rfl

/-- Coordinate evaluation of `Finset.indicatorVec`. -/
@[simp, grind =]
theorem indicatorVec_apply (A : Finset α) (x : α) :
    indicatorVec A x = if x ∈ A then 1 else 0 := rfl

private lemma sum_indicatorVec_mul {U A B : Finset α} (hAU : A ⊆ U) :
    ∑ x ∈ U, indicatorVec A x * indicatorVec B x = (#(A ∩ B) : ℚ) := by
  have h : ∀ x : α, indicatorVec A x * indicatorVec B x = if x ∈ A ∩ B then 1 else 0 := fun x ↦ by
    simp only [indicatorVec_apply, mem_inter]; split_ifs <;> simp_all
  simp_rw [h]
  rw [Finset.sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans hAU)]

/-- **Fisher–Majumdar Linear Independence**: over any ground type `α`, if `1 ≤ k`, `𝒜` is
`{k}`-intersecting, and every member `A ∈ 𝒜` has size strictly greater than `k`, then the rational
indicator vectors `(indicatorVec A)_{A ∈ 𝒜}` in `α → ℚ` are linearly independent over `ℚ`. -/
theorem linearIndependent_indicatorVec_of_isIntersectingOf_singleton
    {𝒜 : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (h𝒜 : Set.IsIntersectingOf {k} (𝒜 : Set (Finset α))) (hgt : ∀ A ∈ 𝒜, k < #A) :
    LinearIndependent ℚ (fun A : ↥𝒜 ↦ A.1.indicatorVec) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc A
  let U : Finset α := 𝒜.biUnion id
  have h0 : ∀ x : α, ∑ B : ↥𝒜, c B * B.1.indicatorVec x = 0 := fun x ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc x
  have hdot : ∑ x ∈ U, (∑ B : ↥𝒜, c B * B.1.indicatorVec x) *
      (∑ D : ↥𝒜, c D * D.1.indicatorVec x) = 0 := by
    simp_rw [h0, zero_mul, Finset.sum_const_zero]
  have hexp : ∑ x ∈ U, (∑ B : ↥𝒜, c B * B.1.indicatorVec x) *
      (∑ D : ↥𝒜, c D * D.1.indicatorVec x) =
      ∑ B : ↥𝒜, ((#B.1 : ℚ) - k) * (c B) ^ 2 + (k : ℚ) * (∑ B : ↥𝒜, c B) ^ 2 := by
    calc ∑ x ∈ U, (∑ B : ↥𝒜, c B * B.1.indicatorVec x) * (∑ D : ↥𝒜, c D * D.1.indicatorVec x)
      _ = ∑ B : ↥𝒜, ∑ D : ↥𝒜, c B * c D *
            (∑ x ∈ U, B.1.indicatorVec x * D.1.indicatorVec x) := by
          simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun D _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ B : ↥𝒜, ∑ D : ↥𝒜, c B * c D * (if B = D then (#B.1 : ℚ) else (k : ℚ)) := by
          refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
          rw [sum_indicatorVec_mul (show B.1 ⊆ U from subset_biUnion_of_mem id B.2)]
          by_cases hBD : B = D
          · subst hBD; simp
          · simp [hBD, Set.mem_singleton_iff.mp (h𝒜 B.2 D.2 fun h ↦ hBD (Subtype.ext h))]
      _ = ∑ B : ↥𝒜, (((#B.1 : ℚ) - k) * (c B) ^ 2 + (k : ℚ) * c B * ∑ D : ↥𝒜, c D) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          have hsplit (D : ↥𝒜) : c B * c D * (if B = D then (#B.1 : ℚ) else (k : ℚ)) =
              (if D = B then ((#B.1 : ℚ) - k) * (c B) ^ 2 else 0) + (k : ℚ) * c B * c D := by
            by_cases hDB : D = B
            · subst hDB; simp only [↓reduceIte]; ring
            · simp only [hDB, Ne.symm hDB, ↓reduceIte]; ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ = ∑ B : ↥𝒜, ((#B.1 : ℚ) - k) * (c B) ^ 2 + (k : ℚ) * (∑ B : ↥𝒜, c B) ^ 2 := by
          rw [Finset.sum_add_distrib]; congr 1
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hexp] at hdot
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hsq2 : 0 ≤ (k : ℚ) * (∑ B : ↥𝒜, c B) ^ 2 := mul_nonneg hk_pos.le (sq_nonneg _)
  have hterm_nonneg : ∀ B : ↥𝒜, 0 ≤ ((#B.1 : ℚ) - k) * (c B) ^ 2 := fun B ↦
    mul_nonneg (sub_nonneg.mpr (Nat.cast_lt.mpr (hgt B.1 B.2)).le) (sq_nonneg _)
  have hsum_zero : ∑ B : ↥𝒜, ((#B.1 : ℚ) - k) * (c B) ^ 2 = 0 := by
    have hsum_nonneg := Finset.sum_nonneg fun B (_ : B ∈ univ) ↦ hterm_nonneg B
    linarith
  have hA_zero : ((#A.1 : ℚ) - k) * (c A) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ hterm_nonneg B).mp hsum_zero A (mem_univ A)
  have hsub_ne : (#A.1 : ℚ) - k ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr (hgt A.1 A.2)).ne'
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hA_zero).resolve_left hsub_ne)

/-- If `1 ≤ k`, `𝒜` is `{k}`-intersecting, and every member of `𝒜` has size strictly greater than
`k`, then `#𝒜 ≤ Fintype.card α` (valid even when `α` is empty, since `𝒜` must then be empty). -/
theorem card_le_of_isIntersectingOf_singleton_of_lt [Fintype α]
    {𝒜 : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (h𝒜 : Set.IsIntersectingOf {k} (𝒜 : Set (Finset α))) (hgt : ∀ A ∈ 𝒜, k < #A) :
    #𝒜 ≤ Fintype.card α := by
  have hli := linearIndependent_indicatorVec_of_isIntersectingOf_singleton hk h𝒜 hgt
  simpa [Fintype.card_coe, Module.finrank_pi] using hli.fintype_card_le_finrank

/-- **Nonuniform Fisher–Majumdar Inequality**: on any nonempty finite ground set `α`, every
`{k}`-intersecting family `𝒜` with `1 ≤ k` satisfies `#𝒜 ≤ Fintype.card α`. -/
theorem card_le_of_isIntersectingOf_singleton [Fintype α] [Nonempty α]
    {𝒜 : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (h𝒜 : Set.IsIntersectingOf {k} (𝒜 : Set (Finset α))) :
    #𝒜 ≤ Fintype.card α := by
  by_cases hcard : #𝒜 ≤ 1
  · exact hcard.trans Fintype.card_pos
  push Not at hcard
  by_cases hgt : ∀ A ∈ 𝒜, k < #A
  · exact card_le_of_isIntersectingOf_singleton_of_lt hk h𝒜 hgt
  push Not at hgt
  obtain ⟨A₀, hA₀, hle⟩ := hgt
  obtain ⟨B₀, hB₀⟩ : (𝒜.erase A₀).Nonempty :=
    (erase_nonempty hA₀).mpr (one_lt_card_iff_nontrivial.mp hcard)
  have hA₀_eq : #A₀ = k := by
    have hinter : #(A₀ ∩ B₀) = k :=
      Set.mem_singleton_iff.mp (h𝒜 hA₀ (mem_of_mem_erase hB₀) (ne_of_mem_erase hB₀).symm)
    have hsub : #(A₀ ∩ B₀) ≤ #A₀ := card_le_card inter_subset_left
    omega
  have hsub_of_mem : ∀ B ∈ 𝒜.erase A₀, A₀ ⊆ B := fun B hB ↦ by
    have hinter : #(A₀ ∩ B) = #A₀ :=
      hA₀_eq.symm ▸ Set.mem_singleton_iff.mp
        (h𝒜 hA₀ (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm)
    rw [← eq_of_subset_of_card_le inter_subset_left hinter.ge]
    exact inter_subset_right
  have hB_sdiff : ∀ B ∈ 𝒜.erase A₀, ∃ x, x ∈ B \ A₀ := fun B hB ↦
    sdiff_nonempty.mpr fun hBA₀ ↦
      (ne_of_mem_erase hB).symm (Subset.antisymm (hsub_of_mem B hB) hBA₀)
  let pick : ↥(𝒜.erase A₀) → ↥(univ \ A₀) := fun B ↦
    ⟨(hB_sdiff B.1 B.2).choose,
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hB_sdiff B.1 B.2).choose_spec).2⟩⟩
  have hpick_inj : Function.Injective pick := by
    intro B₁ B₂ heq
    by_contra hne
    have hx₂ := mem_sdiff.mp (hB_sdiff B₂.1 B₂.2).choose_spec
    have hval_eq : (hB_sdiff B₁.1 B₁.2).choose = (hB_sdiff B₂.1 B₂.2).choose :=
      congr_arg Subtype.val heq
    have hx₁ := mem_sdiff.mp (hval_eq ▸ (hB_sdiff B₁.1 B₁.2).choose_spec)
    have hinter12 : #(B₁.1 ∩ B₂.1) = #A₀ :=
      hA₀_eq.symm ▸ Set.mem_singleton_iff.mp
        (h𝒜 (mem_of_mem_erase B₁.2) (mem_of_mem_erase B₂.2) fun h ↦ hne (Subtype.ext h))
    have h_eq_inter : A₀ = B₁.1 ∩ B₂.1 :=
      eq_of_subset_of_card_le (subset_inter (hsub_of_mem B₁.1 B₁.2) (hsub_of_mem B₂.1 B₂.2))
        hinter12.le
    exact hx₂.2 (h_eq_inter.symm.subset (mem_inter.mpr ⟨hx₁.1, hx₂.1⟩))
  have hcard_le := Fintype.card_le_of_injective pick hpick_inj
  rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hA₀,
    card_sdiff_of_subset (subset_univ A₀), card_univ, hA₀_eq] at hcard_le
  have hA₀_le : k ≤ Fintype.card α := hA₀_eq ▸ card_le_univ A₀
  omega

/-- Sharpness of Majumdar's bound at `k = 1`: for every `x₀ : α`, `majumdarStar {x₀}` is a
nonuniform `{1}`-intersecting family of exact cardinality `Fintype.card α`. -/
theorem isIntersectingOf_majumdarStar_singleton_and_card [Fintype α] (x₀ : α) :
    Set.IsIntersectingOf {1} (majumdarStar ({x₀} : Finset α) : Set (Finset α)) ∧
      #(majumdarStar ({x₀} : Finset α)) = Fintype.card α := by
  refine ⟨by simpa using isIntersectingOf_majumdarStar ({x₀} : Finset α), ?_⟩
  rw [card_majumdarStar, card_singleton, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x₀⟩)]

/-- Boundary witness at `k = 0`: `insert ∅ (univ.image singleton)` is `{0}`-intersecting of
cardinality `Fintype.card α + 1`, showing the hypothesis `1 ≤ k` in Majumdar's theorem is sharp. -/
theorem isIntersectingOf_zero_insert_empty_image_singleton [Fintype α] :
    Set.IsIntersectingOf {0}
      ((insert ∅ (univ.image singleton) : Finset (Finset α)) : Set (Finset α)) ∧
      #(insert ∅ (univ.image singleton) : Finset (Finset α)) = Fintype.card α + 1 := by
  refine ⟨fun A hA B hB hAB ↦ ?_, ?_⟩
  · simp only [mem_coe, mem_insert, mem_image, mem_univ, true_and] at hA hB
    rw [Set.mem_singleton_iff, card_eq_zero]
    rcases hA with rfl | ⟨x, rfl⟩ <;> rcases hB with rfl | ⟨y, rfl⟩
    · exact absurd rfl hAB
    · exact empty_inter _
    · exact inter_empty _
    · have hxy : x ≠ y := fun h ↦ hAB (h ▸ rfl)
      ext z
      simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hxy
  · rw [card_insert_of_notMem (by simp), card_image_of_injective univ singleton_injective,
      card_univ]

/-- Boundary witness on `Empty` (`Fintype.card Empty = 0`): the singleton family `{∅}` is vacuously
`{k}`-intersecting of cardinality `1 > Fintype.card Empty`, showing `[Nonempty α]` is required. -/
theorem isIntersectingOf_singleton_empty_type (k : ℕ) :
    Set.IsIntersectingOf {k} (({∅} : Finset (Finset Empty)) : Set (Finset Empty)) ∧
      #({∅} : Finset (Finset Empty)) = 1 ∧
      Fintype.card Empty < #({∅} : Finset (Finset Empty)) :=
  ⟨by simp, card_singleton ∅, by simp⟩

end MajumdarInequality

section MultilinearSpan

section Semiring
variable {α : Type*} [DecidableEq α] (K : Type*) [Semiring K]

/-- The subset-inclusion monomial `e_J : Finset α → K` sending `S` to `1` if `J ⊆ S` and `0`
otherwise. -/
def subsetMonomial (J : Finset α) : Finset α → K := fun S ↦ if J ⊆ S then 1 else 0

/-- Definitional unfolding of `Finset.subsetMonomial`. -/
theorem subsetMonomial_def (J : Finset α) :
    subsetMonomial K J = fun S ↦ if J ⊆ S then 1 else 0 := rfl

/-- Pointwise evaluation of `Finset.subsetMonomial`. -/
@[simp, grind =]
theorem subsetMonomial_apply (J S : Finset α) :
    subsetMonomial K J S = if J ⊆ S then 1 else 0 := rfl

/-- The empty-set subset monomial is the constant function `1`. -/
@[simp]
theorem subsetMonomial_empty : subsetMonomial K (∅ : Finset α) = 1 := by ext S; simp

/-- Pointwise multiplication of subset-inclusion monomials corresponds to set union:
`e_{J₁} * e_{J₂} = e_{J₁ ∪ J₂}`. -/
theorem subsetMonomial_mul (J₁ J₂ : Finset α) :
    subsetMonomial K J₁ * subsetMonomial K J₂ = subsetMonomial K (J₁ ∪ J₂) := by
  ext S; simp only [Pi.mul_apply, subsetMonomial_apply, union_subset_iff]; split_ifs <;> simp_all

/-- Summing singleton subset-inclusion monomials over `a ∈ A` evaluates to `(#(A ∩ S) : K)`. -/
theorem sum_subsetMonomial_singleton (A S : Finset α) :
    ∑ a ∈ A, subsetMonomial K {a} S = (#(A ∩ S) : K) := by
  have h : ∀ a ∈ A, subsetMonomial K {a} S = if a ∈ S then 1 else 0 := fun a _ ↦ by simp
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Finset.filter_mem_eq_inter]

end Semiring

section FieldDefs
variable (K α : Type*) [Field K] [DecidableEq α] [Fintype α]

/-- The `K`-submodule `V_{≤ s}(α, K)` of functions `Finset α → K` spanned by subset-inclusion
monomials `subsetMonomial K J` of degree `#J ≤ s`. -/
noncomputable def multilinearSubmodule (s : ℕ) : Submodule K (Finset α → K) :=
  Submodule.span K (Set.range
    (fun J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)) ↦ subsetMonomial K J.1))

/-- Definitional unfolding of `Finset.multilinearSubmodule`. -/
theorem multilinearSubmodule_def (s : ℕ) :
    multilinearSubmodule K α s = Submodule.span K (Set.range
      (fun J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)) ↦ subsetMonomial K J.1)) := rfl

end FieldDefs

section Field
variable {K α : Type*} [Field K] [DecidableEq α] [Fintype α]

/-- Over any field `K`, the subset-inclusion monomials `(subsetMonomial K J)` indexed by subsets
`J : Finset α` with `#J ≤ s` are linearly independent in `Finset α → K`. -/
theorem linearIndependent_subsetMonomial (s : ℕ) :
    LinearIndependent K
      (fun J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)) ↦ subsetMonomial K J.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ n : ℕ,
      ∀ J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)), #J.1 = n → c J = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J₀ hJ₀
      have heval : ∑ J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)),
          c J * subsetMonomial K J.1 J₀.1 = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc J₀.1
      rw [Finset.sum_eq_single J₀] at heval
      · simpa using heval
      · intro J _ hne
        by_cases hsub : J.1 ⊆ J₀.1
        · have hssub : J.1 ⊂ J₀.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne (Subtype.ext h)⟩
          rw [ih #J.1 (hJ₀ ▸ Finset.card_lt_card hssub) J rfl, zero_mul]
        · simp [hsub]
      · exact fun hmem ↦ absurd (Finset.mem_univ J₀) hmem
  exact fun J ↦ key #J.1 J rfl

/-- Every subset-inclusion monomial of degree `#J ≤ s` belongs to `multilinearSubmodule K α s`. -/
theorem subsetMonomial_mem_multilinearSubmodule {J : Finset α} {s : ℕ} (hJ : #J ≤ s) :
    subsetMonomial K J ∈ multilinearSubmodule K α s :=
  Submodule.subset_span ⟨⟨J, by simpa using hJ⟩, rfl⟩

/-- `multilinearSubmodule K α s` is monotone in the degree bound `s`. -/
@[gcongr]
theorem multilinearSubmodule_mono {a b : ℕ} (hab : a ≤ b) :
    multilinearSubmodule K α a ≤ multilinearSubmodule K α b := by
  rw [multilinearSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨J, hJ⟩, rfl⟩
  exact subsetMonomial_mem_multilinearSubmodule ((by simpa using hJ : #J ≤ a).trans hab)

/-- The constant function `1` lies in `multilinearSubmodule K α s` for every `s : ℕ`. -/
theorem one_mem_multilinearSubmodule (s : ℕ) :
    (1 : Finset α → K) ∈ multilinearSubmodule K α s :=
  subsetMonomial_empty K (α := α) ▸ subsetMonomial_mem_multilinearSubmodule (Nat.zero_le s)

/-- The `K`-dimension of `multilinearSubmodule K α s` equals
`∑ i ∈ range (s + 1), (Fintype.card α).choose i`. -/
@[simp]
theorem finrank_multilinearSubmodule (s : ℕ) :
    Module.finrank K (multilinearSubmodule K α s) =
      ∑ i ∈ range (s + 1), (Fintype.card α).choose i := by
  rw [multilinearSubmodule_def, finrank_span_eq_card (linearIndependent_subsetMonomial s),
    Fintype.card_coe, card_filter_card_le_eq_sum_choose]

private lemma card_le_sum_choose_of_linearIndependent_mem {ι : Type*} [Fintype ι] {s : ℕ}
    {f : ι → Finset α → K} (hf_mem : ∀ i, f i ∈ multilinearSubmodule K α s)
    (hf_li : LinearIndependent K f) :
    Fintype.card ι ≤ ∑ i ∈ range (s + 1), (Fintype.card α).choose i := by
  let g : ι → multilinearSubmodule K α s := fun i ↦ ⟨f i, hf_mem i⟩
  have hg : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff] at hf_li ⊢
    exact fun c hc i ↦ hf_li c (by simpa [g] using congr_arg Subtype.val hc) i
  simpa [finrank_multilinearSubmodule] using hg.fintype_card_le_finrank

/-- Pointwise multiplication maps `multilinearSubmodule K α a × multilinearSubmodule K α b` into
`multilinearSubmodule K α (a + b)`. -/
theorem mul_mem_multilinearSubmodule {a b : ℕ} {f g : Finset α → K}
    (hf : f ∈ multilinearSubmodule K α a) (hg : g ∈ multilinearSubmodule K α b) :
    f * g ∈ multilinearSubmodule K α (a + b) := by
  rw [multilinearSubmodule_def] at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
      rcases hx with ⟨⟨J₁, hJ₁⟩, rfl⟩; rcases hy with ⟨⟨J₂, hJ₂⟩, rfl⟩
      rw [subsetMonomial_mul]
      exact subsetMonomial_mem_multilinearSubmodule ((card_union_le J₁ J₂).trans
        (Nat.add_le_add (by simpa using hJ₁) (by simpa using hJ₂)))
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x₁ x₂ y _ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂
  | add_right x y₁ y₂ _ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
  | smul_left r x y _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | smul_right r x y _ _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

private lemma prod_mem_multilinearSubmodule_card {ι : Type*} (I : Finset ι)
    {f : ι → Finset α → K} (hf : ∀ i ∈ I, f i ∈ multilinearSubmodule K α 1) :
    (∏ i ∈ I, f i) ∈ multilinearSubmodule K α #I := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using one_mem_multilinearSubmodule (K := K) (α := α) 0
  | insert i₀ I' hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, Nat.add_comm]
      exact mul_mem_multilinearSubmodule (hf i₀ (mem_insert_self i₀ I'))
        (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Any pointwise product of `#I ≤ s` affine-linear forms in `multilinearSubmodule K α 1` belongs
to `multilinearSubmodule K α s`. -/
theorem prod_mem_multilinearSubmodule {ι : Type*} {I : Finset ι} {s : ℕ} {f : ι → Finset α → K}
    (hI : #I ≤ s) (hf : ∀ i ∈ I, f i ∈ multilinearSubmodule K α 1) :
    (∏ i ∈ I, f i) ∈ multilinearSubmodule K α s :=
  multilinearSubmodule_mono hI (prod_mem_multilinearSubmodule_card I hf)

private lemma affineInterForm_mem_multilinearSubmodule (A : Finset α) (c : K) :
    (fun S : Finset α ↦ (#(A ∩ S) : K) - c) ∈ multilinearSubmodule K α 1 := by
  have h1 : (fun S : Finset α ↦ (#(A ∩ S) : K) - c) =
      (∑ a ∈ A, subsetMonomial K {a}) - c • subsetMonomial K (∅ : Finset α) := by
    ext S
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_subsetMonomial_singleton]; simp
  rw [h1]
  exact sub_mem (sum_mem fun a _ ↦ subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ c (subsetMonomial_mem_multilinearSubmodule (by simp)))

end Field

end MultilinearSpan

section PolynomialIntersectionBounds
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Babai–Frankl Nonuniform `L`-Intersecting Theorem**: for any finite set `L : Finset ℕ` and any
`L`-intersecting family `𝒜` of subsets of a finite ground set `α`,
`#𝒜 ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_isIntersectingOf {𝒜 : Finset (Finset α)} {L : Finset ℕ}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  let f : ↥𝒜 → Finset α → ℚ := fun A S ↦
    ∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ S) : ℚ) - (l : ℚ))
  have hf_mem : ∀ A : ↥𝒜, f A ∈ multilinearSubmodule ℚ α #L := fun A ↦ by
    have hprod : f A =
        ∏ l ∈ L.filter (· < #A.1), (fun S : Finset α ↦ (#(A.1 ∩ S) : ℚ) - (l : ℚ)) := by
      ext S; simp [f, Finset.prod_apply]
    rw [hprod]
    exact prod_mem_multilinearSubmodule (card_filter_le L _)
      fun l _ ↦ affineInterForm_mem_multilinearSubmodule A.1 (l : ℚ)
  have hf_li : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hnot
    let supp : Finset ↥𝒜 := univ.filter (fun A ↦ c A ≠ 0)
    obtain ⟨B, hB_mem, hB_min⟩ := supp.exists_min_image (fun A : ↥𝒜 ↦ #A.1)
      (let ⟨A, hA⟩ := hnot; ⟨A, mem_filter.mpr ⟨mem_univ A, hA⟩⟩)
    have heval : ∑ A : ↥𝒜, c A * f A B.1 = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc B.1
    rw [Finset.sum_eq_single B] at heval
    · have hfBB : f B B.1 ≠ 0 := by
        simp only [f, inter_self]
        exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'
      exact (mem_filter.mp hB_mem).2 ((mul_eq_zero.mp heval).resolve_right hfBB)
    · intro A _ hAB
      by_cases hcA : c A = 0
      · simp [hcA]
      · have hle : #B.1 ≤ #A.1 := hB_min A (mem_filter.mpr ⟨mem_univ A, hcA⟩)
        have hnsub : ¬ A.1 ⊆ B.1 := fun hsub ↦
          hAB (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle))
        have hssub : A.1 ∩ B.1 ⊂ A.1 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
        have hl_filt : #(A.1 ∩ B.1) ∈ L.filter (· < #A.1) :=
          mem_filter.mpr ⟨mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h)), card_lt_card hssub⟩
        have hfAB : f A B.1 = 0 := Finset.prod_eq_zero hl_filt (by simp)
        rw [hfAB, mul_zero]
    · exact fun hmem ↦ absurd (mem_univ B) hmem
  simpa using card_le_sum_choose_of_linearIndependent_mem hf_mem hf_li

/-- Sharpness of Babai–Frankl: `{A : Finset α | #A ≤ s}` is `(range s : Set ℕ)`-intersecting, and
when `s ≤ Fintype.card α` (`#(range s) = s`), its cardinality
`∑ i ∈ range (s + 1), (Fintype.card α).choose i` attains the Babai–Frankl bound. -/
theorem isIntersectingOf_filter_card_le (s : ℕ) :
    Set.IsIntersectingOf (range s : Set ℕ)
      (({A : Finset α | #A ≤ s} : Finset (Finset α)) : Set (Finset α)) := by
  intro A hA B hB hAB
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hA hB
  rw [mem_coe, mem_range]
  by_cases hAB_sub : A ⊆ B
  · have hnotBA : ¬ B ⊆ A := fun hBA ↦ hAB (Subset.antisymm hAB_sub hBA)
    have hssub : A ∩ B ⊂ B :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h ↦ hnotBA (inter_eq_right.mp h)⟩
    exact (card_lt_card hssub).trans_le hB
  · have hssub : A ∩ B ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hAB_sub (inter_eq_left.mp h)⟩
    exact (card_lt_card hssub).trans_le hA

/-- **Ray-Chaudhuri–Wilson Uniform `L`-Intersecting Theorem**: if `L : Finset ℕ` satisfies
`∀ l ∈ L, l < r` and `𝒜` is an `r`-uniform `L`-intersecting family of subsets of `α`, then
`#𝒜 ≤ (Fintype.card α).choose #L`. -/
theorem card_le_choose_of_sized_isIntersectingOf {𝒜 : Finset (Finset α)} {r : ℕ} {L : Finset ℕ}
    (hL : ∀ l ∈ L, l < r) (hr : (𝒜 : Set (Finset α)).Sized r)
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  by_cases h𝒜_empty : 𝒜 = ∅
  · simp [h𝒜_empty]
  have hs_le_r : #L ≤ r :=
    (card_le_card (fun l hl ↦ mem_range.mpr (hL l hl))).trans_eq (card_range r)
  by_cases hs0 : #L = 0
  · rw [hs0, Nat.choose_zero_right]
    refine card_le_one.mpr fun A hA B hB ↦ ?_
    by_contra hne
    have hmem := h𝒜 hA hB hne
    simp [card_eq_zero.mp hs0] at hmem
  have hs_pos : 1 ≤ #L := Nat.pos_of_ne_zero hs0
  let ℐ : Finset (Finset α) := {I : Finset α | #I ≤ #L - 1}
  let f : ↥𝒜 → Finset α → ℚ := fun A S ↦ ∏ l ∈ L, ((#(A.1 ∩ S) : ℚ) - (l : ℚ))
  let g : ↥ℐ → Finset α → ℚ := fun I S ↦ subsetMonomial ℚ I.1 S * ((#S : ℚ) - (r : ℚ))
  let fg : ↥𝒜 ⊕ ↥ℐ → Finset α → ℚ := Sum.elim f g
  have hfg_mem : ∀ x : ↥𝒜 ⊕ ↥ℐ, fg x ∈ multilinearSubmodule ℚ α #L := by
    rintro (A | I)
    · have hprod : f A = ∏ l ∈ L, (fun S : Finset α ↦ (#(A.1 ∩ S) : ℚ) - (l : ℚ)) := by
        ext S; simp [f, Finset.prod_apply]
      rw [show fg (Sum.inl A) = f A from rfl, hprod]
      exact prod_mem_multilinearSubmodule le_rfl
        fun l _ ↦ affineInterForm_mem_multilinearSubmodule A.1 (l : ℚ)
    · have hg_eq : g I =
          subsetMonomial ℚ I.1 * (fun S : Finset α ↦ (#(univ ∩ S) : ℚ) - (r : ℚ)) := by
        ext S; simp [g]
      rw [show fg (Sum.inr I) = g I from rfl, hg_eq, ← Nat.sub_add_cancel hs_pos]
      exact mul_mem_multilinearSubmodule
        (subsetMonomial_mem_multilinearSubmodule (mem_filter.mp I.2).2)
        (affineInterForm_mem_multilinearSubmodule univ (r : ℚ))
  have hfg_li : LinearIndependent ℚ fg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_left : ∀ B : ↥𝒜, c (Sum.inl B) = 0 := fun B ↦ by
      have heval : ∑ A : ↥𝒜, c (Sum.inl A) * f A B.1 +
          ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 := by
        simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc B.1
      have hg_zero : ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 :=
        Finset.sum_eq_zero fun I _ ↦ by simp [g, hr B.2]
      rw [hg_zero, add_zero, Finset.sum_eq_single B] at heval
      · have hfBB : f B B.1 ≠ 0 := by
          simp only [f, inter_self, hr B.2]
          exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (Nat.cast_lt.mpr (hL l hl)).ne'
        exact (mul_eq_zero.mp heval).resolve_right hfBB
      · intro A _ hAB
        have hlL : #(A.1 ∩ B.1) ∈ L :=
          mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h))
        have hfAB : f A B.1 = 0 := Finset.prod_eq_zero hlL (by simp)
        rw [hfAB, mul_zero]
      · exact fun hmem ↦ absurd (mem_univ B) hmem
    have hc_right : ∀ n : ℕ, ∀ I : ↥ℐ, #I.1 = n → c (Sum.inr I) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro J hJ
        have heval : ∑ A : ↥𝒜, c (Sum.inl A) * f A J.1 +
            ∑ I : ↥ℐ, c (Sum.inr I) * g I J.1 = 0 := by
          simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc J.1
        have hf_zero : ∑ A : ↥𝒜, c (Sum.inl A) * f A J.1 = 0 :=
          Finset.sum_eq_zero fun A _ ↦ by simp [hc_left A]
        rw [hf_zero, zero_add, Finset.sum_eq_single J] at heval
        · have hJ_le : #J.1 ≤ #L - 1 := (mem_filter.mp J.2).2
          have hne_r : (#J.1 : ℚ) - (r : ℚ) ≠ 0 :=
            sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : #J.1 < r)).ne
          have hgJJ : g J J.1 = (#J.1 : ℚ) - (r : ℚ) := by simp [g]
          exact (mul_eq_zero.mp (hgJJ ▸ heval)).resolve_right hne_r
        · intro I _ hIJ
          by_cases hsub : I.1 ⊆ J.1
          · have hssub : I.1 ⊂ J.1 :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hIJ (Subtype.ext h)⟩
            rw [ih #I.1 (hJ ▸ Finset.card_lt_card hssub) I rfl, zero_mul]
          · simp [g, hsub]
        · exact fun hmem ↦ absurd (mem_univ J) hmem
    exact Sum.rec hc_left fun I ↦ hc_right #I.1 I rfl
  have hcard_le := card_le_sum_choose_of_linearIndependent_mem hfg_mem hfg_li
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_filter_card_le_eq_sum_choose,
    Nat.sub_add_cancel hs_pos, Finset.sum_range_succ] at hcard_le
  omega

/-- Sharpness of Ray-Chaudhuri–Wilson: for every `r : ℕ`, the full `r`-th slice
`powersetCard r univ` is `r`-uniform, `(range r : Set ℕ)`-intersecting with `∀ l ∈ range r, l < r`,
and has exact cardinality `(Fintype.card α).choose #(range r)` (nontrivial for `r ≤ card α`). -/
theorem sized_and_isIntersectingOf_powersetCard_univ (r : ℕ) :
    (powersetCard r (univ : Finset α) : Set (Finset α)).Sized r ∧ (∀ l ∈ range r, l < r) ∧
      Set.IsIntersectingOf (range r : Set ℕ)
        (powersetCard r (univ : Finset α) : Set (Finset α)) ∧
      #(powersetCard r (univ : Finset α)) = (Fintype.card α).choose #(range r) := by
  refine ⟨Set.sized_powersetCard univ r, fun _ hl ↦ mem_range.mp hl, fun A hA B hB hAB ↦ ?_, ?_⟩
  · rw [mem_coe, mem_powersetCard_univ] at hA hB
    rw [mem_coe, mem_range]
    have hnsub : ¬ A ⊆ B := fun hsub ↦ hAB (eq_of_subset_of_card_le hsub (hB.trans hA.symm).le)
    have hssub : A ∩ B ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
    exact hA ▸ card_lt_card hssub
  · rw [card_powersetCard, card_univ, card_range]

/-- Necessity of `∀ l ∈ L, l < r` in Ray-Chaudhuri–Wilson: the `0`-uniform singleton family `{∅}`
is vacuously `(Icc 1 (Fintype.card α + 1) : Set ℕ)`-intersecting, yet
`(Fintype.card α).choose #(Icc 1 (Fintype.card α + 1)) = 0 < 1 = #{∅}`. -/
theorem choose_lt_card_singleton_empty_of_card_lt :
    (({∅} : Finset (Finset α)) : Set (Finset α)).Sized 0 ∧
      Set.IsIntersectingOf (Icc 1 (Fintype.card α + 1) : Set ℕ)
        (({∅} : Finset (Finset α)) : Set (Finset α)) ∧
      (Fintype.card α).choose #(Icc 1 (Fintype.card α + 1)) < #({∅} : Finset (Finset α)) := by
  refine ⟨by simp [Set.Sized], by simp, ?_⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
    card_singleton]
  exact Nat.zero_lt_one

/-- **Frankl–Wilson Prime-Modular Intersection Theorem**: for any prime `p`, any set
`L : Finset (ZMod p)` of modular intersection residues, and any family `𝒜` of subsets of `α` that
is modular `L`-intersecting modulo `p` and satisfies `(#A : ZMod p) ∉ L` for every `A ∈ 𝒜`,
`#𝒜 ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_isModIntersectingOf {p : ℕ} [Fact p.Prime]
    {𝒜 : Finset (Finset α)} {L : Finset (ZMod p)}
    (h𝒜 : Set.IsModIntersectingOf p (L : Set (ZMod p)) (𝒜 : Set (Finset α)))
    (hdiag : ∀ A ∈ 𝒜, (#A : ZMod p) ∉ L) :
    #𝒜 ≤ ∑ i ∈ range (#L + 1), (Fintype.card α).choose i := by
  let f : ↥𝒜 → Finset α → ZMod p := fun A S ↦ ∏ l ∈ L, ((#(A.1 ∩ S) : ZMod p) - l)
  have hf_mem : ∀ A : ↥𝒜, f A ∈ multilinearSubmodule (ZMod p) α #L := fun A ↦ by
    have hprod : f A = ∏ l ∈ L, (fun S : Finset α ↦ (#(A.1 ∩ S) : ZMod p) - l) := by
      ext S; simp [f, Finset.prod_apply]
    rw [hprod]
    exact prod_mem_multilinearSubmodule le_rfl
      fun l _ ↦ affineInterForm_mem_multilinearSubmodule A.1 l
  have hf_li : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B
    have heval : ∑ A : ↥𝒜, c A * f A B.1 = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc B.1
    rw [Finset.sum_eq_single B] at heval
    · have hfBB : f B B.1 ≠ 0 := by
        simp only [f, inter_self]
        exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr fun heq ↦ hdiag B.1 B.2 (heq ▸ hl)
      exact (mul_eq_zero.mp heval).resolve_right hfBB
    · intro A _ hAB
      have hlL : (#(A.1 ∩ B.1) : ZMod p) ∈ L :=
        mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h))
      have hfAB : f A B.1 = 0 := Finset.prod_eq_zero hlL (by simp)
      rw [hfAB, mul_zero]
    · exact fun hmem ↦ absurd (mem_univ B) hmem
  simpa using card_le_sum_choose_of_linearIndependent_mem hf_mem hf_li

/-- **Frankl–Wilson Forbidden Single-Intersection Corollary** (pairwise distinct form): if `p` is
prime and `𝒜` is a `(2 * p - 1)`-uniform family of subsets of `α` such that `#(A ∩ B) ≠ p - 1` for
all distinct `A, B ∈ 𝒜`, then `#𝒜 ≤ ∑ i ∈ range p, (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_sized_pairwise_card_inter_ne {p : ℕ} [Fact p.Prime]
    {𝒜 : Finset (Finset α)} (hr : (𝒜 : Set (Finset α)).Sized (2 * p - 1))
    (hforb : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ #(A ∩ B) ≠ p - 1) :
    #𝒜 ≤ ∑ i ∈ range p, (Fintype.card α).choose i := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let r₀ : ZMod p := ((p - 1 : ℕ) : ZMod p)
  let L : Finset (ZMod p) := univ.erase r₀
  have hcardL : #L = p - 1 := by rw [card_erase_of_mem (mem_univ r₀), card_univ, ZMod.card]
  have hcast_diag : ((2 * p - 1 : ℕ) : ZMod p) = r₀ := by
    rw [show 2 * p - 1 = p + (p - 1) by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hdiag : ∀ A ∈ 𝒜, (#A : ZMod p) ∉ L := fun A hA ↦ by
    rw [hr hA, hcast_diag]; exact notMem_erase r₀ univ
  have hmod : Set.IsModIntersectingOf p (L : Set (ZMod p)) (𝒜 : Set (Finset α)) := by
    intro A hA B hB hAB
    rw [mem_coe, mem_erase]
    refine ⟨fun heq ↦ ?_, mem_univ _⟩
    have hssub : A ∩ B ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦
        hAB (Finset.eq_of_subset_of_card_le (inter_eq_left.mp h) ((hr hB).trans (hr hA).symm).le)⟩
    have hlt : #(A ∩ B) < 2 * p - 1 := (hr hA) ▸ card_lt_card hssub
    have hmod_eq : #(A ∩ B) % p = (p - 1) % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hmod_eq
    have hdiv := Nat.div_add_mod #(A ∩ B) p
    have h_inter_eq : #(A ∩ B) = p - 1 := by
      by_cases hq : #(A ∩ B) / p = 0
      · rw [hq, Nat.mul_zero, Nat.zero_add, hmod_eq] at hdiv; exact hdiv.symm
      · have hmul : p ≤ p * (#(A ∩ B) / p) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hq)
        omega
    exact hforb hA hB hAB h_inter_eq
  have hbound := card_le_sum_choose_of_isModIntersectingOf hmod hdiag
  rwa [show #L + 1 = p by omega] at hbound

/-- **Frankl–Wilson Forbidden Single-Intersection Corollary** (universal form): if `p` is prime
and `𝒜` is a `(2 * p - 1)`-uniform family of subsets of `α` such that `#(A ∩ B) ≠ p - 1` for all
`A, B ∈ 𝒜`, then `#𝒜 ≤ ∑ i ∈ range p, (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_sized_forall_card_inter_ne {p : ℕ} [Fact p.Prime]
    {𝒜 : Finset (Finset α)} (hr : (𝒜 : Set (Finset α)).Sized (2 * p - 1))
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, #(A ∩ B) ≠ p - 1) :
    #𝒜 ≤ ∑ i ∈ range p, (Fintype.card α).choose i :=
  card_le_sum_choose_of_sized_pairwise_card_inter_ne hr fun A hA B hB _ ↦ hforb A hA B hB

end PolynomialIntersectionBounds

end Finset
