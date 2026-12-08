module

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.CodegreeContainer

import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Sidon Quadruple Hypergraphs, Codegree Bounds, and Induced Container Bounds

This module defines the $4$-uniform Sidon quadruple hypergraph `Nat.sidonQuadHypergraph` on
`Fin n` and its vertex-subset restriction `Nat.sidonQuadSubHypergraph`, proving strong
independence for additive Sidon sets, exact codegree bounds (`Δ_2 ≤ 3 * #C`, `Δ_3 ≤ 3`, `Δ_4 ≤ 1`),
the Cauchy–Schwarz induced hyperedge lower bound, and the resulting upper bound on
`TauCeti.UniformHypergraph.unscaledCodegreeFunctional`.

## Main declarations
- `Nat.sidonQuadHypergraph`, `Nat.sidonQuadHypergraph_def`,
  `Nat.mem_sidonQuadHypergraph_edges_iff`, `Nat.isWeakIndep_sidonQuadHypergraph_of_isAddSidon`
- `Nat.sidonQuadSubHypergraph`, `Nat.sidonQuadSubHypergraph_def`,
  `Nat.mem_sidonQuadSubHypergraph_edges_iff`, `Nat.card_edges_sidonQuadSubHypergraph_eq`,
  `Nat.isWeakIndep_sidonQuadSubHypergraph`
- `Nat.maxCodegree_two_sidonQuadSubHypergraph_le`,
  `Nat.maxCodegree_three_sidonQuadSubHypergraph_le`,
  `Nat.maxCodegree_four_sidonQuadSubHypergraph_le`
- `Nat.card_edges_sidonQuadSubHypergraph_ge`,
  `Nat.unscaledCodegreeFunctional_sidonQuadSubHypergraph_le`
- `Nat.sidonQuadHypergraph_five_edge_witness`, `Nat.sidonQuadHypergraph_five_weakIndep_witness`
-/

@[expose] public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Nat

section Definitions

/-- The $4$-uniform Sidon quadruple hypergraph on `Fin n`, whose hyperedges are $4$-element subsets
`{a, b, c, d} ⊆ Fin n` satisfying `(a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ)`. -/
def sidonQuadHypergraph (n : ℕ) : TauCeti.UniformHypergraph 4 (Fin n) where
  edges := ((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun e ↦
    ∃ a b c d : Fin n, ({a, b, c, d} : Finset (Fin n)) = e ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `Nat.sidonQuadHypergraph n`. -/
lemma sidonQuadHypergraph_def (n : ℕ) :
    sidonQuadHypergraph n =
      ⟨((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun e ↦
          ∃ a b c d : Fin n,
            ({a, b, c, d} : Finset (Fin n)) = e ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ),
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := rfl

/-- Membership characterization for `(Nat.sidonQuadHypergraph n).edges`. -/
theorem mem_sidonQuadHypergraph_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (sidonQuadHypergraph n).edges ↔
      #e = 4 ∧ ∃ a b c d : Fin n,
        ({a, b, c, d} : Finset (Fin n)) = e ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ) := by
  rw [sidonQuadHypergraph_def]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Additive Sidon sets (shifted by `+ 1` into `ℕ`) are weakly independent in
`Nat.sidonQuadHypergraph n`. -/
theorem isWeakIndep_sidonQuadHypergraph_of_isAddSidon {n : ℕ} {I : Finset (Fin n)}
    (hI : Set.IsAddSidon ((I.image fun i : Fin n ↦ (i : ℕ) + 1 : Finset ℕ) : Set ℕ)) :
    (sidonQuadHypergraph n).IsWeakIndep I := by
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff]
  intro e he heI
  rcases mem_sidonQuadHypergraph_edges_iff.mp he with ⟨hcard, a, b, c, d, rfl, hsum⟩
  have haI : a ∈ I := heI (by simp)
  have hbI : b ∈ I := heI (by simp)
  have hcI : c ∈ I := heI (by simp)
  have hdI : d ∈ I := heI (by simp)
  have hsid := hI
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ haI))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hbI))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hcI))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hdI))
    (by omega : ((a : ℕ) + 1) + ((b : ℕ) + 1) = ((c : ℕ) + 1) + ((d : ℕ) + 1))
  rcases hsid with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · have hac' : a = c := Fin.ext (by omega)
    have hbd' : b = d := Fin.ext (by omega)
    subst hac' hbd'
    have hsub : ({a, b, a, b} : Finset (Fin n)) ⊆ {a, b} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl;
        exact Or.inl rfl; exact Or.inr rfl]
    have hle : #({a, b, a, b} : Finset (Fin n)) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · have had' : a = d := Fin.ext (by omega)
    have hbc' : b = c := Fin.ext (by omega)
    subst had' hbc'
    have hsub : ({a, b, b, a} : Finset (Fin n)) ⊆ {a, b} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl;
        exact Or.inr rfl; exact Or.inl rfl]
    have hle : #({a, b, b, a} : Finset (Fin n)) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- The restriction of `Nat.sidonQuadHypergraph n` to the subtype `↥C` of vertices in
`C : Finset (Fin n)`. -/
def sidonQuadSubHypergraph (n : ℕ) (C : Finset (Fin n)) : TauCeti.UniformHypergraph 4 ↥C where
  edges := ((Finset.univ : Finset ↥C).powersetCard 4).filter fun e' ↦
    e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ (sidonQuadHypergraph n).edges
  edge_card _ he' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he').1).2

/-- Definitional unfolding of `Nat.sidonQuadSubHypergraph n C`. -/
lemma sidonQuadSubHypergraph_def (n : ℕ) (C : Finset (Fin n)) :
    sidonQuadSubHypergraph n C =
      ⟨((Finset.univ : Finset ↥C).powersetCard 4).filter fun e' ↦
          e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ (sidonQuadHypergraph n).edges,
        fun _ he' ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he').1).2⟩ := rfl

/-- Membership characterization for `(Nat.sidonQuadSubHypergraph n C).edges`. -/
theorem mem_sidonQuadSubHypergraph_edges_iff {n : ℕ} {C : Finset (Fin n)}
    {e' : Finset ↥C} :
    e' ∈ (sidonQuadSubHypergraph n C).edges ↔
      #e' = 4 ∧ e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ (sidonQuadHypergraph n).edges := by
  rw [sidonQuadSubHypergraph_def]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- The edge count of `Nat.sidonQuadSubHypergraph n C` equals the edge count of the induced
subhypergraph `(Nat.sidonQuadHypergraph n).induce C`. -/
theorem card_edges_sidonQuadSubHypergraph_eq (n : ℕ) (C : Finset (Fin n)) :
    #(sidonQuadSubHypergraph n C).edges = #((sidonQuadHypergraph n).induce C).edges := by
  refine Finset.card_bij (fun e' _ ↦ e'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro e' he'
    rcases mem_sidonQuadSubHypergraph_edges_iff.mp he' with ⟨_, hmem⟩
    refine TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr ⟨hmem, fun x hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  · intro e₁ _ e₂ _ hEq
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heC⟩
    have hmap : (e.subtype (· ∈ C)).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, heC hx⟩, hx, rfl⟩⟩
    have hcard : #(e.subtype (· ∈ C)) = 4 := by
      have h1 : #(e.subtype (· ∈ C)) =
          #((e.subtype (· ∈ C)).map ⟨Subtype.val, Subtype.val_injective⟩) :=
        (Finset.card_map _).symm
      rw [hmap] at h1; exact h1.trans ((sidonQuadHypergraph n).edge_card e heH)
    refine ⟨e.subtype (· ∈ C), mem_sidonQuadSubHypergraph_edges_iff.mpr ⟨hcard, ?_⟩, hmap⟩
    rw [hmap]; exact heH

/-- Weak independence of `I` in `Nat.sidonQuadHypergraph n` transfers to strong
independence of `I.subtype (· ∈ C)` in `Nat.sidonQuadSubHypergraph n C`. -/
theorem isWeakIndep_sidonQuadSubHypergraph {n : ℕ} {C I : Finset (Fin n)}
    (hI : (sidonQuadHypergraph n).IsWeakIndep I) :
    (sidonQuadSubHypergraph n C).IsWeakIndep (I.subtype (· ∈ C)) := by
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff] at hI ⊢
  intro e' he' he'sub
  rcases mem_sidonQuadSubHypergraph_edges_iff.mp he' with ⟨_, hmem⟩
  refine hI (e'.map ⟨Subtype.val, Subtype.val_injective⟩) hmem fun x hx ↦ ?_
  rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (Finset.mem_subtype.mp (he'sub hy))

end Definitions

section CodegreeBounds

private lemma card_insert_four_le_three {α : Type*} [DecidableEq α] (x₁ x₂ x₃ x₄ : α)
    (h : x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄ ∨ x₂ = x₃ ∨ x₂ = x₄ ∨ x₃ = x₄) :
    #({x₁, x₂, x₃, x₄} : Finset α) ≤ 3 := by
  have hle3 : ∀ y₁ y₂ y₃ : α, #({y₁, y₂, y₃} : Finset α) ≤ 3 := fun y₁ y₂ y₃ ↦
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.insert_idem]; exact hle3 x₁ x₃ x₄
  · rw [Finset.insert_comm x₁ x₂, Finset.insert_idem]; exact hle3 x₂ x₁ x₄
  · rw [Finset.insert_comm x₁ x₂, Finset.insert_comm x₁ x₃]
    simpa [Finset.insert_idem] using hle3 x₂ x₃ x₁
  · rw [Finset.insert_idem]; exact hle3 x₁ x₂ x₄
  · rw [Finset.insert_comm x₂ x₃]; simpa [Finset.insert_idem] using hle3 x₁ x₃ x₂
  · simpa [Finset.insert_idem] using hle3 x₁ x₂ x₃

private lemma sum_coe_four_of_nodup {n : ℕ} {x₁ x₂ x₃ x₄ : Fin n}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄)
    (h₂₃ : x₂ ≠ x₃) (h₂₄ : x₂ ≠ x₄) (h₃₄ : x₃ ≠ x₄) :
    ∑ x ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin n)), (x : ℕ) =
      (x₁ : ℕ) + (x₂ : ℕ) + (x₃ : ℕ) + (x₄ : ℕ) := by
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃, h₁₄]),
    Finset.sum_insert (by simp [h₂₃, h₂₄]), Finset.sum_pair h₃₄]
  ring

private lemma quad_sum_cases {n : ℕ} {a b c d u v z w : Fin n}
    (hcard : #({u, v, z, w} : Finset (Fin n)) = 4)
    (hset : ({a, b, c, d} : Finset (Fin n)) = {u, v, z, w})
    (hsum : (a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ)) :
    (w : ℕ) + (z : ℕ) = (u : ℕ) + (v : ℕ) ∨
      (w : ℕ) + (v : ℕ) = (u : ℕ) + (z : ℕ) ∨
      (w : ℕ) + (u : ℕ) = (v : ℕ) + (z : ℕ) := by
  have huv : u ≠ v := fun h ↦ by have := card_insert_four_le_three u v z w (Or.inl h); omega
  have huz : u ≠ z := fun h ↦ by
    have := card_insert_four_le_three u v z w (Or.inr (Or.inl h)); omega
  have huw : u ≠ w := fun h ↦ by
    have := card_insert_four_le_three u v z w (Or.inr (Or.inr (Or.inl h))); omega
  have hvz : v ≠ z := fun h ↦ by
    have := card_insert_four_le_three u v z w (Or.inr (Or.inr (Or.inr (Or.inl h)))); omega
  have hvw : v ≠ w := fun h ↦ by
    have := card_insert_four_le_three u v z w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    omega
  have hzw : z ≠ w := fun h ↦ by
    have := card_insert_four_le_three u v z w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    omega
  have hnodup : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    by_contra hnot
    have hdisj : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
      rcases not_and_or.mp hnot with hab | hnot; · exact Or.inl (not_ne_iff.mp hab)
      rcases not_and_or.mp hnot with hac | hnot; · exact Or.inr (Or.inl (not_ne_iff.mp hac))
      rcases not_and_or.mp hnot with had | hnot
      · exact Or.inr (Or.inr (Or.inl (not_ne_iff.mp had)))
      rcases not_and_or.mp hnot with hbc | hnot
      · exact Or.inr (Or.inr (Or.inr (Or.inl (not_ne_iff.mp hbc))))
      rcases not_and_or.mp hnot with hbd | hcd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (not_ne_iff.mp hbd)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (not_ne_iff.mp hcd)))))
    have hle : #({a, b, c, d} : Finset (Fin n)) ≤ 3 := card_insert_four_le_three a b c d hdisj
    rw [hset] at hle; omega
  rcases hnodup with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hsum_eq : (u : ℕ) + (v : ℕ) + (z : ℕ) + (w : ℕ) =
      (a : ℕ) + (b : ℕ) + (c : ℕ) + (d : ℕ) := by
    rw [← sum_coe_four_of_nodup huv huz huw hvz hvw hzw,
      ← sum_coe_four_of_nodup hab hac had hbc hbd hcd, hset]
  have hw : w ∈ ({a, b, c, d} : Finset (Fin n)) := hset.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · have hm : b ∈ ({u, v, z, w} : Finset (Fin n)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | hne <;> [exact Or.inr (Or.inr (by omega));
      exact Or.inr (Or.inl (by omega)); exact Or.inl (by omega); exact absurd hne hab.symm]
  · have hm : a ∈ ({u, v, z, w} : Finset (Fin n)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | hne <;> [exact Or.inr (Or.inr (by omega));
      exact Or.inr (Or.inl (by omega)); exact Or.inl (by omega); exact absurd hne hab]
  · have hm : d ∈ ({u, v, z, w} : Finset (Fin n)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | hne <;> [exact Or.inr (Or.inr (by omega));
      exact Or.inr (Or.inl (by omega)); exact Or.inl (by omega); exact absurd hne hcd.symm]
  · have hm : c ∈ ({u, v, z, w} : Finset (Fin n)) := hset ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | hne <;> [exact Or.inr (Or.inr (by omega));
      exact Or.inr (Or.inl (by omega)); exact Or.inl (by omega); exact absurd hne hcd]

private lemma codegree_three_subHypergraph_le {n : ℕ} (C : Finset (Fin n)) (S : Finset ↥C)
    (hS : #S = 3) : (sidonQuadSubHypergraph n C).codegree S ≤ 3 := by
  rcases Finset.card_eq_three.mp hS with ⟨u, v, z, huv, huz, hvz, rfl⟩
  let vals : Finset ℕ := {(u.1 : ℕ) + v.1 - z.1, (u.1 : ℕ) + z.1 - v.1, (v.1 : ℕ) + z.1 - u.1}
  have hvals : #vals ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  rw [TauCeti.UniformHypergraph.codegree_def]
  set E := (sidonQuadSubHypergraph n C).edges.filter ({u, v, z} ⊆ ·)
  have hmap : E.image (fun e' : Finset ↥C ↦ ∑ x ∈ e' \ {u, v, z}, (x.1 : ℕ)) ⊆ vals := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨e', he', rfl⟩
    rcases Finset.mem_filter.mp he' with ⟨he'E, hsub⟩
    rcases mem_sidonQuadSubHypergraph_edges_iff.mp he'E with ⟨he'4, hmem⟩
    rcases mem_sidonQuadHypergraph_edges_iff.mp hmem with ⟨hmap4, a, b, c, d, hset, hsum⟩
    have hdiff_card : #(e' \ {u, v, z}) = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, he'4, Finset.card_insert_of_notMem (by simp [huv, huz]),
        Finset.card_pair hvz]
    rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw⟩
    have he'_eq : e' = {u, v, z, w} := by
      have hcard_eq : e' = insert w {u, v, z} := by
        rw [← Finset.sdiff_union_of_subset hsub, hw, Finset.union_comm]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨by rintro (h | rfl); exacts [Or.inr h, Or.inl rfl],
          by rintro (rfl | h); exacts [Or.inr rfl, Or.inl h]⟩
      ext x; rw [hcard_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
        by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    have hsum_eq : ∑ x ∈ e' \ {u, v, z}, (x.1 : ℕ) = (w.1 : ℕ) := by rw [hw, Finset.sum_singleton]
    have hmap_eq : e'.map ⟨Subtype.val, Subtype.val_injective⟩ =
        ({u.1, v.1, z.1, w.1} : Finset (Fin n)) := by
      rw [he'_eq]; simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk]
    have hcases := quad_sum_cases (hmap_eq ▸ hmap4) (hset.trans hmap_eq) hsum
    rw [hsum_eq]
    rcases hcases with h | h | h
    · rw [show (w.1 : ℕ) = (u.1 : ℕ) + (v.1 : ℕ) - (z.1 : ℕ) by omega]; simp [vals]
    · rw [show (w.1 : ℕ) = (u.1 : ℕ) + (z.1 : ℕ) - (v.1 : ℕ) by omega]; simp [vals]
    · rw [show (w.1 : ℕ) = (v.1 : ℕ) + (z.1 : ℕ) - (u.1 : ℕ) by omega]; simp [vals]
  have hinj : Set.InjOn (fun e' : Finset ↥C ↦ ∑ x ∈ e' \ {u, v, z}, (x.1 : ℕ))
      (E : Set (Finset ↥C)) := by
    intro e₁ he₁ e₂ he₂ hEq; dsimp only at hEq
    rcases Finset.mem_filter.mp he₁ with ⟨he₁E, hsub₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂E, hsub₂⟩
    have hc₁ : #(e₁ \ {u, v, z}) = 1 := by
      rw [Finset.card_sdiff_of_subset hsub₁, (mem_sidonQuadSubHypergraph_edges_iff.mp he₁E).1,
        Finset.card_insert_of_notMem (by simp [huv, huz]), Finset.card_pair hvz]
    have hc₂ : #(e₂ \ {u, v, z}) = 1 := by
      rw [Finset.card_sdiff_of_subset hsub₂, (mem_sidonQuadSubHypergraph_edges_iff.mp he₂E).1,
        Finset.card_insert_of_notMem (by simp [huv, huz]), Finset.card_pair hvz]
    rcases Finset.card_eq_one.mp hc₁ with ⟨w₁, hw₁⟩
    rcases Finset.card_eq_one.mp hc₂ with ⟨w₂, hw₂⟩
    rw [hw₁, Finset.sum_singleton, hw₂, Finset.sum_singleton] at hEq
    rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, hw₁, hw₂,
      Subtype.ext (Fin.ext hEq)]
  rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hmap).trans hvals

/-- The maximum $2$-codegree of `Nat.sidonQuadSubHypergraph n C` is at most `3 * #C`. -/
theorem maxCodegree_two_sidonQuadSubHypergraph_le (n : ℕ) (C : Finset (Fin n)) :
    (sidonQuadSubHypergraph n C).maxCodegree 2 ≤ 3 * #C := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun S hS ↦ ?_
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨u, v, huv, rfl⟩
  rw [TauCeti.UniformHypergraph.codegree_def]
  set E := (sidonQuadSubHypergraph n C).edges.filter ({u, v} ⊆ ·)
  let pick : Finset ↥C → ↥C := fun e' ↦
    if hne : (e' \ {u, v}).Nonempty then (e' \ {u, v}).min' hne else u
  have hpick_mem : ∀ e' ∈ E, pick e' ∈ e' \ {u, v} := fun e' he' ↦ by
    rcases Finset.mem_filter.mp he' with ⟨he'E, hsub⟩
    have hc : #(e' \ {u, v}) = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, (mem_sidonQuadSubHypergraph_edges_iff.mp he'E).1,
        Finset.card_pair huv]
    have hne : (e' \ {u, v}).Nonempty := Finset.card_pos.mp (by omega)
    simpa [pick, hne] using Finset.min'_mem (e' \ {u, v}) hne
  have hfib : #E = ∑ z ∈ Finset.univ, #{e' ∈ E | pick e' = z} := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; congr 1; ext e'; simp
  rw [hfib]
  calc ∑ z : ↥C, #{e' ∈ E | pick e' = z} ≤ ∑ _z : ↥C, 3 := Finset.sum_le_sum fun z _ ↦ ?_
    _ = 3 * #C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  by_cases hne_fib : ({e' ∈ E | pick e' = z}).Nonempty
  · rcases hne_fib with ⟨e₀, he₀⟩
    rcases Finset.mem_filter.mp he₀ with ⟨he₀E, hpick0⟩
    have hz_diff : z ∈ e₀ \ {u, v} := hpick0 ▸ hpick_mem e₀ he₀E
    have hzu : z ≠ u := fun h ↦ (Finset.mem_sdiff.mp hz_diff).2 (by simp [h])
    have hzv : z ≠ v := fun h ↦ (Finset.mem_sdiff.mp hz_diff).2 (by simp [h])
    have hcard3 : #({u, v, z} : Finset ↥C) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hzu.symm]), Finset.card_pair hzv.symm]
    have hsub_fib : {e' ∈ E | pick e' = z} ⊆
        (sidonQuadSubHypergraph n C).edges.filter ({u, v, z} ⊆ ·) := fun e' he' ↦ by
      rcases Finset.mem_filter.mp he' with ⟨he'E, hpick⟩
      rcases Finset.mem_filter.mp he'E with ⟨he'edges, hsub_uv⟩
      have hze' : z ∈ e' := (Finset.mem_sdiff.mp (hpick ▸ hpick_mem e' he'E)).1
      exact Finset.mem_filter.mpr ⟨he'edges, Finset.insert_subset_iff.mpr
        ⟨hsub_uv (by simp), Finset.insert_subset_iff.mpr ⟨hsub_uv (by simp),
          Finset.singleton_subset_iff.mpr hze'⟩⟩⟩
    exact (Finset.card_le_card hsub_fib).trans
      (by simpa [TauCeti.UniformHypergraph.codegree_def, Finset.insert_comm] using
        codegree_three_subHypergraph_le C {u, v, z} hcard3)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_fib, Finset.card_empty]; exact Nat.zero_le 3

/-- The maximum $3$-codegree of `Nat.sidonQuadSubHypergraph n C` is at most `3`. -/
theorem maxCodegree_three_sidonQuadSubHypergraph_le (n : ℕ) (C : Finset (Fin n)) :
    (sidonQuadSubHypergraph n C).maxCodegree 3 ≤ 3 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  exact Finset.sup_le fun S hS ↦
    codegree_three_subHypergraph_le C S (Finset.mem_powersetCard.mp hS).2

/-- The maximum $4$-codegree of `Nat.sidonQuadSubHypergraph n C` is at most `1`. -/
theorem maxCodegree_four_sidonQuadSubHypergraph_le (n : ℕ) (C : Finset (Fin n)) :
    (sidonQuadSubHypergraph n C).maxCodegree 4 ≤ 1 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun S hS ↦ ?_
  have hS4 : #S = 4 := (Finset.mem_powersetCard.mp hS).2
  rw [TauCeti.UniformHypergraph.codegree_def]
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  rcases Finset.mem_filter.mp he₁ with ⟨he₁E, hsub₁⟩
  rcases Finset.mem_filter.mp he₂ with ⟨he₂E, hsub₂⟩
  have heq₁ : S = e₁ := Finset.eq_of_subset_of_card_le hsub₁
    (by rw [(mem_sidonQuadSubHypergraph_edges_iff.mp he₁E).1, hS4])
  have heq₂ : S = e₂ := Finset.eq_of_subset_of_card_le hsub₂
    (by rw [(mem_sidonQuadSubHypergraph_edges_iff.mp he₂E).1, hS4])
  exact heq₁.symm.trans heq₂

end CodegreeBounds

section EnergyLowerBound

private lemma card_filter_four_le_of_eq {α : Type*} [DecidableEq α] (A : Finset α) :
    #{x ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | x.1.1 = x.2.1 ∧ x.1.2 = x.2.2} ≤ #A ^ 2 := by
  have hsub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x ↦ x.1.1 = x.2.1 ∧ x.1.2 = x.2.2) ⊆
      (A ×ˢ A).image fun p ↦ (p, p) := by
    rintro ⟨⟨a, b⟩, c, d⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, h1, h2⟩; dsimp only at h1 h2
    exact Finset.mem_image.mpr ⟨(a, b), (Finset.mem_product.mp hmem).1,
      Prod.ext rfl (Prod.ext h1 h2)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
    rw [Finset.card_product, sq]))

private lemma card_filter_four_le_of_swap {α : Type*} [DecidableEq α] (A : Finset α) :
    #{x ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | x.1.1 = x.2.2 ∧ x.1.2 = x.2.1} ≤ #A ^ 2 := by
  have hsub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x ↦ x.1.1 = x.2.2 ∧ x.1.2 = x.2.1) ⊆
      (A ×ˢ A).image fun p ↦ (p, p.swap) := by
    rintro ⟨⟨a, b⟩, c, d⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, h1, h2⟩; dsimp only at h1 h2
    exact Finset.mem_image.mpr ⟨(a, b), (Finset.mem_product.mp hmem).1,
      Prod.ext rfl (Prod.ext h2 h1)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
    rw [Finset.card_product, sq]))

private lemma card_filter_diag_left_le (A : Finset ℕ) :
    #{x ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.1.1 = x.1.2} ≤ #A ^ 2 := by
  let S := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.1.1 = x.1.2
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2) (S : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨a₁, b₁⟩, c₁, d₁⟩ hx₁ ⟨⟨a₂, b₂⟩, c₂, d₂⟩ hx₂ hEq
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hsum₁, hab₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hsum₂, hab₂⟩
    dsimp only at hsum₁ hab₁ hsum₂ hab₂ hEq
    have hc : c₁ = c₂ := (Prod.ext_iff.mp hEq).1; have hd : d₁ = d₂ := (Prod.ext_iff.mp hEq).2
    have ha : a₁ = a₂ := by subst hc hd; omega
    have hb : b₁ = b₂ := by subst hc hd; omega
    exact Prod.ext (Prod.ext ha hb) hEq
  have himg : S.image (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.2) ⊆ A ×ˢ A := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans (by rw [Finset.card_product, sq])

private lemma card_filter_diag_right_le (A : Finset ℕ) :
    #{x ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.2.1 = x.2.2} ≤ #A ^ 2 := by
  let S := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.2.1 = x.2.2
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1) (S : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨a₁, b₁⟩, c₁, d₁⟩ hx₁ ⟨⟨a₂, b₂⟩, c₂, d₂⟩ hx₂ hEq
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hsum₁, hcd₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hsum₂, hcd₂⟩
    dsimp only at hsum₁ hcd₁ hsum₂ hcd₂ hEq
    have ha : a₁ = a₂ := (Prod.ext_iff.mp hEq).1; have hb : b₁ = b₂ := (Prod.ext_iff.mp hEq).2
    have hc : c₁ = c₂ := by subst ha hb; omega
    have hd : d₁ = d₂ := by subst ha hb; omega
    exact Prod.ext hEq (Prod.ext hc hd)
  have himg : S.image (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1) ⊆ A ×ˢ A := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans (by rw [Finset.card_product, sq])

private lemma quad_not_four_distinct_imp_cases {a b c d : ℕ} (hsum : a + b = c + d)
    (hle : #({a, b, c, d} : Finset ℕ) ≠ 4) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ a = b ∨ c = d := by
  by_contra hnone; push Not at hnone
  rcases hnone with ⟨hac_or_bd, had_or_bc, hab, hcd⟩
  have hac : a ≠ c := fun h ↦ hac_or_bd h (by omega)
  have hbd : b ≠ d := fun h ↦ hac_or_bd (by omega) h
  have had : a ≠ d := fun h ↦ had_or_bc h (by omega)
  have hbc : b ≠ c := fun h ↦ had_or_bc (by omega) h
  have h4 : #({a, b, c, d} : Finset ℕ) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  exact hle h4

private lemma card_four_tuples_mem_edge_le {n : ℕ} {C : Finset (Fin n)} :
    #{x ∈ (C ×ˢ C) ×ˢ (C ×ˢ C) |
        (x.1.1 : ℕ) + (x.1.2 : ℕ) = (x.2.1 : ℕ) + (x.2.2 : ℕ) ∧
          #({x.1.1, x.1.2, x.2.1, x.2.2} : Finset (Fin n)) = 4} ≤
      256 * #(sidonQuadSubHypergraph n C).edges := by
  let Q := ((C ×ˢ C) ×ˢ (C ×ˢ C)).filter fun x : (Fin n × Fin n) × (Fin n × Fin n) ↦
    (x.1.1 : ℕ) + (x.1.2 : ℕ) = (x.2.1 : ℕ) + (x.2.2 : ℕ) ∧
      #({x.1.1, x.1.2, x.2.1, x.2.2} : Finset (Fin n)) = 4
  let E := (sidonQuadSubHypergraph n C).edges
  let F : Finset ↥C → Finset ((Fin n × Fin n) × (Fin n × Fin n)) := fun e' ↦
    let e := e'.map ⟨Subtype.val, Subtype.val_injective⟩; (e ×ˢ e) ×ˢ (e ×ˢ e)
  have hcov : Q ⊆ E.biUnion F := by
    rintro ⟨⟨a, b⟩, c, d⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, hsum, hcard4⟩
    rcases Finset.mem_product.mp hmem with ⟨hab, hcd⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩; rcases Finset.mem_product.mp hcd with ⟨hc, hd⟩
    let e : Finset (Fin n) := {a, b, c, d}
    have heH : e ∈ (sidonQuadHypergraph n).edges :=
      mem_sidonQuadHypergraph_edges_iff.mpr ⟨hcard4, a, b, c, d, rfl, hsum⟩
    have heC : e ⊆ C := fun y hy ↦ by
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    let e' : Finset ↥C := e.subtype (· ∈ C)
    have hmap : e'.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext y; simp only [e', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hy ↦ ⟨⟨y, heC hy⟩, hy, rfl⟩⟩
    have he'4 : #e' = 4 := by
      have h1 : #e' = #(e'.map ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
      rw [h1, hmap]; exact hcard4
    refine Finset.mem_biUnion.mpr ⟨e', mem_sidonQuadSubHypergraph_edges_iff.mpr ⟨he'4, hmap ▸ heH⟩,
      ?_⟩
    dsimp only [F]; rw [hmap]
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by simp [e], by simp [e]⟩,
      Finset.mem_product.mpr ⟨by simp [e], by simp [e]⟩⟩
  have hF_card : ∀ e' ∈ E, #(F e') = 256 := fun e' he' ↦ by
    dsimp only [F]; set e := e'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : #e = 4 := by
      rw [Finset.card_map]; exact (mem_sidonQuadSubHypergraph_edges_iff.mp he').1
    rw [Finset.card_product, Finset.card_product, hcard]
  calc #Q ≤ #(E.biUnion F) := Finset.card_le_card hcov
    _ ≤ ∑ e' ∈ E, #(F e') := Finset.card_biUnion_le
    _ = ∑ _e' ∈ E, 256 := Finset.sum_congr rfl hF_card
    _ = 256 * #E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cauchy–Schwarz induced hyperedge lower bound for `Nat.sidonQuadSubHypergraph n C`: when
`1 ≤ n` and `4 * √n ≤ #C`, at least `(#C) ^ 4 / (1024 * n)` Sidon quadruples lie inside `C`. -/
theorem card_edges_sidonQuadSubHypergraph_ge {n : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n)} (hC : 4 * Real.sqrt n ≤ (#C : ℝ)) :
    (#C : ℝ) ^ 4 / (1024 * (n : ℝ)) ≤ (#(sidonQuadSubHypergraph n C).edges : ℝ) := by
  let f : Fin n → ℕ := fun i ↦ (i : ℕ) + 1
  have hf_inj : Function.Injective f := fun i j h ↦ Fin.ext (by dsimp [f] at h; omega)
  let A : Finset ℕ := C.image f
  have hA_card : #A = #C := Finset.card_image_of_injective C hf_inj
  have hA_sub : A ⊆ Finset.Icc 1 n := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; exact i.isLt⟩
  have hAA_sub : A + A ⊆ Finset.Icc 2 (2 * n) := fun z hz ↦ by
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxI := Finset.mem_Icc.mp (hA_sub hx)
    have hyI := Finset.mem_Icc.mp (hA_sub hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hAA_card : #(A + A) ≤ 2 * n := by
    have hle := Finset.card_le_card hAA_sub
    rw [Nat.card_Icc] at hle; omega
  have hCS' : #C ^ 4 ≤ 2 * n * E[A] := by
    have h1 : #A ^ 4 ≤ #(A + A) * E[A] := by
      simpa [pow_succ, mul_assoc] using Finset.le_card_add_mul_addEnergy A A
    rw [← hA_card]; exact h1.trans (Nat.mul_le_mul_right _ hAA_card)
  let T1 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x ↦ x.1.1 = x.2.1 ∧ x.1.2 = x.2.2
  let T2 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x ↦ x.1.1 = x.2.2 ∧ x.1.2 = x.2.1
  let T3 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.1.1 = x.1.2
  let T4 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.2.1 = x.2.2
  let U4 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun x ↦
    x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ #({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ) = 4
  have hE_sub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2) ⊆
      T1 ∪ (T2 ∪ (T3 ∪ (T4 ∪ U4))) := by
    rintro ⟨⟨a, b⟩, c, d⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, hsum⟩
    by_cases h4 : #({a, b, c, d} : Finset ℕ) = 4
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hsum, h4⟩))))
    · rcases quad_not_four_distinct_imp_cases hsum h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hmem, h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hsum, h1⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hsum, h1⟩))))
  have hU4_le : #U4 ≤ 256 * #(sidonQuadSubHypergraph n C).edges := by
    let Q := ((C ×ˢ C) ×ˢ (C ×ˢ C)).filter fun x : (Fin n × Fin n) × (Fin n × Fin n) ↦
      (x.1.1 : ℕ) + (x.1.2 : ℕ) = (x.2.1 : ℕ) + (x.2.2 : ℕ) ∧
        #({x.1.1, x.1.2, x.2.1, x.2.2} : Finset (Fin n)) = 4
    let g : (Fin n × Fin n) × (Fin n × Fin n) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun x ↦ ((f x.1.1, f x.1.2), (f x.2.1, f x.2.2))
    have hU4_sub : U4 ⊆ Q.image g := by
      rintro ⟨⟨a, b⟩, c, d⟩ hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hsum, hcard4⟩
      rcases Finset.mem_product.mp hmem with ⟨hab, hcd⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩; rcases Finset.mem_product.mp hcd with ⟨hc, hd⟩
      rcases Finset.mem_image.mp ha with ⟨a', ha'C, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb'C, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c', hc'C, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨d', hd'C, rfl⟩
      dsimp only at hsum hcard4
      refine Finset.mem_image.mpr ⟨((a', b'), c', d'), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha'C, hb'C⟩,
          Finset.mem_product.mpr ⟨hc'C, hd'C⟩⟩
      · dsimp only [f] at hsum ⊢; omega
      · have himg : ({a', b', c', d'} : Finset (Fin n)).image f =
            ({f a', f b', f c', f d'} : Finset ℕ) := by
          ext y; simp [Finset.mem_insert, Finset.mem_singleton]
        rw [← Finset.card_image_of_injective _ hf_inj, himg]; exact hcard4
    exact ((Finset.card_le_card hU4_sub).trans Finset.card_image_le).trans
      card_four_tuples_mem_edge_le
  have hE_bound : E[A] ≤ 4 * #C ^ 2 + 256 * #(sidonQuadSubHypergraph n C).edges := by
    have h1 := (Finset.card_le_card hE_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le T2 (T3 ∪ (T4 ∪ U4))
    have h3 := Finset.card_union_le T3 (T4 ∪ U4); have h4 := Finset.card_union_le T4 U4
    have ht1 : #T1 ≤ #C ^ 2 := hA_card ▸ card_filter_four_le_of_eq A
    have ht2 : #T2 ≤ #C ^ 2 := hA_card ▸ card_filter_four_le_of_swap A
    have ht3 : #T3 ≤ #C ^ 2 := hA_card ▸ card_filter_diag_left_le A
    have ht4 : #T4 ≤ #C ^ 2 := hA_card ▸ card_filter_diag_right_le A
    rw [Finset.addEnergy_eq_card_filter]; omega
  have hCS_real : (#C : ℝ) ^ 4 ≤
      2 * (n : ℝ) * (4 * (#C : ℝ) ^ 2 + 256 * (#(sidonQuadSubHypergraph n C).edges : ℝ)) := by
    exact_mod_cast hCS'.trans (Nat.mul_le_mul_left (2 * n) hE_bound)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h16n : 16 * (n : ℝ) ≤ (#C : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt n) hC 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; nlinarith
  have hquad_cancel : 8 * (n : ℝ) * (#C : ℝ) ^ 2 ≤ (#C : ℝ) ^ 4 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right h16n (by positivity : 0 ≤ (#C : ℝ) ^ 2 / 2); nlinarith
  have hfinal : (#C : ℝ) ^ 4 / 2 ≤ 512 * (n : ℝ) * (#(sidonQuadSubHypergraph n C).edges : ℝ) := by
    nlinarith
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Upper bound on the unscaled codegree functional of `Nat.sidonQuadSubHypergraph n C` whenever
`1 ≤ n`, `4 * √n ≤ #C`, and `0 < τ`. -/
theorem unscaledCodegreeFunctional_sidonQuadSubHypergraph_le {n : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n)} (hC : 4 * Real.sqrt n ≤ (#C : ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    (sidonQuadSubHypergraph n C).unscaledCodegreeFunctional τ ≤
      3072 * (n : ℝ) / ((#C : ℝ) ^ 2 * τ) +
        3072 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 2) +
        1024 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 3) := by
  have hfour := (sidonQuadSubHypergraph n C).unscaledCodegreeFunctional_four_le hτ.le
  rw [Fintype.card_coe] at hfour
  have hE := card_edges_sidonQuadSubHypergraph_ge hn hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC_pos : (0 : ℝ) < (#C : ℝ) := lt_of_lt_of_le (by positivity) hC
  have hE_pos : (0 : ℝ) < (#(sidonQuadSubHypergraph n C).edges : ℝ) :=
    lt_of_lt_of_le (by positivity) hE
  have hinv : (#C : ℝ) / (#(sidonQuadSubHypergraph n C).edges : ℝ) ≤
      1024 * (n : ℝ) / (#C : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hE_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1024 * (n : ℝ))
    have h2 : 1024 * (n : ℝ) * ((#C : ℝ) ^ 4 / (1024 * (n : ℝ))) = (#C : ℝ) ^ 4 := by
      field_simp [hn_pos.ne']
    nlinarith
  have hd2 : ((sidonQuadSubHypergraph n C).maxCodegree 2 : ℝ) ≤ 3 * (#C : ℝ) := by
    exact_mod_cast maxCodegree_two_sidonQuadSubHypergraph_le n C
  have hd3 : ((sidonQuadSubHypergraph n C).maxCodegree 3 : ℝ) ≤ 3 := by
    exact_mod_cast maxCodegree_three_sidonQuadSubHypergraph_le n C
  have hd4 : ((sidonQuadSubHypergraph n C).maxCodegree 4 : ℝ) ≤ 1 := by
    exact_mod_cast maxCodegree_four_sidonQuadSubHypergraph_le n C
  have hsum_le : ((sidonQuadSubHypergraph n C).maxCodegree 2 : ℝ) / τ +
      ((sidonQuadSubHypergraph n C).maxCodegree 3 : ℝ) / τ ^ 2 +
      ((sidonQuadSubHypergraph n C).maxCodegree 4 : ℝ) / τ ^ 3 ≤
      3 * (#C : ℝ) / τ + 3 / τ ^ 2 + 1 / τ ^ 3 := by gcongr
  have hprod := mul_le_mul hinv hsum_le (by positivity) (by positivity)
  have hfinal := hfour.trans hprod
  have hEq : (1024 * (n : ℝ) / (#C : ℝ) ^ 3) * (3 * (#C : ℝ) / τ + 3 / τ ^ 2 + 1 / τ ^ 3) =
      3072 * (n : ℝ) / ((#C : ℝ) ^ 2 * τ) + 3072 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 2) +
        1024 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 3) := by
    field_simp [hC_pos.ne', hτ.ne']; ring
  linarith

end EnergyLowerBound

section Witnesses

/-- Concrete hyperedge witness on `Fin 5`: `{0, 1, 3, 4}` belongs to
`(Nat.sidonQuadHypergraph 5).edges` (since `0 + 4 = 1 + 3`). -/
theorem sidonQuadHypergraph_five_edge_witness :
    ({0, 1, 3, 4} : Finset (Fin 5)) ∈ (sidonQuadHypergraph 5).edges := by
  rw [mem_sidonQuadHypergraph_edges_iff]; exact ⟨by decide, 0, 4, 1, 3, by decide, by decide⟩

/-- Concrete strong-independence witness on `Fin 5`: `{0, 1, 3}` (corresponding to `{1, 2, 4}`)
is weakly independent in `Nat.sidonQuadHypergraph 5`. -/
theorem sidonQuadHypergraph_five_weakIndep_witness :
    (sidonQuadHypergraph 5).IsWeakIndep ({0, 1, 3} : Finset (Fin 5)) := by
  apply isWeakIndep_sidonQuadHypergraph_of_isAddSidon
  have himg : (({0, 1, 3} : Finset (Fin 5)).image fun i : Fin 5 ↦ (i : ℕ) + 1) =
      ({1, 2, 4} : Finset ℕ) := by decide
  rw [himg]; intro a ha b hb c hc d hd hsum
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> omega

end Witnesses

end Nat
