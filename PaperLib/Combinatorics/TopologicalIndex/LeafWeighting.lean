/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.TreeSwitch

import Mathlib.Tactic.Linarith

/-!
# Leaf Weightings, Antitone Pair Matching, and Star Leaf-Neighbor Counts

Reusable infrastructure (under standard Lean axioms) supporting Wang's (2014) alternating greedy
tree minimization on finite simple trees:

1. **Multiset pair-matching and subset selection**: `List.getLast_le_of_pairwise`,
   `Multiset.pair_eq_of_antitone`, `Finset.exists_subset_map_eq_take`, and
   `Multiset.eq_take_drop_of_add_eq_of_le`.
2. **Leaf weightings and canonical antitone assignment**: `SimpleGraph.LeafWeighting`,
   `SimpleGraph.leafNeighborDeg`, `SimpleGraph.leafNeighborDeg_eq_of_adj`, and
   `SimpleGraph.exists_canonicalLeafWeights`.
3. **Tree-degree and star leaf-neighbor degree helpers**: `SimpleGraph.two_le_degree_of_adj_leaf`,
   `SimpleGraph.not_adj_internal_of_adj_root`, `SimpleGraph.internalNodes_map_degree`,
   `SimpleGraph.exists_degree_eq_getLast`, `SimpleGraph.internal_erase_map_degree`,
   `SimpleGraph.star_edgeWeightSum_decomp`, `SimpleGraph.star_leafNeighborDeg_count`, and
   `SimpleGraph.leafNeighborDeg_treeSwitch`.

## Main declarations

- `List.getLast_le_of_pairwise`, `Multiset.pair_eq_of_antitone`,
  `Finset.exists_subset_map_eq_take`, `Multiset.eq_take_drop_of_add_eq_of_le`.
- `SimpleGraph.LeafWeighting`, `SimpleGraph.leafWeighting_def`,
  `SimpleGraph.leafNeighborDeg`, `SimpleGraph.leafNeighborDeg_def`,
  `SimpleGraph.leafNeighborDeg_eq_of_adj`, `SimpleGraph.exists_canonicalLeafWeights`.
- `SimpleGraph.two_le_degree_of_adj_leaf`, `SimpleGraph.not_adj_internal_of_adj_root`,
  `SimpleGraph.internalNodes_map_degree`, `SimpleGraph.exists_degree_eq_getLast`,
  `SimpleGraph.internal_erase_map_degree`, `SimpleGraph.star_edgeWeightSum_decomp`,
  `SimpleGraph.star_leafNeighborDeg_count`, `SimpleGraph.leafNeighborDeg_treeSwitch`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Multiset Pair-Matching and Subset Selection Helpers -/

section MultisetHelpers

/-- In a nonincreasing list `l`, the last element bounds every element from below. -/
theorem List.getLast_le_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hne : l ≠ []) {x : ℕ}
    (hx : x ∈ l) : l.getLast hne ≤ x := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, s⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; simp
    · have ht_ne : b :: s ≠ [] := List.cons_ne_nil b s
      have hlast : (a :: b :: s).getLast hne = (b :: s).getLast ht_ne := rfl
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (List.pairwise_cons.mp hl).1 _ (List.getLast_mem ht_ne)
      · exact ih (List.pairwise_cons.mp hl).2 ht_ne hx'

namespace Multiset

private def pairLexRel (p q : ℕ × ℕ) : Prop :=
  q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private lemma list_eq_of_map_fst_snd {L₁ L₂ : List (ℕ × ℕ)}
    (hf : L₁.map Prod.fst = L₂.map Prod.fst) (hs : L₁.map Prod.snd = L₂.map Prod.snd) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons a t₁ ih =>
    cases L₂ with
    | nil => simp at hf
    | cons b t₂ =>
      simp only [List.map_cons, List.cons.injEq] at hf hs
      exact congrArg₂ List.cons (Prod.ext hf.1 hs.1) (ih hf.2 hs.2)

private lemma list_snd_pairwise_of_lex {L : List (ℕ × ℕ)}
    (hP : L.Pairwise pairLexRel)
    (hant : ∀ p ∈ L, ∀ q ∈ L, p.1 < q.1 → q.2 ≤ p.2) :
    (L.map Prod.snd).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.pairwise_cons]
    have ha := List.pairwise_cons.mp hP
    refine ⟨fun x hx ↦ ?_, ih ha.2 fun p hp q hq ↦
      hant p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq)⟩
    obtain ⟨q, hqt, rfl⟩ := List.mem_map.mp hx
    rcases ha.1 q hqt with h1 | ⟨_, h2⟩
    · exact hant q (List.mem_cons_of_mem a hqt) a (List.mem_cons_self ..) h1
    · exact h2

/-- Two multisets of pairs in `ℕ × ℕ` with identical `fst` and `snd` projections and antitone
pairing (`p.1 < q.1 → q.2 ≤ p.2`) are equal. -/
theorem pair_eq_of_antitone {M₁ M₂ : Multiset (ℕ × ℕ)}
    (hfst : M₁.map Prod.fst = M₂.map Prod.fst)
    (hsnd : M₁.map Prod.snd = M₂.map Prod.snd)
    (hant₁ : ∀ p ∈ M₁, ∀ q ∈ M₁, p.1 < q.1 → q.2 ≤ p.2)
    (hant₂ : ∀ p ∈ M₂, ∀ q ∈ M₂, p.1 < q.1 → q.2 ≤ p.2) :
    M₁ = M₂ := by
  let _ : DecidableRel pairLexRel := fun p q ↦
    inferInstanceAs (Decidable (q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))
  have htr : IsTrans (ℕ × ℕ) pairLexRel := ⟨fun p q r hpq hqr ↦ by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩⟩
  have han : Std.Antisymm pairLexRel := ⟨fun p q hpq hqp ↦ by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
    · exact (Nat.lt_asymm h1 h3).elim
    · rw [h3] at h1; exact (lt_irrefl _ h1).elim
    · rw [h1] at h3; exact (lt_irrefl _ h3).elim
    · exact Prod.ext h1 (le_antisymm h2 h4)⟩
  have hto : Std.Total pairLexRel := ⟨fun p q ↦ by
    rcases Nat.lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases le_total p.2 q.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inl h1)⟩
  let L₁ : List (ℕ × ℕ) := @Multiset.sort (ℕ × ℕ) M₁ pairLexRel _ htr han hto
  let L₂ : List (ℕ × ℕ) := @Multiset.sort (ℕ × ℕ) M₂ pairLexRel _ htr han hto
  have hS₁ : (↑L₁ : Multiset (ℕ × ℕ)) = M₁ :=
    @Multiset.sort_eq (ℕ × ℕ) M₁ pairLexRel _ htr han hto
  have hS₂ : (↑L₂ : Multiset (ℕ × ℕ)) = M₂ :=
    @Multiset.sort_eq (ℕ × ℕ) M₂ pairLexRel _ htr han hto
  have hP₁ : L₁.Pairwise pairLexRel :=
    @Multiset.pairwise_sort (ℕ × ℕ) M₁ pairLexRel _ htr han hto
  have hP₂ : L₂.Pairwise pairLexRel :=
    @Multiset.pairwise_sort (ℕ × ℕ) M₂ pairLexRel _ htr han hto
  have hfst_L : L₁.map Prod.fst = L₂.map Prod.fst := by
    have hperm : (L₁.map Prod.fst).Perm (L₂.map Prod.fst) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, hS₁, hS₂, hfst]
    have hP1 : (L₁.map Prod.fst).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]; exact hP₁.imp fun h ↦ by rcases h with h1 | ⟨h1, _⟩ <;> omega
    have hP2 : (L₂.map Prod.fst).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]; exact hP₂.imp fun h ↦ by rcases h with h1 | ⟨h1, _⟩ <;> omega
    exact hperm.eq_of_pairwise' hP1 hP2
  have hsnd_L : L₁.map Prod.snd = L₂.map Prod.snd := by
    have hperm : (L₁.map Prod.snd).Perm (L₂.map Prod.snd) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, hS₁, hS₂, hsnd]
    have hP1 : (L₁.map Prod.snd).Pairwise (· ≤ ·) :=
      list_snd_pairwise_of_lex hP₁ fun p hp q hq ↦
        hant₁ p (hS₁ ▸ Multiset.mem_coe.mpr hp) q (hS₁ ▸ Multiset.mem_coe.mpr hq)
    have hP2 : (L₂.map Prod.snd).Pairwise (· ≤ ·) :=
      list_snd_pairwise_of_lex hP₂ fun p hp q hq ↦
        hant₂ p (hS₂ ▸ Multiset.mem_coe.mpr hp) q (hS₂ ▸ Multiset.mem_coe.mpr hq)
    exact hperm.eq_of_pairwise' hP1 hP2
  rw [← hS₁, ← hS₂, list_eq_of_map_fst_snd hfst_L hsnd_L]

/-- If two multisets `s₁ + s₂` partition a nondecreasing list `l` with `s₁ ≤ s₂` pointwise, then
`s₁ = l.take s₁.card` and `s₂ = l.drop s₁.card`. -/
theorem eq_take_drop_of_add_eq_of_le {s₁ s₂ : Multiset ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hadd : s₁ + s₂ = ↑l)
    (hle : ∀ a ∈ s₁, ∀ b ∈ s₂, a ≤ b) :
    s₁ = ↑(l.take s₁.card) ∧ s₂ = ↑(l.drop s₁.card) := by
  let L₁ : List ℕ := s₁.sort (· ≤ ·)
  let L₂ : List ℕ := s₂.sort (· ≤ ·)
  have hS₁ : (↑L₁ : Multiset ℕ) = s₁ := Multiset.sort_eq s₁ (· ≤ ·)
  have hS₂ : (↑L₂ : Multiset ℕ) = s₂ := Multiset.sort_eq s₂ (· ≤ ·)
  have hlen₁ : L₁.length = s₁.card := by rw [← Multiset.coe_card, hS₁]
  have hP : (L₁ ++ L₂).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨Multiset.pairwise_sort s₁ (· ≤ ·),
      Multiset.pairwise_sort s₂ (· ≤ ·), fun a ha b hb ↦
        hle a (hS₁ ▸ Multiset.mem_coe.mpr ha) b (hS₂ ▸ Multiset.mem_coe.mpr hb)⟩
  have hperm : (L₁ ++ L₂).Perm l := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, hS₁, hS₂, hadd]
  have heq : L₁ ++ L₂ = l := hperm.eq_of_pairwise' hP hl
  refine ⟨?_, ?_⟩
  · rw [← heq, ← hlen₁, List.take_left, hS₁]
  · rw [← heq, ← hlen₁, List.drop_left, hS₂]

end Multiset

/-- Given a nonincreasing list `l` and a finset `s` whose image under `g : α → ℕ` has multiset
`l`, any prefix length `k ≤ l.length` yields a `k`-element subset `K ⊆ s` realizing `l.take k`
whose complement `s \ K` realizes `l.drop k` and satisfies `g y ≤ g x` for `x ∈ K`, `y ∈ s \ K`. -/
theorem Finset.exists_subset_map_eq_take {α : Type*} [DecidableEq α] (g : α → ℕ) :
    ∀ (l : List ℕ) (s : Finset α) (k : ℕ),
      l.Pairwise (· ≥ ·) → s.val.map g = ↑l → k ≤ l.length →
      ∃ K ⊆ s, K.card = k ∧ K.val.map g = ↑(l.take k) ∧
        (s \ K).val.map g = ↑(l.drop k) ∧ ∀ x ∈ K, ∀ y ∈ s \ K, g y ≤ g x
  | [], s, k, _, hs, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have hs0 : s = ∅ := Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp hs)
    subst hs0; exact ⟨∅, Finset.Subset.refl _, rfl, rfl, rfl, fun _ hx ↦ by simp at hx⟩
  | a :: t, s, 0, _, hs, _ => by
    refine ⟨∅, Finset.empty_subset _, rfl, rfl, ?_, fun _ hx ↦ by simp at hx⟩
    simpa using hs
  | a :: t, s, k + 1, hpair, hs, hk => by
    have ha_mem : a ∈ s.val.map g := by
      rw [hs]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..)
    obtain ⟨x₀, hx₀, hx₀g⟩ := Multiset.mem_map.mp ha_mem
    have hx₀s : x₀ ∈ s := hx₀
    have hpair_t := (List.pairwise_cons.mp hpair).2
    have hbound_a := (List.pairwise_cons.mp hpair).1
    have hs'_map : (s.erase x₀).val.map g = ↑t := by
      have hcons : g x₀ ::ₘ (s.erase x₀).val.map g = a ::ₘ ↑t := by
        rw [← Multiset.map_cons g, Finset.erase_val, Multiset.cons_erase hx₀]; exact hs
      rw [hx₀g, ← Multiset.singleton_add, ← Multiset.singleton_add a] at hcons
      exact add_left_cancel hcons
    obtain ⟨K', hK'sub, hK'card, hK'map, hK'diff, hK'le⟩ :=
      Finset.exists_subset_map_eq_take g t (s.erase x₀) k hpair_t hs'_map (by simpa using hk)
    have hx₀_not : x₀ ∉ K' := fun hx ↦ (Finset.mem_erase.mp (hK'sub hx)).1 rfl
    have hdiff_eq : s \ insert x₀ K' = (s.erase x₀) \ K' := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    refine ⟨insert x₀ K',
      Finset.insert_subset_iff.mpr ⟨hx₀s, hK'sub.trans (Finset.erase_subset _ _)⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx₀_not, hK'card]
    · rw [Finset.insert_val_of_notMem hx₀_not, Multiset.map_cons, hx₀g, hK'map]
      rfl
    · rw [hdiff_eq]; exact hK'diff
    · intro x hx y hy
      rw [hdiff_eq] at hy
      have hy_mem : g y ∈ t := by
        have h1 : g y ∈ (s.erase x₀ \ K').val.map g := Multiset.mem_map_of_mem _ hy
        rw [hK'diff] at h1
        exact List.mem_of_mem_drop (Multiset.mem_coe.mp h1)
      rcases Finset.mem_insert.mp hx with rfl | hxK'
      · exact hx₀g.symm ▸ hbound_a _ hy_mem
      · exact hK'le x hxK' y hy

end MultisetHelpers

namespace SimpleGraph

private lemma multiset_count_map_eq_filter_card {α : Type*} (s : Finset α) (g : α → ℕ) (k : ℕ) :
    (s.val.map g).count k = (s.filter fun x ↦ g x = k).card := by
  rw [Multiset.count_map, Finset.card_def]
  exact congrArg Multiset.card
    (by rw [Finset.filter_val]; exact Multiset.filter_congr fun _ _ ↦ by simp [eq_comm])

/-! ### 2. Leaf Weightings and Canonical Antitone Leaf Assignment -/

section LeafWeighting

/-- A vertex weighting `w : V → ℕ` on `T` is a **`LeafWeighting` for `lw`** if `w` matches
`T.degree` on every internal vertex (`2 ≤ T.degree v`) and maps `T.leaves` to `lw`. -/
def LeafWeighting {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (lw : Multiset ℕ) (w : V → ℕ) : Prop :=
  (∀ v, 2 ≤ T.degree v → w v = T.degree v) ∧ T.leaves.val.map w = lw

/-- Definitional unfolding of `SimpleGraph.LeafWeighting`. -/
theorem leafWeighting_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (lw : Multiset ℕ) (w : V → ℕ) :
    LeafWeighting T lw w ↔
      (∀ v, 2 ≤ T.degree v → w v = T.degree v) ∧ T.leaves.val.map w = lw := Iff.rfl

/-- Sum of neighbor degrees of vertex `l` in `T`, equal to the unique neighbor's degree when `l` is
a leaf. -/
def leafNeighborDeg {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (l : V) : ℕ :=
  ∑ u ∈ T.neighborFinset l, T.degree u

/-- Definitional unfolding of `SimpleGraph.leafNeighborDeg`. -/
theorem leafNeighborDeg_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (l : V) : leafNeighborDeg T l = ∑ u ∈ T.neighborFinset l, T.degree u := rfl

/-- When `T.degree l = 1` and `T.Adj l u`, `leafNeighborDeg T l = T.degree u`. -/
theorem leafNeighborDeg_eq_of_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {l u : V} (hl : T.degree l = 1) (hlu : T.Adj l u) :
    leafNeighborDeg T l = T.degree u := by
  obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  have hnf : T.neighborFinset l = {u} := by
    ext y; rw [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hly ↦ (huniq y hly).trans (huniq u hlu).symm, fun hyu ↦ hyu ▸ hlu⟩
  rw [leafNeighborDeg_def, hnf, Finset.sum_singleton]

private def leafSortRel {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (L : Finset V) (e : L ≃ Fin L.card) (p q : L) : Prop :=
  leafNeighborDeg T q.1 < leafNeighborDeg T p.1 ∨
    (leafNeighborDeg T p.1 = leafNeighborDeg T q.1 ∧ e p ≤ e q)

/-- On any leaf subset `L ⊆ T.leaves` of cardinality `lw.card`, there exists a vertex weighting `w`
agreeing with `T.degree` at all internal vertices, equal to `fallback` outside `L` on degree `< 2`
vertices, mapping `L` to `lw`, and pairing larger `leafNeighborDeg` antitonically with smaller `w`
values on `L`. -/
theorem exists_canonicalLeafWeights {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (L : Finset V) (hL : L ⊆ T.leaves)
    (lw : Multiset ℕ) (hlw : L.card = lw.card) (fallback : V → ℕ) :
    ∃ w : V → ℕ,
      (∀ v, 2 ≤ T.degree v → w v = T.degree v) ∧
      (∀ v ∉ L, T.degree v < 2 → w v = fallback v) ∧
      L.val.map w = lw ∧
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, leafNeighborDeg T l₁ < leafNeighborDeg T l₂ → w l₂ ≤ w l₁ := by
  classical
  let eFin : L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let R := leafSortRel T L eFin
  let _ : DecidableRel R := fun p q ↦
    inferInstanceAs (Decidable (leafNeighborDeg T q.1 < leafNeighborDeg T p.1 ∨
      (leafNeighborDeg T p.1 = leafNeighborDeg T q.1 ∧ eFin p ≤ eFin q)))
  have htr : IsTrans L R := ⟨fun p q r hpq hqr ↦ by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩⟩
  have han : Std.Antisymm R := ⟨fun p q hpq hqp ↦ by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
    · exact (Nat.lt_asymm h1 h3).elim
    · rw [h3] at h1; exact (lt_irrefl _ h1).elim
    · rw [h1] at h3; exact (lt_irrefl _ h3).elim
    · exact eFin.injective (le_antisymm h2 h4)⟩
  have hto : Std.Total R := ⟨fun p q ↦ by
    rcases Nat.lt_trichotomy (leafNeighborDeg T p.1) (leafNeighborDeg T q.1) with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases le_total (eFin p) (eFin q) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inl h1)⟩
  let ordL : List L := @Multiset.sort L (Finset.univ : Finset L).val R _ htr han hto
  have hordS : (↑ordL : Multiset L) = (Finset.univ : Finset L).val :=
    @Multiset.sort_eq L _ R _ htr han hto
  have hordP : ordL.Pairwise R := @Multiset.pairwise_sort L _ R _ htr han hto
  have hordND : ordL.Nodup := by
    rw [← Multiset.coe_nodup, hordS]; exact Finset.univ.nodup
  have hordLen : ordL.length = L.card := by
    rw [← Multiset.coe_card, hordS, ← Finset.card_def, Finset.card_univ, Fintype.card_coe]
  let lws : List ℕ := lw.sort (· ≤ ·)
  have hlwsS : (↑lws : Multiset ℕ) = lw := Multiset.sort_eq lw (· ≤ ·)
  have hlwsP : lws.Pairwise (· ≤ ·) := Multiset.pairwise_sort lw (· ≤ ·)
  have hlwsLen : lws.length = L.card := by
    rw [← Multiset.coe_card, hlwsS, hlw]
  let g : Fin ordL.length → L := fun i ↦ ordL[i]
  have hg_bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun i j hij ↦ ?_, by
      simp [hordLen]⟩
    exact Fin.ext ((List.Nodup.getElem_inj_iff hordND).mp hij)
  let eOrd := Equiv.ofBijective g hg_bij
  let w : V → ℕ := fun v ↦
    if hv : v ∈ L then
      lws[(eOrd.symm ⟨v, hv⟩).1]'(by have := (eOrd.symm ⟨v, hv⟩).2; omega)
    else if 2 ≤ T.degree v then T.degree v else fallback v
  refine ⟨w, fun v hv2 ↦ ?_, fun v hvL hvlt ↦ ?_, ?_, fun l₁ hl₁ l₂ hl₂ hlt ↦ ?_⟩
  · have hvL : v ∉ L := fun hv ↦ by
      have := mem_leaves_iff.mp (hL hv); omega
    simp only [w, hvL, ↓reduceDIte, hv2, ↓reduceIte]
  · simp only [w, hvL, ↓reduceDIte, not_le.mpr hvlt, ↓reduceIte]
  · have hL_val : L.val = ↑(ordL.map Subtype.val) := by
      rw [← Multiset.map_coe, hordS]
      change L.val = L.attach.val.map (Function.Embedding.subtype fun x ↦ x ∈ L)
      rw [← Finset.map_val, Finset.attach_map_val]
    have heq_list : ordL.map (w ∘ Subtype.val) = lws := by
      refine List.ext_getElem (by simp [hordLen, hlwsLen]) fun i hi1 hi2 ↦ ?_
      have hi' : i < ordL.length := by simpa using hi1
      let x : L := ordL[i]
      have hsymm : (eOrd.symm x).1 = i := by
        have hx_eq : eOrd ⟨i, hi'⟩ = x := rfl
        rw [← hx_eq, eOrd.symm_apply_apply]
      have hwx : w x.1 = lws[i] := by
        simp only [w, x.2, ↓reduceDIte]
        congr 1
      simpa [x] using hwx
    rw [hL_val, ← Multiset.map_coe Subtype.val ordL, Multiset.map_map,
      Multiset.map_coe (w ∘ Subtype.val) ordL, heq_list, hlwsS]
  · let i₁ := (eOrd.symm ⟨l₁, hl₁⟩).1
    let i₂ := (eOrd.symm ⟨l₂, hl₂⟩).1
    have hi₁ : i₁ < ordL.length := (eOrd.symm ⟨l₁, hl₁⟩).2
    have hi₂ : i₂ < ordL.length := (eOrd.symm ⟨l₂, hl₂⟩).2
    have h1 : ordL[i₁] = ⟨l₁, hl₁⟩ := eOrd.apply_symm_apply ⟨l₁, hl₁⟩
    have h2 : ordL[i₂] = ⟨l₂, hl₂⟩ := eOrd.apply_symm_apply ⟨l₂, hl₂⟩
    have hi₂_lt_i₁ : i₂ < i₁ := by
      by_contra hle
      have hi₁_le_i₂ : i₁ ≤ i₂ := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hi₁_le_i₂ with heq | hlt_i
      · have heqx : (⟨l₁, hl₁⟩ : L) = ⟨l₂, hl₂⟩ := by
          rw [← h1, ← h2]
          exact congrArg (fun k : Fin ordL.length ↦ ordL[k]) (Fin.ext heq)
        have heqv : l₁ = l₂ := congrArg Subtype.val heqx
        rw [heqv] at hlt; exact (lt_irrefl _ hlt).elim
      · have hR : R (ordL[i₁]) (ordL[i₂]) := List.pairwise_iff_getElem.mp hordP i₁ i₂ hi₁ hi₂ hlt_i
        rw [h1, h2] at hR
        rcases hR with h1' | ⟨h1', _⟩
        · exact absurd h1' (not_lt_of_gt hlt)
        · exact (ne_of_lt hlt h1').elim
    have hw₁ : w l₁ = lws[i₁] := by simp [w, hl₁, i₁]
    have hw₂ : w l₂ = lws[i₂] := by simp [w, hl₂, i₂]
    rw [hw₁, hw₂]
    exact List.pairwise_iff_getElem.mp hlwsP i₂ i₁ (by omega) (by omega) hi₂_lt_i₁

end LeafWeighting

/-! ### 3. Auxiliary Tree-Degree and Leaf-Decomposition Helpers -/

section TreeHelpers

/-- In a tree on at least `3` vertices, the unique neighbor `u` of any leaf `l` has degree at
least `2`. -/
theorem two_le_degree_of_adj_leaf {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {l u : V}
    (hl : T.degree l = 1) (hlu : T.Adj l u) : 2 ≤ T.degree u := by
  classical
  have hu1 := hT.one_le_degree (by omega) u
  by_contra hlt
  have hu_deg : T.degree u = 1 := by omega
  obtain ⟨_, _, huniq_l⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  obtain ⟨_, _, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg
  have hcomp : ∀ z : V, z = l ∨ z = u := fun z ↦ by
    by_cases hzl : z = l
    · exact Or.inl hzl
    · by_cases hzu : z = u
      · exact Or.inr hzu
      · exfalso
        let p := hT.uniquePath l z
        have hp_ne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hzl)
        have hsnd : p.snd = u := (huniq_l p.snd (p.adj_snd hp_ne)).trans (huniq_l u hlu).symm
        have hp_tail_ne : ¬p.tail.Nil := Walk.not_nil_of_ne (by rw [hsnd]; exact Ne.symm hzu)
        have htsnd : p.tail.snd = l :=
          (huniq_u p.tail.snd (by rw [← hsnd]; exact p.tail.adj_snd hp_tail_ne)).trans
            (huniq_u l hlu.symm).symm
        have hnodup := (hT.uniquePath_isPath l z).support_nodup
        change p.support.Nodup at hnodup
        rw [← Walk.cons_tail_eq p hp_ne, Walk.support_cons, List.nodup_cons] at hnodup
        have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
        rw [htsnd] at hmem
        exact hnodup.1 hmem
  have hsub : (Finset.univ : Finset V) ⊆ {l, u} := fun z _ ↦ by
    rcases hcomp z with rfl | rfl <;> simp
  have := (Finset.card_le_card hsub).trans (Finset.card_pair hlu.ne).le
  rw [Finset.card_univ] at this
  omega

/-- Distinct neighbors `x ≠ y` of a common vertex `r` in a tree `T` cannot be adjacent. -/
theorem not_adj_internal_of_adj_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x y : V} (hrx : T.Adj r x) (hry : T.Adj r y) (hxy : x ≠ y) : ¬T.Adj x y := fun hadj ↦ by
  have h1 : hT.IsChild r r x := ⟨hrx, hT.isAncestor_root r x⟩
  have h2 : hT.IsChild r r y := ⟨hry, hT.isAncestor_root r y⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hp
  · exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hxy) hc.isAncestor
      (hT.self_mem_sector r y)
  · exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hxy)
      (hT.self_mem_sector r x) hp.isAncestor

/-- For a finite tree with `2 ≤ |V|`, `T.internalNodes.val.map T.degree = ↑d` whenever
`T.HasInternalDegSeq d`. -/
theorem internalNodes_map_degree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hdT : T.HasInternalDegSeq d) :
    T.internalNodes.val.map (fun v ↦ T.degree v) = Multiset.ofList d := by
  have hfilt : T.internalNodes = Finset.univ.filter fun v ↦ 2 ≤ T.degree v := by
    ext v; simp [hT.mem_internalNodes_iff_two_le_degree hcard]
  rw [hfilt]; exact hdT

/-- Any finite tree with nonempty internal degree sequence `d` has an internal vertex of degree
`d.getLast hdne`. -/
theorem exists_degree_eq_getLast {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hdne : d ≠ []) (hdT : T.HasInternalDegSeq d) :
    ∃ r ∈ T.internalNodes, T.degree r = d.getLast hdne := by
  have hm : d.getLast hdne ∈ T.internalNodes.val.map (fun v ↦ T.degree v) := by
    rw [internalNodes_map_degree hT hcard hdT]
    exact Multiset.mem_coe.mpr (List.getLast_mem hdne)
  exact Multiset.mem_map.mp hm

/-- Removing a vertex `r ∈ T.internalNodes` of degree `d.getLast hdne` leaves remaining internal
degrees `Multiset.ofList d.dropLast`. -/
theorem internal_erase_map_degree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    {d : List ℕ} (hdne : d ≠ []) (hdT : T.HasInternalDegSeq d)
    {r : V} (hr : r ∈ T.internalNodes) (hrdeg : T.degree r = d.getLast hdne) :
    (T.internalNodes.erase r).val.map (fun v ↦ T.degree v) = Multiset.ofList d.dropLast := by
  have hcons : T.degree r ::ₘ (T.internalNodes.erase r).val.map (fun v ↦ T.degree v) =
      d.getLast hdne ::ₘ Multiset.ofList d.dropLast := by
    rw [← Multiset.map_cons (fun v ↦ T.degree v), Finset.erase_val, Multiset.cons_erase hr,
      internalNodes_map_degree hT hcard hdT]
    conv_lhs => rw [← List.dropLast_append_getLast hdne]
    rw [← Multiset.coe_add, add_comm, ← Multiset.singleton_add]
    rfl
  rw [hrdeg, ← Multiset.singleton_add, ← Multiset.singleton_add (d.getLast hdne)] at hcons
  exact add_left_cancel hcons

/-- In a two-level star-centered tree rooted at `r` (every other internal node adjacent to `r`),
the weighted edge sum splits into internal edges out of `r` and leaf edges evaluated at
`(leafNeighborDeg T l, w l)`. -/
theorem star_edgeWeightSum_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r : V} (hr : r ∈ T.internalNodes)
    (hadj : ∀ x ∈ T.internalNodes.erase r, T.Adj r x)
    (w : V → ℕ) (hw : ∀ v, 2 ≤ T.degree v → w v = T.degree v)
    (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf _ _) =
      ∑ x ∈ T.internalNodes.erase r, f (T.degree r) (T.degree x) +
        ∑ l ∈ T.leaves, f (leafNeighborDeg T l) (w l) := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ f (w a) (w b), fun _ _ ↦ hf _ _⟩
  have hr2 : 2 ≤ T.degree r := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
  have hsplit := Finset.sum_filter_add_sum_filter_not T.edgeFinset
    (fun e ↦ ∃ l ∈ T.leaves, l ∈ e) g
  have hleaf_sum :
      ∑ e ∈ T.edgeFinset.filter (fun e ↦ ∃ l ∈ T.leaves, l ∈ e), g e =
        ∑ l ∈ T.leaves, f (leafNeighborDeg T l) (w l) := by
    refine (Finset.sum_bij (fun l hl ↦ s(l, Classical.choose ((T.degree_pos_iff_exists_adj l).mp
        (by rw [mem_leaves_iff.mp hl]; exact zero_lt_one)))) (fun l hl ↦ ?_)
      (fun l₁ hl₁ l₂ hl₂ h ↦ ?_) (fun e he ↦ ?_) (fun l hl ↦ ?_)).symm
    · have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl
      have hadj_l : T.Adj l (Classical.choose ((T.degree_pos_iff_exists_adj l).mp
          (by rw [hl_deg]; exact zero_lt_one))) :=
        Classical.choose_spec
          ((T.degree_pos_iff_exists_adj l).mp (by rw [hl_deg]; exact zero_lt_one))
      exact Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr hadj_l, l, hl, Sym2.mem_mk_left _ _⟩
    · have hl₁_deg : T.degree l₁ = 1 := mem_leaves_iff.mp hl₁
      let u₂ := Classical.choose ((T.degree_pos_iff_exists_adj l₂).mp
        (by rw [mem_leaves_iff.mp hl₂]; exact zero_lt_one))
      have hu₂_adj : T.Adj l₂ u₂ := Classical.choose_spec
        ((T.degree_pos_iff_exists_adj l₂).mp (by rw [mem_leaves_iff.mp hl₂]; exact zero_lt_one))
      have hu₂_deg : 2 ≤ T.degree u₂ :=
        two_le_degree_of_adj_leaf hT hcard (mem_leaves_iff.mp hl₂) hu₂_adj
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨h1, _⟩
      · rfl
      · exfalso; change l₁ = u₂ at h1; rw [h1] at hl₁_deg; omega
    · rcases Finset.mem_filter.mp he with ⟨heE, l, hl, hle⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : T.Adj a b := T.mem_edgeFinset.mp heE
      have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl
      let u := Classical.choose ((T.degree_pos_iff_exists_adj l).mp
        (by rw [hl_deg]; exact zero_lt_one))
      have hu_adj : T.Adj l u := Classical.choose_spec
        ((T.degree_pos_iff_exists_adj l).mp (by rw [hl_deg]; exact zero_lt_one))
      obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl_deg
      refine ⟨l, hl, ?_⟩
      rcases Sym2.mem_iff.mp hle with rfl | rfl
      · have h1 : Classical.choose ((T.degree_pos_iff_exists_adj l).mp
            (by rw [hl_deg]; exact zero_lt_one)) = b :=
          (huniq u hu_adj).trans (huniq b hab).symm
        rw [h1]
      · have h1 : Classical.choose ((T.degree_pos_iff_exists_adj l).mp
            (by rw [hl_deg]; exact zero_lt_one)) = a :=
          (huniq u hu_adj).trans (huniq a hab.symm).symm
        rw [h1, Sym2.eq_swap]
    · have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl
      let u := Classical.choose ((T.degree_pos_iff_exists_adj l).mp
        (by rw [hl_deg]; exact zero_lt_one))
      have hu_adj : T.Adj l u := Classical.choose_spec
        ((T.degree_pos_iff_exists_adj l).mp (by rw [hl_deg]; exact zero_lt_one))
      have hu_deg : 2 ≤ T.degree u := two_le_degree_of_adj_leaf hT hcard hl_deg hu_adj
      change f (leafNeighborDeg T l) (w l) = f (w l) (w u)
      rw [leafNeighborDeg_eq_of_adj hl_deg hu_adj, hw u hu_deg, hf]
  have hint_sum :
      ∑ e ∈ T.edgeFinset.filter (fun e ↦ ¬∃ l ∈ T.leaves, l ∈ e), g e =
        ∑ x ∈ T.internalNodes.erase r, f (T.degree r) (T.degree x) := by
    refine (Finset.sum_bij (fun x _ ↦ s(r, x)) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun e he ↦ ?_) (fun x hx ↦ ?_)).symm
    · refine Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr (hadj x hx), fun ⟨l, hl, hle⟩ ↦ ?_⟩
      have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl
      rcases Sym2.mem_iff.mp hle with rfl | rfl
      · omega
      · have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase hx)
        omega
    · have hne₁ : r ≠ x₁ := (Finset.mem_erase.mp hx₁).1.symm
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact h'
      · exact (hne₁ h'.symm).elim
    · rcases Finset.mem_filter.mp he with ⟨heE, hnol⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : T.Adj a b := T.mem_edgeFinset.mp heE
      have ha_int : a ∈ T.internalNodes := by
        by_contra hnot
        have hal : a ∈ T.leaves := by
          have := hT.one_le_degree (by omega) a
          rw [mem_internalNodes_iff] at hnot; rw [mem_leaves_iff]; omega
        exact hnol ⟨a, hal, Sym2.mem_mk_left _ _⟩
      have hb_int : b ∈ T.internalNodes := by
        by_contra hnot
        have hbl : b ∈ T.leaves := by
          have := hT.one_le_degree (by omega) b
          rw [mem_internalNodes_iff] at hnot; rw [mem_leaves_iff]; omega
        exact hnol ⟨b, hbl, Sym2.mem_mk_right _ _⟩
      by_cases har : a = r
      · subst har; exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne', hb_int⟩, rfl⟩
      · by_cases hbr : b = r
        · subst hbr; exact ⟨a, Finset.mem_erase.mpr ⟨hab.ne, ha_int⟩, Sym2.eq_swap⟩
        · exact (not_adj_internal_of_adj_root hT (hadj a (Finset.mem_erase.mpr ⟨har, ha_int⟩))
            (hadj b (Finset.mem_erase.mpr ⟨hbr, hb_int⟩)) hab.ne hab).elim
    · have hx2 : 2 ≤ T.degree x :=
        (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp (Finset.mem_of_mem_erase hx)
      change f (T.degree r) (T.degree x) = f (w r) (w x)
      rw [hw r hr2, hw x hx2]
  rw [edgeWeightSum_def, ← hsplit, add_comm, hleaf_sum, hint_sum]

/-- Exact multiplicity count of `leafNeighborDeg T l = k` across all leaves `l` of a two-level
star-centered tree rooted at `r`. -/
theorem star_leafNeighborDeg_count {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r : V} (hr : r ∈ T.internalNodes) (hadj : ∀ x ∈ T.internalNodes.erase r, T.Adj r x)
    (k : ℕ) :
    (T.leaves.val.map (leafNeighborDeg T)).count k =
      (if T.degree r = k then T.degree r - (T.internalNodes.erase r).card else 0) +
        ((T.internalNodes.erase r).filter fun x ↦ T.degree x = k).card * (k - 1) := by
  classical
  have hl_map : ∀ l ∈ T.leaves, ∃! u ∈ T.internalNodes, T.Adj l u := fun l hl ↦ by
    have hl_deg : T.degree l = 1 := mem_leaves_iff.mp hl
    obtain ⟨u, hlu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl_deg
    refine ⟨u, ⟨(hT.mem_internalNodes_iff_two_le_degree (by omega)).mpr
      (two_le_degree_of_adj_leaf hT hcard hl_deg hlu), hlu⟩, fun v ⟨_, hlv⟩ ↦ huniq v hlv⟩
  rw [multiset_count_map_eq_filter_card]
  let fiber : V → Finset V := fun u ↦ T.neighborFinset u ∩ T.leaves
  have hpart : T.leaves.filter (fun l ↦ leafNeighborDeg T l = k) =
      (T.internalNodes.filter fun u ↦ T.degree u = k).biUnion fiber := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter, mem_neighborFinset, fiber]
    constructor
    · rintro ⟨hl, hdeg_l⟩
      obtain ⟨u, ⟨hu_int, hlu⟩, _⟩ := hl_map l hl
      rw [leafNeighborDeg_eq_of_adj (mem_leaves_iff.mp hl) hlu] at hdeg_l
      exact ⟨u, ⟨hu_int, hdeg_l⟩, hlu.symm, hl⟩
    · rintro ⟨u, ⟨_, rfl⟩, hul, hl⟩
      rw [leafNeighborDeg_eq_of_adj (mem_leaves_iff.mp hl) hul.symm]
      exact ⟨hl, rfl⟩
  have hdisj : Set.PairwiseDisjoint (T.internalNodes.filter fun u ↦ T.degree u = k) fiber := by
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_inter, mem_neighborFinset] at hl₁ hl₂
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hl₁.2)
    exact hne ((huniq u₁ hl₁.1.symm).trans (huniq u₂ hl₂.1.symm).symm)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfiber_r : (fiber r).card = T.degree r - (T.internalNodes.erase r).card := by
    have hsub : T.internalNodes.erase r ⊆ T.neighborFinset r := fun x hx ↦
      (mem_neighborFinset T r x).mpr (hadj x hx)
    have hset : T.neighborFinset r \ T.internalNodes.erase r = fiber r := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, Finset.mem_inter,
        mem_leaves_iff, fiber]
      refine ⟨fun ⟨hrz, hnot⟩ ↦ ⟨hrz, ?_⟩, fun ⟨hrz, hzl⟩ ↦ ⟨hrz, fun ⟨_, hzint⟩ ↦ ?_⟩⟩
      · have h1 := hT.one_le_degree (by omega) z
        by_contra hne1
        exact hnot ⟨hrz.ne', mem_internalNodes_iff.mpr hne1⟩
      · exact (mem_internalNodes_iff.mp hzint) hzl
    rw [← hset, Finset.card_sdiff_of_subset hsub, T.card_neighborFinset_eq_degree]
  have hfiber_x : ∀ x ∈ T.internalNodes.erase r, (fiber x).card = T.degree x - 1 := fun x hx ↦ by
    have hset : (T.neighborFinset x).erase r = fiber x := by
      ext z
      simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_inter, mem_leaves_iff, fiber]
      refine ⟨fun ⟨hzr, hxz⟩ ↦ ⟨hxz, ?_⟩, fun ⟨hxz, hzl⟩ ↦ ⟨fun heq ↦ ?_, hxz⟩⟩
      · have h1 := hT.one_le_degree (by omega) z
        by_contra hne1
        exact not_adj_internal_of_adj_root hT (hadj x hx)
          (hadj z (Finset.mem_erase.mpr ⟨hzr, mem_internalNodes_iff.mpr hne1⟩))
          hxz.ne hxz
      · rw [heq] at hzl
        have := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
        omega
    rw [← hset, Finset.card_erase_of_mem ((mem_neighborFinset T x r).mpr (hadj x hx).symm),
      T.card_neighborFinset_eq_degree]
  have hsum_erase :
      ∑ x ∈ (T.internalNodes.filter fun u ↦ T.degree u = k).erase r, (fiber x).card =
        ((T.internalNodes.erase r).filter fun x ↦ T.degree x = k).card * (k - 1) := by
    have heq_f : (T.internalNodes.filter fun u ↦ T.degree u = k).erase r =
        (T.internalNodes.erase r).filter fun x ↦ T.degree x = k := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    rw [heq_f]
    calc ∑ x ∈ (T.internalNodes.erase r).filter (fun x ↦ T.degree x = k), (fiber x).card
        = ∑ _x ∈ (T.internalNodes.erase r).filter (fun x ↦ T.degree x = k), (k - 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rcases Finset.mem_filter.mp hx with ⟨hx_er, hxk⟩
          rw [hfiber_x x hx_er, hxk]
      _ = ((T.internalNodes.erase r).filter fun x ↦ T.degree x = k).card * (k - 1) := by
          simp [Finset.sum_const, smul_eq_mul]
  by_cases hrk : T.degree r = k
  · have hrmem : r ∈ T.internalNodes.filter (fun u ↦ T.degree u = k) :=
      Finset.mem_filter.mpr ⟨hr, hrk⟩
    rw [← Finset.add_sum_erase _ _ hrmem, hfiber_r, hsum_erase]
    simp [hrk]
  · have hrmem : r ∉ T.internalNodes.filter (fun u ↦ T.degree u = k) := fun h ↦
      hrk (Finset.mem_filter.mp h).2
    rw [← Finset.erase_eq_of_notMem hrmem, hsum_erase]
    simp [hrk]

/-- Effect of switching two leaves `(p₁, p₂, l₁, l₂)` on `leafNeighborDeg`: `l₁` and `l₂` swap
neighbor degrees `T.degree p₂` and `T.degree p₁`, while every other leaf preserves its neighbor
degree. -/
theorem leafNeighborDeg_treeSwitch {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {p₁ p₂ l₁ l₂ : V} (hs : hT.Switchable p₁ p₂ l₁ l₂)
    (hl₁ : T.degree l₁ = 1) (hl₂ : T.degree l₂ = 1) :
    let T' := T.treeSwitch p₁ p₂ l₁ l₂
    let _ : DecidableRel T'.Adj := instDecidableRelTreeSwitchAdj T p₁ p₂ l₁ l₂
    leafNeighborDeg T' l₁ = T.degree p₂ ∧ leafNeighborDeg T' l₂ = T.degree p₁ ∧
      ∀ l ∈ T.leaves, l ≠ l₁ → l ≠ l₂ → leafNeighborDeg T' l = leafNeighborDeg T l := by
  let T' := T.treeSwitch p₁ p₂ l₁ l₂
  let _ : DecidableRel T'.Adj := instDecidableRelTreeSwitchAdj T p₁ p₂ l₁ l₂
  have hdeg : ∀ z, T'.degree z = T.degree z := fun z ↦ hs.degree_treeSwitch z
  have h1 : T'.degree l₁ = 1 := by rw [hdeg, hl₁]
  have h2 : T'.degree l₂ = 1 := by rw [hdeg, hl₂]
  have ha1 : T'.Adj l₁ p₂ := (T.treeSwitch_adj p₁ p₂ l₁ l₂ l₁ p₂).mpr
    (Or.inr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hs.y_ne_u.symm⟩)))
  have ha2 : T'.Adj l₂ p₁ := (T.treeSwitch_adj p₁ p₂ l₁ l₂ l₂ p₁).mpr
    (Or.inr (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hs.x_ne_v.symm⟩)))
  refine ⟨?_, ?_, fun l hl hne1 hne2 ↦ ?_⟩
  · rw [leafNeighborDeg_eq_of_adj h1 ha1, hdeg]
  · rw [leafNeighborDeg_eq_of_adj h2 ha2, hdeg]
  · have hldeg : T.degree l = 1 := mem_leaves_iff.mp hl
    obtain ⟨u, hlu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hldeg
    have hlu' : T'.Adj l u := by
      rw [T.treeSwitch_adj]
      refine Or.inl ⟨hlu, ?_, ?_⟩
      · intro h; rcases Sym2.eq_iff.mp h with ⟨hlp, _⟩ | ⟨hll, _⟩
        · have := two_le_degree_of_adj_leaf hT hcard hl₁ hs.2.1.symm; rw [← hlp] at this; omega
        · exact hne1 hll
      · intro h; rcases Sym2.eq_iff.mp h with ⟨hlp, _⟩ | ⟨hll, _⟩
        · have := two_le_degree_of_adj_leaf hT hcard hl₂ hs.2.2.2.1.symm; rw [← hlp] at this; omega
        · exact hne2 hll
    rw [leafNeighborDeg_eq_of_adj (by rw [hdeg, hldeg]) hlu', leafNeighborDeg_eq_of_adj hldeg hlu,
      hdeg]

end TreeHelpers

end SimpleGraph
