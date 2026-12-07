/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationSmallM1

import Mathlib.Tactic.IntervalCases

/-!
# Clique-Core Hamiltonian `(x, y)`-Path Construction

Constructs a Hamiltonian `(x, y)`-path in a clique-core graph `Y ∪ Z` where `Y` is a clique with
`x ≠ y ∈ Y`, `|Z| + 2 ≤ |Y|`, each `w ∈ Y` misses at most one `z ∈ Z`, and every `z ∈ Z` has at
least `2` neighbors in `Y` not both in `{x, y}`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

variable {V : Type u}

private lemma clique_core_empty_Z [DecidableEq V] {H : SimpleGraph V}
    (Y : Finset V) (hclique : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → H.Adj a b)
    (x y : V) (hxY : x ∈ Y) (hyY : y ∈ Y) (hxy : x ≠ y) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∧ P.length + 1 = Y.card := by
  let Yint : Finset V := (Y.erase x).erase y
  let l : List V := x :: Yint.toList ++ [y]
  have hnd : l.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp [Yint, hxy]
    · refine List.nodup_append.mpr
        ⟨Finset.nodup_toList _, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      intro hEq; subst hEq; exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 rfl
  have hmemY : ∀ w ∈ l, w ∈ Y := fun w hw ↦ by
    simp only [l, List.cons_append, List.mem_cons, List.mem_append, Finset.mem_toList,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | h1 | rfl
    · exact hxY
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
    · exact hyY
  have hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro i hi
    refine hclique _ (hmemY _ (List.getElem_mem _)) _ (hmemY _ (List.getElem_mem _)) (fun h ↦ ?_)
    have hEq := congrArg Fin.val
      ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h)
    dsimp only at hEq; omega
  obtain ⟨P, hPp, hPsp, hPl⟩ := exists_isPath_of_list l (List.cons_ne_nil _ _) hnd hadj
  have hhead : l.head (List.cons_ne_nil _ _) = x := rfl
  have hlast : l.getLast (List.cons_ne_nil _ _) = y := by simp [l]
  refine ⟨P.copy hhead hlast, (Walk.isPath_copy P hhead hlast).mpr hPp, ?_, ?_⟩
  · rw [Walk.support_copy, hPsp]; ext w
    simp only [List.mem_toFinset, l, List.cons_append, List.mem_cons, List.mem_append,
      Finset.mem_toList, List.not_mem_nil, or_false, Yint, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, _, h⟩ | rfl) <;> assumption
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · by_cases hwy : w = y
        · exact Or.inr (Or.inr hwy)
        · exact Or.inr (Or.inl ⟨hwy, hwx, hw⟩)
  · rw [Walk.length_copy]
    have hY2 : 2 ≤ Y.card := by
      have := Finset.card_le_card (show ({x, y} : Finset V) ⊆ Y from fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption)
      rw [Finset.card_pair hxy] at this; exact this
    have hlen : l.length = Y.card := by
      simp only [l, List.cons_append, List.length_cons, List.length_append, Finset.length_toList,
        List.length_nil, Yint]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
        Finset.card_erase_of_mem hxY]
      omega
    omega

private lemma clique_core_mk5 [DecidableEq V] {H : SimpleGraph V}
    {Y Z : Finset V} {x y u1 u2 u3 u4 u5 : V}
    (h1 : u1 = x) (h5 : u5 = y) (hnd : [u1, u2, u3, u4, u5].Nodup)
    (h12 : H.Adj u1 u2) (h23 : H.Adj u2 u3) (h34 : H.Adj u3 u4) (h45 : H.Adj u4 u5)
    (hset : ({u1, u2, u3, u4, u5} : Finset V) = Y ∪ Z) (hcard : Y.card + Z.card = 5) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
  obtain ⟨P, hPp, hPsp, hPl⟩ := exists_isPath_of_list [u1, u2, u3, u4, u5]
    (List.cons_ne_nil _ _) hnd (fun i hi ↦ by
      simp only [List.length_cons, List.length_nil] at hi
      have hi' : i < 4 := by omega
      interval_cases i <;> assumption)
  have hhead : ([u1, u2, u3, u4, u5] : List V).head (List.cons_ne_nil _ _) = x := h1
  have hlast : ([u1, u2, u3, u4, u5] : List V).getLast (List.cons_ne_nil _ _) = y := h5
  refine ⟨P.copy hhead hlast, (Walk.isPath_copy P hhead hlast).mpr hPp, ?_, ?_⟩
  · rw [Walk.support_copy, hPsp, ← hset]
    ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  · rw [Walk.length_copy]; simp only [List.length_cons, List.length_nil] at hPl; omega

private lemma clique_core_mk6 [DecidableEq V] {H : SimpleGraph V}
    {Y Z : Finset V} {x y u1 u2 u3 u4 u5 u6 : V}
    (h1 : u1 = x) (h6 : u6 = y) (hnd : [u1, u2, u3, u4, u5, u6].Nodup)
    (h12 : H.Adj u1 u2) (h23 : H.Adj u2 u3) (h34 : H.Adj u3 u4)
    (h45 : H.Adj u4 u5) (h56 : H.Adj u5 u6)
    (hset : ({u1, u2, u3, u4, u5, u6} : Finset V) = Y ∪ Z) (hcard : Y.card + Z.card = 6) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
  obtain ⟨P, hPp, hPsp, hPl⟩ := exists_isPath_of_list [u1, u2, u3, u4, u5, u6]
    (List.cons_ne_nil _ _) hnd (fun i hi ↦ by
      simp only [List.length_cons, List.length_nil] at hi
      have hi' : i < 5 := by omega
      interval_cases i <;> assumption)
  have hhead : ([u1, u2, u3, u4, u5, u6] : List V).head (List.cons_ne_nil _ _) = x := h1
  have hlast : ([u1, u2, u3, u4, u5, u6] : List V).getLast (List.cons_ne_nil _ _) = y := h6
  refine ⟨P.copy hhead hlast, (Walk.isPath_copy P hhead hlast).mpr hPp, ?_, ?_⟩
  · rw [Walk.support_copy, hPsp, ← hset]
    ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  · rw [Walk.length_copy]; simp only [List.length_cons, List.length_nil] at hPl; omega

private lemma clique_core_m4_Z1 [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y Z : Finset V} {x a b y z : V}
    (hYm : Y.card = 4) (hYeq : Y = {x, a, b, y}) (hZeq : Z = {z})
    (hdisj : Disjoint Y Z) (hclique : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → H.Adj u v)
    (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b)
    (hZ_deg : 2 ≤ (Y.filter fun w ↦ H.Adj w z).card)
    (hZ_not_xy : ∃ w ∈ Y, w ≠ x ∧ w ≠ y ∧ H.Adj w z) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
  have hxY : x ∈ Y := hYeq ▸ by simp
  have haY : a ∈ Y := hYeq ▸ by simp
  have hbY : b ∈ Y := hYeq ▸ by simp
  have hyY : y ∈ Y := hYeq ▸ by simp
  have hzZ : z ∈ Z := hZeq ▸ Finset.mem_singleton_self _
  have hzY : z ∉ Y := Finset.disjoint_right.mp hdisj hzZ
  have hcard : Y.card + Z.card = 5 := by rw [hYm, hZeq, Finset.card_singleton]
  obtain ⟨w, hwY, hwx, hwy, hwz⟩ := hZ_not_xy
  have hpair : (H.Adj x z ∧ H.Adj a z) ∨ (H.Adj a z ∧ H.Adj b z) ∨
      (H.Adj b z ∧ H.Adj y z) ∨ (H.Adj x z ∧ H.Adj b z) ∨ (H.Adj a z ∧ H.Adj y z) := by
    have hw_ab : w = a ∨ w = b := by
      rw [hYeq] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
      rcases hwY with rfl | rfl | rfl | rfl
      · exact (hwx rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwy rfl).elim
    have hne_w : ∃ v ∈ Y.filter (fun t ↦ H.Adj t z), v ≠ w := by
      have hpos : 0 < ((Y.filter fun t ↦ H.Adj t z).erase w).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hwY, hwz⟩)]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
    obtain ⟨v, hv, hvw⟩ := hne_w
    obtain ⟨hvY, hvz⟩ := Finset.mem_filter.mp hv
    rw [hYeq] at hvY; simp only [Finset.mem_insert, Finset.mem_singleton] at hvY
    rcases hw_ab with rfl | rfl <;> rcases hvY with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hvz, hwz⟩
    · exact (hvw rfl).elim
    · exact Or.inr (Or.inl ⟨hwz, hvz⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwz, hvz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hvz, hwz⟩)))
    · exact Or.inr (Or.inl ⟨hvz, hwz⟩)
    · exact (hvw rfl).elim
    · exact Or.inr (Or.inr (Or.inl ⟨hwz, hvz⟩))
  have h5 : ({x, a, b, y, z} : Finset V) = Y ∪ Z := by
    rw [hYeq, hZeq]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hgo : ∀ (u1 u2 u3 u4 u5 : V), u1 = x → u5 = y →
      H.Adj u1 u2 → H.Adj u2 u3 → H.Adj u3 u4 → H.Adj u4 u5 →
      ({u1, u2, u3, u4, u5} : Finset V) = {x, a, b, y, z} →
      ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
    intro u1 u2 u3 u4 u5 h1 h5' h12 h23 h34 h45 hs
    have hnd : [u1, u2, u3, u4, u5].Nodup := by
      have htf : [u1, u2, u3, u4, u5].toFinset = {u1, u2, u3, u4, u5} := by
        ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
      have hc : [u1, u2, u3, u4, u5].dedup.length = [u1, u2, u3, u4, u5].length := by
        rw [← List.card_toFinset, htf, hs, h5, Finset.card_union_of_disjoint hdisj, hcard]; rfl
      have heq := (List.dedup_sublist [u1, u2, u3, u4, u5]).eq_of_length hc
      exact heq ▸ List.nodup_dedup _
    exact clique_core_mk5 h1 h5' hnd h12 h23 h34 h45 (hs.trans h5) hcard
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hgo x z a b y rfl rfl h1 h2.symm (hclique a haY b hbY hab) (hclique b hbY y hyY hby)
      (by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hgo x a z b y rfl rfl (hclique x hxY a haY hax.symm) h1 h2.symm (hclique b hbY y hyY hby)
      (by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hgo x a b z y rfl rfl (hclique x hxY a haY hax.symm) (hclique a haY b hbY hab) h1 h2.symm
      (by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hgo x z b a y rfl rfl h1 h2.symm (hclique b hbY a haY hab.symm) (hclique a haY y hyY hay)
      (by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hgo x b a z y rfl rfl (hclique x hxY b hbY hbx.symm)
      (hclique b hbY a haY hab.symm) h1 h2.symm
      (by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)

private lemma clique_core_m4_Z2 [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y Z : Finset V} {x a b y z1 z2 : V}
    (hYm : Y.card = 4) (hYeq : Y = {x, a, b, y}) (hZ2 : Z.card = 2) (hZeq : Z = {z1, z2})
    (hdisj : Disjoint Y Z) (hclique : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → H.Adj u v)
    (hmiss1 : ∀ w ∈ Y, ∀ u1 ∈ Z, ∀ u2 ∈ Z, ¬ H.Adj w u1 → ¬ H.Adj w u2 → u1 = u2)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b)
    (hz12 : z1 ≠ z2)
    (hZ_deg : ∀ z ∈ Z, 2 ≤ (Y.filter fun w ↦ H.Adj w z).card)
    (hZ_not_xy : ∀ z ∈ Z, ∃ w ∈ Y, w ≠ x ∧ w ≠ y ∧ H.Adj w z) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
  have hxY : x ∈ Y := hYeq ▸ by simp
  have haY : a ∈ Y := hYeq ▸ by simp
  have hbY : b ∈ Y := hYeq ▸ by simp
  have hyY : y ∈ Y := hYeq ▸ by simp
  have hz1Z : z1 ∈ Z := hZeq ▸ Finset.mem_insert_self _ _
  have hz2Z : z2 ∈ Z := hZeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard : Y.card + Z.card = 6 := by omega
  have hcov : ∀ w ∈ Y, H.Adj w z1 ∨ H.Adj w z2 := fun w hw ↦ by
    by_contra h; push Not at h; exact hz12 (hmiss1 w hw z1 hz1Z z2 hz2Z h.1 h.2)
  have hcx := hcov x hxY
  have hca := hcov a haY
  have hcb := hcov b hbY
  have hcy := hcov y hyY
  have hpair_of : ∀ z ∈ Z,
      (H.Adj a z ∧ H.Adj b z) ∨ (H.Adj x z ∧ H.Adj a z) ∨ (H.Adj x z ∧ H.Adj b z) ∨
      (H.Adj a z ∧ H.Adj y z) ∨ (H.Adj b z ∧ H.Adj y z) := by
    intro z hz
    have hdeg2 := hZ_deg z hz
    obtain ⟨w, hwY, hwx, hwy, hwz⟩ := hZ_not_xy z hz
    have hw_ab : w = a ∨ w = b := by
      rw [hYeq] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
      rcases hwY with rfl | rfl | rfl | rfl
      · exact (hwx rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwy rfl).elim
    have hpos : 0 < ((Y.filter fun t ↦ H.Adj t z).erase w).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hwY, hwz⟩)]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvw, hvf⟩ := Finset.mem_erase.mp hv
    obtain ⟨hvY, hvz⟩ := Finset.mem_filter.mp hvf
    rw [hYeq] at hvY; simp only [Finset.mem_insert, Finset.mem_singleton] at hvY
    rcases hw_ab with rfl | rfl <;> rcases hvY with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨hvz, hwz⟩)
    · exact (hvw rfl).elim
    · exact Or.inl ⟨hwz, hvz⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hwz, hvz⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hvz, hwz⟩))
    · exact Or.inl ⟨hvz, hwz⟩
    · exact (hvw rfl).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwz, hvz⟩)))
  have hw1_ab : H.Adj a z1 ∨ H.Adj b z1 := by
    obtain ⟨w1, hw1Y, hw1x, hw1y, hw1z1⟩ := hZ_not_xy z1 hz1Z
    rw [hYeq] at hw1Y; simp only [Finset.mem_insert, Finset.mem_singleton] at hw1Y
    rcases hw1Y with rfl | rfl | rfl | rfl
    · exact (hw1x rfl).elim
    · exact Or.inl hw1z1
    · exact Or.inr hw1z1
    · exact (hw1y rfl).elim
  have hw2_ab : H.Adj a z2 ∨ H.Adj b z2 := by
    obtain ⟨w2, hw2Y, hw2x, hw2y, hw2z2⟩ := hZ_not_xy z2 hz2Z
    rw [hYeq] at hw2Y; simp only [Finset.mem_insert, Finset.mem_singleton] at hw2Y
    rcases hw2Y with rfl | rfl | rfl | rfl
    · exact (hw2x rfl).elim
    · exact Or.inl hw2z2
    · exact Or.inr hw2z2
    · exact (hw2y rfl).elim
  have h6 : ({x, a, b, y, z1, z2} : Finset V) = Y ∪ Z := by
    rw [hYeq, hZeq]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hgo : ∀ (u1 u2 u3 u4 u5 u6 : V), u1 = x → u6 = y →
      H.Adj u1 u2 → H.Adj u2 u3 → H.Adj u3 u4 → H.Adj u4 u5 → H.Adj u5 u6 →
      ({u1, u2, u3, u4, u5, u6} : Finset V) = {x, a, b, y, z1, z2} →
      ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
    intro u1 u2 u3 u4 u5 u6 h1 h6' h12 h23 h34 h45 h56 hs
    have hnd : [u1, u2, u3, u4, u5, u6].Nodup := by
      have htf : [u1, u2, u3, u4, u5, u6].toFinset = {u1, u2, u3, u4, u5, u6} := by
        ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
      have hc : [u1, u2, u3, u4, u5, u6].dedup.length = [u1, u2, u3, u4, u5, u6].length := by
        rw [← List.card_toFinset, htf, hs, h6, Finset.card_union_of_disjoint hdisj, hcard]; rfl
      have heq := (List.dedup_sublist [u1, u2, u3, u4, u5, u6]).eq_of_length hc
      exact heq ▸ List.nodup_dedup _
    exact clique_core_mk6 h1 h6' hnd h12 h23 h34 h45 h56 (hs.trans h6) hcard
  have hsame : ∀ (u v : V),
      ({x, a, b, y, u, v} : Finset V) = {x, a, b, y, z1, z2} →
      H.Adj x u → H.Adj y u →
      (H.Adj a u ∨ H.Adj b u) →
      (H.Adj a u ∨ H.Adj a v) → (H.Adj b u ∨ H.Adj b v) →
      ((H.Adj a v ∧ H.Adj b v) ∨ (H.Adj x v ∧ H.Adj a v) ∨ (H.Adj x v ∧ H.Adj b v) ∨
        (H.Adj a v ∧ H.Adj y v) ∨ (H.Adj b v ∧ H.Adj y v)) →
      ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
    intro u v hEq hxu hyu hub hau hbu hpv
    have hset : ∀ (u1 u2 u3 u4 u5 u6 : V),
        ({u1, u2, u3, u4, u5, u6} : Finset V) = {x, a, b, y, u, v} →
        ({u1, u2, u3, u4, u5, u6} : Finset V) = {x, a, b, y, z1, z2} :=
          fun _ _ _ _ _ _ h ↦ h.trans hEq
    rcases hpv with ⟨hav, hbv⟩ | ⟨hxv, hav⟩ | ⟨hxv, hbv⟩ | ⟨hav, hyv⟩ | ⟨hbv, hyv⟩
    · rcases hub with hau' | hbu'
      · exact hgo x u a v b y rfl rfl hxu hau'.symm hav hbv.symm (hclique b hbY y hyY hby)
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · exact hgo x u b v a y rfl rfl hxu hbu'.symm hbv hav.symm (hclique a haY y hyY hay)
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · rcases hbu with hbu' | hbv'
      · exact hgo x v a b u y rfl rfl hxv hav.symm (hclique a haY b hbY hab) hbu' hyu.symm
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · rcases hub with hau' | hbu'
        · exact hgo x u a v b y rfl rfl hxu hau'.symm hav hbv'.symm (hclique b hbY y hyY hby)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        · exact hgo x u b v a y rfl rfl hxu hbu'.symm hbv' hav.symm (hclique a haY y hyY hay)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · rcases hau with hau' | hav'
      · exact hgo x v b a u y rfl rfl hxv hbv.symm (hclique b hbY a haY hab.symm) hau' hyu.symm
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · rcases hub with hau' | hbu'
        · exact hgo x u a v b y rfl rfl hxu hau'.symm hav' hbv.symm (hclique b hbY y hyY hby)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        · exact hgo x u b v a y rfl rfl hxu hbu'.symm hbv hav'.symm (hclique a haY y hyY hay)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · rcases hbu with hbu' | hbv'
      · exact hgo x u b a v y rfl rfl hxu hbu'.symm (hclique b hbY a haY hab.symm) hav hyv.symm
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · rcases hub with hau' | hbu'
        · exact hgo x u a v b y rfl rfl hxu hau'.symm hav hbv'.symm (hclique b hbY y hyY hby)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        · exact hgo x u b v a y rfl rfl hxu hbu'.symm hbv' hav.symm (hclique a haY y hyY hay)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · rcases hau with hau' | hav'
      · exact hgo x u a b v y rfl rfl hxu hau'.symm (hclique a haY b hbY hab) hbv hyv.symm
          (hset _ _ _ _ _ _ (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · rcases hub with hau' | hbu'
        · exact hgo x u a v b y rfl rfl hxu hau'.symm hav' hbv.symm (hclique b hbY y hyY hby)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        · exact hgo x u b v a y rfl rfl hxu hbu'.symm hbv hav'.symm (hclique a haY y hyY hay)
            (hset _ _ _ _ _ _ (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  rcases hcx with hx1 | hx2 <;> rcases hcy with hy1 | hy2
  · exact hsame z1 z2 rfl hx1 hy1 hw1_ab hca hcb (hpair_of z2 hz2Z)
  · rcases hca with ha1 | ha2
    · rcases hcb with hb1 | hb2
      · rcases hw2_ab with ha2 | hb2
        · exact hgo x z1 b a z2 y rfl rfl hx1 hb1.symm (hclique b hbY a haY hab.symm) ha2 hy2.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · exact hgo x z1 a b z2 y rfl rfl hx1 ha1.symm (hclique a haY b hbY hab) hb2 hy2.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · exact hgo x z1 a b z2 y rfl rfl hx1 ha1.symm (hclique a haY b hbY hab) hb2 hy2.symm
          (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · rcases hcb with hb1 | hb2
      · exact hgo x z1 b a z2 y rfl rfl hx1 hb1.symm (hclique b hbY a haY hab.symm) ha2 hy2.symm
          (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · rcases hw1_ab with ha1 | hb1
        · exact hgo x z1 a b z2 y rfl rfl hx1 ha1.symm (hclique a haY b hbY hab) hb2 hy2.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · exact hgo x z1 b a z2 y rfl rfl hx1 hb1.symm (hclique b hbY a haY hab.symm) ha2 hy2.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · rcases hca with ha1 | ha2
    · rcases hcb with hb1 | hb2
      · rcases hw2_ab with ha2 | hb2
        · exact hgo x z2 a b z1 y rfl rfl hx2 ha2.symm (hclique a haY b hbY hab) hb1 hy1.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · exact hgo x z2 b a z1 y rfl rfl hx2 hb2.symm (hclique b hbY a haY hab.symm) ha1 hy1.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · exact hgo x z2 b a z1 y rfl rfl hx2 hb2.symm (hclique b hbY a haY hab.symm) ha1 hy1.symm
          (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · rcases hcb with hb1 | hb2
      · exact hgo x z2 a b z1 y rfl rfl hx2 ha2.symm (hclique a haY b hbY hab) hb1 hy1.symm
          (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> exact fun h ↦ by
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · rcases hw1_ab with ha1 | hb1
        · exact hgo x z2 b a z1 y rfl rfl hx2 hb2.symm (hclique b hbY a haY hab.symm) ha1 hy1.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · exact hgo x z2 a b z1 y rfl rfl hx2 ha2.symm (hclique a haY b hbY hab) hb1 hy1.symm
            (by
              ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> exact fun h ↦ by
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hsame z2 z1 (by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hx2 hy2 hw2_ab hca.symm hcb.symm (hpair_of z1 hz1Z)

/-- Clique-core Hamiltonian `(x, y)`-path: if `Y` is a clique, `x ≠ y ∈ Y`,
`Z` is disjoint from `Y` with `|Z| + 2 ≤ |Y|`, each `w ∈ Y` misses at most one `z ∈ Z`, and every
`z ∈ Z` has at least `2` neighbors in `Y` not both in `{x, y}`, then `H` has a Hamiltonian
`(x, y)`-path covering `Y ∪ Z`. -/
theorem exists_hamiltonian_path_of_clique_core [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (Y Z : Finset V) (hdisj : Disjoint Y Z)
    (hclique : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → H.Adj a b)
    (hmiss1 : ∀ w ∈ Y, ∀ z1 ∈ Z, ∀ z2 ∈ Z, ¬ H.Adj w z1 → ¬ H.Adj w z2 → z1 = z2)
    (hcard_Z : Z.card + 2 ≤ Y.card)
    (x y : V) (hxY : x ∈ Y) (hyY : y ∈ Y) (hxy : x ≠ y)
    (hZ_deg : ∀ z ∈ Z, 2 ≤ (Y.filter fun w ↦ H.Adj w z).card)
    (hZ_not_xy : ∀ z ∈ Z, ∃ w ∈ Y, w ≠ x ∧ w ≠ y ∧ H.Adj w z) :
    ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card := by
  classical
  -- Induction on `Y.card` (with `2 ≤ Y.card` and `Z.card + 2 ≤ Y.card`).
  suffices ∀ (m : ℕ) (Y Z : Finset V), Y.card = m → Disjoint Y Z →
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → H.Adj a b) →
      (∀ w ∈ Y, ∀ z1 ∈ Z, ∀ z2 ∈ Z, ¬ H.Adj w z1 → ¬ H.Adj w z2 → z1 = z2) →
      Z.card + 2 ≤ Y.card →
      ∀ (x y : V), x ∈ Y → y ∈ Y → x ≠ y →
      (∀ z ∈ Z, 2 ≤ (Y.filter fun w ↦ H.Adj w z).card) →
      (∀ z ∈ Z, ∃ w ∈ Y, w ≠ x ∧ w ≠ y ∧ H.Adj w z) →
      ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card from
    this Y.card Y Z rfl hdisj hclique hmiss1 hcard_Z x y hxY hyY hxy hZ_deg hZ_not_xy
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Y Z hYm hdisj hclique hmiss1 hcard_Z x y hxY hyY hxy hZ_deg hZ_not_xy
    -- If `Z = ∅`, build any clique path through `Y` from `x` to `y`.
    by_cases hZ0 : Z = ∅
    · subst hZ0
      obtain ⟨P, hPp, hPsp, hPl⟩ := clique_core_empty_Z Y hclique x y hxY hyY hxy
      exact ⟨P, hPp, by simpa using hPsp, by simpa using hPl⟩
    -- `Z` is nonempty, so `1 ≤ Z.card` and `3 ≤ m`!
    have hZ_ne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ0
    have hZ_pos : 0 < Z.card := Finset.card_pos.mpr hZ_ne
    have hm3 : 3 ≤ m := by omega
    -- Base case `m = 3`: `Y = {x, w, y}` and `Z = {z}`.
    by_cases hm3_eq : m = 3
    · have hZ1 : Z.card = 1 := by omega
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hZ1
      obtain ⟨w, hwY, hwx, hwy, hwz⟩ := hZ_not_xy z (Finset.mem_singleton_self _)
      have hYeq : Y = {x, w, y} := (Finset.eq_of_subset_of_card_le
        (fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.card_insert_of_notMem (by simp [hwx.symm, hxy]),
            Finset.card_pair hwy]; omega)).symm
      have hdeg2 := hZ_deg z (Finset.mem_singleton_self _)
      have hxz_or_yz : H.Adj x z ∨ H.Adj y z := by
        by_contra hneither; push Not at hneither
        have hsub : Y.filter (fun t ↦ H.Adj t z) ⊆ {w} := fun t ht ↦ by
          obtain ⟨htY, htz⟩ := Finset.mem_filter.mp ht
          rw [hYeq] at htY
          simp only [Finset.mem_insert, Finset.mem_singleton] at htY ⊢
          rcases htY with rfl | rfl | rfl
          · exact (hneither.1 htz).elim
          · rfl
          · exact (hneither.2 htz).elim
        have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this; omega
      have hzx : z ≠ x :=
        fun h ↦ Finset.disjoint_left.mp hdisj hxY (h ▸ Finset.mem_singleton_self _)
      have hzw : z ≠ w :=
        fun h ↦ Finset.disjoint_left.mp hdisj hwY (h ▸ Finset.mem_singleton_self _)
      have hzy : z ≠ y :=
        fun h ↦ Finset.disjoint_left.mp hdisj hyY (h ▸ Finset.mem_singleton_self _)
      rcases hxz_or_yz with hxz | hyz
      · refine ⟨Walk.cons hxz (Walk.cons hwz.symm (Walk.cons (hclique w hwY y hyY hwy) Walk.nil)),
          ?_, ?_, by simp [Walk.length_cons, hYm, hm3_eq]⟩
        · exact Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [hwy])) (by simp [hzw, hzy])) (by simp [hzx.symm, hwx.symm, hxy])
        · ext t; simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
            Finset.mem_union, Finset.mem_singleton, hYeq]; tauto
      · refine ⟨Walk.cons (hclique x hxY w hwY hwx.symm) (Walk.cons hwz
        (Walk.cons hyz.symm Walk.nil)),
          ?_, ?_, by simp [Walk.length_cons, hYm, hm3_eq]⟩
        · exact Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [hzy])) (by simp [hzw.symm, hwy])) (by simp [hwx.symm, hzx.symm, hxy])
        · ext t; simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
            Finset.mem_union, Finset.mem_singleton, hYeq]; tauto
    -- Base case `m = 4`: `Y = {x, a, b, y}`, `Z.card ∈ {1, 2}`!
    by_cases hm4_eq : m = 4
    · have hYint_card : ((Y.erase x).erase y).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
          Finset.card_erase_of_mem hxY]; omega
      obtain ⟨a, b, hab, hYint_eq⟩ := Finset.card_eq_two.mp hYint_card
      have ha_er : a ∈ (Y.erase x).erase y := hYint_eq ▸ Finset.mem_insert_self _ _
      have hb_er : b ∈ (Y.erase x).erase y :=
        hYint_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hay : a ≠ y := (Finset.mem_erase.mp ha_er).1
      have hax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).1
      have haY : a ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2
      have hby : b ≠ y := (Finset.mem_erase.mp hb_er).1
      have hbx : b ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).1
      have hbY : b ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).2
      have hYeq : Y = {x, a, b, y} := (Finset.eq_of_subset_of_card_le
        (fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> assumption)
        (by
          rw [Finset.card_insert_of_notMem (by simp [hax.symm, hbx.symm, hxy]),
            Finset.card_insert_of_notMem (by simp [hab, hay]),
            Finset.card_pair hby]; omega)).symm
      by_cases hZ1 : Z.card = 1
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hZ1
        exact clique_core_m4_Z1 (hYm.trans hm4_eq) hYeq hz hdisj hclique
          hxy hax hay hbx hby hab (hZ_deg z (hz ▸ Finset.mem_singleton_self _))
          (hZ_not_xy z (hz ▸ Finset.mem_singleton_self _))
      · have hZ2 : Z.card = 2 := by omega
        obtain ⟨z1, z2, hz12, hZeq⟩ := Finset.card_eq_two.mp hZ2
        exact clique_core_m4_Z2 (hYm.trans hm4_eq) hYeq hZ2 hZeq hdisj hclique hmiss1
          hax hay hbx hby hab hz12 hZ_deg hZ_not_xy
    -- Inductive step `5 ≤ m`: pick `z1 ∈ Z` maximizing `|F z1| = |{w ∈ Y | ¬ H.Adj w z1}|`.
    have hm5 : 5 ≤ m := by omega
    obtain ⟨z1, hz1Z, hz1_max⟩ :=
      Finset.exists_max_image Z (fun z ↦ (Y.filter fun w ↦ ¬ H.Adj w z).card) hZ_ne
    -- Helper: step from `x` via `z0 ∈ Z` and `w0 ∈ (Y \ {x, y})` with `H.Adj x z0 ∧ H.Adj w0 z0`!
    have hstep_x : ∀ (z0 w0 : V), z0 ∈ Z → H.Adj x z0 →
        w0 ∈ Y → w0 ≠ x → w0 ≠ y → H.Adj w0 z0 →
        (∀ z ∈ Z.erase z0, 2 ≤ ((Y.erase x).filter fun w ↦ H.Adj w z).card) →
        (∀ z ∈ Z.erase z0, ∃ u ∈ Y.erase x, u ≠ w0 ∧ u ≠ y ∧ H.Adj u z) →
        ∃ P : H.Walk x y, P.IsPath ∧ P.support.toFinset = Y ∪ Z ∧ P.length + 1 = Y.card + Z.card :=
          by
      intro z0 w0 hz0Z hxz0 hw0Y hw0x hw0y hw0z0 hdeg' hnot'
      have hY'card : (Y.erase x).card = m - 1 := by rw [Finset.card_erase_of_mem hxY]; omega
      have hZ'card : (Z.erase z0).card + 2 ≤ (Y.erase x).card := by
        rw [Finset.card_erase_of_mem hz0Z, Finset.card_erase_of_mem hxY]; omega
      obtain ⟨P', hP'p, hP'sp, hP'l⟩ := ih (m - 1) (by omega) (Y.erase x) (Z.erase z0) hY'card
        (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        (fun a ha b hb hab ↦ hclique a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab)
        (fun w hw z1' hz1' z2' hz2' ↦ hmiss1 w (Finset.mem_erase.mp hw).2 z1'
          (Finset.mem_erase.mp hz1').2 z2' (Finset.mem_erase.mp hz2').2)
        hZ'card w0 y (Finset.mem_erase.mpr ⟨hw0x, hw0Y⟩) (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩)
        hw0y hdeg' hnot'
      have hz0_not : z0 ∉ P'.support := fun h ↦ by
        have h1 : z0 ∈ Y.erase x ∪ Z.erase z0 := hP'sp ▸ List.mem_toFinset.mpr h
        rcases Finset.mem_union.mp h1 with hY' | hZ'
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hY').2 hz0Z
        · exact (Finset.mem_erase.mp hZ').1 rfl
      have hx_not : x ∉ (Walk.cons hw0z0.symm P').support := fun h ↦ by
        rw [Walk.support_cons, List.mem_cons] at h
        rcases h with rfl | h1
        · exact Finset.disjoint_left.mp hdisj hxY hz0Z
        · have h2 : x ∈ Y.erase x ∪ Z.erase z0 := hP'sp ▸ List.mem_toFinset.mpr h1
          rcases Finset.mem_union.mp h2 with hY' | hZ'
          · exact (Finset.mem_erase.mp hY').1 rfl
          · exact Finset.disjoint_left.mp hdisj hxY (Finset.mem_erase.mp hZ').2
      refine ⟨Walk.cons hxz0 (Walk.cons hw0z0.symm P'),
        Walk.IsPath.cons (Walk.IsPath.cons hP'p hz0_not) hx_not, ?_, ?_⟩
      · ext t; simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_insert, hP'sp,
          Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩)
          · exact Or.inl hxY
          · exact Or.inr hz0Z
          · exact Or.inl h
          · exact Or.inr h
        · rintro (htY | htZ)
          · by_cases htx : t = x
            · exact Or.inl htx
            · exact Or.inr (Or.inr (Or.inl ⟨htx, htY⟩))
          · by_cases htz : t = z0
            · exact Or.inr (Or.inl htz)
            · exact Or.inr (Or.inr (Or.inr ⟨htz, htZ⟩))
      · rw [Walk.length_cons, Walk.length_cons]
        rw [Finset.card_erase_of_mem hxY, Finset.card_erase_of_mem hz0Z] at hP'l
        have := hZ_ne.card_pos; omega
    have hdisj_F : ∀ z ∈ Z.erase z1,
        (Y.filter fun w ↦ ¬ H.Adj w z1).card + (Y.filter fun w ↦ ¬ H.Adj w z).card ≤ m := by
      intro z hz
      have hdisjF : Disjoint (Y.filter fun w ↦ ¬ H.Adj w z1) (Y.filter fun w ↦ ¬ H.Adj w z) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ (Finset.mem_erase.mp hz).1
          (hmiss1 w (Finset.mem_filter.mp hw1).1 z1 hz1Z z (Finset.mem_erase.mp hz).2
            (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2).symm
      rw [← Finset.card_union_of_disjoint hdisjF, ← hYm]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    by_cases hxz1 : H.Adj x z1
    · obtain ⟨w0, hw0Y, hw0x, hw0y, hw0z1⟩ := hZ_not_xy z1 hz1Z
      refine hstep_x z1 w0 hz1Z hxz1 hw0Y hw0x hw0y hw0z1 (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · have h1 := hdisj_F z hz
        have h2 := hz1_max z (Finset.mem_erase.mp hz).2
        have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (p := fun w ↦ H.Adj w z)
        have hsub : (Y.filter fun w ↦ H.Adj w z).erase x ⊆ (Y.erase x).filter fun w ↦ H.Adj w z :=
          fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp ht).1, (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1⟩,
            (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩
        have h3 := Finset.card_le_card hsub
        have h4 := Finset.pred_card_le_card_erase (s := Y.filter fun w ↦ H.Adj w z) (a := x)
        omega
      · by_contra hnone; push Not at hnone
        have hsub : ((Y.erase x).erase w0).erase y ⊆ Y.filter fun w ↦ ¬ H.Adj w z := fun t ht ↦ by
          obtain ⟨hty, ht1⟩ := Finset.mem_erase.mp ht
          obtain ⟨htw0, ht2⟩ := Finset.mem_erase.mp ht1
          obtain ⟨htx, htY⟩ := Finset.mem_erase.mp ht2
          exact Finset.mem_filter.mpr ⟨htY, hnone t (Finset.mem_erase.mpr ⟨htx, htY⟩) htw0 hty⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0y.symm,
          Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0x, hw0Y⟩),
          Finset.card_erase_of_mem hxY] at h1
        have h2 := hdisj_F z hz
        have h3 := hz1_max z (Finset.mem_erase.mp hz).2
        have hF1_le1 : (Y.filter fun w ↦ ¬ H.Adj w z1).card ≤ 1 := by
          have hsub1 : Y.filter (fun w ↦ ¬ H.Adj w z1) ⊆ {y} := fun t ht ↦ by
            obtain ⟨htY, hntz1⟩ := Finset.mem_filter.mp ht
            by_contra hty; rw [Finset.mem_singleton] at hty
            have htx : t ≠ x := fun h ↦ hntz1 (h ▸ hxz1)
            have htw0 : t ≠ w0 := fun h ↦ hntz1 (h ▸ hw0z1)
            have hntz : ¬ H.Adj t z := hnone t (Finset.mem_erase.mpr ⟨htx, htY⟩) htw0 hty
            exact (Finset.mem_erase.mp hz).1
              (hmiss1 t htY z1 hz1Z z (Finset.mem_erase.mp hz).2 hntz1 hntz).symm
          have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; exact this
        omega
    · by_cases hyz1 : H.Adj y z1
      · obtain ⟨w0, hw0Y, hw0x, hw0y, hw0z1⟩ := hZ_not_xy z1 hz1Z
        have hY'card : (Y.erase y).card = m - 1 := by rw [Finset.card_erase_of_mem hyY]; omega
        have hZ'card : (Z.erase z1).card + 2 ≤ (Y.erase y).card := by
          rw [Finset.card_erase_of_mem hz1Z, Finset.card_erase_of_mem hyY]; omega
        have hdeg' : ∀ z ∈ Z.erase z1, 2 ≤ ((Y.erase y).filter fun w ↦ H.Adj w z).card := by
          intro z hz
          have h1 := hdisj_F z hz
          have h2 := hz1_max z (Finset.mem_erase.mp hz).2
          have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (p := fun w ↦ H.Adj w z)
          have hsub : (Y.filter fun w ↦ H.Adj w z).erase y ⊆ (Y.erase y).filter fun w ↦ H.Adj w z :=
            fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp ht).1, (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1⟩,
              (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩
          have h3 := Finset.card_le_card hsub
          have h4 := Finset.pred_card_le_card_erase (s := Y.filter fun w ↦ H.Adj w z) (a := y)
          omega
        have hnot' : ∀ z ∈ Z.erase z1, ∃ u ∈ Y.erase y, u ≠ x ∧ u ≠ w0 ∧ H.Adj u z := by
          intro z hz
          by_contra hnone; push Not at hnone
          have hsub : ((Y.erase y).erase w0).erase x ⊆ Y.filter fun w ↦ ¬ H.Adj w z := fun t ht ↦ by
            obtain ⟨htx, ht1⟩ := Finset.mem_erase.mp ht
            obtain ⟨htw0, ht2⟩ := Finset.mem_erase.mp ht1
            obtain ⟨hty, htY⟩ := Finset.mem_erase.mp ht2
            exact Finset.mem_filter.mpr ⟨htY, hnone t (Finset.mem_erase.mpr ⟨hty, htY⟩) htx htw0⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0x.symm, Finset.mem_erase.mpr ⟨hxy,
            hxY⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0y, hw0Y⟩),
            Finset.card_erase_of_mem hyY] at h1
          have h2 := hdisj_F z hz
          have h3 := hz1_max z (Finset.mem_erase.mp hz).2
          have hF1_le1 : (Y.filter fun w ↦ ¬ H.Adj w z1).card ≤ 1 := by
            have hsub1 : Y.filter (fun w ↦ ¬ H.Adj w z1) ⊆ {x} := fun t ht ↦ by
              obtain ⟨htY, hntz1⟩ := Finset.mem_filter.mp ht
              by_contra htx; rw [Finset.mem_singleton] at htx
              have hty : t ≠ y := fun h ↦ hntz1 (h ▸ hyz1)
              have htw0 : t ≠ w0 := fun h ↦ hntz1 (h ▸ hw0z1)
              have hntz : ¬ H.Adj t z := hnone t (Finset.mem_erase.mpr ⟨hty, htY⟩) htx htw0
              exact (Finset.mem_erase.mp hz).1
                (hmiss1 t htY z1 hz1Z z (Finset.mem_erase.mp hz).2 hntz1 hntz).symm
            have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; exact this
          omega
        obtain ⟨P1, hP1p, hP1sp, hP1l⟩ := ih (m - 1) (by omega) (Y.erase y) (Z.erase z1) hY'card
          (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          (fun a ha b hb hab ↦
            hclique a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab)
          (fun w hw z1' hz1' z2' hz2' ↦ hmiss1 w (Finset.mem_erase.mp hw).2 z1'
            (Finset.mem_erase.mp hz1').2 z2' (Finset.mem_erase.mp hz2').2)
          hZ'card x w0 (Finset.mem_erase.mpr ⟨hxy, hxY⟩) (Finset.mem_erase.mpr ⟨hw0y, hw0Y⟩)
          hw0x.symm hdeg' hnot'
        have hz1_not : z1 ∉ P1.reverse.support := fun h ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at h
          have h1 : z1 ∈ Y.erase y ∪ Z.erase z1 := hP1sp ▸ List.mem_toFinset.mpr h
          rcases Finset.mem_union.mp h1 with hY' | hZ'
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hY').2 hz1Z
          · exact (Finset.mem_erase.mp hZ').1 rfl
        have hy_not : y ∉ (Walk.cons hw0z1.symm P1.reverse).support := fun h ↦ by
          rw [Walk.support_cons, List.mem_cons] at h
          rcases h with rfl | h1
          · exact Finset.disjoint_left.mp hdisj hyY hz1Z
          · rw [Walk.support_reverse, List.mem_reverse] at h1
            have h2 : y ∈ Y.erase y ∪ Z.erase z1 := hP1sp ▸ List.mem_toFinset.mpr h1
            rcases Finset.mem_union.mp h2 with hY' | hZ'
            · exact (Finset.mem_erase.mp hY').1 rfl
            · exact Finset.disjoint_left.mp hdisj hyY (Finset.mem_erase.mp hZ').2
        let Q := (Walk.cons hyz1 (Walk.cons hw0z1.symm P1.reverse)).reverse
        refine ⟨Q, (Walk.IsPath.cons (Walk.IsPath.cons hP1p.reverse hz1_not) hy_not).reverse, ?_,
          ?_⟩
        · ext t; simp only [Q, Walk.support_reverse, List.mem_toFinset, List.mem_reverse,
            Walk.support_cons, List.mem_cons, Finset.mem_union]
          have hmemP1 : t ∈ P1.support ↔ t ∈ Y.erase y ∪ Z.erase z1 := by
            rw [← List.mem_toFinset, hP1sp]
          rw [hmemP1, Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩)
            · exact Or.inl hyY
            · exact Or.inr hz1Z
            · exact Or.inl h
            · exact Or.inr h
          · rintro (htY | htZ)
            · by_cases hty : t = y
              · exact Or.inl hty
              · exact Or.inr (Or.inr (Or.inl ⟨hty, htY⟩))
            · by_cases htz : t = z1
              · exact Or.inr (Or.inl htz)
              · exact Or.inr (Or.inr (Or.inr ⟨htz, htZ⟩))
        · simp only [Q, Walk.length_reverse, Walk.length_cons]
          rw [Finset.card_erase_of_mem hyY, Finset.card_erase_of_mem hz1Z] at hP1l
          have := hZ_ne.card_pos; omega
      · -- Both `¬ H.Adj x z1` AND `¬ H.Adj y z1`!
        by_cases hZ_one : Z.card = 1
        · obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZ_one
          have hz_eq : z1 = z := Finset.mem_singleton.mp (hZeq ▸ hz1Z)
          subst hz_eq
          have hdeg2 := hZ_deg z1 hz1Z
          obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter fun w ↦ H.Adj w z1).card)
          obtain ⟨hw1Y, hw1z1⟩ := Finset.mem_filter.mp hw1
          have hw1x : w1 ≠ x := fun h ↦ hxz1 (h ▸ hw1z1)
          have hw1y : w1 ≠ y := fun h ↦ hyz1 (h ▸ hw1z1)
          have hw2_pos : 0 < ((Y.filter fun w ↦ H.Adj w z1).erase w1).card := by
            rw [Finset.card_erase_of_mem hw1]; omega
          obtain ⟨w2, hw2⟩ := Finset.card_pos.mp hw2_pos
          obtain ⟨hw21, hw2f⟩ := Finset.mem_erase.mp hw2
          obtain ⟨hw2Y, hw2z1⟩ := Finset.mem_filter.mp hw2f
          have hw2x : w2 ≠ x := fun h ↦ hxz1 (h ▸ hw2z1)
          have hw2y : w2 ≠ y := fun h ↦ hyz1 (h ▸ hw2z1)
          let Yrest : Finset V := (((Y.erase x).erase y).erase w1).erase w2
          let l : List V := [x, w1, z1, w2] ++ Yrest.toList ++ [y]
          have hz1Y : z1 ∉ Y := Finset.disjoint_right.mp hdisj hz1Z
          have hnd : l.Nodup := by
            have hxz1' : x ≠ z1 := fun h ↦ hz1Y (h ▸ hxY)
            have hw1z1' : w1 ≠ z1 := fun h ↦ hz1Y (h ▸ hw1Y)
            have hz1w2' : z1 ≠ w2 := fun h ↦ hz1Y (h ▸ hw2Y)
            have h1 : [x, w1, z1, w2].Nodup := by
              simp [hw1x.symm, hw2x.symm, hw21.symm, hxz1', hw1z1', hz1w2']
            have h2 : ([x, w1, z1, w2] ++ Yrest.toList).Nodup := by
              refine List.nodup_append.mpr ⟨h1, Finset.nodup_toList _, fun a ha b hb hEq ↦ ?_⟩
              subst hEq; have hbR := Finset.mem_toList.mp hb
              simp only [Yrest, Finset.mem_erase] at hbR
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl
              · exact hbR.2.2.2.1 rfl
              · exact hbR.2.1 rfl
              · exact hz1Y hbR.2.2.2.2
              · exact hbR.1 rfl
            refine List.nodup_append.mpr ⟨h2, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
            rw [List.mem_singleton] at hb; subst hb; subst hEq
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              Finset.mem_toList, Yrest, Finset.mem_erase] at ha
            rcases ha with (rfl | rfl | rfl | rfl) | ⟨_, _, h, _⟩
            · exact hxy rfl
            · exact hw1y rfl
            · exact hz1Y hyY
            · exact hw2y rfl
            · exact h rfl
          have hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
            intro i hi
            have hmemY_ge3 : ∀ (j : ℕ) (hj : j < l.length), 3 ≤ j → l[j]'hj ∈ Y := by
              intro j hj hj3
              have hmem := List.getElem_mem hj
              simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                Finset.mem_toList, Yrest, Finset.mem_erase] at hmem
              rcases hmem with ((h | h | h | h) | ⟨_, _, _, _, h⟩) | h
              · exact h ▸ hxY
              · exact h ▸ hw1Y
              · exfalso
                have h2 : l[2]'(by omega) = z1 := by simp [l]
                have hEq := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hj⟩) (a₂ := ⟨2, by omega⟩)
                    (h.trans h2.symm))
                dsimp only at hEq; omega
              · exact h ▸ hw2Y
              · exact h
              · exact h ▸ hyY
            by_cases hi0 : i = 0
            · subst hi0; simp only [l, List.cons_append, List.getElem_cons_zero,
                List.getElem_cons_succ]; exact hclique x hxY w1 hw1Y hw1x.symm
            by_cases hi1 : i = 1
            · subst hi1; simp only [l, List.cons_append, List.getElem_cons_zero,
                List.getElem_cons_succ]; exact hw1z1
            by_cases hi2 : i = 2
            · subst hi2; simp only [l, List.cons_append, List.getElem_cons_zero,
                List.getElem_cons_succ]; exact hw2z1.symm
            refine hclique _ (hmemY_ge3 i (by omega) (by omega)) _
              (hmemY_ge3 (i + 1) hi (by omega)) (fun h ↦ ?_)
            have hEq := congrArg Fin.val
              ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ :=
                ⟨i + 1, hi⟩) h)
            dsimp only at hEq; omega
          obtain ⟨P, hPp, hPsp, hPl⟩ := exists_isPath_of_list l (by simp [l]) hnd hadj
          have hhead : l.head (by simp [l]) = x := rfl
          have hlast : l.getLast (by simp [l]) = y := by simp [l]
          refine ⟨P.copy hhead hlast, (Walk.isPath_copy P hhead hlast).mpr hPp, ?_, ?_⟩
          · rw [Walk.support_copy, hPsp]; ext t
            simp only [List.mem_toFinset, l, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, Finset.mem_toList, Yrest, Finset.mem_erase, Finset.mem_singleton,
              Finset.mem_union, hZeq]
            constructor
            · rintro (((rfl | rfl | rfl | rfl) | ⟨_, _, _, _, h⟩) | rfl)
              · exact Or.inl hxY
              · exact Or.inl hw1Y
              · exact Or.inr rfl
              · exact Or.inl hw2Y
              · exact Or.inl h
              · exact Or.inl hyY
            · rintro (htY | rfl)
              · by_cases h1 : t = x; · exact Or.inl (Or.inl (Or.inl h1))
                by_cases h2 : t = w1; · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
                by_cases h3 : t = w2; · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h3))))
                by_cases h4 : t = y; · exact Or.inr h4
                exact Or.inl (Or.inr ⟨h3, h2, h4, h1, htY⟩)
              · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
          · rw [Walk.length_copy, hZ_one]
            have hlen : l.length = Y.card + 1 := by
              simp only [l, List.length_append, List.length_cons, List.length_nil,
                Finset.length_toList, Yrest]
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw21, Finset.mem_erase.mpr
                  ⟨hw2y, Finset.mem_erase.mpr ⟨hw2x, hw2Y⟩⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw1y, Finset.mem_erase.mpr ⟨hw1x,
                  hw1Y⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
                Finset.card_erase_of_mem hxY]; omega
            omega
        · -- `2 ≤ Z.card`: pick any `z2 ∈ Z.erase z1` (`H.Adj x z2` since `¬ H.Adj x z1`).
          obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hz1Z]; omega : 0 < (Z.erase z1).card)
          obtain ⟨hz21, hz2Z⟩ := Finset.mem_erase.mp hz2
          have hxz2 : H.Adj x z2 := by
            by_contra hnot; exact hz21 (hmiss1 x hxY z2 hz2Z z1 hz1Z hnot hxz1)
          have hF1_ge2 : 2 ≤ (Y.filter fun w ↦ ¬ H.Adj w z1).card := by
            have hsub : ({x, y} : Finset V) ⊆ Y.filter fun w ↦ ¬ H.Adj w z1 := fun t ht ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hxY, hxz1⟩
              · exact Finset.mem_filter.mpr ⟨hyY, hyz1⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_pair hxy] at h1; exact h1
          have hdeg_z2 : ∀ z ∈ Z.erase z2, 2 ≤ ((Y.erase x).filter fun w ↦ H.Adj w z).card := by
            intro z hz
            by_cases hzz1 : z = z1
            · rcases hzz1 with rfl
              have heq : (Y.erase x).filter (fun w ↦ H.Adj w z) = Y.filter (fun w ↦ H.Adj w z) := by
                ext w; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hxz1 (h ▸ h2), h1⟩, h2⟩⟩
              rw [heq]; exact hZ_deg z hz1Z
            · have hz_er : z ∈ Z.erase z1 := Finset.mem_erase.mpr ⟨hzz1, (Finset.mem_erase.mp hz).2⟩
              have h1 := hdisj_F z hz_er
              have h2 := hz1_max z (Finset.mem_erase.mp hz).2
              have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (p :=
                fun w ↦ H.Adj w z)
              have hsub : (Y.filter fun w ↦ H.Adj w z).erase x ⊆ (Y.erase x).filter fun w ↦
                H.Adj w z :=
                fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp ht).1, (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1⟩,
                  (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩
              have h3 := Finset.card_le_card hsub
              have h4 := Finset.pred_card_le_card_erase (s := Y.filter fun w ↦ H.Adj w z) (a := x)
              omega
          -- Pick `w0 ∈ (Y \ {x,
          -- y}) ∩ N(z2)`: if `∃ zb ∈ (Z.erase z1).erase z2` with `m - 3 ≤ |F zb|`,
          -- pick `w0 ∈ F zb` (so `w0 ∉ N(zb)` and `zb` still has a neighbor in `Y \ {x, w0, y}`).
          have hex_w0 : ∃ w0 ∈ Y, w0 ≠ x ∧ w0 ≠ y ∧ H.Adj w0 z2 ∧
              ∀ z ∈ Z.erase z2, ∃ u ∈ Y.erase x, u ≠ w0 ∧ u ≠ y ∧ H.Adj u z := by
            by_cases hbad : ∃ zb ∈ (Z.erase z1).erase z2, m - 3 ≤ (Y.filter fun w ↦
              ¬ H.Adj w zb).card
            · obtain ⟨zb, hzb_mem, hzb_big⟩ := hbad
              obtain ⟨hzb2, hzb1_mem⟩ := Finset.mem_erase.mp hzb_mem
              obtain ⟨hzb1, hzbZ⟩ := Finset.mem_erase.mp hzb1_mem
              obtain ⟨w0, hw0f⟩ :=
                Finset.card_pos.mp (by omega : 0 < (Y.filter fun w ↦ ¬ H.Adj w zb).card)
              obtain ⟨hw0Y, hw0nb⟩ := Finset.mem_filter.mp hw0f
              have hw0x : w0 ≠ x := fun h ↦ hzb1 (hmiss1 w0 hw0Y zb hzbZ z1 hz1Z hw0nb (h ▸ hxz1))
              have hw0y : w0 ≠ y := fun h ↦ hzb1 (hmiss1 w0 hw0Y zb hzbZ z1 hz1Z hw0nb (h ▸ hyz1))
              have hw0z2 : H.Adj w0 z2 := by
                by_contra hnot; exact hzb2 (hmiss1 w0 hw0Y zb hzbZ z2 hz2Z hw0nb hnot)
              refine ⟨w0, hw0Y, hw0x, hw0y, hw0z2, fun z hz ↦ ?_⟩
              by_cases hzz1 : z = z1
              · rcases hzz1 with rfl
                have hdeg2 := hZ_deg z hz1Z
                have hu_pos : 0 < ((Y.filter fun w ↦ H.Adj w z).erase w0).card := by
                  have := Finset.pred_card_le_card_erase (s := Y.filter fun w ↦ H.Adj w z) (a := w0)
                  omega
                obtain ⟨u, hu⟩ := Finset.card_pos.mp hu_pos
                obtain ⟨huw0, huf⟩ := Finset.mem_erase.mp hu
                obtain ⟨huY, huz1⟩ := Finset.mem_filter.mp huf
                exact ⟨u, Finset.mem_erase.mpr ⟨fun h ↦ hxz1 (h ▸ huz1), huY⟩,
                  huw0, fun h ↦ hyz1 (h ▸ huz1), huz1⟩
              · by_cases hzzb : z = zb
                · rcases hzzb with rfl
                  obtain ⟨u, huY, hux, huy, huzb⟩ := hZ_not_xy z hzbZ
                  exact ⟨u, Finset.mem_erase.mpr ⟨hux, huY⟩, fun h ↦ hw0nb (h ▸ huzb), huy, huzb⟩
                · by_contra hnone; push Not at hnone
                  have hsub : ((Y.erase x).erase w0).erase y ⊆ Y.filter fun w ↦ ¬ H.Adj w z :=
                    fun t ht ↦ by
                    obtain ⟨hty, ht1⟩ := Finset.mem_erase.mp ht
                    obtain ⟨htw0, ht2⟩ := Finset.mem_erase.mp ht1
                    obtain ⟨htx, htY⟩ := Finset.mem_erase.mp ht2
                    exact Finset.mem_filter.mpr ⟨htY, hnone t (Finset.mem_erase.mpr ⟨htx,
                      htY⟩) htw0 hty⟩
                  have h1 := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0y.symm,
                    Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩⟩),
                    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0x, hw0Y⟩),
                    Finset.card_erase_of_mem hxY] at h1
                  have hd1b : Disjoint (Y.filter fun w ↦ ¬ H.Adj w z1) (Y.filter fun w ↦
                    ¬ H.Adj w zb) :=
                    Finset.disjoint_left.mpr fun w h1' h2' ↦ hzb1
                      (hmiss1 w (Finset.mem_filter.mp h1').1 zb hzbZ z1 hz1Z
                        (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2)
                  have hd1bz : Disjoint ((Y.filter fun w ↦ ¬ H.Adj w z1) ∪ (Y.filter fun w ↦
                    ¬ H.Adj w zb))
                      (Y.filter fun w ↦ ¬ H.Adj w z) :=
                    Finset.disjoint_left.mpr fun w h12' h3' ↦ by
                      rcases Finset.mem_union.mp h12' with h1' | h2'
                      · exact hzz1 (hmiss1 w (Finset.mem_filter.mp h1').1 z
                        (Finset.mem_erase.mp hz).2
                          z1 hz1Z (Finset.mem_filter.mp h3').2 (Finset.mem_filter.mp h1').2)
                      · exact hzzb (hmiss1 w (Finset.mem_filter.mp h2').1 z
                        (Finset.mem_erase.mp hz).2
                          zb hzbZ (Finset.mem_filter.mp h3').2 (Finset.mem_filter.mp h2').2)
                  have hsum3 : (Y.filter fun w ↦ ¬ H.Adj w z1).card +
                      (Y.filter fun w ↦ ¬ H.Adj w zb).card +
                      (Y.filter fun w ↦ ¬ H.Adj w z).card ≤ m := by
                    rw [← Finset.card_union_of_disjoint hd1b,
                      ← Finset.card_union_of_disjoint hd1bz, ← hYm]
                    exact Finset.card_le_card (Finset.union_subset
                      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                      (Finset.filter_subset _ _))
                  omega
            · push Not at hbad
              obtain ⟨w0, hw0Y, hw0x, hw0y, hw0z2⟩ := hZ_not_xy z2 hz2Z
              refine ⟨w0, hw0Y, hw0x, hw0y, hw0z2, fun z hz ↦ ?_⟩
              by_cases hzz1 : z = z1
              · rcases hzz1 with rfl
                have hdeg2 := hZ_deg z hz1Z
                have hu_pos : 0 < ((Y.filter fun w ↦ H.Adj w z).erase w0).card := by
                  have := Finset.pred_card_le_card_erase (s := Y.filter fun w ↦ H.Adj w z) (a := w0)
                  omega
                obtain ⟨u, hu⟩ := Finset.card_pos.mp hu_pos
                obtain ⟨huw0, huf⟩ := Finset.mem_erase.mp hu
                obtain ⟨huY, huz1⟩ := Finset.mem_filter.mp huf
                exact ⟨u, Finset.mem_erase.mpr ⟨fun h ↦ hxz1 (h ▸ huz1), huY⟩,
                  huw0, fun h ↦ hyz1 (h ▸ huz1), huz1⟩
              · by_contra hnone; push Not at hnone
                have hsub : ((Y.erase x).erase w0).erase y ⊆ Y.filter fun w ↦ ¬ H.Adj w z :=
                  fun t ht ↦ by
                  obtain ⟨hty, ht1⟩ := Finset.mem_erase.mp ht
                  obtain ⟨htw0, ht2⟩ := Finset.mem_erase.mp ht1
                  obtain ⟨htx, htY⟩ := Finset.mem_erase.mp ht2
                  exact Finset.mem_filter.mpr ⟨htY, hnone t (Finset.mem_erase.mpr ⟨htx,
                    htY⟩) htw0 hty⟩
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0y.symm,
                  Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩⟩),
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0x, hw0Y⟩),
                  Finset.card_erase_of_mem hxY] at h1
                have hlt := hbad z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
                  Finset.mem_erase.mpr ⟨hzz1, (Finset.mem_erase.mp hz).2⟩⟩)
                omega
          obtain ⟨w0, hw0Y, hw0x, hw0y, hw0z2, hnot'⟩ := hex_w0
          exact hstep_x z2 w0 hz2Z hxz2 hw0Y hw0x hw0y hw0z2 hdeg_z2 hnot'

end PaperLib.SimpleGraph
