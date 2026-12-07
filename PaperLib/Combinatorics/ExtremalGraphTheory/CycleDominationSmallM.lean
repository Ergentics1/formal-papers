/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ENat.Basic
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationSmallM2

/-!
# Small-`M` Path Block Extraction for Nikoghosyan's Cycle Domination Theorem

Combines Li–Ning (2021) Theorem 1.1 (`exists_isPath_length_ge_of_card_degree_ge`) with the
small-order Bondy–Chvátal / clique-core lemma on `H₂ = B[D ∪ R_out,2]` to discharge the
`2 * (|U_D| + k) < q + 2` regime of Nikoghosyan's 2009 theorem.

## Main declarations

* `PaperLib.SimpleGraph.exists_isPath_length_ge_of_small_order_endpoints_in_Y`: in a finite
  graph `H` on `n ∈ {q + 2, q + 3}` vertices (`4 ≤ q`) with `Y ⊆ V(H)` (`n + 1 ≤ 2 * |Y|`,
  `deg_H w ≥ q + 1` for all `w ∈ Y`) and `x, y ∈ Y` (`x ≠ y`), there is a simple `(x, y)`-path
  of length at least `q`.
* `PaperLib.SimpleGraph.exists_isPath_length_ge_of_small_M`: produces a vertex subset `AD ⊇ V(D)`
  (`H₂ = B[D ∪ R_out,2]`) in which every pair of distinct vertices is joined by a simple path
  inside `AD` of length at least `q`.
-/

public section

open _root_.SimpleGraph Finset

namespace PaperLib.SimpleGraph

universe u

variable {V : Type u}

/-! ### 1. Small-Order (`n ∈ {q + 2, q + 3}`) Endpoint Lemma -/

/-- In a finite graph `H` on `n ∈ {q + 2, q + 3}` vertices (`4 ≤ q`) with a high-degree core `Y`
(`∀ w ∈ Y, q + 1 ≤ H.degree w`, `n + 1 ≤ 2 * Y.card`) and distinct `x, y ∈ Y`, there is a simple
`(x, y)`-path in `H` of length at least `q`. -/
theorem exists_isPath_length_ge_of_small_order_endpoints_in_Y [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {q : ℕ} (hq : 4 ≤ q)
    (hn_lo : q + 2 ≤ Fintype.card V) (hn_hi : Fintype.card V ≤ q + 3)
    {Y : Finset V} (hY_card : Fintype.card V + 1 ≤ 2 * Y.card)
    (hY_deg : ∀ w ∈ Y, q + 1 ≤ H.degree w)
    {x y : V} (hxY : x ∈ Y) (hyY : y ∈ Y) (hxy : x ≠ y) :
    ∃ P : H.Walk x y, P.IsPath ∧ q ≤ P.length := by
  classical
  let Z : Finset V := Finset.univ \ Y
  have hYZ_card : Y.card + Z.card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]
    have := Finset.card_le_univ Y; omega
  have hZ_lt_Y : Z.card + 1 ≤ Y.card := by omega
  have hY_ge4 : 4 ≤ Y.card := by omega
  -- Case 1: `n = q + 2` — every `w ∈ Y` has `deg = n - 1`,
  -- so `w` is adjacent to ALL other vertices!
  by_cases hn_eq : Fintype.card V = q + 2
  · have huniv_Y : ∀ w ∈ Y, ∀ v : V, v ≠ w → H.Adj w v := by
      intro w hw v hvw
      have hdw : H.degree w = Fintype.card V - 1 := by
        have := H.degree_lt_card_verts w; have := hY_deg w hw; omega
      have hsub : H.neighborFinset w ⊆ Finset.univ.erase w := fun z hz ↦
        Finset.mem_erase.mpr ⟨((H.mem_neighborFinset w z).mp hz).ne', Finset.mem_univ _⟩
      have heq : H.neighborFinset w = Finset.univ.erase w := Finset.eq_of_subset_of_card_le hsub
        (by rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ w),
          Finset.card_univ]; omega)
      exact (H.mem_neighborFinset w v).mp (heq ▸ Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩)
    -- Interleave `Z` and `Yint = (Y.erase x).erase y` starting at `x` and ending at `y`.
    have hdisj : Disjoint Y Z := Finset.disjoint_sdiff
    have hinterleave : ∀ (lz ly : List V), lz.Nodup → ly.Nodup →
        (∀ z ∈ lz, z ∈ Z) → (∀ w ∈ ly, w ∈ (Y.erase x).erase y) →
        lz.length ≤ ly.length + 1 →
        ∃ mid : List V, mid.Nodup ∧ (∀ u ∈ mid, u ∈ lz ∨ u ∈ ly) ∧
          (∀ z ∈ lz, z ∈ mid) ∧ (∀ w ∈ ly, w ∈ mid) ∧
          mid.length = lz.length + ly.length ∧
          (∀ (i : ℕ) (hi : i + 1 < mid.length),
            H.Adj (mid[i]'(by omega)) (mid[i + 1]'hi)) ∧
          (∀ (h : mid ≠ []), H.Adj x (mid.head h) ∧ H.Adj (mid.getLast h) y) := by
      intro lz
      induction lz with
      | nil =>
        intro ly _ hndy _ hly _
        refine ⟨ly, hndy, fun u hu ↦ Or.inr hu, fun _ h ↦ (List.not_mem_nil h).elim,
          fun _ h ↦ h, by simp, fun i hi ↦ ?_, fun hne ↦ ?_⟩
        · have h1 := hly (ly[i]'(by omega)) (List.getElem_mem (by omega))
          refine huniv_Y (ly[i]'(by omega)) (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
            (ly[i + 1]'hi) (fun hEq ↦ ?_)
          have h := congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp hndy) (a₁ := ⟨i + 1, hi⟩)
              (a₂ := ⟨i, by omega⟩) hEq)
          dsimp only at h; omega
        · have hhd := hly _ (List.head_mem hne)
          have hlt := hly _ (List.getLast_mem hne)
          exact ⟨huniv_Y x hxY _ (Finset.mem_erase.mp (Finset.mem_erase.mp hhd).2).1,
            (huniv_Y y hyY _ (Finset.mem_erase.mp hlt).1).symm⟩
      | cons z tz ih =>
        intro ly hndz hndy hlz hly hlen
        have hndz' := List.nodup_cons.mp hndz
        have hzZ : z ∈ Z := hlz z List.mem_cons_self
        have hzx : z ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj hxY (h ▸ hzZ)
        have hzy : z ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hyY (h ▸ hzZ)
        cases ly with
        | nil =>
          have htz : tz = [] := by
            cases tz with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst htz
          refine ⟨[z], List.nodup_singleton _, fun u hu ↦ Or.inl hu, fun u hu ↦ hu,
            fun _ h ↦ (List.not_mem_nil h).elim, rfl,
            fun i hi ↦ by simp at hi, fun _ ↦ ⟨huniv_Y x hxY z hzx, (huniv_Y y hyY z hzy).symm⟩⟩
        | cons w ty =>
          have hndy' := List.nodup_cons.mp hndy
          have hwYint : w ∈ (Y.erase x).erase y := hly w List.mem_cons_self
          have hwy : w ≠ y := (Finset.mem_erase.mp hwYint).1
          have hwY : w ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hwYint).2).2
          have hzw : z ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj hwY (h ▸ hzZ)
          obtain ⟨mid, hndm, hsubm, htzm, htym, hlenm, hadjm, hterm⟩ := ih ty hndz'.2 hndy'.2
            (fun u hu ↦ hlz u (List.mem_cons_of_mem _ hu))
            (fun u hu ↦ hly u (List.mem_cons_of_mem _ hu)) (by simp at hlen ⊢; omega)
          have hz_notm : z ∉ mid := fun h ↦ by
            rcases hsubm z h with h1 | h1
            · exact hndz'.1 h1
            · exact Finset.disjoint_left.mp hdisj
                (Finset.mem_erase.mp (Finset.mem_erase.mp (hly z
                  (List.mem_cons_of_mem _ h1))).2).2 hzZ
          have hw_notm : w ∉ mid := fun h ↦ by
            rcases hsubm w h with h1 | h1
            · exact Finset.disjoint_left.mp hdisj hwY (hlz w (List.mem_cons_of_mem _ h1))
            · exact hndy'.1 h1
          refine ⟨z :: w :: mid, List.nodup_cons.mpr ⟨by simp [hzw, hz_notm],
              List.nodup_cons.mpr ⟨hw_notm, hndm⟩⟩, ?_, ?_, ?_, by simp [hlenm]; omega, ?_, ?_⟩
          · intro u hu; simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hm
            · exact Or.inl List.mem_cons_self
            · exact Or.inr List.mem_cons_self
            · rcases hsubm u hm with h1 | h1
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr (List.mem_cons_of_mem _ h1)
          · intro u hu; simp only [List.mem_cons] at hu ⊢
            rcases hu with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (htzm u h1))
          · intro u hu; simp only [List.mem_cons] at hu ⊢
            rcases hu with rfl | h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (htym u h1))
          · intro i hi
            cases i with
            | zero => exact (huniv_Y w hwY z hzw).symm
            | succ j =>
              cases j with
              | zero =>
                cases mid with
                | nil => simp at hi
                | cons m0 tm =>
                  have hm0w : m0 ≠ w := fun h ↦ hw_notm (h ▸ List.mem_cons_self)
                  exact huniv_Y w hwY m0 hm0w
              | succ k =>
                exact hadjm k (by simp at hi ⊢; omega)
          · intro _
            refine ⟨huniv_Y x hxY z hzx, ?_⟩
            cases mid with
            | nil => exact (huniv_Y y hyY w hwy).symm
            | cons m0 tm =>
              have hne : (m0 :: tm) ≠ [] := List.cons_ne_nil _ _
              have hlast : (z :: w :: m0 :: tm).getLast (List.cons_ne_nil _ _) =
                  (m0 :: tm).getLast hne := by simp
              rw [hlast]; exact (hterm hne).2
    have hlen_le : Z.toList.length ≤ ((Y.erase x).erase y).toList.length + 1 := by
      rw [Finset.length_toList, Finset.length_toList,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
        Finset.card_erase_of_mem hxY]; omega
    obtain ⟨mid, hndm, hsubm, hzm, hym, hlenm, hadjm, hterm⟩ :=
      hinterleave Z.toList ((Y.erase x).erase y).toList (Finset.nodup_toList _)
        (Finset.nodup_toList _) (fun _ h ↦ Finset.mem_toList.mp h)
        (fun _ h ↦ Finset.mem_toList.mp h) hlen_le
    let l : List V := x :: mid ++ [y]
    have hx_notm : x ∉ mid := fun h ↦ by
      rcases hsubm x h with h1 | h1
      · exact Finset.disjoint_left.mp hdisj hxY (Finset.mem_toList.mp h1)
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h1)).2).1 rfl
    have hy_notm : y ∉ mid := fun h ↦ by
      rcases hsubm y h with h1 | h1
      · exact Finset.disjoint_left.mp hdisj hyY (Finset.mem_toList.mp h1)
      · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h1)).1 rfl
    have hnd : l.Nodup := by
      refine List.nodup_cons.mpr ⟨by simp [hx_notm, hxy],
        List.nodup_append.mpr ⟨hndm, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩⟩
      rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hy_notm ha
    have hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
      intro i hi
      cases mid with
      | nil =>
        have hi0 : i = 0 := by simp [l] at hi; omega
        subst hi0; exact huniv_Y x hxY y hxy.symm
      | cons m0 tm =>
        have hne : (m0 :: tm) ≠ [] := List.cons_ne_nil _ _
        cases i with
        | zero => exact (hterm hne).1
        | succ j =>
          have hlen_m : (m0 :: tm).length = tm.length + 1 := rfl
          by_cases hj : j + 1 < (m0 :: tm).length
          · have h1 : l[j + 1]'(by omega) = (m0 :: tm)[j]'(by omega) := by
              dsimp only [l]
              rw [List.getElem_append_left (by simp only [List.length_cons]; omega),
                List.getElem_cons_succ]
            have h2 : l[j + 2]'hi = (m0 :: tm)[j + 1]'hj := by
              dsimp only [l]
              rw [List.getElem_append_left (by simp only [List.length_cons]; omega),
                List.getElem_cons_succ]
            rw [h1, h2]; exact hadjm j hj
          · have hjeq : j + 1 = (m0 :: tm).length := by
              simp only [l, List.cons_append, List.length_cons, List.length_append,
                List.length_nil] at hi
              omega
            have h1 : l[j + 1]'(by omega) = (m0 :: tm).getLast hne := by
              dsimp only [l]
              rw [List.getElem_append_left (by simp only [List.length_cons]; omega),
                List.getElem_cons_succ, List.getLast_eq_getElem]
              congr 1; omega
            have h2 : l[j + 2]'hi = y := by
              dsimp only [l]
              rw [List.getElem_append_right (by simp only [List.length_cons]; omega)]
              simp
            rw [h1, h2]; exact (hterm hne).2
    obtain ⟨P, hPp, _, hPl⟩ := exists_isPath_of_list l (List.cons_ne_nil _ _) hnd hadj
    have hhead : l.head (List.cons_ne_nil _ _) = x := rfl
    have hlast : l.getLast (List.cons_ne_nil _ _) = y := by simp [l]
    have hY2 : 2 ≤ Y.card := by
      have := Finset.card_le_card (show ({x, y} : Finset V) ⊆ Y from fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption)
      rw [Finset.card_pair hxy] at this; exact this
    have hl_len : l.length = Fintype.card V := by
      simp only [l, List.cons_append, List.length_cons, List.length_append, List.length_nil,
        hlenm, Finset.length_toList]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
        Finset.card_erase_of_mem hxY]; omega
    exact ⟨P.copy hhead hlast, (Walk.isPath_copy _ _ _).mpr hPp, by rw [Walk.length_copy]; omega⟩
  -- Case 2: `n = q + 3` — every `w ∈ Y` has `deg ≥ n - 2`, so `w` misses at most ONE vertex!
  have hn_eq3 : Fintype.card V = q + 3 := by omega
  have hmiss1_all : ∀ w ∈ Y, ∀ z1 z2 : V, z1 ≠ w → z2 ≠ w →
      ¬ H.Adj w z1 → ¬ H.Adj w z2 → z1 = z2 := by
    intro w hw z1 z2 hz1w hz2w h1 h2
    by_contra hne
    have hne' : z1 ≠ z2 := hne
    have hsub : H.neighborFinset w ⊆ ((Finset.univ.erase w).erase z1).erase z2 := fun t ht ↦ by
      have hwt := (H.mem_neighborFinset w t).mp ht
      exact Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hwt), Finset.mem_erase.mpr
        ⟨fun h ↦ h1 (h ▸ hwt), Finset.mem_erase.mpr ⟨hwt.ne', Finset.mem_univ _⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_erase.mpr ⟨hz2w,
        Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1w, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hle
    have := hY_deg w hw; omega
  -- If `Z = ∅`, `Y = univ` and every vertex has `deg ≥ q + 1`,
  -- so `H` is `2`-connected and Li–Ning applies!
  by_cases hZ0 : Z = ∅
  · have hY_univ : Y = Finset.univ := by
      have hcard : Y.card = Fintype.card V := by
        rw [hZ0, Finset.card_empty, add_zero] at hYZ_card; exact hYZ_card
      exact Finset.eq_univ_of_card Y hcard
    have hH2 : H.IsVertexConnected 2 := by
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 3 ≤ Fintype.card V),
        fun K hK a b ↦ ?_⟩
      by_cases hab : a = b
      · rw [hab]
      · by_cases hadj : H.Adj a.1 b.1
        · exact Adj.reachable hadj
        · -- `a.1` and `b.1` miss at most 1 vertex each,
          -- so they share a common neighbor outside `K`!
          have hK1 : K.encard ≤ 1 := by
            have hfin : K.Finite := Set.toFinite K
            rw [← hfin.cast_ncard_eq] at hK ⊢
            have hlt : K.ncard < 2 := by exact_mod_cast hK
            exact_mod_cast (show K.ncard ≤ 1 by omega)
          let Kf : Finset V := (Set.toFinite K).toFinset
          have hKf_le : Kf.card ≤ 1 := by
            have hfin : K.Finite := Set.toFinite K
            have : (Kf.card : ℕ∞) ≤ 1 := by
              rw [← Set.encard_coe_eq_coe_finsetCard]; convert hK1; ext z; simp [Kf]
            exact_mod_cast this
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            have hsub : ((Finset.univ.erase a.1).erase b.1) \ Kf ⊆ Finset.univ :=
              Finset.subset_univ _
            have h1 := Finset.le_card_sdiff Kf ((Finset.univ.erase a.1).erase b.1)
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h ↦
              hab (Subtype.ext h.symm), Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
            omega : 0 < (((Finset.univ.erase a.1).erase b.1) \ Kf).card)
          obtain ⟨hc1, hcK⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨hcb, hc2⟩ := Finset.mem_erase.mp hc1
          obtain ⟨hca, _⟩ := Finset.mem_erase.mp hc2
          have hc_notK : c ∈ Kᶜ := fun h ↦ hcK ((Set.Finite.mem_toFinset _).mpr h)
          have hac : H.Adj a.1 c := by
            by_contra hnot
            exact hcb (hmiss1_all a.1 (hY_univ ▸ Finset.mem_univ _) c b.1 hca
              (fun h ↦ hab (Subtype.ext h.symm)) hnot hadj)
          have hbc : H.Adj b.1 c := by
            by_contra hnot
            exact hca (hmiss1_all b.1 (hY_univ ▸ Finset.mem_univ _) c a.1 hcb
              (fun h ↦ hab (Subtype.ext h)) hnot (fun h ↦ hadj h.symm))
          exact (Adj.reachable (show (H.induce Kᶜ).Adj a ⟨c, hc_notK⟩ from hac)).trans
            (Adj.reachable (show (H.induce Kᶜ).Adj ⟨c, hc_notK⟩ b from hbc.symm))
    exact exists_isPath_length_ge_of_card_degree_ge hH2 hxy (k := q) (by
      have heq : (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ q ≤ H.degree z) =
          (Finset.univ.erase x).erase y := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1, trivial⟩,
          fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2, by have := hY_deg z (hY_univ ▸ Finset.mem_univ _); omega⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  -- `Z.Nonempty`: pick `z0 ∈ Z` that has `N_Y(z0) ⊆ {x, y}` if one exists,
  -- else minimizing `|N_Y(z0)|`!
  have hZ_ne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ0
  have hex_z0 : ∃ z0 ∈ Z,
      (∀ z ∈ Z.erase z0, 2 ≤ (Y.filter fun w ↦ H.Adj w z).card) ∧
      (∀ z ∈ Z.erase z0, ∃ w ∈ Y, w ≠ x ∧ w ≠ y ∧ H.Adj w z) := by
    by_cases hbad : ∃ z0 ∈ Z, ∀ w ∈ Y, w ≠ x → w ≠ y → ¬ H.Adj w z0
    · obtain ⟨z0, hz0Z, hz0_bad⟩ := hbad
      refine ⟨z0, hz0Z, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨hzz0, hzZ⟩ := Finset.mem_erase.mp hz
        have hsub : (Y.erase x).erase y ⊆ Y.filter fun w ↦ H.Adj w z := fun w hw ↦ by
          obtain ⟨hwy, hwer⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwx, hwY⟩ := Finset.mem_erase.mp hwer
          refine Finset.mem_filter.mpr ⟨hwY, ?_⟩
          by_contra hnot
          exact hzz0 (hmiss1_all w hwY z z0
            (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hzZ))
            (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hz0Z))
            hnot (hz0_bad w hwY hwx hwy))
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
          Finset.card_erase_of_mem hxY] at h1; omega
      · obtain ⟨hzz0, hzZ⟩ := Finset.mem_erase.mp hz
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyY⟩),
            Finset.card_erase_of_mem hxY]; omega : 0 < ((Y.erase x).erase y).card)
        obtain ⟨hwy, hwer⟩ := Finset.mem_erase.mp hw
        obtain ⟨hwx, hwY⟩ := Finset.mem_erase.mp hwer
        refine ⟨w, hwY, hwx, hwy, ?_⟩
        by_contra hnot
        exact hzz0 (hmiss1_all w hwY z z0
          (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hzZ))
          (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hz0Z))
          hnot (hz0_bad w hwY hwx hwy))
    · push Not at hbad
      obtain ⟨z0, hz0Z, hz0_min⟩ :=
        Finset.exists_min_image Z (fun z ↦ (Y.filter fun w ↦ H.Adj w z).card) hZ_ne
      refine ⟨z0, hz0Z, fun z hz ↦ ?_, fun z hz ↦ hbad z (Finset.mem_erase.mp hz).2⟩
      obtain ⟨hzz0, hzZ⟩ := Finset.mem_erase.mp hz
      by_contra hlt; push Not at hlt
      have hmin := hz0_min z hzZ
      have hdisjF : Disjoint (Y.filter fun w ↦ ¬ H.Adj w z0) (Y.filter fun w ↦ ¬ H.Adj w z) :=
        Finset.disjoint_left.mpr fun w h1 h2 ↦ hzz0
          (hmiss1_all w (Finset.mem_filter.mp h1).1 z z0
            (fun h ↦
              Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_filter.mp h1).1 (h ▸ hzZ))
            (fun h ↦
              Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_filter.mp h1).1 (h ▸ hz0Z))
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      have hsum := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset (fun w ↦ ¬ H.Adj w z0) Y)
        (Finset.filter_subset (fun w ↦ ¬ H.Adj w z) Y))
      rw [Finset.card_union_of_disjoint hdisjF] at hsum
      have hs1 := Finset.card_filter_add_card_filter_not (s := Y) (p := fun w ↦ H.Adj w z0)
      have hs2 := Finset.card_filter_add_card_filter_not (s := Y) (p := fun w ↦ H.Adj w z)
      omega
  obtain ⟨z0, hz0Z, hZ1_deg, hZ1_not_xy⟩ := hex_z0
  -- Delete `z0`: `H1 = H.induce ({z0}ᶜ)` has `q + 2` vertices, `deg_{H1}(u) ≥ q` for all `u ∈ Y1`!
  let H1 := H.induce ({z0}ᶜ : Set V)
  have hH1_card : Fintype.card ({z0}ᶜ : Set V) = q + 2 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z0) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  let Y1 : Finset ({z0}ᶜ : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ Y
  let Z1 : Finset ({z0}ᶜ : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ Z.erase z0
  have hY1_card : Y1.card = Y.card := by
    have heq : Y1.image Subtype.val = Y := by
      ext w; simp only [Finset.mem_image, Y1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hw ↦
        ⟨⟨w, fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hw (h ▸ hz0Z)⟩, hw, rfl⟩⟩
    rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hZ1_card : Z1.card = Z.card - 1 := by
    have heq : Z1.image Subtype.val = Z.erase z0 := by
      ext w; simp only [Finset.mem_image, Z1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, hw, rfl⟩⟩
    rw [← Finset.card_erase_of_mem hz0Z, ← heq,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hxz0 : x ≠ z0 := fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hxY (h ▸ hz0Z)
  have hyz0 : y ≠ z0 := fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hyY (h ▸ hz0Z)
  have hdeg_Y1 : ∀ u ∈ Y1, ∀ v ∈ Y1, u ≠ v →
    Fintype.card ({z0}ᶜ : Set V) + 1 ≤ H1.degree u + H1.degree v := by
    intro u hu v hv _
    have hdeg_ge : ∀ a ∈ Y1, q ≤ H1.degree a := fun a ha ↦ by
      have haY : a.1 ∈ Y := (Finset.mem_filter.mp ha).2
      have hda := hY_deg a.1 haY
      rw [← H.card_neighborFinset_eq_degree] at hda
      have hsub : (H.neighborFinset a.1).erase z0 ⊆ (H1.neighborFinset a).image Subtype.val := by
        intro b hb
        obtain ⟨hbz0, hab⟩ := Finset.mem_erase.mp hb
        exact Finset.mem_image.mpr ⟨⟨b, hbz0⟩,
          (H1.mem_neighborFinset a ⟨b, hbz0⟩).mpr ((H.mem_neighborFinset a.1 b).mp hab), rfl⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        H1.card_neighborFinset_eq_degree] at h1
      have h2 := Finset.pred_card_le_card_erase (s := H.neighborFinset a.1) (a := z0)
      omega
    have := hdeg_ge u hu; have := hdeg_ge v hv; omega
  let H1' : SimpleGraph ({z0}ᶜ : Set V) :=
    H1 ⊔ SimpleGraph.fromEdgeSet {e | ∃ u ∈ Y1, ∃ v ∈ Y1, u ≠ v ∧ e = s(u, v)}
  have hP' : ∃ P : H1'.Walk ⟨x, hxz0⟩ ⟨y, hyz0⟩,
      P.IsPath ∧ P.length + 1 = Fintype.card ({z0}ᶜ : Set V) := by
    obtain ⟨P, hPp, _, hPl⟩ := exists_hamiltonian_path_of_clique_core (H := H1') Y1 Z1
      (Finset.disjoint_left.mpr fun a haY haZ ↦
        Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_filter.mp haY).2
          (Finset.mem_erase.mp (Finset.mem_filter.mp haZ).2).2)
      (fun a ha b hb hab ↦ Or.inr ⟨⟨a, ha, b, hb, hab, rfl⟩, hab⟩)
      (fun w hw a1 ha1 a2 ha2 h1 h2 ↦ Subtype.ext (hmiss1_all w.1 (Finset.mem_filter.mp hw).2
        a1.1 a2.1
        (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_filter.mp hw).2
          (h ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp ha1).2).2))
        (fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_filter.mp hw).2
          (h ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp ha2).2).2))
        (fun hadj ↦ h1 (Or.inl hadj)) (fun hadj ↦ h2 (Or.inl hadj))))
      (by omega) ⟨x, hxz0⟩ ⟨y, hyz0⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyY⟩)
      (fun h ↦ hxy (congrArg Subtype.val h))
      (fun z hz ↦ by
        have hz_er := (Finset.mem_filter.mp hz).2
        have h2 := hZ1_deg z.1 hz_er
        have hsub : (Y.filter fun w ↦ H.Adj w z.1) ⊆
            (Y1.filter fun w ↦ H1'.Adj w z).image Subtype.val := fun w hw ↦ by
          obtain ⟨hwY, hwz⟩ := Finset.mem_filter.mp hw
          have hwz0 : w ≠ z0 := fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hz0Z)
          exact Finset.mem_image.mpr ⟨⟨w, hwz0⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwY⟩, Or.inl hwz⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1; omega)
      (fun z hz ↦ by
        obtain ⟨w, hwY, hwx, hwy, hwz⟩ := hZ1_not_xy z.1 (Finset.mem_filter.mp hz).2
        have hwz0 : w ≠ z0 := fun h ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff hwY (h ▸ hz0Z)
        exact ⟨⟨w, hwz0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwY⟩,
          fun h ↦ hwx (congrArg Subtype.val h), fun h ↦ hwy (congrArg Subtype.val h), Or.inl hwz⟩)
    have hZ_pos : 0 < Z.card := Finset.card_pos.mpr hZ_ne
    exact ⟨P, hPp, by omega⟩
  obtain ⟨Q, hQp, hQl⟩ := exists_hamiltonian_path_of_clique_closure hdeg_Y1 hP'
  let QG : H.Walk x y := Q.map (Embedding.induce (G := H) ({z0}ᶜ : Set V)).toHom
  have hQlen : QG.length = Q.length := Walk.length_map _ _
  exact ⟨QG, hQp.map Subtype.val_injective, by omega⟩

/-! ### 2. Small-`M` Path Block Extraction (`H₂ = B[D ∪ R_out,2]`) -/

/-- **Small-`M` path block extraction**: in a finite `2`-connected graph `B` with a longest cycle
`D` of length `≥ q + 2` (`4 ≤ q`) and a threshold-`q` Menger matching `(a, b, P, R, r)` with
empty reachable exterior (`Q = ∅`) and `2 * (|U_D| + k) < q + 2`, the induced subgraph
`H₂ = B[D ∪ R_out,2]` has vertex set `AD ⊇ V(D)` in which every pair of distinct vertices is
joined by a simple path inside `AD` of length at least `q`. -/
theorem exists_isPath_length_ge_of_small_M [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    {q : ℕ} (hq : 4 ≤ q) (hqt : q + 2 ≤ D.length)
    {k : ℕ} (a b : Fin k → V) (P : ∀ i : Fin k, B.Walk (a i) (b i))
    {R : Finset V} {r : Fin k → V}
    (ha_WD : ∀ i : Fin k, a i ∈ D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset))
    (hP_meet_D : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support.toFinset → z = a i)
    (hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support)
    (hr_supp : ∀ i : Fin k, r i ∈ (P i).support)
    (hR_eq_img : R = Finset.univ.image r)
    (hWD_nbr_sub : ∀ w ∈ (D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)) \ R,
      ∀ y : V, B.Adj w y → y ∈ D.support.toFinset ∨
        y ∈ R \ (D.support.toFinset \
          ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)))
    (har_adj : ∀ i : Fin k, r i ∈ R \ (D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)) →
      B.Adj (a i) (r i))
    (hsmallM : 2 * (((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩
      D.support.toFinset).card + k) < q + 2) :
    ∃ AD : Finset V, D.support.toFinset ⊆ AD ∧
      ∀ x ∈ AD, ∀ y ∈ AD, x ≠ y →
        ∃ Q : B.Walk x y, Q.IsPath ∧ q ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ AD := by
  classical
  let Dset : Finset V := D.support.toFinset
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ q
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  change 2 * (UD.card + k) < q + 2 at hsmallM
  have hDcard : Dset.card = D.length := by
    have hnd : D.support.tail.Nodup := hD.support_nodup
    have hsp : D.support = v₀ :: D.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil D)).symm
      rwa [Walk.head_support] at h
    have hv0_mem : v₀ ∈ D.support.tail := by
      have hlast : D.support.getLast (Walk.support_ne_nil D) = v₀ := Walk.getLast_support D
      have htail_ne : D.support.tail ≠ [] := by
        intro hemp; have hlen := Walk.length_support D
        rw [hsp, hemp] at hlen; simp only [List.length_cons, List.length_nil] at hlen
        have := hD.three_le_length; omega
      have hlast_eq : D.support.tail.getLast htail_ne = v₀ :=
        (List.getLast_tail htail_ne).trans hlast
      have hmem := List.getLast_mem htail_ne
      rwa [hlast_eq] at hmem
    have hto : D.support.toFinset = D.support.tail.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [hsp, List.mem_cons]; exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hv0_mem) id, Or.inr⟩
    rw [show Dset = D.support.toFinset from rfl, hto, List.toFinset_card_of_nodup hnd]
    have hlen := Walk.length_support D; rw [hsp, List.length_cons] at hlen; omega
  let Rout2 : Finset V := (R \ WD).filter fun v ↦ 2 ≤ (B.neighborFinset v ∩ Dset).card
  let AD : Finset V := Dset ∪ Rout2
  have hD_sub_AD : Dset ⊆ AD := Finset.subset_union_left
  have hRout2_disj_D : Disjoint Dset Rout2 := by
    refine Finset.disjoint_left.mpr fun v hvD hvR ↦ ?_
    obtain ⟨hvR_mem, hvnotWD⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hvR).1
    rw [hR_eq_img] at hvR_mem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvR_mem
    have hEq : r i = a i := hP_meet_D i (r i) (hr_supp i) hvD
    exact hvnotWD (hEq ▸ ha_WD i)
  have hAD_card : AD.card = Dset.card + Rout2.card := Finset.card_union_of_disjoint hRout2_disj_D
  -- Step 1: `H2 := B.induce (AD : Set V)` is `2`-connected!
  let H2 := B.induce (AD : Set V)
  have hH2_2 : H2.IsVertexConnected 2 := by
    -- Deleting any `≤ 1` vertex from `AD` leaves `Dset \ K` connected (since `D` is a cycle),
    -- and every `v ∈ Rout2 \ K` has `≥ 2` neighbors in `Dset`, hence at least one in `Dset \ K`!
    have hD_conn_erase : ∀ (K : Set (AD : Set V)), K.encard < 2 →
        ∀ a b : (Kᶜ : Set (AD : Set V)), a.1.1 ∈ Dset → b.1.1 ∈ Dset →
          (H2.induce Kᶜ).Reachable a b := by
      intro K hK a b haD hbD
      -- Simply walk around `D` either forward or backward, avoiding the at-most-1 vertex of `K`!
      have hK_le1 : ∀ c1 c2 : (AD : Set V), c1 ∈ K → c2 ∈ K → c1 = c2 := fun c1 c2 h1 h2 ↦ by
        by_contra hne
        have hsub : ({c1, c2} : Set (AD : Set V)) ⊆ K := by
          intro t ht; rcases ht with rfl | rfl <;> assumption
        have h2le : (2 : ℕ∞) ≤ K.encard := by
          calc (2 : ℕ∞) = ({c1, c2} : Set (AD : Set V)).encard := by
                rw [Set.encard_pair hne]
            _ ≤ K.encard := Set.encard_le_encard hsub
        exact absurd hK (not_lt.mpr h2le)
      -- Split `D` at `a.1.1` into a cycle `Da` based at `a.1.1`, then take the two arcs to `b.1.1`!
      have ha_supp : a.1.1 ∈ D.support := List.mem_toFinset.mp haD
      have hb_supp : b.1.1 ∈ D.support := List.mem_toFinset.mp hbD
      let Da : B.Walk a.1.1 a.1.1 := D.rotate a.1.1 ha_supp
      have hDa_cyc : Da.IsCycle := hD.rotate ha_supp
      have hb_Da : b.1.1 ∈ Da.support := (Walk.mem_support_rotate_iff D a.1.1 ha_supp).mpr hb_supp
      let arc1 : B.Walk a.1.1 b.1.1 := Da.takeUntil b.1.1 hb_Da
      let arc2 : B.Walk b.1.1 a.1.1 := Da.dropUntil b.1.1 hb_Da
      have h_in_D : ∀ z ∈ Da.support, z ∈ Dset := fun z hz ↦
        List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff D a.1.1 ha_supp).mp hz)
      have h_lift : ∀ (x y : V) (p : B.Walk x y) (hx : x ∈ AD) (hy : y ∈ AD)
          (hxK : (⟨x, hx⟩ : (AD : Set V)) ∈ Kᶜ) (hyK : (⟨y, hy⟩ : (AD : Set V)) ∈ Kᶜ),
          (∀ z ∈ p.support, z ∈ AD) →
            (∀ z ∈ p.support, ∀ (hz : z ∈ AD), (⟨z, hz⟩ : (AD : Set V)) ∉ K) →
          (H2.induce Kᶜ).Reachable ⟨⟨x, hx⟩, hxK⟩ ⟨⟨y, hy⟩, hyK⟩ := by
        intro x y p
        induction p with
        | nil =>
          intro _ _ _ _ _ _; exact Reachable.refl _
        | @cons x1 x2 x3 hadj rest ih =>
          intro hx1 hx3 hx1K hx3K hpAD hpK
          have hx2AD : x2 ∈ AD := hpAD x2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          have hx2K : (⟨x2, hx2AD⟩ : (AD : Set V)) ∈ Kᶜ :=
            hpK x2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)) hx2AD
          exact (Adj.reachable (show (H2.induce Kᶜ).Adj ⟨⟨x1, hx1⟩, hx1K⟩
              ⟨⟨x2, hx2AD⟩, hx2K⟩ from hadj)).trans
            (ih hx2AD hx3 hx2K hx3K
              (fun z hz ↦ hpAD z (List.mem_cons_of_mem _ hz))
              (fun z hz ↦ hpK z (List.mem_cons_of_mem _ hz)))
      by_cases harc1 : ∀ z ∈ arc1.support, ∀ (hz : z ∈ AD), (⟨z, hz⟩ : (AD : Set V)) ∉ K
      · exact h_lift a.1.1 b.1.1 arc1 a.1.2 b.1.2 a.2 b.2 (fun z hz ↦
          hD_sub_AD (h_in_D z (Walk.support_takeUntil_subset_support Da hb_Da hz)))
          harc1
      · push Not at harc1
        obtain ⟨c, hc_arc1, hcAD, hcK⟩ := harc1
        -- `c ∈ K` is an internal vertex of `arc1` (since `a, b ∉ K`), so `c ∉ arc2.support`!
        have hca : c ≠ a.1.1 := fun h ↦
          a.2 (show a.1 ∈ K from (Subtype.ext h.symm : a.1 = ⟨c, hcAD⟩) ▸ hcK)
        have hcb : c ≠ b.1.1 := fun h ↦
          b.2 (show b.1 ∈ K from (Subtype.ext h.symm : b.1 = ⟨c, hcAD⟩) ▸ hcK)
        have hc_not_arc2 : c ∉ arc2.support := by
          intro hc_arc2
          have hcat : Da = arc1.append arc2 := (Walk.take_spec Da hb_Da).symm
          have hnd : Da.support.tail.Nodup := hDa_cyc.support_nodup
          have hsp_app : Da.support = arc1.support ++ arc2.support.tail := by
            rw [hcat, Walk.support_append]
          have hsp1 : arc1.support = a.1.1 :: arc1.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil arc1)).symm
            rwa [Walk.head_support] at h
          have hsp2 : arc2.support = b.1.1 :: arc2.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil arc2)).symm
            rwa [Walk.head_support] at h
          have hc_t1 : c ∈ arc1.support.tail := by
            rw [hsp1, List.mem_cons] at hc_arc1; exact hc_arc1.resolve_left hca
          have hc_t2 : c ∈ arc2.support.tail := by
            rw [hsp2, List.mem_cons] at hc_arc2; exact hc_arc2.resolve_left hcb
          have htail_eq : Da.support.tail = arc1.support.tail ++ arc2.support.tail := by
            rw [hsp_app, hsp1, List.cons_append, List.tail_cons, List.tail_cons]
          rw [htail_eq, List.nodup_append] at hnd
          exact hnd.2.2 c hc_t1 c hc_t2 rfl
        have harc2 : ∀ z ∈ arc2.support, ∀ (hz : z ∈ AD), (⟨z, hz⟩ : (AD : Set V)) ∉ K := by
          intro z hz hzAD hzK
          have hzc : z = c := congrArg Subtype.val (hK_le1 ⟨z, hzAD⟩ ⟨c, hcAD⟩ hzK hcK)
          exact hc_not_arc2 (hzc ▸ hz)
        exact (h_lift b.1.1 a.1.1 arc2 b.1.2 a.1.2 b.2 a.2 (fun z hz ↦
          hD_sub_AD (h_in_D z (Walk.support_dropUntil_subset_support Da hb_Da hz)))
          harc2).symm
    rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype AD (fun _ ↦ by simp)]
               exact_mod_cast (by omega : 3 ≤ AD.card), fun K hK a b ↦ ?_⟩
    -- Every vertex `u ∈ Kᶜ` reaches some vertex of `Dset` in `H2.induce Kᶜ`!
    have hreach_D : ∀ u : (Kᶜ : Set (AD : Set V)),
        ∃ d : (Kᶜ : Set (AD : Set V)), d.1.1 ∈ Dset ∧ (H2.induce Kᶜ).Reachable u d := by
      intro u
      by_cases huD : u.1.1 ∈ Dset
      · exact ⟨u, huD, Reachable.refl _⟩
      · have huR2 : u.1.1 ∈ Rout2 := (Finset.mem_union.mp u.1.2).resolve_left huD
        have hdeg2 : 2 ≤ (B.neighborFinset u.1.1 ∩ Dset).card := (Finset.mem_filter.mp huR2).2
        -- Since `K.encard < 2`,
        -- at least one neighbor `d ∈ B.neighborFinset u.1.1 ∩ Dset` is not in `K`!
        have hex_d : ∃ d, ∃ hd : d ∈ B.neighborFinset u.1.1 ∩ Dset,
            (⟨d, hD_sub_AD (Finset.mem_inter.mp hd).2⟩ : (AD : Set V)) ∉ K := by
          by_contra hall; push Not at hall
          have hsub : (B.neighborFinset u.1.1 ∩ Dset).attach.image
              (fun z ↦ (⟨z.1, hD_sub_AD (Finset.mem_inter.mp z.2).2⟩ : (AD : Set V))) ⊆
              (Set.toFinite K).toFinset := fun t ht ↦ by
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
            exact (Set.Finite.mem_toFinset _).mpr (hall z.1 z.2)
          have hinj : Function.Injective (fun z : {x // x ∈ B.neighborFinset u.1.1 ∩ Dset} ↦
              (⟨z.1, hD_sub_AD (Finset.mem_inter.mp z.2).2⟩ : (AD : Set V))) :=
            fun _ _ h ↦ Subtype.ext (congrArg (fun t : (AD : Set V) ↦ t.1) h)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach] at h1
          have hK_le1 : ((Set.toFinite K).toFinset.card : ℕ∞) < 2 := by
            rw [← Set.encard_coe_eq_coe_finsetCard]; convert hK; ext z; simp
          have hK_lt2 : (Set.toFinite K).toFinset.card < 2 := by exact_mod_cast hK_le1
          omega
        obtain ⟨d, hd, hdK⟩ := hex_d
        obtain ⟨hud, hdD⟩ := Finset.mem_inter.mp hd
        rw [B.mem_neighborFinset] at hud
        exact ⟨⟨⟨d, hD_sub_AD hdD⟩, hdK⟩, hdD,
          Adj.reachable (show (H2.induce Kᶜ).Adj u ⟨⟨d, hD_sub_AD hdD⟩, hdK⟩ from hud)⟩
    obtain ⟨da, hdaD, hra⟩ := hreach_D a
    obtain ⟨db, hdbD, hrb⟩ := hreach_D b
    exact hra.trans ((hD_conn_erase K hK da db hdaD hdbD).trans hrb.symm)
  -- Step 2: Build high-degree core `Y := (Dset \ M) ∪ A2` inside `H2`!
  let M : Finset V := UD ∪ Finset.univ.image a
  have ha_inj : Function.Injective a := fun i j hEq ↦ by
    by_contra hne
    let s : List V := (P j).support
    have hmem : a j ∈ s := Walk.start_mem_support (P j)
    rw [← hEq] at hmem
    exact List.disjoint_left.mp (hP_disj hne) (Walk.start_mem_support (P i)) hmem
  have hM_card : M.card ≤ UD.card + k := by
    have h1 := Finset.card_union_le UD (Finset.univ.image a)
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin] at h1; exact h1
  let I2 : Finset (Fin k) := Finset.univ.filter fun i ↦ r i ∈ Rout2
  let A2 : Finset V := I2.image a
  have hA2_card : Rout2.card ≤ A2.card := by
    rw [Finset.card_image_of_injective _ ha_inj]
    have hsub : Rout2 ⊆ I2.image r := fun v hv ↦ by
      have hvR : v ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
      rw [hR_eq_img] at hvR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvR
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := r) (s := I2)
    omega
  let YV : Finset V := (Dset \ M) ∪ A2
  have hYV_sub_D : YV ⊆ Dset := Finset.union_subset Finset.sdiff_subset (fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_sdiff.mp (ha_WD i)).1)
  have hYV_disj : Disjoint (Dset \ M) A2 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
    exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,
      Finset.mem_univ _, rfl⟩))
  have hYV_card : AD.card - M.card ≤ YV.card := by
    rw [Finset.card_union_of_disjoint hYV_disj]
    have h1 := Finset.le_card_sdiff M Dset
    omega
  -- Every `w ∈ YV` has `deg_{H2}(w) = deg_B(w) ≥ q + 1`!
  have hYV_deg : ∀ (w : V) (hw : w ∈ YV), q + 1 ≤ H2.degree ⟨w, hD_sub_AD (hYV_sub_D hw)⟩ := by
    intro w hw
    have hwWD : w ∈ WD := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1,
          fun hUD ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hUD)⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact ha_WD i
    have hw_deg : q + 1 ≤ B.degree w := by
      by_contra hlt; push Not at hlt
      exact (Finset.mem_sdiff.mp hwWD).2 (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, (Finset.mem_sdiff.mp hwWD).1⟩)
    have hw_notR : w ∉ R := fun hwR ↦ by
      rw [hR_eq_img] at hwR; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwR
      have hEq : r j = a j := hP_meet_D j (r j) (hr_supp j) (Finset.mem_sdiff.mp hwWD).1
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩))
      · obtain ⟨i, hiI2, hiEq⟩ := Finset.mem_image.mp h2
        have hij : i = j := ha_inj (hiEq.trans hEq)
        subst hij
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiI2).2).1).2
          (hEq ▸ ha_WD i)
    have hN_sub : B.neighborFinset w ⊆ (H2.neighborFinset ⟨w,
      hD_sub_AD (hYV_sub_D hw)⟩).image Subtype.val := by
      intro z hz
      have hwz : B.Adj w z := (B.mem_neighborFinset w z).mp hz
      have hzAD : z ∈ AD := by
        rcases hWD_nbr_sub w (Finset.mem_sdiff.mpr ⟨hwWD, hw_notR⟩) z hwz with hzD | hzR
        · exact hD_sub_AD hzD
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzR, ?_⟩)
          by_contra hlt; push Not at hlt
          have hzR_mem := (Finset.mem_sdiff.mp hzR).1
          rw [hR_eq_img] at hzR_mem; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzR_mem
          have haj_adj : B.Adj (a j) (r j) := har_adj j hzR
          have haj_in : a j ∈ B.neighborFinset (r j) ∩ Dset := Finset.mem_inter.mpr
            ⟨(B.mem_neighborFinset _ _).mpr haj_adj.symm, (Finset.mem_sdiff.mp (ha_WD j)).1⟩
          have hw_in : w ∈ B.neighborFinset (r j) ∩ Dset := Finset.mem_inter.mpr
            ⟨(B.mem_neighborFinset _ _).mpr hwz.symm, hYV_sub_D hw⟩
          have hw_eq : w = a j := by
            by_contra hne
            have h2le : 2 ≤ (B.neighborFinset (r j) ∩ Dset).card := by
              have h1 :=
                Finset.card_le_card (show ({w, a j} : Finset V) ⊆ B.neighborFinset (r j) ∩ Dset from
                fun t ht ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption)
              rw [Finset.card_pair hne] at h1; exact h1
            omega
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hw_eq.symm⟩))
          · obtain ⟨i, hiI2, hiEq⟩ := Finset.mem_image.mp h2
            have hij : i = j := ha_inj (hiEq.trans hw_eq)
            subst hij
            have hge2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hiI2).2).2
            omega
      exact Finset.mem_image.mpr ⟨⟨z, hzAD⟩, (H2.mem_neighborFinset _ _).mpr hwz, rfl⟩
    have h1 := Finset.card_le_card hN_sub
    rw [B.card_neighborFinset_eq_degree, Finset.card_image_of_injective _ Subtype.val_injective,
      H2.card_neighborFinset_eq_degree] at h1
    omega
  -- Step 3: For every `x ≠ y ∈ AD`, lift a simple `(x, y)`-path of length `≥ q` in `H2` to `B`!
  refine ⟨AD, hD_sub_AD, fun x hxAD y hyAD hxy ↦ ?_⟩
  let Y2 : Finset (AD : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ YV
  have hY2_card : Y2.card = YV.card := by
    have heq : Y2.image Subtype.val = YV := by
      ext w; simp only [Finset.mem_image, Y2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hw ↦ ⟨⟨w, hD_sub_AD (hYV_sub_D hw)⟩, hw, rfl⟩⟩
    rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hH2_card : Fintype.card (AD : Set V) = AD.card :=
    Fintype.card_of_subtype AD (fun _ ↦ by simp)
  have hex_H2 : ∃ Q : H2.Walk ⟨x, hxAD⟩ ⟨y, hyAD⟩, Q.IsPath ∧ q ≤ Q.length := by
    by_cases hboth : x ∈ YV ∧ y ∈ YV ∧ AD.card ≤ q + 3
    · exact exists_isPath_length_ge_of_small_order_endpoints_in_Y hq (by omega) (by omega)
        (Y := Y2) (by omega)
        (fun a ha ↦ by
          have hda := hYV_deg a.1 (Finset.mem_filter.mp ha).2
          rwa [show (⟨a.1, hD_sub_AD (hYV_sub_D (Finset.mem_filter.mp ha).2)⟩ : (AD : Set V)) = a
            from Subtype.ext rfl] at hda)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2.1⟩)
        (fun h ↦ hxy (congrArg Subtype.val h))
    · refine exists_isPath_length_ge_of_card_degree_ge hH2_2 (fun h ↦
      hxy (congrArg Subtype.val h)) (k := q) ?_
      have hsub : (Y2.erase ⟨x, hxAD⟩).erase ⟨y, hyAD⟩ ⊆
          Finset.univ.filter fun a : (AD : Set V) ↦
            a ≠ ⟨x, hxAD⟩ ∧ a ≠ ⟨y, hyAD⟩ ∧ q ≤ H2.degree a := fun a ha ↦ by
        obtain ⟨hay, ha1⟩ := Finset.mem_erase.mp ha
        obtain ⟨hax, haY2⟩ := Finset.mem_erase.mp ha1
        have hda := hYV_deg a.1 (Finset.mem_filter.mp haY2).2
        rw [show (⟨a.1, hD_sub_AD (hYV_sub_D (Finset.mem_filter.mp haY2).2)⟩ : (AD : Set V)) = a
          from Subtype.ext rfl] at hda
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hay, by omega⟩
      have hle := Finset.card_le_card hsub
      by_cases hxY : x ∈ YV
      · by_cases hyY : y ∈ YV
        · have hAD4 : q + 4 ≤ AD.card := by
            by_contra hlt; exact hboth ⟨hxY, hyY, by omega⟩
          have h1 := Finset.pred_card_le_card_erase (s := Y2.erase ⟨x, hxAD⟩) (a := ⟨y, hyAD⟩)
          have h2 := Finset.pred_card_le_card_erase (s := Y2) (a := ⟨x, hxAD⟩)
          omega
        · have hyNot : (⟨y, hyAD⟩ : (AD : Set V)) ∉ Y2.erase ⟨x, hxAD⟩ := fun h ↦
            hyY (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
          rw [Finset.erase_eq_of_notMem hyNot] at hle
          have h2 := Finset.pred_card_le_card_erase (s := Y2) (a := ⟨x, hxAD⟩)
          omega
      · have hxNot : (⟨x, hxAD⟩ : (AD : Set V)) ∉ Y2 := fun h ↦ hxY (Finset.mem_filter.mp h).2
        rw [Finset.erase_eq_of_notMem hxNot] at hle
        have h1 := Finset.pred_card_le_card_erase (s := Y2) (a := ⟨y, hyAD⟩)
        omega
  obtain ⟨Q, hQp, hQl⟩ := hex_H2
  let QG : B.Walk x y := Q.map (Embedding.induce (G := B) (AD : Set V)).toHom
  have hQlen : QG.length = Q.length := Walk.length_map _ _
  refine ⟨QG, hQp.map Subtype.val_injective, by omega, fun z hz ↦ ?_⟩
  have hm : z ∈ (Q.map (Embedding.induce (G := B) (AD : Set V)).toHom).support := hz
  rw [Walk.support_map, List.mem_map] at hm
  obtain ⟨u, _, rfl⟩ := hm
  exact u.2

end PaperLib.SimpleGraph
