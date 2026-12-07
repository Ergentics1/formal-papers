/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath2
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ENat.Basic
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath4a
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath4

/-!
# Li–Ning (2021) Theorem 1.1 Helpers: Claim 9 (`|Y| = 1`)

This module completes the proof of Li and Ning's 2021 Theorem 1.1 (*J. Combin. Theory Ser. B*
**149**, 166–195, arXiv:2002.04198): in any `2`-connected finite graph `G` on `n` vertices and
distinct vertices `x, y`, if at least `(n - 1) / 2` vertices outside `{x, y}` have degree at least
`k`, then `G` contains a simple `(x, y)`-path of length at least `k`.

## Main declarations

* `PaperLib.SimpleGraph.isVertexConnected_two_add_edge_two_blocks`: adding an edge between
  non-cut-vertices of two nonseparable blocks sharing a cut-vertex produces a `2`-connected graph.
* `PaperLib.SimpleGraph.liNing_claim9_case_singleton`: eliminates the case where the block `B ∋ y`
  of `G - {x, x'}` is an end-block (`|Y| = 1`).
* `PaperLib.SimpleGraph.liNing_final_step`: eliminates the remaining case `|Y| ≥ 2` by bounding
  feasible vertices in each branch `S c` and applying induction on `G[B]` at threshold `k - 3`.
* `PaperLib.SimpleGraph.exists_isPath_length_ge_of_card_degree_ge`: full Li–Ning (2021)
  Theorem 1.1 via well-founded lexicographic induction on `(k, n, e, n^3 - ∑ deg^2)`.
-/

public section

open _root_.SimpleGraph Finset

namespace PaperLib.SimpleGraph

universe u

variable {V : Type u}

/-! ### 1. Reusable `2`-Connectivity Helpers -/

/-- Adding an edge between non-cut-vertices `u ∈ B₁ \ {y'}` and `y ∈ B \ {y'}` of two nonseparable
blocks `B, B₁` sharing only `y'` yields a `2`-connected graph. -/
theorem isVertexConnected_two_add_edge_two_blocks {W : Type u} [Finite W]
    {H : SimpleGraph W} {B B₁ : Finset W} {y' y u : W}
    (hy'B : y' ∈ B) (hy'B₁ : y' ∈ B₁) (hyB : y ∈ B) (hyy' : y ≠ y')
    (huB₁ : u ∈ B₁) (huy' : u ≠ y')
    (hcover : ∀ w : W, w ∈ B ∨ w ∈ B₁)
    (hinter : ∀ w : W, w ∈ B → w ∈ B₁ → w = y')
    (hB_ns : (B.card = 2 ∧ H.Adj y' y) ∨ (H.induce (B : Set W)).IsVertexConnected 2)
    (hB₁_ns : (B₁.card = 2 ∧ H.Adj y' u) ∨ (H.induce (B₁ : Set W)).IsVertexConnected 2) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, y)}).IsVertexConnected 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let H' : SimpleGraph W := H ⊔ SimpleGraph.fromEdgeSet {s(u, y)}
  have huy : u ≠ y := fun h ↦ huy' (hinter u (h ▸ hyB) huB₁)
  have huy_adj : H'.Adj u y := Or.inr ⟨Set.mem_singleton _, huy⟩
  have hB_card2 : 2 ≤ B.card := by
    have h1 := Finset.card_le_card (show ({y', y} : Finset W) ⊆ B from fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    rw [Finset.card_pair hyy'.symm] at h1; exact h1
  have hB₁_card2 : 2 ≤ B₁.card := by
    have h1 := Finset.card_le_card (show ({y', u} : Finset W) ⊆ B₁ from fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    rw [Finset.card_pair huy'.symm] at h1; exact h1
  have hcard3 : 3 ≤ Fintype.card W := by
    have hsub : ({y', y, u} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hyy'.symm, huy'.symm]),
      Finset.card_pair huy.symm, Finset.card_univ] at h1
    exact h1
  -- Deleting any vertex `v` from a nonseparable block `X` leaves `X \ {v}` connected in `H - v`.
  have hns_conn : ∀ (X : Finset W) (a0 : W), y' ∈ X → a0 ∈ X → a0 ≠ y' →
      ((X.card = 2 ∧ H.Adj y' a0) ∨ (H.induce (X : Set W)).IsVertexConnected 2) →
      ∀ (v : W) (a b : ({v}ᶜ : Set W)), a.1 ∈ X → b.1 ∈ X →
        (H'.induce ({v}ᶜ : Set W)).Reachable a b := by
    intro X a0 hy'X ha0X ha0y' hns v a b haX hbX
    rcases hns with ⟨hcard2, hadj⟩ | h2X
    · have hXeq : X = {y', a0} := (Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair ha0y'.symm, hcard2])).symm
      rw [hXeq, Finset.mem_insert, Finset.mem_singleton] at haX hbX
      rcases haX with ha1 | ha1 <;> rcases hbX with hb1 | hb1
      · have : a = b := Subtype.ext (ha1.trans hb1.symm); rw [this]
      · exact Adj.reachable (Or.inl (show H.Adj a.1 b.1 from ha1.symm ▸ hb1.symm ▸ hadj))
      · exact Adj.reachable (Or.inl (show H.Adj a.1 b.1 from ha1.symm ▸ hb1.symm ▸ hadj.symm))
      · have : a = b := Subtype.ext (ha1.trans hb1.symm); rw [this]
    · by_cases hvX : v ∈ X
      · have hconn_v :=
          (isVertexConnected_iff.mp h2X).2 (by simp : ({⟨v, hvX⟩} : Set (X : Set W)).encard < 2)
        have ha_ne : (⟨a.1, haX⟩ : (X : Set W)) ∈ ({⟨v, hvX⟩}ᶜ : Set (X : Set W)) :=
          fun h ↦ a.2 (congrArg Subtype.val h)
        have hb_ne : (⟨b.1, hbX⟩ : (X : Set W)) ∈ ({⟨v, hvX⟩}ᶜ : Set (X : Set W)) :=
          fun h ↦ b.2 (congrArg Subtype.val h)
        obtain ⟨p⟩ := hconn_v ⟨⟨a.1, haX⟩, ha_ne⟩ ⟨⟨b.1, hbX⟩, hb_ne⟩
        let f : (H.induce (X : Set W)).induce ({⟨v, hvX⟩}ᶜ : Set (X : Set W)) →g
            H'.induce ({v}ᶜ : Set W) :=
          ⟨fun z ↦ ⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩, fun {_ _} h ↦ Or.inl h⟩
        exact ⟨p.map f⟩
      · have hconn :=
          (isVertexConnected_iff.mp h2X).2 (by simp : (∅ : Set (X : Set W)).encard < 2)
        obtain ⟨p⟩ := hconn ⟨⟨a.1, haX⟩, by simp⟩ ⟨⟨b.1, hbX⟩, by simp⟩
        let f : (H.induce (X : Set W)).induce (∅ᶜ : Set (X : Set W)) →g
            H'.induce ({v}ᶜ : Set W) :=
          ⟨fun z ↦ ⟨z.1.1, fun h ↦ hvX (h ▸ z.1.2)⟩, fun {_ _} h ↦ Or.inl h⟩
        exact ⟨p.map f⟩
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard3, fun K hK ↦ ?_⟩
  have hK1 : K.encard ≤ 1 := by
    have : K.encard < 2 := hK
    have hfin : K.Finite := Set.toFinite K
    rw [← hfin.cast_ncard_eq] at this ⊢
    have hlt2 : K.ncard < 2 := by exact_mod_cast this
    exact_mod_cast (show K.ncard ≤ 1 by omega)
  by_cases hK0 : K = ∅
  · subst hK0
    intro a b
    have hreach_y' : ∀ z : (∅ᶜ : Set W), (H'.induce (∅ᶜ : Set W)).Reachable z ⟨y', by simp⟩ := by
      intro z
      have h1 : ∀ (X : Finset W) (a0 : W), y' ∈ X → a0 ∈ X → a0 ≠ y' →
          ((X.card = 2 ∧ H.Adj y' a0) ∨ (H.induce (X : Set W)).IsVertexConnected 2) →
          z.1 ∈ X → (H'.induce (∅ᶜ : Set W)).Reachable z ⟨y', by simp⟩ := by
        intro X a0 hy'X ha0X ha0y' hns hzX
        rcases hns with ⟨hcard2, hadj⟩ | h2X
        · have hXeq : X = {y', a0} := (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair ha0y'.symm, hcard2])).symm
          rw [hXeq, Finset.mem_insert, Finset.mem_singleton] at hzX
          rcases hzX with h1 | h1
          · have : z = ⟨y', by simp⟩ := Subtype.ext h1; rw [this]
          · exact Adj.reachable (Or.inl (show H.Adj z.1 y' from h1.symm ▸ hadj.symm))
        · have hconn :=
            (isVertexConnected_iff.mp h2X).2 (by simp : (∅ : Set (X : Set W)).encard < 2)
          obtain ⟨p⟩ := hconn ⟨⟨z.1, hzX⟩, by simp⟩ ⟨⟨y', hy'X⟩, by simp⟩
          let f : (H.induce (X : Set W)).induce (∅ᶜ : Set (X : Set W)) →g
              H'.induce (∅ᶜ : Set W) :=
            ⟨fun t ↦ ⟨t.1.1, by simp⟩, fun {_ _} h ↦ Or.inl h⟩
          exact ⟨p.map f⟩
      rcases hcover z.1 with hzB | hzB₁
      · exact h1 B y hy'B hyB hyy' hB_ns hzB
      · exact h1 B₁ u hy'B₁ huB₁ huy' hB₁_ns hzB₁
    exact (hreach_y' a).trans (hreach_y' b).symm
  · obtain ⟨v, hvK⟩ := Set.nonempty_iff_ne_empty.mpr hK0
    have hKeq : K = {v} := by
      have hfin : K.Finite := Set.toFinite K
      have hnc1 : K.ncard = 1 := by
        have hpos : 0 < K.ncard := (Set.ncard_pos hfin).mpr ⟨v, hvK⟩
        have hle : K.ncard ≤ 1 := by rw [← hfin.cast_ncard_eq] at hK1; exact_mod_cast hK1
        omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hnc1
      rw [hw] at hvK; rw [← Set.mem_singleton_iff.mp hvK] at hw; exact hw
    subst hKeq
    intro a b
    by_cases hvy' : v = y'
    · subst hvy'
      have hreach_y : ∀ z : ({v}ᶜ : Set W), (H'.induce ({v}ᶜ : Set W)).Reachable z ⟨y, hyy'⟩ := by
        intro z
        rcases hcover z.1 with hzB | hzB₁
        · exact hns_conn B y hy'B hyB hyy' hB_ns v z ⟨y, hyy'⟩ hzB hyB
        · exact (hns_conn B₁ u hy'B₁ huB₁ huy' hB₁_ns v z ⟨u, huy'⟩ hzB₁ huB₁).trans
            (Adj.reachable huy_adj)
      exact (hreach_y a).trans (hreach_y b).symm
    · have hreach_y' : ∀ z : ({v}ᶜ : Set W),
          (H'.induce ({v}ᶜ : Set W)).Reachable z ⟨y', Ne.symm hvy'⟩ := by
        intro z
        rcases hcover z.1 with hzB | hzB₁
        · exact hns_conn B y hy'B hyB hyy' hB_ns v z ⟨y', Ne.symm hvy'⟩ hzB hy'B
        · exact hns_conn B₁ u hy'B₁ huB₁ huy' hB₁_ns v z ⟨y', Ne.symm hvy'⟩ hzB₁ hy'B₁
      exact (hreach_y' a).trans (hreach_y' b).symm

/-- Private helper: lifts Lemma 3.2(iv) on `G - x` directly to `G[C ∪ {x', c}] + x'c` in `V`. -/
theorem isVertexConnected_two_two_cut_in_Gx [DecidableEq V]
    {G : SimpleGraph V} {x x' c : V}
    (hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2)
    (hxx' : x' ≠ x) (hcx : c ≠ x) (hx'c : x' ≠ c)
    {C : Finset V} (hC_ne : C.Nonempty) (hxC : x ∉ C) (hx'C : x' ∉ C) (hcC : c ∉ C)
    (hC_cl : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ c → b ∈ C) :
    let U : Finset V := insert x' (insert c C)
    ((G.induce (U : Set V)) ⊔ SimpleGraph.fromEdgeSet
      {s(⟨x', Finset.mem_insert_self _ _⟩,
        ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}).IsVertexConnected 2 := by
  classical
  let CH : Finset ({x}ᶜ : Set V) := C.attach.image fun a ↦ ⟨a.1, fun h ↦ hxC (h ▸ a.2)⟩
  have hCH_ne : CH.Nonempty := by
    obtain ⟨w, hw⟩ := hC_ne
    exact ⟨⟨w, fun h ↦ hxC (h ▸ hw)⟩,
      Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hx'CH : (⟨x', hxx'⟩ : ({x}ᶜ : Set V)) ∉ CH := fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have h1 : a.1 = x' := congrArg Subtype.val ha; exact hx'C (h1 ▸ a.2)
  have hcCH : (⟨c, hcx⟩ : ({x}ᶜ : Set V)) ∉ CH := fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have h1 : a.1 = c := congrArg Subtype.val ha; exact hcC (h1 ▸ a.2)
  have hCH_cl : ∀ a ∈ CH, ∀ b : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Adj a b →
      b ≠ ⟨x', hxx'⟩ → b ≠ ⟨c, hcx⟩ → b ∈ CH := by
    intro a ha b hab hbx' hbc
    obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨⟨b.1, hC_cl a0.1 a0.2 b.1 hab b.2
      (fun h ↦ hbx' (Subtype.ext h)) (fun h ↦ hbc (Subtype.ext h))⟩,
      Finset.mem_attach _ _, rfl⟩
  have hraw := isVertexConnected_two_of_two_cut_add_edge hGx2
    (fun h ↦ hx'c (congrArg Subtype.val h)) hCH_ne hx'CH hcCH hCH_cl
  dsimp only
  refine isVertexConnected_two_of_iso
    { toFun := fun a ↦ ⟨a.1.1, by
        rcases Finset.mem_insert.mp a.2 with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h1))
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h2)))
          · obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp h2
            have h3 : a0.1 = a.1.1 := congrArg Subtype.val ha0
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h3 ▸ a0.2))⟩
      invFun := fun a ↦ ⟨⟨a.1, by
        rcases Finset.mem_insert.mp a.2 with h1 | h1
        · exact fun h ↦ hxx' (h1.symm.trans h)
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact fun h ↦ hcx (h2.symm.trans h)
          · exact fun h ↦ hxC (h ▸ h2)⟩, by
        rcases Finset.mem_insert.mp a.2 with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Subtype.ext h2)))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨⟨a.1, h2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩))⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {a b} ↦ by
        constructor
        · rintro (hG | ⟨hm, hne⟩)
          · exact Or.inl hG
          · right
            refine ⟨?_, fun h ↦ hne (Subtype.ext (congrArg (fun z ↦ z.1.1) h))⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : a.1.1 = x' := congrArg Subtype.val h1
              have h2' : b.1.1 = c := congrArg Subtype.val h2
              exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                (Or.inl ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
            · have h1' : a.1.1 = c := congrArg Subtype.val h1
              have h2' : b.1.1 = x' := congrArg Subtype.val h2
              exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                (Or.inr ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
        · rintro (hG | ⟨hm, hne⟩)
          · exact Or.inl hG
          · right
            refine ⟨?_, fun h ↦ hne (Subtype.ext (Subtype.ext
              (congrArg (fun z : ((insert x' (insert c C) : Finset V) : Set V) ↦ z.1) h)))⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : a.1.1 = x' := congrArg (fun z ↦ z.1.1) h1
              have h2' : b.1.1 = c := congrArg (fun z ↦ z.1.1) h2
              exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
            · have h1' : a.1.1 = c := congrArg (fun z ↦ z.1.1) h1
              have h2' : b.1.1 = x' := congrArg (fun z ↦ z.1.1) h2
              exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) } hraw

/-- Private helper: lifts `exists_isPath_ge_two_in_closed_component` on `G - x` directly to `V`. -/
theorem exists_isPath_ge_two_in_closed_component_Gx
    {G : SimpleGraph V} {x x' c : V}
    (hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2)
    (hxx' : x' ≠ x) (hcx : c ≠ x) (hx'c : x' ≠ c)
    {C : Finset V} (hC_ne : C.Nonempty) (hxC : x ∉ C) (hx'C : x' ∉ C) (hcC : c ∉ C)
    (hC_cl : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ c → b ∈ C) :
    ∃ R : G.Walk x' c, R.IsPath ∧ 2 ≤ R.length ∧
      ∀ z ∈ R.support, z ≠ x' → z ≠ c → z ∈ C := by
  classical
  let CH : Finset ({x}ᶜ : Set V) := C.attach.image fun a ↦ ⟨a.1, fun h ↦ hxC (h ▸ a.2)⟩
  have hCH_ne : CH.Nonempty := by
    obtain ⟨w, hw⟩ := hC_ne
    exact ⟨⟨w, fun h ↦ hxC (h ▸ hw)⟩,
      Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hx'CH : (⟨x', hxx'⟩ : ({x}ᶜ : Set V)) ∉ CH := fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have h1 : a.1 = x' := congrArg Subtype.val ha; exact hx'C (h1 ▸ a.2)
  have hcCH : (⟨c, hcx⟩ : ({x}ᶜ : Set V)) ∉ CH := fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have h1 : a.1 = c := congrArg Subtype.val ha; exact hcC (h1 ▸ a.2)
  have hCH_cl : ∀ a ∈ CH, ∀ b : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Adj a b →
      b ≠ ⟨x', hxx'⟩ → b ≠ ⟨c, hcx⟩ → b ∈ CH := by
    intro a ha b hab hbx' hbc
    obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨⟨b.1, hC_cl a0.1 a0.2 b.1 hab b.2
      (fun h ↦ hbx' (Subtype.ext h)) (fun h ↦ hbc (Subtype.ext h))⟩,
      Finset.mem_attach _ _, rfl⟩
  obtain ⟨R, hRp, hRl, hR_in⟩ := exists_isPath_ge_two_in_closed_component hGx2
    (fun h ↦ hx'c (congrArg Subtype.val h)) hCH_ne hx'CH hcCH hCH_cl
  let RG : G.Walk x' c := R.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom
  have hlen : RG.length = R.length := Walk.length_map _ _
  refine ⟨RG, hRp.map Subtype.val_injective, by omega, fun z hz hzx' hzc ↦ ?_⟩
  have hm : z ∈ (R.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom).support := hz
  rw [Walk.support_map, List.mem_map] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  have huCH := hR_in u hu (fun h ↦ hzx' (congrArg Subtype.val h))
    (fun h ↦ hzc (congrArg Subtype.val h))
  obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp huCH
  have h1 : a0.1 = u.1 := congrArg Subtype.val ha0
  exact show u.1 ∈ C from h1 ▸ a0.2

/-! ### 2. Claim 9: `B` Is Not an End-Block of `G - {x, x'}` (`2 ≤ Y.card`) -/

/-- **Li–Ning Claim 9**: in the block decomposition `(B, Y, S)` of `H = G - {x, x'}` around `y`,
the block `B` cannot be an end-block (`Y.card = 1` is impossible). -/
theorem liNing_claim9_case_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    {x' : V} (hxx' : G.Adj x x') (hx'y : x' ≠ y)
    {B Y : Finset ({x, x'}ᶜ : Set V)} {S : ({x, x'}ᶜ : Set V) → Finset ({x, x'}ᶜ : Set V)}
    (hy_mem : y ∈ ({x, x'}ᶜ : Set V))
    (hyB : ⟨y, hy_mem⟩ ∈ B)
    (hNyB : ∀ w : ({x, x'}ᶜ : Set V), (G.induce ({x, x'}ᶜ : Set V)).Adj ⟨y, hy_mem⟩ w → w ∈ B)
    (hYsub : Y ⊆ B.erase ⟨y, hy_mem⟩)
    (hB2 : 3 ≤ B.card → ((G.induce ({x, x'}ᶜ : Set V)).induce (B : Set _)).IsVertexConnected 2)
    (hS_prop : ∀ c ∈ Y, (S c).Nonempty ∧ (∀ z ∈ S c, z ∉ B) ∧
      (∀ a ∈ S c, ∀ b : ({x, x'}ᶜ : Set V), (G.induce ({x, x'}ᶜ : Set V)).Adj a b →
        b ≠ c → b ∈ S c))
    (hcover : ∀ z : ({x, x'}ᶜ : Set V), z ∉ B → ∃ c ∈ Y, z ∈ S c)
    (hY1 : Y.card = 1) : False := by
  classical
  let H := G.induce ({x, x'}ᶜ : Set V)
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
  have hH_conn : H.Preconnected := by
    have hGx_conn := (isVertexConnected_iff.mp hGx2).2
      (by simp : ({⟨x', hxx'.ne'⟩} : Set ({x}ᶜ : Set V)).encard < 2)
    intro a b
    have ha_ne : (⟨a.1, fun h ↦ a.2 (Or.inl h)⟩ : ({x}ᶜ : Set V)) ∈
        ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set V)) := fun h ↦ a.2 (Or.inr (congrArg Subtype.val h))
    have hb_ne : (⟨b.1, fun h ↦ b.2 (Or.inl h)⟩ : ({x}ᶜ : Set V)) ∈
        ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set V)) := fun h ↦ b.2 (Or.inr (congrArg Subtype.val h))
    obtain ⟨p⟩ := hGx_conn ⟨⟨a.1, fun h ↦ a.2 (Or.inl h)⟩, ha_ne⟩
      ⟨⟨b.1, fun h ↦ b.2 (Or.inl h)⟩, hb_ne⟩
    let f : (G.induce ({x}ᶜ : Set V)).induce ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set V)) →g H :=
      ⟨fun z ↦ ⟨z.1.1, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩⟩, fun {_ _} h ↦ h⟩
    exact ⟨p.map f⟩
  have hcl3 : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b :=
    fun u hux huy hdu ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
  have hNxF : ∀ z : V, G.Adj x z → z ≠ y → k ≤ G.degree z :=
    (liNing_claim6 h2 hxy hxy_adj hk5 hF hno hIH).2
  -- Symmetry helpers for `(y, x)`: Claim 7 gives `2 ≤ |N_G(u) ∩ N_G(y)|` for non-feasible `u`.
  have hcl7_y : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      2 ≤ (G.neighborFinset u ∩ G.neighborFinset y).card := by
    intro u hux huy hdu
    have hF' : Fintype.card V - 1 ≤
        2 * (Finset.univ.filter fun z : V ↦ z ≠ y ∧ z ≠ x ∧ k ≤ G.degree z).card := by
      have heq : (Finset.univ.filter fun z : V ↦ z ≠ y ∧ z ≠ x ∧ k ≤ G.degree z) = F := by
        ext z; simp [F, and_left_comm]
      rw [heq]; exact hF
    have hno' : ¬ ∃ P : G.Walk y x, P.IsPath ∧ k ≤ P.length := fun ⟨P, hPp, hPl⟩ ↦
      hno ⟨P.reverse, hPp.reverse, by rw [Walk.length_reverse]; exact hPl⟩
    have hIH' : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(y, x)).card
        (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2) := by
      rw [Sym2.eq_swap]; exact hIH
    exact liNing_claim7 h2 hxy.symm hxy_adj.symm hk5 hF' hno' hIH' huy hux hdu
  obtain ⟨y'H, hYeq⟩ := Finset.card_eq_one.mp hY1
  have hy'Y : y'H ∈ Y := hYeq ▸ Finset.mem_singleton_self _
  have hy'B : y'H ∈ B := (Finset.mem_erase.mp (hYsub hy'Y)).2
  have hy'y_H : y'H ≠ ⟨y, hy_mem⟩ := (Finset.mem_erase.mp (hYsub hy'Y)).1
  let y' : V := y'H.1
  have hy'x : y' ≠ x := fun h ↦ y'H.2 (Or.inl h)
  have hy'x' : y' ≠ x' := fun h ↦ y'H.2 (Or.inr h)
  have hy'y : y' ≠ y := fun h ↦ hy'y_H (Subtype.ext h)
  obtain ⟨hS1H_ne, hS1H_disj, hS1H_cl⟩ := hS_prop y'H hy'Y
  -- Lift `B`, `S'`, and `S₁` to `Finset V`.
  let BV : Finset V := B.image Subtype.val
  let S1V : Finset V := (S y'H).image Subtype.val
  let S'V : Finset V := (BV.erase y).erase y'
  have hyBV : y ∈ BV := Finset.mem_image.mpr ⟨⟨y, hy_mem⟩, hyB, rfl⟩
  have hy'BV : y' ∈ BV := Finset.mem_image.mpr ⟨y'H, hy'B, rfl⟩
  have hxBV : x ∉ BV := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inl hz)
  have hx'BV : x' ∉ BV := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inr hz)
  have hxS1V : x ∉ S1V := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inl hz)
  have hx'S1V : x' ∉ S1V := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inr hz)
  have hS1V_disj_BV : ∀ z ∈ S1V, z ∉ BV := fun z hzS hzB ↦ by
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨b, hbB, hab⟩ := Finset.mem_image.mp hzB
    exact hS1H_disj a haS ((Subtype.ext hab) ▸ hbB)
  have hy'S1V : y' ∉ S1V := fun h ↦ hS1V_disj_BV y' h hy'BV
  have hyS1V : y ∉ S1V := fun h ↦ hS1V_disj_BV y h hyBV
  have hS1V_ne : S1V.Nonempty := hS1H_ne.image _
  have hS1V_cl : ∀ a ∈ S1V, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ y' → b ∈ S1V := by
    intro a ha b hab hbx hbx' hby'
    obtain ⟨aH, haH, rfl⟩ := Finset.mem_image.mp ha
    have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
    exact Finset.mem_image.mpr ⟨⟨b, hbM⟩, hS1H_cl aH haH ⟨b, hbM⟩ hab
      (fun h ↦ hby' (congrArg Subtype.val h)), rfl⟩
  have hBV_card : BV.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS1V_card : S1V.card = (S y'H).card := Finset.card_image_of_injective _ Subtype.val_injective
  have hB_ge2 : 2 ≤ B.card := by
    have h1 := Finset.card_le_card (show ({⟨y, hy_mem⟩, y'H} : Finset ({x, x'}ᶜ : Set V)) ⊆ B from
      fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
    rw [Finset.card_pair hy'y_H.symm] at h1; exact h1
  -- `BV` has a `(y', y)`-path `Q_B` of length `≥ 1` inside `BV`!
  have hex_QB : ∃ QB : G.Walk y' y, QB.IsPath ∧ 1 ≤ QB.length ∧ ∀ z ∈ QB.support, z ∈ BV := by
    by_cases hB3 : 3 ≤ B.card
    · have hconn := (isVertexConnected_iff.mp (hB2 hB3)).2
        (by simp : (∅ : Set (B : Set ({x, x'}ᶜ : Set V))).encard < 2)
      obtain ⟨p⟩ := hconn ⟨⟨y'H, hy'B⟩, by simp⟩ ⟨⟨⟨y, hy_mem⟩, hyB⟩, by simp⟩
      let q := p.toPath
      let QG : G.Walk y' y := q.1.map ⟨fun z ↦ z.1.1.1, fun {_ _} h ↦ h⟩
      have hlen : QG.length = q.1.length := Walk.length_map _ _
      refine ⟨QG, q.2.map (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))), ?_, ?_⟩
      · have hpos : 1 ≤ q.1.length := by
          by_contra h0
          exact hy'y (congrArg (fun z ↦ z.1.1.1) (Walk.eq_of_length_eq_zero (p := q.1) (by omega)))
        omega
      · intro z hz
        have hm : z ∈ (q.1.map ⟨fun t ↦ t.1.1.1, fun {_ _} h ↦ h⟩).support := hz
        rw [Walk.support_map, List.mem_map] at hm
        obtain ⟨u, _, rfl⟩ := hm
        exact Finset.mem_image.mpr ⟨u.1.1, u.1.2, rfl⟩
    · have hB_eq2 : B.card = 2 := by omega
      have hBeq : B = {⟨y, hy_mem⟩, y'H} := (Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hy'y_H.symm, hB_eq2])).symm
      -- Since `H` is connected and `y ≠ y'`, `y` has a neighbor in `H`, lying in `B = {y, y'}`.
      obtain ⟨p⟩ := hH_conn ⟨y, hy_mem⟩ y'H
      cases p with
      | nil => exact (hy'y rfl).elim
      | @cons _ w _ hyw _ =>
        have hwB := hNyB w hyw
        rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hwB
        have hwy' : w = y'H := hwB.resolve_left (fun h ↦ hyw.ne (h.symm))
        have hadj : G.Adj y' y := (hwy' ▸ hyw).symm
        refine ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hy'y]),
          by simp, fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> assumption
  obtain ⟨QB, hQBp, hQBl, hQB_in⟩ := hex_QB
  -- **Fact 3**: for any nonempty closed subset `C ⊆ S1V` in `G - {x, x', y'}`,
  -- `C` has a non-feasible vertex AND `2 * (C ∩ F).card ≤ C.card - 1`!
  have hFact3 : ∀ C : Finset V, C.Nonempty → C ⊆ S1V →
      (∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ y' → b ∈ C) →
      (∃ v ∈ C, v ∉ F) ∧ 2 * (C.filter fun w ↦ w ∈ F).card ≤ C.card - 1 := by
    intro C hC_ne hC_sub hC_cl
    have hxC : x ∉ C := fun h ↦ hxS1V (hC_sub h)
    have hx'C : x' ∉ C := fun h ↦ hx'S1V (hC_sub h)
    have hy'C : y' ∉ C := fun h ↦ hy'S1V (hC_sub h)
    have hGC2 := isVertexConnected_two_two_cut_in_Gx hGx2 hxx'.ne' hy'x hy'x'.symm
      hC_ne hxC hx'C hy'C hC_cl
    let UC : Finset V := insert x' (insert y' C)
    let GC : SimpleGraph (UC : Set V) := (G.induce (UC : Set V)) ⊔ SimpleGraph.fromEdgeSet
      {s(⟨x', Finset.mem_insert_self _ _⟩,
        ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
    -- Helper: glue an `(x', y')`-path `P1` in `G[UC]` with `x — x'` and `QB` (`y' — B — y`).
    have hglue : ∀ P1 : (G.induce (UC : Set V)).Walk ⟨x', Finset.mem_insert_self _ _⟩
        ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
        P1.IsPath → k - 2 ≤ P1.length → False := by
      intro P1 hP1p hP1l
      let PG : G.Walk x' y' := P1.map (Embedding.induce (G := G) (UC : Set V)).toHom
      have hPGp : PG.IsPath := hP1p.map Subtype.val_injective
      have hPGlen : PG.length = P1.length := Walk.length_map _ _
      have hdisj : ∀ z ∈ PG.support, z ∈ QB.support → z = y' := by
        intro z hzP hzQ
        have hm : z ∈ (P1.map (Embedding.induce (G := G) (UC : Set V)).toHom).support := hzP
        rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm
        have huB := hQB_in u.1 hzQ
        rcases Finset.mem_insert.mp u.2 with h1 | h1
        · exact (hx'BV (h1 ▸ huB)).elim
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact h2
          · exact (hS1V_disj_BV u.1 (hC_sub h2) huB).elim
      have hPQ_p : (PG.append QB).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hPGp.support_nodup, hQBp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
        subst hEq
        have haQ : a ∈ QB.support := List.mem_of_mem_tail hb
        have hay' : a = y' := hdisj a ha haQ
        rw [hay'] at hb
        have hnd := hQBp.support_nodup
        have hsp : QB.support = y' :: QB.support.tail := by
          have h := (List.cons_head_tail (Walk.support_ne_nil QB)).symm
          rwa [Walk.head_support] at h
        rw [hsp, List.nodup_cons] at hnd
        exact hnd.1 hb
      have hx_not : x ∉ (PG.append QB).support := fun h ↦ by
        rw [Walk.support_append, List.mem_append] at h
        rcases h with h1 | h1
        · have hm : x ∈ (P1.map (Embedding.induce (G := G) (UC : Set V)).toHom).support := h1
          rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
          rcases Finset.mem_insert.mp u.2 with h2 | h2
          · exact hxx'.ne (hu.symm.trans h2)
          · rcases Finset.mem_insert.mp h2 with h3 | h3
            · exact hy'x (h3.symm.trans hu)
            · exact hxC (hu ▸ h3)
        · exact hxBV (hQB_in x (List.mem_of_mem_tail h1))
      exact hno ⟨Walk.cons hxx' (PG.append QB), Walk.IsPath.cons hPQ_p hx_not,
        by rw [Walk.length_cons, Walk.length_append, hPGlen]; omega⟩
    -- First: `C` contains a non-feasible vertex `v ∈ C \ F`.
    have hex_nf : ∃ v ∈ C, v ∉ F := by
      by_contra hall; push Not at hall
      have hC_ge2 : 2 ≤ C.card := by
        by_contra hlt
        have h1 : C.card = 1 := by have := hC_ne.card_pos; omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hwF : w ∈ F := hall w (hw ▸ Finset.mem_singleton_self _)
        have hdw3 : G.degree w ≤ 3 := by
          rw [← G.card_neighborFinset_eq_degree]
          have hsubN : G.neighborFinset w ⊆ {x, x', y'} := fun b hb ↦ by
            rw [G.mem_neighborFinset] at hb
            by_cases hbx : b = x
            · exact Finset.mem_insert.mpr (Or.inl hbx)
            · by_cases hbx' : b = x'
              · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbx'))
              · by_cases hby' : b = y'
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hby'))
                · exfalso
                  have hbC := hC_cl w (hw ▸ Finset.mem_singleton_self _) b hb hbx hbx' hby'
                  rw [hw, Finset.mem_singleton] at hbC; exact hb.ne' hbC
          have h1' := Finset.card_le_card hsubN
          have h2' := Finset.card_insert_le x {x', y'}
          have h3' := Finset.card_insert_le x' {y'}
          simp at h3'; omega
        have := (Finset.mem_filter.mp hwF).2.2.2; omega
      have hF'_le : Fintype.card (UC : Set V) - 1 ≤
          2 * (Finset.univ.filter fun a : (UC : Set V) ↦
            a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
            a ≠ ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
            k - 1 ≤ GC.degree a).card := by
        have hsub : C.card ≤ (Finset.univ.filter fun a : (UC : Set V) ↦
            a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
            a ≠ ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
            k - 1 ≤ GC.degree a).card := by
          refine Finset.card_le_card_of_injOn
            (fun w ↦ if h : w ∈ UC then ⟨w, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
            (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
          · have hwUC : w ∈ UC := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dite_eq_left_of_eq_true (eq_true hwUC)]
            refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'C (h1 ▸ hw),
              fun h ↦ by have h1 : w = y' := congrArg Subtype.val h; exact hy'C (h1 ▸ hw), ?_⟩
            have hdw : k ≤ G.degree w := (Finset.mem_filter.mp (hall w hw)).2.2.2
            have hdeg : G.degree w - 1 ≤ GC.degree ⟨w, hwUC⟩ := by
              rw [← G.card_neighborFinset_eq_degree, ← GC.card_neighborFinset_eq_degree]
              have h1 : ((G.neighborFinset w).erase x).card ≤
                  (GC.neighborFinset ⟨w, hwUC⟩).card := by
                refine Finset.card_le_card_of_injOn
                  (fun b ↦ if h : b ∈ UC then ⟨b, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
                  (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
                · obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb
                  rw [G.mem_neighborFinset] at hwb
                  have hbUC : b ∈ UC := by
                    by_cases hbx' : b = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby' : b = y'
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hC_cl w hw b hwb hbx hbx' hby'))
                  simp only [Finset.mem_coe, GC.mem_neighborFinset]
                  rw [dite_eq_left_of_eq_true (eq_true hbUC)]; exact Or.inl hwb
                · obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1
                  obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2
                  rw [G.mem_neighborFinset] at hwb1 hwb2
                  have hb1UC : b1 ∈ UC := by
                    by_cases hbx' : b1 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby' : b1 = y'
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hC_cl w hw b1 hwb1 hb1x hbx' hby'))
                  have hb2UC : b2 ∈ UC := by
                    by_cases hbx' : b2 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby' : b2 = y'
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hC_cl w hw b2 hwb2 hb2x hbx' hby'))
                  dsimp only at hEq
                  rw [dite_eq_left_of_eq_true (eq_true hb1UC),
                    dite_eq_left_of_eq_true (eq_true hb2UC)] at hEq
                  exact congrArg Subtype.val hEq
              have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
              omega
            omega
          · have ha1UC : a1 ∈ UC := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1)
            have ha2UC : a2 ∈ UC := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2)
            dsimp only at hEq
            rw [dite_eq_left_of_eq_true (eq_true ha1UC),
              dite_eq_left_of_eq_true (eq_true ha2UC)] at hEq
            exact congrArg Subtype.val hEq
        rw [Fintype.card_of_subtype UC (fun _ ↦ by simp),
          Finset.card_insert_of_notMem (by simp [hy'x'.symm, hx'C]),
          Finset.card_insert_of_notMem hy'C]
        omega
      obtain ⟨P, hPp, hPl⟩ := hIH GC ⟨x', Finset.mem_insert_self _ _⟩
        ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        (fun h ↦ hy'x'.symm (congrArg Subtype.val h)) (k - 1) hGC2 hF'_le
        (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
          Prod.Lex.left _ _ (by omega))
      obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 1) P hPp hPl
      exact hglue P1 hP1p (by omega)
    refine ⟨hex_nf, ?_⟩
    -- Second: `2 * (C ∩ F).card ≤ C.card - 1` (else delete `v ∈ C \ F` and apply `hIH` at `k - 2`).
    by_contra hgt; push Not at hgt
    obtain ⟨v, hvC, hvNF⟩ := hex_nf
    have hC_ge2 : 2 ≤ C.card := by
      have hpos : 1 ≤ (C.filter fun w ↦ w ∈ F).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwC, hwF⟩ := Finset.mem_filter.mp hw
      have hne : w ≠ v := fun h ↦ hvNF (h ▸ hwF)
      have h1 := Finset.card_le_card (show ({w, v} : Finset V) ⊆ C from fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption)
      rw [Finset.card_pair hne] at h1; exact h1
    have hUC_card : UC.card = C.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hy'x'.symm, hx'C]),
        Finset.card_insert_of_notMem hy'C]
    have hvUC : v ∈ UC := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC)
    have hvx : v ≠ x := fun h ↦ hxC (h ▸ hvC)
    have hvy : v ≠ y := fun h ↦ hyS1V (h ▸ hC_sub hvC)
    have hdv : G.degree v < k := by
      by_contra hge; push Not at hge
      exact hvNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, hvy, hge⟩)
    have hv_cl : ∀ a ∈ GC.neighborFinset ⟨v, hvUC⟩, ∀ b ∈ GC.neighborFinset ⟨v, hvUC⟩,
        a ≠ b → GC.Adj a b := fun a ha b hb hab ↦ by
      rw [GC.mem_neighborFinset] at ha hb
      have hva : G.Adj v a.1 := ha.resolve_right fun ⟨hm, _⟩ ↦ by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h1' : v = x' := congrArg Subtype.val h1; exact hx'C (h1' ▸ hvC)
        · have h1' : v = y' := congrArg Subtype.val h1; exact hy'C (h1' ▸ hvC)
      have hvb : G.Adj v b.1 := hb.resolve_right fun ⟨hm, _⟩ ↦ by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h1' : v = x' := congrArg Subtype.val h1; exact hx'C (h1' ▸ hvC)
        · have h1' : v = y' := congrArg Subtype.val h1; exact hy'C (h1' ▸ hvC)
      exact Or.inl (hcl3 v hvx hvy hdv a.1 ((G.mem_neighborFinset v a.1).mpr hva)
        b.1 ((G.mem_neighborFinset v b.1).mpr hvb) (fun h ↦ hab (Subtype.ext h)))
    have hGC'_raw := isVertexConnected_two_erase_of_isClique_neighborFinset hGC2
      (by
        change 4 ≤ Fintype.card (UC : Set V)
        rw [Fintype.card_of_subtype UC (fun _ ↦ by simp), hUC_card]; omega) hv_cl
    let UC' : Finset V := UC.erase v
    have hx'UC' : x' ∈ UC' := Finset.mem_erase.mpr
      ⟨fun h ↦ hx'C (h ▸ hvC), Finset.mem_insert_self _ _⟩
    have hy'UC' : y' ∈ UC' := Finset.mem_erase.mpr
      ⟨fun h ↦ hy'C (h ▸ hvC), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let GC' : SimpleGraph (UC' : Set V) :=
      (G.induce (UC' : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(⟨x', hx'UC'⟩, ⟨y', hy'UC'⟩)}
    have hGC'2 : GC'.IsVertexConnected 2 := by
      let e : GC.induce ({(⟨v, hvUC⟩ : (UC : Set V))}ᶜ : Set (UC : Set V)) ≃g GC' :=
        { toFun := fun a ↦ ⟨a.1.1, Finset.mem_erase.mpr ⟨fun h ↦ a.2 (Subtype.ext h), a.1.2⟩⟩
          invFun := fun a ↦ ⟨⟨a.1, (Finset.mem_erase.mp a.2).2⟩,
            fun h ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {a b} ↦ by
            constructor
            · rintro (hG | ⟨hm, hne⟩)
              · exact Or.inl hG
              · right
                refine ⟨?_, fun h ↦ hne (Subtype.ext (show a.1.1 = b.1.1 from
                  congrArg Subtype.val h))⟩
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' : a.1.1 = x' := congrArg Subtype.val h1
                  have h2' : b.1.1 = y' := congrArg Subtype.val h2
                  exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                    (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                · have h1' : a.1.1 = y' := congrArg Subtype.val h1
                  have h2' : b.1.1 = x' := congrArg Subtype.val h2
                  exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                    (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩))
            · rintro (hG | ⟨hm, hne⟩)
              · exact Or.inl hG
              · right
                refine ⟨?_, fun h ↦ hne (Subtype.ext (show a.1.1 = b.1.1 from
                  congrArg (fun z : (UC' : Set V) ↦ z.1) h))⟩
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' : a.1.1 = x' := congrArg Subtype.val h1
                  have h2' : b.1.1 = y' := congrArg Subtype.val h2
                  exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                    (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                · have h1' : a.1.1 = y' := congrArg Subtype.val h1
                  have h2' : b.1.1 = x' := congrArg Subtype.val h2
                  exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                    (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) }
      exact isVertexConnected_two_of_iso e hGC'_raw
    have hF'_le : Fintype.card (UC' : Set V) - 1 ≤
        2 * (Finset.univ.filter fun a : (UC' : Set V) ↦
          a ≠ ⟨x', hx'UC'⟩ ∧ a ≠ ⟨y', hy'UC'⟩ ∧ k - 2 ≤ GC'.degree a).card := by
      have hsub : (C.filter fun w ↦ w ∈ F).card ≤
          (Finset.univ.filter fun a : (UC' : Set V) ↦
            a ≠ ⟨x', hx'UC'⟩ ∧ a ≠ ⟨y', hy'UC'⟩ ∧ k - 2 ≤ GC'.degree a).card := by
        refine Finset.card_le_card_of_injOn
          (fun w ↦ if h : w ∈ UC' then ⟨w, h⟩ else ⟨x', hx'UC'⟩)
          (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
        · obtain ⟨hwC, hwF⟩ := Finset.mem_filter.mp hw
          have hwv : w ≠ v := fun h ↦ hvNF (h ▸ hwF)
          have hwUC' : w ∈ UC' := Finset.mem_erase.mpr
            ⟨hwv, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hwUC')]
          refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'C (h1 ▸ hwC),
            fun h ↦ by have h1 : w = y' := congrArg Subtype.val h; exact hy'C (h1 ▸ hwC), ?_⟩
          have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
          have hdeg : G.degree w - 2 ≤ GC'.degree ⟨w, hwUC'⟩ := by
            rw [← G.card_neighborFinset_eq_degree, ← GC'.card_neighborFinset_eq_degree]
            have h1 : (((G.neighborFinset w).erase x).erase v).card ≤
                (GC'.neighborFinset ⟨w, hwUC'⟩).card := by
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ∈ UC' then ⟨b, h⟩ else ⟨x', hx'UC'⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbv, hber⟩ := Finset.mem_erase.mp hb
                obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hber
                rw [G.mem_neighborFinset] at hwb
                have hbUC' : b ∈ UC' := Finset.mem_erase.mpr ⟨hbv, by
                  by_cases hbx' : b = x'
                  · exact Finset.mem_insert.mpr (Or.inl hbx')
                  · by_cases hby' : b = y'
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hC_cl w hwC b hwb hbx hbx' hby'))⟩
                simp only [Finset.mem_coe, GC'.mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbUC')]; exact Or.inl hwb
              · obtain ⟨hb1v, hb1er⟩ := Finset.mem_erase.mp hb1
                obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1er
                obtain ⟨hb2v, hb2er⟩ := Finset.mem_erase.mp hb2
                obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2er
                rw [G.mem_neighborFinset] at hwb1 hwb2
                have hb1UC' : b1 ∈ UC' := Finset.mem_erase.mpr ⟨hb1v, by
                  by_cases hbx' : b1 = x'
                  · exact Finset.mem_insert.mpr (Or.inl hbx')
                  · by_cases hby' : b1 = y'
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hC_cl w hwC b1 hwb1 hb1x hbx' hby'))⟩
                have hb2UC' : b2 ∈ UC' := Finset.mem_erase.mpr ⟨hb2v, by
                  by_cases hbx' : b2 = x'
                  · exact Finset.mem_insert.mpr (Or.inl hbx')
                  · by_cases hby' : b2 = y'
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby'))
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hC_cl w hwC b2 hwb2 hb2x hbx' hby'))⟩
                dsimp only at hEq
                rw [dite_eq_left_of_eq_true (eq_true hb1UC'),
                  dite_eq_left_of_eq_true (eq_true hb2UC')] at hEq
                exact congrArg Subtype.val hEq
            have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset w).erase x) (a := v)
            have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
            omega
          omega
        · obtain ⟨ha1C, ha1F⟩ := Finset.mem_filter.mp ha1
          obtain ⟨ha2C, ha2F⟩ := Finset.mem_filter.mp ha2
          have h1UC' : a1 ∈ UC' := Finset.mem_erase.mpr ⟨fun h ↦ hvNF (h ▸ ha1F),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1C)⟩
          have h2UC' : a2 ∈ UC' := Finset.mem_erase.mpr ⟨fun h ↦ hvNF (h ▸ ha2F),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2C)⟩
          dsimp only at hEq
          rw [dite_eq_left_of_eq_true (eq_true h1UC'),
            dite_eq_left_of_eq_true (eq_true h2UC')] at hEq
          exact congrArg Subtype.val hEq
      rw [Fintype.card_of_subtype UC' (fun _ ↦ by simp),
        Finset.card_erase_of_mem hvUC, hUC_card]
      omega
    obtain ⟨P, hPp, hPl⟩ := hIH GC' ⟨x', hx'UC'⟩ ⟨y', hy'UC'⟩
      (fun h ↦ hy'x'.symm (congrArg Subtype.val h)) (k - 2) hGC'2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.left _ _ (by omega))
    obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 2) P hPp hPl
    let fUC : G.induce (UC' : Set V) →g G.induce (UC : Set V) :=
      ⟨fun z ↦ ⟨z.1, (Finset.mem_erase.mp z.2).2⟩, fun {_ _} h ↦ h⟩
    let P1' : (G.induce (UC : Set V)).Walk ⟨x', Finset.mem_insert_self _ _⟩
        ⟨y', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ := P1.map fUC
    have hlen' : P1'.length = P1.length := Walk.length_map _ _
    exact hglue P1' (hP1p.map fun _ _ h ↦
      Subtype.ext (congrArg (fun z : (UC : Set V) ↦ z.1) h)) (by omega)
  -- **Fact 4**: `2 * (S'V ∩ F).card ≤ S'V.card`!
  have hFact4 : 2 * (S'V.filter fun w ↦ w ∈ F).card ≤ S'V.card := by
    by_contra hgt; push Not at hgt
    have hS'pos : 0 < S'V.card := by
      have h1 := Finset.card_filter_le S'V (fun w ↦ w ∈ F); omega
    have hS'_card : S'V.card + 2 = BV.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy'y, hy'BV⟩),
        Finset.card_erase_of_mem hyBV]
      omega
    have hGB2 : (G.induce (BV : Set V)).IsVertexConnected 2 := by
      have hB2' := hB2 (by omega)
      let e : (H.induce (B : Set ({x, x'}ᶜ : Set V))) ≃g (G.induce (BV : Set V)) :=
        { toFun := fun a ↦ ⟨a.1.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
          invFun := fun a ↦ ⟨⟨a.1, by
              obtain ⟨z, _, hz⟩ := Finset.mem_image.mp a.2; exact hz ▸ z.2⟩, by
              obtain ⟨z, hzB, hz⟩ := Finset.mem_image.mp a.2
              have hz' : z = ⟨a.1, by
                  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp a.2; exact hw ▸ w.2⟩ := Subtype.ext hz
              exact hz' ▸ hzB⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact isVertexConnected_two_of_iso e hB2'
    have hF'_le : Fintype.card (BV : Set V) - 1 ≤
        2 * (Finset.univ.filter fun a : (BV : Set V) ↦
          a ≠ ⟨y', hy'BV⟩ ∧ a ≠ ⟨y, hyBV⟩ ∧ k - 2 ≤ (G.induce (BV : Set V)).degree a).card := by
      have hsub : (S'V.filter fun w ↦ w ∈ F).card ≤
          (Finset.univ.filter fun a : (BV : Set V) ↦
            a ≠ ⟨y', hy'BV⟩ ∧ a ≠ ⟨y, hyBV⟩ ∧ k - 2 ≤ (G.induce (BV : Set V)).degree a).card := by
        refine Finset.card_le_card_of_injOn
          (fun w ↦ if h : w ∈ BV then ⟨w, h⟩ else ⟨y, hyBV⟩)
          (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
        · obtain ⟨hwS', hwF⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwy', hwer⟩ := Finset.mem_erase.mp hwS'
          obtain ⟨hwy, hwBV⟩ := Finset.mem_erase.mp hwer
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hwBV)]
          refine ⟨fun h ↦ hwy' (congrArg Subtype.val h), fun h ↦ hwy (congrArg Subtype.val h), ?_⟩
          have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
          have hdeg : G.degree w - 2 ≤ (G.induce (BV : Set V)).degree ⟨w, hwBV⟩ := by
            rw [← G.card_neighborFinset_eq_degree,
              ← (G.induce (BV : Set V)).card_neighborFinset_eq_degree]
            have h1 : (((G.neighborFinset w).erase x).erase x').card ≤
                ((G.induce (BV : Set V)).neighborFinset ⟨w, hwBV⟩).card := by
              have hN_BV : ∀ b : V, G.Adj w b → b ≠ x → b ≠ x' → b ∈ BV := by
                intro b hwb hbx hbx'
                by_contra hbBV
                have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
                have hbB : (⟨b, hbM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
                  hbBV (Finset.mem_image.mpr ⟨⟨b, hbM⟩, h, rfl⟩)
                obtain ⟨c, hcY, hbc⟩ := hcover ⟨b, hbM⟩ hbB
                have hcy' : c = y'H := Finset.mem_singleton.mp (hYeq ▸ hcY)
                subst hcy'
                have hwM : w ∈ ({x, x'}ᶜ : Set V) := by
                  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hwBV; exact hz ▸ z.2
                have hwS1 := hS1H_cl ⟨b, hbM⟩ hbc ⟨w, hwM⟩ hwb.symm
                  (fun h ↦ hwy' (congrArg Subtype.val h))
                exact hS1V_disj_BV w (Finset.mem_image.mpr ⟨⟨w, hwM⟩, hwS1, rfl⟩) hwBV
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ∈ BV then ⟨b, h⟩ else ⟨y, hyBV⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbx', hber⟩ := Finset.mem_erase.mp hb
                obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hber
                rw [G.mem_neighborFinset] at hwb
                have hbBV := hN_BV b hwb hbx hbx'
                simp only [Finset.mem_coe, (G.induce (BV : Set V)).mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbBV)]; exact hwb
              · obtain ⟨hb1x', hb1er⟩ := Finset.mem_erase.mp hb1
                obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1er
                obtain ⟨hb2x', hb2er⟩ := Finset.mem_erase.mp hb2
                obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2er
                rw [G.mem_neighborFinset] at hwb1 hwb2
                have hb1BV := hN_BV b1 hwb1 hb1x hb1x'
                have hb2BV := hN_BV b2 hwb2 hb2x hb2x'
                dsimp only at hEq
                rw [dite_eq_left_of_eq_true (eq_true hb1BV),
                  dite_eq_left_of_eq_true (eq_true hb2BV)] at hEq
                exact congrArg Subtype.val hEq
            have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset w).erase x) (a := x')
            have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
            omega
          omega
        · obtain ⟨ha1S', _⟩ := Finset.mem_filter.mp ha1
          obtain ⟨ha2S', _⟩ := Finset.mem_filter.mp ha2
          have ha1BV := (Finset.mem_erase.mp (Finset.mem_erase.mp ha1S').2).2
          have ha2BV := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2S').2).2
          dsimp only at hEq
          rw [dite_eq_left_of_eq_true (eq_true ha1BV),
            dite_eq_left_of_eq_true (eq_true ha2BV)] at hEq
          exact congrArg Subtype.val hEq
      rw [Fintype.card_of_subtype BV (fun _ ↦ by simp)]
      omega
    obtain ⟨P, hPp, hPl⟩ := hIH (G.induce (BV : Set V)) ⟨y', hy'BV⟩ ⟨y, hyBV⟩
      (fun h ↦ hy'y (congrArg Subtype.val h)) (k - 2) hGB2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.left _ _ (by omega))
    obtain ⟨R, hRp, hRl, hR_in⟩ := exists_isPath_ge_two_in_closed_component_Gx hGx2
      hxx'.ne' hy'x hy'x'.symm hS1V_ne hxS1V hx'S1V hy'S1V hS1V_cl
    let PG : G.Walk y' y := P.map (Embedding.induce (G := G) (BV : Set V)).toHom
    have hPGp : PG.IsPath := hPp.map Subtype.val_injective
    have hPGlen : PG.length = P.length := Walk.length_map _ _
    have hdisj : ∀ z ∈ R.support, z ∈ PG.support → z = y' := by
      intro z hzR hzP
      have hm : z ∈ (P.map (Embedding.induce (G := G) (BV : Set V)).toHom).support := hzP
      rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm
      by_contra hzy'
      have hzx' : u.1 ≠ x' := fun h ↦ hx'BV (h ▸ u.2)
      exact hS1V_disj_BV u.1 (hR_in u.1 hzR hzx' hzy') u.2
    have hRP_p : (R.append PG).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hRp.support_nodup, hPGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
      subst hEq
      have haP : a ∈ PG.support := List.mem_of_mem_tail hb
      have hay' : a = y' := hdisj a ha haP
      rw [hay'] at hb
      have hnd := hPGp.support_nodup
      have hsp : PG.support = y' :: PG.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil PG)).symm
        rwa [Walk.head_support] at h
      rw [hsp, List.nodup_cons] at hnd
      exact hnd.1 hb
    have hx_not : x ∉ (R.append PG).support := fun h ↦ by
      rw [Walk.support_append, List.mem_append] at h
      rcases h with h1 | h1
      · exact hxS1V (hR_in x h1 hxx'.ne hy'x.symm)
      · have hm : x ∈ (P.map (Embedding.induce (G := G) (BV : Set V)).toHom).support :=
          List.mem_of_mem_tail h1
        rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
        exact hxBV (hu ▸ u.2)
    exact hno ⟨Walk.cons hxx' (R.append PG), Walk.IsPath.cons hRP_p hx_not,
      by rw [Walk.length_cons, Walk.length_append, hPGlen]; omega⟩
  -- **Counting**: `S1V` must be connected (`t = 1`), else splitting `S1V = C₁ ⊔ C₂` gives
  -- `2 * |F| ≤ n - 2`, contradicting `n - 1 ≤ 2 * |F|`!
  have hS1_conn : (G.induce (S1V : Set V)).Preconnected := by
    by_contra hdisc
    have hex : ∃ a b : (S1V : Set V), ¬ (G.induce (S1V : Set V)).Reachable a b := by
      by_contra hall; push Not at hall; exact hdisc hall
    obtain ⟨a0, b0, hab0⟩ := hex
    let C₁ : Finset V := Finset.univ.filter fun z ↦
      ∃ (hz : z ∈ S1V), (G.induce (S1V : Set V)).Reachable a0 ⟨z, hz⟩
    let C₂ : Finset V := S1V \ C₁
    have hC1_sub : C₁ ⊆ S1V := fun z hz ↦ (Finset.mem_filter.mp hz).2.1
    have hC2_sub : C₂ ⊆ S1V := Finset.sdiff_subset
    have hC1_ne : C₁.Nonempty := ⟨a0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a0.2,
      Reachable.refl _⟩⟩
    have hC2_ne : C₂.Nonempty := ⟨b0.1, Finset.mem_sdiff.mpr ⟨b0.2,
      fun h ↦ hab0 (Finset.mem_filter.mp h).2.2⟩⟩
    have hC1_cl : ∀ a ∈ C₁, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ y' → b ∈ C₁ := by
      intro a ha b hab hbx hbx' hby'
      obtain ⟨haS, hra⟩ := (Finset.mem_filter.mp ha).2
      have hbS := hS1V_cl a haS b hab hbx hbx' hby'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS,
        hra.trans (Adj.reachable (show (G.induce (S1V : Set V)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hab))⟩
    have hC2_cl : ∀ a ∈ C₂, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ y' → b ∈ C₂ := by
      intro a ha b hab hbx hbx' hby'
      obtain ⟨haS, haC1⟩ := Finset.mem_sdiff.mp ha
      have hbS := hS1V_cl a haS b hab hbx hbx' hby'
      refine Finset.mem_sdiff.mpr ⟨hbS, fun hbC1 ↦ haC1 ?_⟩
      obtain ⟨_, hrb⟩ := (Finset.mem_filter.mp hbC1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS,
        hrb.trans (Adj.reachable
          (show (G.induce (S1V : Set V)).Adj ⟨b, hbS⟩ ⟨a, haS⟩ from hab.symm))⟩
    have hF1 := (hFact3 C₁ hC1_ne hC1_sub hC1_cl).2
    have hF2 := (hFact3 C₂ hC2_ne hC2_sub hC2_cl).2
    have hF_le : F.card ≤ 2 + (S'V.filter fun w ↦ w ∈ F).card +
        (C₁.filter fun w ↦ w ∈ F).card + (C₂.filter fun w ↦ w ∈ F).card := by
      have hsub : F ⊆ insert x' (insert y' ((S'V.filter fun w ↦ w ∈ F) ∪
          ((C₁.filter fun w ↦ w ∈ F) ∪ (C₂.filter fun w ↦ w ∈ F)))) := by
        intro w hw
        obtain ⟨hwx, hwy, _⟩ := (Finset.mem_filter.mp hw).2
        by_cases hwx' : w = x'
        · exact Finset.mem_insert.mpr (Or.inl hwx')
        · refine Finset.mem_insert_of_mem ?_
          by_cases hwy' : w = y'
          · exact Finset.mem_insert.mpr (Or.inl hwy')
          · refine Finset.mem_insert_of_mem ?_
            by_cases hwBV : w ∈ BV
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hwy', Finset.mem_erase.mpr ⟨hwy, hwBV⟩⟩, hw⟩)
            · have hwM : w ∈ ({x, x'}ᶜ : Set V) := by simp [hwx, hwx']
              have hwB : (⟨w, hwM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
                hwBV (Finset.mem_image.mpr ⟨⟨w, hwM⟩, h, rfl⟩)
              obtain ⟨c, hcY, hwc⟩ := hcover ⟨w, hwM⟩ hwB
              have hcy' : c = y'H := Finset.mem_singleton.mp (hYeq ▸ hcY)
              have hwS1 : w ∈ S1V := Finset.mem_image.mpr ⟨⟨w, hwM⟩, hcy' ▸ hwc, rfl⟩
              refine Finset.mem_union_right _ ?_
              by_cases hwC1 : w ∈ C₁
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwC1, hw⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hwS1, hwC1⟩, hw⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le x' (insert y' ((S'V.filter fun w ↦ w ∈ F) ∪
        ((C₁.filter fun w ↦ w ∈ F) ∪ (C₂.filter fun w ↦ w ∈ F))))
      have h3 := Finset.card_insert_le y' ((S'V.filter fun w ↦ w ∈ F) ∪
        ((C₁.filter fun w ↦ w ∈ F) ∪ (C₂.filter fun w ↦ w ∈ F)))
      have h4 := Finset.card_union_le (S'V.filter fun w ↦ w ∈ F)
        ((C₁.filter fun w ↦ w ∈ F) ∪ (C₂.filter fun w ↦ w ∈ F))
      have h5 := Finset.card_union_le (C₁.filter fun w ↦ w ∈ F) (C₂.filter fun w ↦ w ∈ F)
      omega
    have hV_sum : S'V.card + C₁.card + C₂.card + 4 = Fintype.card V := by
      have hC12 : C₁.card + C₂.card = S1V.card := by
        rw [Finset.card_sdiff_of_subset hC1_sub]
        have := Finset.card_le_card hC1_sub; omega
      have hS'_card : S'V.card + 2 = BV.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy'y, hy'BV⟩),
          Finset.card_erase_of_mem hyBV]
        omega
      have hBS1 : BV.card + S1V.card = Fintype.card V - 2 := by
        have hdisj : Disjoint BV S1V := Finset.disjoint_right.mpr hS1V_disj_BV
        rw [← Finset.card_union_of_disjoint hdisj]
        have heq : BV ∪ S1V = (Finset.univ.erase x).erase x' := by
          ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro (h | h)
            · exact ⟨fun h1 ↦ hx'BV (h1 ▸ h), fun h1 ↦ hxBV (h1 ▸ h)⟩
            · exact ⟨fun h1 ↦ hx'S1V (h1 ▸ h), fun h1 ↦ hxS1V (h1 ▸ h)⟩
          · rintro ⟨hwx', hwx⟩
            have hwM : w ∈ ({x, x'}ᶜ : Set V) := by simp [hwx, hwx']
            by_cases hwB : (⟨w, hwM⟩ : ({x, x'}ᶜ : Set V)) ∈ B
            · exact Or.inl (Finset.mem_image.mpr ⟨⟨w, hwM⟩, hwB, rfl⟩)
            · obtain ⟨c, hcY, hwc⟩ := hcover ⟨w, hwM⟩ hwB
              have hcy' : c = y'H := Finset.mem_singleton.mp (hYeq ▸ hcY)
              exact Or.inr (Finset.mem_image.mpr ⟨⟨w, hwM⟩, hcy' ▸ hwc, rfl⟩)
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
      have hcard3 : 3 ≤ Fintype.card V := by
        have h := (isVertexConnected_iff.mp h2).1
        rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
      omega
    have hC1_pos := hC1_ne.card_pos
    have hC2_pos := hC2_ne.card_pos
    omega
  -- **Nonseparability of `B₁ := insert y'H (S y'H)`**:
  -- Apply `exists_end_block_in_component` to `H` with `y'H` and `S y'H`.
  let B1H : Finset ({x, x'}ᶜ : Set V) := insert y'H (S y'H)
  have hB1_ns : (B1H.card = 2 ∧ ∃ w ∈ B1H, w ≠ y'H ∧ H.Adj y'H w) ∨
      (H.induce (B1H : Set _)).IsVertexConnected 2 := by
    obtain ⟨B1', c1, hc1B1', hB1'_sub, ⟨w0, hw0B1', hw0c1⟩, hB1'_in, hB1'_cl, hB1'_ns⟩ :=
      exists_end_block_in_component hH_conn hS1H_ne (fun h ↦ hS1H_disj y'H h hy'B) hS1H_cl
    by_cases hc1y' : c1 = y'H
    · rw [hc1y'] at hc1B1' hB1'_in hB1'_cl hB1'_ns hw0c1
      -- Since `S1V` is connected in `H - y'H` and `B1' \ {y'H}` is nonempty and closed in `S y'H`,
      -- `B1' = insert y'H (S y'H) = B1H`!
      have hB1'_eq : B1' = B1H := by
        refine Finset.Subset.antisymm hB1'_sub fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hc1B1'
        · have hw0S : w0 ∈ S y'H := hB1'_in w0 hw0B1' hw0c1
          have hw0V : w0.1 ∈ S1V := Finset.mem_image.mpr ⟨w0, hw0S, rfl⟩
          have hzV : z.1 ∈ S1V := Finset.mem_image.mpr ⟨z, hzS, rfl⟩
          obtain ⟨p⟩ := hS1_conn ⟨w0.1, hw0V⟩ ⟨z.1, hzV⟩
          suffices ∀ (a b : (S1V : Set V)) (q : (G.induce (S1V : Set V)).Walk a b),
              ∀ (ha : a.1 ∈ ({x, x'}ᶜ : Set V)) (hb : b.1 ∈ ({x, x'}ᶜ : Set V)),
              ⟨a.1, ha⟩ ∈ B1' → ⟨b.1, hb⟩ ∈ B1' from
            this ⟨w0.1, hw0V⟩ ⟨z.1, hzV⟩ p w0.2 z.2 hw0B1'
          intro a b q
          induction q with
          | nil => intro ha hb h; exact h
          | @cons u1 u2 u3 hadj rest ih =>
            intro ha hb hu1B1'
            have hu1y' : (⟨u1.1, ha⟩ : ({x, x'}ᶜ : Set V)) ≠ y'H := fun h ↦ by
              have h1 : u1.1 = y' := congrArg Subtype.val h; exact hy'S1V (h1 ▸ u1.2)
            have hu2M : u2.1 ∈ ({x, x'}ᶜ : Set V) := by
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp u2.2; exact ht ▸ t.2
            exact ih hu2M hb (hB1'_cl ⟨u1.1, ha⟩ hu1B1' hu1y' ⟨u2.1, hu2M⟩ hadj)
      rw [← hB1'_eq]; exact hB1'_ns
    · -- `c1 ≠ y'H`: then `y'H ∉ B1'` and `K1 := (B1'.erase c1).image Subtype.val ⊆ S1V`!
      exfalso
      have hy'B1' : y'H ∉ B1' := fun h ↦ hS1H_disj y'H (hB1'_in y'H h (Ne.symm hc1y')) hy'B
      let K1 : Finset V := (B1'.erase c1).image Subtype.val
      have hK1_ne : K1.Nonempty := ⟨w0.1, Finset.mem_image.mpr
        ⟨w0, Finset.mem_erase.mpr ⟨hw0c1, hw0B1'⟩, rfl⟩⟩
      have hK1_sub : K1 ⊆ S1V := fun z hz ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨huc1, huB1'⟩ := Finset.mem_erase.mp hu
        exact Finset.mem_image.mpr ⟨u, hB1'_in u huB1' huc1, rfl⟩
      have hxK1 : x ∉ K1 := fun h ↦ hxS1V (hK1_sub h)
      have hx'K1 : x' ∉ K1 := fun h ↦ hx'S1V (hK1_sub h)
      have hc1K1 : c1.1 ∉ K1 := fun h ↦ by
        obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp h
        exact (Finset.mem_erase.mp hu).1 (Subtype.ext huEq)
      have hc1x : c1.1 ≠ x := fun h ↦ c1.2 (Or.inl h)
      have hc1x' : c1.1 ≠ x' := fun h ↦ c1.2 (Or.inr h)
      have hK1_cl : ∀ a ∈ K1, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ c1.1 → b ∈ K1 := by
        intro a ha b hab hbx hbx' hbc1
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨huc1, huB1'⟩ := Finset.mem_erase.mp hu
        have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
        have hbB1' := hB1'_cl u huB1' huc1 ⟨b, hbM⟩ hab
        exact Finset.mem_image.mpr ⟨⟨b, hbM⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hbc1 (congrArg Subtype.val h), hbB1'⟩, rfl⟩
      -- If `K1` has a non-feasible vertex `v`, `N_G(v) ∩ N_G(y) ⊆ {x'}`, contradicting `hcl7_y`.
      by_cases hex_nf : ∃ v ∈ K1, v ∉ F
      · obtain ⟨v, hvK1, hvNF⟩ := hex_nf
        have hvx : v ≠ x := fun h ↦ hxK1 (h ▸ hvK1)
        have hvy : v ≠ y := fun h ↦ hyS1V (h ▸ hK1_sub hvK1)
        have hdv : G.degree v < k := by
          by_contra hge; push Not at hge
          exact hvNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, hvy, hge⟩)
        have hcomm := hcl7_y v hvx hvy hdv
        have hsub1 : G.neighborFinset v ∩ G.neighborFinset y ⊆ {x'} := fun z hz ↦ by
          obtain ⟨hvz, hyz⟩ := Finset.mem_inter.mp hz
          rw [G.mem_neighborFinset] at hvz hyz
          have hzx : z ≠ x := fun h ↦ by have := hNxF v (h ▸ hvz.symm) hvy; omega
          by_contra hzx'
          rw [Finset.mem_singleton] at hzx'
          have hzM : z ∈ ({x, x'}ᶜ : Set V) := by simp [hzx, hzx']
          have hzB : (⟨z, hzM⟩ : ({x, x'}ᶜ : Set V)) ∈ B := hNyB ⟨z, hzM⟩ hyz
          obtain ⟨vH, hvH, hvEq⟩ := Finset.mem_image.mp hvK1
          obtain ⟨hvHc1, hvHB1'⟩ := Finset.mem_erase.mp hvH
          have hzB1' := hB1'_cl vH hvHB1' hvHc1 ⟨z, hzM⟩
            (show G.Adj vH.1 z from hvEq.symm ▸ hvz)
          have hzS : (⟨z, hzM⟩ : ({x, x'}ᶜ : Set V)) ∈ S y'H := by
            rcases Finset.mem_insert.mp (hB1'_sub hzB1') with h1 | h1
            · exact (hy'B1' (h1 ▸ hzB1')).elim
            · exact h1
          exact hS1H_disj ⟨z, hzM⟩ hzS hzB
        have h1 := Finset.card_le_card hsub1
        simp only [Finset.card_singleton] at h1; omega
      · -- All vertices of `K1` are feasible: `G[K1 ∪ {x', c1}] + x'c1` gives `(x', c1)`-path
        -- of length `≥ k - 1`, extend in `H - K1` from `c1` to `y` + `x — x'` → length `≥ k`!
        push Not at hex_nf
        have hK1_ge2 : 2 ≤ K1.card := by
          by_contra hlt
          have h1 : K1.card = 1 := by have := hK1_ne.card_pos; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
          have hwF := hex_nf w (hw ▸ Finset.mem_singleton_self _)
          have hdw3 : G.degree w ≤ 3 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsubN : G.neighborFinset w ⊆ {x, x', c1.1} := fun b hb ↦ by
              rw [G.mem_neighborFinset] at hb
              by_cases hbx : b = x
              · exact Finset.mem_insert.mpr (Or.inl hbx)
              · by_cases hbx' : b = x'
                · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbx'))
                · by_cases hbc1 : b = c1.1
                  · exact Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hbc1))
                  · exfalso
                    have hbK1 := hK1_cl w (hw ▸ Finset.mem_singleton_self _) b hb hbx hbx' hbc1
                    rw [hw, Finset.mem_singleton] at hbK1; exact hb.ne' hbK1
            have h1' := Finset.card_le_card hsubN
            have h2' := Finset.card_insert_le x {x', c1.1}
            have h3' := Finset.card_insert_le x' {c1.1}
            simp at h3'; omega
          have := (Finset.mem_filter.mp hwF).2.2.2; omega
        have hGK2 := isVertexConnected_two_two_cut_in_Gx hGx2 hxx'.ne' hc1x hc1x'.symm
          hK1_ne hxK1 hx'K1 hc1K1 hK1_cl
        let UK : Finset V := insert x' (insert c1.1 K1)
        let GK : SimpleGraph (UK : Set V) := (G.induce (UK : Set V)) ⊔ SimpleGraph.fromEdgeSet
          {s(⟨x', Finset.mem_insert_self _ _⟩,
            ⟨c1.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
        have hF'_le : Fintype.card (UK : Set V) - 1 ≤
            2 * (Finset.univ.filter fun a : (UK : Set V) ↦
              a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
              a ≠ ⟨c1.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
              k - 1 ≤ GK.degree a).card := by
          have hsub : K1.card ≤ (Finset.univ.filter fun a : (UK : Set V) ↦
              a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
              a ≠ ⟨c1.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
              k - 1 ≤ GK.degree a).card := by
            refine Finset.card_le_card_of_injOn
              (fun w ↦ if h : w ∈ UK then ⟨w, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
              (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
            · have hwUK : w ∈ UK := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [dite_eq_left_of_eq_true (eq_true hwUK)]
              refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'K1 (h1 ▸ hw),
                fun h ↦ by have h1 : w = c1.1 := congrArg Subtype.val h; exact hc1K1 (h1 ▸ hw), ?_⟩
              have hdw : k ≤ G.degree w := (Finset.mem_filter.mp (hex_nf w hw)).2.2.2
              have hdeg : G.degree w - 1 ≤ GK.degree ⟨w, hwUK⟩ := by
                rw [← G.card_neighborFinset_eq_degree, ← GK.card_neighborFinset_eq_degree]
                have h1 : ((G.neighborFinset w).erase x).card ≤
                    (GK.neighborFinset ⟨w, hwUK⟩).card := by
                  refine Finset.card_le_card_of_injOn
                    (fun b ↦ if h : b ∈ UK then ⟨b, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
                    (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
                  · obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb
                    rw [G.mem_neighborFinset] at hwb
                    have hbUK : b ∈ UK := by
                      by_cases hbx' : b = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hbc1 : b = c1.1
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc1))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hK1_cl w hw b hwb hbx hbx' hbc1))
                    simp only [Finset.mem_coe, GK.mem_neighborFinset]
                    rw [dite_eq_left_of_eq_true (eq_true hbUK)]; exact Or.inl hwb
                  · obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1
                    obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2
                    rw [G.mem_neighborFinset] at hwb1 hwb2
                    have hb1UK : b1 ∈ UK := by
                      by_cases hbx' : b1 = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hbc1 : b1 = c1.1
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc1))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hK1_cl w hw b1 hwb1 hb1x hbx' hbc1))
                    have hb2UK : b2 ∈ UK := by
                      by_cases hbx' : b2 = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hbc1 : b2 = c1.1
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc1))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hK1_cl w hw b2 hwb2 hb2x hbx' hbc1))
                    dsimp only at hEq
                    rw [dite_eq_left_of_eq_true (eq_true hb1UK),
                      dite_eq_left_of_eq_true (eq_true hb2UK)] at hEq
                    exact congrArg Subtype.val hEq
                have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
                omega
              omega
            · have ha1UK : a1 ∈ UK := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1)
              have ha2UK : a2 ∈ UK := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2)
              dsimp only at hEq
              rw [dite_eq_left_of_eq_true (eq_true ha1UK),
                dite_eq_left_of_eq_true (eq_true ha2UK)] at hEq
              exact congrArg Subtype.val hEq
          rw [Fintype.card_of_subtype UK (fun _ ↦ by simp),
            Finset.card_insert_of_notMem (by simp [hc1x'.symm, hx'K1]),
            Finset.card_insert_of_notMem hc1K1]
          omega
        obtain ⟨P, hPp, hPl⟩ := hIH GK ⟨x', Finset.mem_insert_self _ _⟩
          ⟨c1.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          (fun h ↦ hc1x'.symm (congrArg Subtype.val h)) (k - 1) hGK2 hF'_le
          (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
            Prod.Lex.left _ _ (by omega))
        obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 1) P hPp hPl
        let PG : G.Walk x' c1.1 := P1.map (Embedding.induce (G := G) (UK : Set V)).toHom
        have hPGp : PG.IsPath := hP1p.map Subtype.val_injective
        have hPGlen : PG.length = P1.length := Walk.length_map _ _
        -- Find a `(c1, y)`-path `Q` in `H` avoiding `B1'.erase c1`!
        obtain ⟨p0⟩ := hH_conn c1 ⟨y, hy_mem⟩
        let q0 := p0.toPath
        have hq0_disj : ∀ z ∈ q0.1.support, z ∉ B1'.erase c1 := by
          intro z hz hzK
          have h1 : ∀ (a b : ({x, x'}ᶜ : Set V)) (r : H.Walk a b), r.IsPath →
              a ∉ B1'.erase c1 → b ∉ B1'.erase c1 → ∀ t ∈ r.support, t ∉ B1'.erase c1 := by
            intro a b r hr ha hb
            induction r with
            | nil => intro t ht; rw [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ ha
            | @cons u1 u2 u3 hadj rest ih =>
              intro t ht
              rw [Walk.support_cons, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact ha
              · by_cases hu2K : u2 ∈ B1'.erase c1
                · -- Every vertex in `rest` after entering `B1' \ {c1}` must leave through `c1`,
                  -- so `u1 = c1`, meaning `c1` appears twice in `r` — contradicting `hr`!
                  have hu1B1' : u1 ∈ B1' :=
                    hB1'_cl u2 (Finset.mem_erase.mp hu2K).2
                      (Finset.mem_erase.mp hu2K).1 u1 hadj.symm
                  have hu1c1 : u1 = c1 := by
                    by_contra hne; exact ha (Finset.mem_erase.mpr ⟨hne, hu1B1'⟩)
                  have hc1_in : u1 ∈ rest.support := by
                    rw [hu1c1]
                    have hcross : ∀ (a b : ({x, x'}ᶜ : Set V)) (q : H.Walk a b),
                        a ∈ B1'.erase c1 → b ∉ B1'.erase c1 → c1 ∈ q.support := by
                      intro a b q
                      induction q with
                      | nil => intro ha1 hb1; exact (hb1 ha1).elim
                      | @cons v1 v2 v3 hvadj r2 ih2 =>
                        intro hv1K hv3not
                        by_cases hv2K : v2 ∈ B1'.erase c1
                        · exact List.mem_cons_of_mem _ (ih2 hv2K hv3not)
                        · have hv2B1' := hB1'_cl v1 (Finset.mem_erase.mp hv1K).2
                            (Finset.mem_erase.mp hv1K).1 v2 hvadj
                          have hv2c1 : v2 = c1 := by
                            by_contra hne; exact hv2K (Finset.mem_erase.mpr ⟨hne, hv2B1'⟩)
                          rw [← hv2c1]
                          exact List.mem_cons_of_mem _ (Walk.start_mem_support r2)
                    exact hcross _ _ rest hu2K hb
                  exact ((Walk.cons_isPath_iff _ _).mp hr).2 hc1_in |>.elim
                · exact ih hr.of_cons hu2K hb t ht
          have hy_not : (⟨y, hy_mem⟩ : ({x, x'}ᶜ : Set V)) ∉ B1'.erase c1 := fun h ↦
            hS1H_disj ⟨y, hy_mem⟩
              (hB1'_in _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) hyB
          exact h1 c1 ⟨y, hy_mem⟩ q0.1 q0.2 (Finset.notMem_erase _ _) hy_not z hz hzK
        let QG : G.Walk c1.1 y := q0.1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom
        have hQGp : QG.IsPath := q0.2.map Subtype.val_injective
        have hdisj : ∀ z ∈ PG.support, z ∈ QG.support → z = c1.1 := by
          intro z hzP hzQ
          have hm1 : z ∈ (P1.map (Embedding.induce (G := G) (UK : Set V)).toHom).support := hzP
          rw [Walk.support_map, List.mem_map] at hm1; obtain ⟨u1, _, rfl⟩ := hm1
          have hm2 : u1.1 ∈
              (q0.1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support := hzQ
          rw [Walk.support_map, List.mem_map] at hm2; obtain ⟨u2, hu2, huEq⟩ := hm2
          rcases Finset.mem_insert.mp u1.2 with h1 | h1
          · exact (u2.2 (Or.inr (huEq.trans h1))).elim
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact h2
            · obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp h2
              exact (hq0_disj u2 hu2 ((Subtype.ext (hwEq.trans huEq.symm)) ▸ hw)).elim
        have hPQ_p : (PG.append QG).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hPGp.support_nodup, hQGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
          subst hEq
          have haQ : a ∈ QG.support := List.mem_of_mem_tail hb
          have hac1 : a = c1.1 := hdisj a ha haQ
          rw [hac1] at hb
          have hnd := hQGp.support_nodup
          have hsp : QG.support = c1.1 :: QG.support.tail := by cases QG <;> simp
          rw [hsp, List.nodup_cons] at hnd
          exact hnd.1 hb
        have hx_not : x ∉ (PG.append QG).support := fun h ↦ by
          rw [Walk.support_append, List.mem_append] at h
          rcases h with h1 | h1
          · have hm : x ∈ (P1.map (Embedding.induce (G := G) (UK : Set V)).toHom).support := h1
            rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
            rcases Finset.mem_insert.mp u.2 with h2 | h2
            · exact hxx'.ne (hu.symm.trans h2)
            · rcases Finset.mem_insert.mp h2 with h3 | h3
              · exact hc1x (h3.symm.trans hu)
              · exact hxK1 (hu ▸ h3)
          · have hm : x ∈ (q0.1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support :=
              List.mem_of_mem_tail h1
            rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
            exact u.2 (Or.inl hu)
        exact hno ⟨Walk.cons hxx' (PG.append QG), Walk.IsPath.cons hPQ_p hx_not,
          by rw [Walk.length_cons, Walk.length_append, hPGlen]; omega⟩
  -- **Final step of Claim 9**: pick `u ∈ S1V \ F`, get `G.Adj x' u` from `hcl7_y`, add edge `uy`
  -- to `H = G - {x, x'}` (which is `2`-connected by `isVertexConnected_two_add_edge_two_blocks`!),
  -- and apply `hIH` with `k - 2` to get `(u, y)`-path `P` in `H` of length `≥ k - 2`!
  obtain ⟨u, huS1, huNF⟩ := (hFact3 S1V hS1V_ne (Finset.Subset.refl _) hS1V_cl).1
  have hux : u ≠ x := fun h ↦ hxS1V (h ▸ huS1)
  have hux' : u ≠ x' := fun h ↦ hx'S1V (h ▸ huS1)
  have huy : u ≠ y := fun h ↦ hyS1V (h ▸ huS1)
  have huy' : u ≠ y' := fun h ↦ hy'S1V (h ▸ huS1)
  have hdu : G.degree u < k := by
    by_contra hge; push Not at hge
    exact huNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huy, hge⟩)
  have hcomm := hcl7_y u hux huy hdu
  have hsub2 : G.neighborFinset u ∩ G.neighborFinset y ⊆ {x', y'} := fun z hz ↦ by
    obtain ⟨huz, hyz⟩ := Finset.mem_inter.mp hz
    rw [G.mem_neighborFinset] at huz hyz
    have hzx : z ≠ x := fun h ↦ by have := hNxF u (h ▸ huz.symm) huy; omega
    by_cases hzx' : z = x'
    · exact Finset.mem_insert.mpr (Or.inl hzx')
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
      by_contra hzy'
      have hzS1 := hS1V_cl u huS1 z huz hzx hzx' hzy'
      have hzM : z ∈ ({x, x'}ᶜ : Set V) := by simp [hzx, hzx']
      have hzB : (⟨z, hzM⟩ : ({x, x'}ᶜ : Set V)) ∈ B := hNyB ⟨z, hzM⟩ hyz
      exact hS1V_disj_BV z hzS1 (Finset.mem_image.mpr ⟨⟨z, hzM⟩, hzB, rfl⟩)
  have hx'_in : x' ∈ G.neighborFinset u ∩ G.neighborFinset y := by
    by_contra hnot
    have hsub1 : G.neighborFinset u ∩ G.neighborFinset y ⊆ {y'} := fun z hz ↦ by
      rcases Finset.mem_insert.mp (hsub2 hz) with rfl | h1
      · exact (hnot hz).elim
      · exact h1
    have h1 := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at h1; omega
  have hx'u : G.Adj x' u := ((G.mem_neighborFinset u x').mp (Finset.mem_inter.mp hx'_in).1).symm
  have hu_mem : u ∈ ({x, x'}ᶜ : Set V) := by simp [hux, hux']
  have huB1H : (⟨u, hu_mem⟩ : ({x, x'}ᶜ : Set V)) ∈ B1H := by
    obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp huS1
    have hz' : z = ⟨u, hu_mem⟩ := Subtype.ext hzEq
    exact Finset.mem_insert_of_mem (hz' ▸ hz)
  have hB_ns : (B.card = 2 ∧ H.Adj y'H ⟨y, hy_mem⟩) ∨
      (H.induce (B : Set _)).IsVertexConnected 2 := by
    by_cases hB3 : 3 ≤ B.card
    · exact Or.inr (hB2 hB3)
    · left
      have hB_eq2 : B.card = 2 := by omega
      have hBeq : B = {⟨y, hy_mem⟩, y'H} := (Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hy'y_H.symm, hB_eq2])).symm
      obtain ⟨p⟩ := hH_conn ⟨y, hy_mem⟩ y'H
      cases p with
      | nil => exact (hy'y rfl).elim
      | @cons _ w _ hyw _ =>
        have hwB := hNyB w hyw
        rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hwB
        have hwy' : w = y'H := hwB.resolve_left (fun h ↦ hyw.ne h.symm)
        exact ⟨hB_eq2, (hwy' ▸ hyw).symm⟩
  have hB1_ns' : (B1H.card = 2 ∧ H.Adj y'H ⟨u, hu_mem⟩) ∨
      (H.induce (B1H : Set _)).IsVertexConnected 2 := by
    rcases hB1_ns with ⟨hcard2, w, hwB1, hwy', hadj⟩ | h2B1
    · left
      have hB1eq : B1H = {y'H, ⟨u, hu_mem⟩} := (Finset.eq_of_subset_of_card_le
        (fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact huB1H)
        (by rw [Finset.card_pair (fun h ↦ huy' (congrArg Subtype.val h).symm), hcard2])).symm
      rw [hB1eq, Finset.mem_insert, Finset.mem_singleton] at hwB1
      have hwu : w = ⟨u, hu_mem⟩ := hwB1.resolve_left hwy'
      exact ⟨hcard2, hwu ▸ hadj⟩
    · exact Or.inr h2B1
  let H' : SimpleGraph ({x, x'}ᶜ : Set V) :=
    H ⊔ SimpleGraph.fromEdgeSet {s(⟨u, hu_mem⟩, ⟨y, hy_mem⟩)}
  have hH'2 : H'.IsVertexConnected 2 := isVertexConnected_two_add_edge_two_blocks
    hy'B (Finset.mem_insert_self _ _) hyB hy'y_H.symm huB1H
    (fun h ↦ huy' (congrArg Subtype.val h))
    (fun w ↦ by
      by_cases hwB : w ∈ B
      · exact Or.inl hwB
      · obtain ⟨c, hcY, hwc⟩ := hcover w hwB
        have hcy' : c = y'H := Finset.mem_singleton.mp (hYeq ▸ hcY)
        exact Or.inr (Finset.mem_insert_of_mem (hcy' ▸ hwc)))
    (fun w hwB hwB1 ↦ by
      rcases Finset.mem_insert.mp hwB1 with rfl | hwS
      · rfl
      · exact (hS1H_disj w hwS hwB).elim)
    hB_ns hB1_ns'
  have hF'_le : Fintype.card ({x, x'}ᶜ : Set V) - 1 ≤
      2 * (Finset.univ.filter fun a : ({x, x'}ᶜ : Set V) ↦
        a ≠ ⟨u, hu_mem⟩ ∧ a ≠ ⟨y, hy_mem⟩ ∧ k - 2 ≤ H'.degree a).card := by
    have hsub : (F.erase x').card ≤ (Finset.univ.filter fun a : ({x, x'}ᶜ : Set V) ↦
        a ≠ ⟨u, hu_mem⟩ ∧ a ≠ ⟨y, hy_mem⟩ ∧ k - 2 ≤ H'.degree a).card := by
      refine Finset.card_le_card_of_injOn
        (fun a ↦ if h : a ∈ ({x, x'}ᶜ : Set V) then ⟨a, h⟩ else ⟨y, hy_mem⟩)
        (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
      · obtain ⟨hax', haF⟩ := Finset.mem_erase.mp ha
        obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp haF).2
        have haM : a ∈ ({x, x'}ᶜ : Set V) := by simp [hax, hax']
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true haM)]
        refine ⟨fun h ↦ by have h1 : a = u := congrArg Subtype.val h; exact huNF (h1 ▸ haF),
          fun h ↦ hay (congrArg Subtype.val h), ?_⟩
        have hdeg : G.degree a - 2 ≤ H'.degree ⟨a, haM⟩ := by
          rw [← G.card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
          have h1 : (((G.neighborFinset a).erase x).erase x').card ≤
              (H'.neighborFinset ⟨a, haM⟩).card := by
            refine Finset.card_le_card_of_injOn
              (fun b ↦ if h : b ∈ ({x, x'}ᶜ : Set V) then ⟨b, h⟩ else ⟨y, hy_mem⟩)
              (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
            · obtain ⟨hbx', hber⟩ := Finset.mem_erase.mp hb
              obtain ⟨hbx, hab⟩ := Finset.mem_erase.mp hber
              rw [G.mem_neighborFinset] at hab
              have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
              simp only [Finset.mem_coe, H'.mem_neighborFinset]
              rw [dite_eq_left_of_eq_true (eq_true hbM)]; exact Or.inl hab
            · obtain ⟨hb1x', hb1er⟩ := Finset.mem_erase.mp hb1
              obtain ⟨hb1x, _⟩ := Finset.mem_erase.mp hb1er
              obtain ⟨hb2x', hb2er⟩ := Finset.mem_erase.mp hb2
              obtain ⟨hb2x, _⟩ := Finset.mem_erase.mp hb2er
              have h1M : b1 ∈ ({x, x'}ᶜ : Set V) := by simp [hb1x, hb1x']
              have h2M : b2 ∈ ({x, x'}ᶜ : Set V) := by simp [hb2x, hb2x']
              dsimp only at hEq
              rw [dite_eq_left_of_eq_true (eq_true h1M),
                dite_eq_left_of_eq_true (eq_true h2M)] at hEq
              exact congrArg Subtype.val hEq
          have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset a).erase x) (a := x')
          have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := x)
          omega
        omega
      · obtain ⟨ha1x', ha1F⟩ := Finset.mem_erase.mp ha1
        obtain ⟨ha2x', ha2F⟩ := Finset.mem_erase.mp ha2
        have h1M : a1 ∈ ({x, x'}ᶜ : Set V) := by simp [(Finset.mem_filter.mp ha1F).2.1, ha1x']
        have h2M : a2 ∈ ({x, x'}ᶜ : Set V) := by simp [(Finset.mem_filter.mp ha2F).2.1, ha2x']
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true h1M),
          dite_eq_left_of_eq_true (eq_true h2M)] at hEq
        exact congrArg Subtype.val hEq
    rw [Fintype.card_of_subtype ((Finset.univ.erase x).erase x') (by simp [and_comm]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have h1 := Finset.pred_card_le_card_erase (s := F) (a := x')
    omega
  obtain ⟨P, hPp, hPl⟩ := hIH H' ⟨u, hu_mem⟩ ⟨y, hy_mem⟩
    (fun h ↦ huy (congrArg Subtype.val h)) (k - 2) hH'2 hF'_le
    (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
      Prod.Lex.left _ _ (by omega))
  obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 2) P hPp hPl
  let PG : G.Walk u y := P1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom
  have hPGlen : PG.length = P1.length := Walk.length_map _ _
  have hx'_not : x' ∉ PG.support := fun h ↦ by
    have hm : x' ∈ (P1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support := h
    rw [Walk.support_map, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
    exact z.2 (Or.inr hz)
  have hx_not : x ∉ (Walk.cons hx'u PG).support := fun h ↦ by
    rw [Walk.support_cons, List.mem_cons] at h
    rcases h with h1 | h1
    · exact hxx'.ne h1
    · have hm : x ∈ (P1.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support := h1
      rw [Walk.support_map, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
      exact z.2 (Or.inl hz)
  exact hno ⟨Walk.cons hxx' (Walk.cons hx'u PG),
    Walk.IsPath.cons (Walk.IsPath.cons (hP1p.map Subtype.val_injective) hx'_not) hx_not,
    by rw [Walk.length_cons, Walk.length_cons, hPGlen]; omega⟩

end PaperLib.SimpleGraph
