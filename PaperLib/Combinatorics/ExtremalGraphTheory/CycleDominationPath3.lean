/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Prod.Lex.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath2
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ENat.Basic
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a

/-!
# Claim 3 (Subcase B.2 and Combined Theorem) of Li–Ning (2021) Theorem 1.1

This module finishes Claim 3 of Li and Ning (2021) Theorem 1.1 by discharging Subcase B.2 (where
every end-block of `G - u` is a leaf edge inside `N_G(u)`) and combining Case A, Subcase B.1, and
Subcase B.2 into `PaperLib.SimpleGraph.liNing_claim3`.

## Main results

- `PaperLib.SimpleGraph.liNing_claim3`: for every non-feasible `u ∉ {x, y}` (`deg_G(u) < k`),
  `N_G(u)` is a clique in `G`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

variable {V : Type u}

/-! ### 4. Subcase B.2: every end-block of `G - u` is a leaf edge inside `N_G(u)` -/

/-- Subcase B.2 of Claim 3: every end-block `(B, c)` of `G - u` has `B.card = 2` and
`B ⊆ N_G(u)`. -/
private lemma liNing_claim3_caseB2 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (hxy_adj : G.Adj x y) {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    {u : V} (hux : u ≠ x) (huy : u ≠ y) (hdu : G.degree u < k)
    (hsep : ¬ (G.induce ({u}ᶜ : Set V)).IsVertexConnected 2)
    (hall_leaf : ∀ (B : Finset V) (c : V), u ∉ B → c ∈ B → (∃ w ∈ B, w ≠ c) →
      (∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B) →
      ((B.card = 2 ∧ ∃ w ∈ B, w ≠ c ∧ G.Adj c w) ∨ (G.induce (B : Set V)).IsVertexConnected 2) →
      (∃ z : V, z ≠ u ∧ z ∉ B) → B.card = 2 ∧ ∀ w ∈ B, G.Adj u w) :
    False := by
  classical
  let F : Finset V := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  have hcard6 : 6 ≤ Fintype.card V := by
    have hcard3 : 3 ≤ Fintype.card V := by
      have := (isVertexConnected_iff.mp h2).1
      rw [ENat.card_eq_coe_fintype_card] at this
      have : 2 < Fintype.card V := by exact_mod_cast this
      omega
    have hFpos : 0 < F.card := by change Fintype.card V - 1 ≤ 2 * F.card at hF; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hFpos
    have hdz := (Finset.mem_filter.mp hz).2.2.2
    have hlt := G.degree_lt_card_verts z
    omega
  let H := G.induce ({u}ᶜ : Set V)
  have hH_conn : H.Preconnected :=
    (isVertexConnected_iff.mp h2).2 (s := {u}) (by rw [Set.encard_singleton]; decide)
  -- Leaves `L` of `G - u` and core `R = (V \ {u}) \ L`.
  let L : Finset V := (Finset.univ.erase u).filter fun w ↦ ((G.neighborFinset w).erase u).card = 1
  let R : Finset V := (Finset.univ.erase u) \ L
  -- Every leaf `w ∈ L` has a unique neighbor `c ∈ R` in `G - u`, and `G.Adj u w`, `G.Adj u c`,
  -- `G.degree w = 2`.
  have hL_props : ∀ w ∈ L, ∃ c ∈ R, ((G.neighborFinset w).erase u) = {c} ∧
      G.Adj w c ∧ G.Adj u w ∧ G.Adj u c ∧ G.degree w = 2 := by
    intro w hw
    obtain ⟨hwu', hcard1⟩ := Finset.mem_filter.mp hw
    have hwu : w ≠ u := (Finset.mem_erase.mp hwu').1
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
    have hwc_mem : c ∈ (G.neighborFinset w).erase u := by
      rw [hc_eq]; exact Finset.mem_singleton_self c
    obtain ⟨hcu, hwc⟩ := Finset.mem_erase.mp hwc_mem
    rw [G.mem_neighborFinset] at hwc
    -- `{c, w}` is an end-block of `G - u` (and `|V| ≥ 6` so `∃ z ≠ u, z ∉ {c, w}`).
    have hnot_all : ∃ z : V, z ≠ u ∧ z ∉ ({c, w} : Finset V) := by
      by_contra hno'; push Not at hno'
      have hsub : Finset.univ.erase u ⊆ ({c, w} : Finset V) := fun z hz ↦
        hno' z (Finset.mem_erase.mp hz).1
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
      have h2' := Finset.card_pair hwc.ne'
      omega
    have hcl_cw : ∀ a ∈ ({c, w} : Finset V), a ≠ c → ∀ b : V, G.Adj a b → b ≠ u →
        b ∈ ({c, w} : Finset V) := by
      intro a ha hac b hab hbu
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      have haw : a = w := ha.resolve_left hac
      subst haw
      have hb : b ∈ (G.neighborFinset a).erase u :=
        Finset.mem_erase.mpr ⟨hbu, (G.mem_neighborFinset a b).mpr hab⟩
      rw [hc_eq, Finset.mem_singleton] at hb
      exact hb ▸ Finset.mem_insert_self _ _
    have ⟨_, hall_u⟩ := hall_leaf {c, w} c (by simp [hcu.symm, hwu.symm])
      (Finset.mem_insert_self _ _)
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hwc.ne⟩
      hcl_cw (Or.inl ⟨Finset.card_pair hwc.ne', w,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hwc.ne, hwc.symm⟩) hnot_all
    have huw : G.Adj u w := hall_u w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have huc : G.Adj u c := hall_u c (Finset.mem_insert_self _ _)
    have hdw : G.degree w = 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      have := Finset.card_erase_add_one ((G.mem_neighborFinset w u).mpr huw.symm)
      omega
    have hcR : c ∈ R := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hcu, Finset.mem_univ _⟩, fun hcL ↦ ?_⟩
      -- If `c ∈ L`, `{c, w}` is a connected component of `H` of size 2, contradicting `|H| ≥ 5`.
      have hccard1 := (Finset.mem_filter.mp hcL).2
      have hw_in_c : w ∈ (G.neighborFinset c).erase u :=
        Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset c w).mpr hwc.symm⟩
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hccard1
      rw [ht, Finset.mem_singleton] at hw_in_c
      rw [← hw_in_c] at ht
      obtain ⟨z, hzu, hznot⟩ := hnot_all
      obtain ⟨p⟩ := hH_conn ⟨w, hwu⟩ ⟨z, hzu⟩
      have hstay : ∀ {p1 p2 : ({u}ᶜ : Set V)} (q : H.Walk p1 p2),
          p1.1 ∈ ({c, w} : Finset V) → p2.1 ∈ ({c, w} : Finset V) := by
        intro p1 p2 q
        induction q with
        | nil => exact id
        | @cons p1 p3 p2 hp _ ih =>
          intro hp1
          apply ih
          rw [Finset.mem_insert, Finset.mem_singleton] at hp1
          rcases hp1 with h1 | h1
          · have hm : p3.1 ∈ (G.neighborFinset c).erase u :=
              Finset.mem_erase.mpr ⟨p3.2, (G.mem_neighborFinset c _).mpr (h1 ▸ hp)⟩
            rw [ht, Finset.mem_singleton] at hm
            exact hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · have hm : p3.1 ∈ (G.neighborFinset w).erase u :=
              Finset.mem_erase.mpr ⟨p3.2, (G.mem_neighborFinset w _).mpr (h1 ▸ hp)⟩
            rw [hc_eq, Finset.mem_singleton] at hm
            exact hm ▸ Finset.mem_insert_self _ _
      exact hznot (hstay p (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨c, hcR, hc_eq, hwc, huw, huc, hdw⟩
  -- `L` is nonempty (since `H` is separable, it has an end-block, which has size 2).
  have hL_ne : L.Nonempty := by
    have hcardH : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
      rw [Fintype.card_of_subtype (Finset.univ.erase u) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    have hex_cut : ∃ c : ({u}ᶜ : Set V), ¬ (H.induce ({c}ᶜ : Set ({u}ᶜ : Set V))).Preconnected := by
      by_contra hno'; push Not at hno'
      apply hsep; rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < _),
        fun s hs a b ↦ ?_⟩
      by_cases hemp : s = ∅
      · subst hemp; obtain ⟨p⟩ := hH_conn a.1 b.1
        exact ⟨p.induce _ (fun _ _ ↦ by simp)⟩
      · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hs_eq : s = {c} := by
          ext z; simp only [Set.mem_singleton_iff]
          constructor
          · intro hz; by_contra hne
            have hle' : ({c, z} : Set ({u}ᶜ : Set V)).encard ≤ s.encard :=
              Set.encard_le_encard (Set.pair_subset hc hz)
            rw [Set.encard_pair (Ne.symm hne)] at hle'; exact not_lt_of_ge hle' hs
          · rintro rfl; exact hc
        subst hs_eq; exact hno' c a b
    obtain ⟨c, hnot_c⟩ := hex_cut
    -- Pick two vertices in different components of `H - c`; one component gives an end-block.
    have hex_unreach : ∃ a b : ({c}ᶜ : Set ({u}ᶜ : Set V)),
        ¬ (H.induce ({c}ᶜ : Set ({u}ᶜ : Set V))).Reachable a b := by
      by_contra hno'; push Not at hno'; exact hnot_c hno'
    obtain ⟨a, b, hab⟩ := hex_unreach
    let K : Finset V := Finset.univ.filter fun z ↦
      ∃ (hzu : z ≠ u) (hzc : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ≠ c),
        (H.induce ({c}ᶜ : Set ({u}ᶜ : Set V))).Reachable a ⟨⟨z, hzu⟩, hzc⟩
    have hK_ne : K.Nonempty := ⟨a.1.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, a.1.2, a.2, Reachable.refl _⟩⟩
    have huK : u ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hcK : c.1 ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.2.1 (Subtype.ext rfl)
    have hK_cl : ∀ z ∈ K, ∀ t : V, G.Adj z t → t ≠ u → t ≠ c.1 → t ∈ K := by
      intro z hz t hzt htu htc
      obtain ⟨hzu, hzc, hrz⟩ := (Finset.mem_filter.mp hz).2
      have htc' : (⟨t, htu⟩ : ({u}ᶜ : Set V)) ≠ c := fun h ↦ htc (congrArg Subtype.val h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu, htc',
        hrz.trans (Adj.reachable (show (H.induce ({c}ᶜ : Set ({u}ᶜ : Set V))).Adj _ _ from hzt))⟩
    obtain ⟨B, c', huB, hc'B, hBsub, ⟨w, hwB, hwc'⟩, hBinK, hBcl, hBtype⟩ :=
      exists_end_block_of_erase_component h2 c.2 hK_ne huK hcK hK_cl
    have hb_not_B : b.1.1 ∉ B := fun hbB ↦ by
      rcases Finset.mem_insert.mp (hBsub hbB) with hEq | hbK
      · exact b.2 (Subtype.ext hEq)
      · obtain ⟨_, _, hrb⟩ := (Finset.mem_filter.mp hbK).2; exact hab hrb
    have ⟨hBcard2, _⟩ := hall_leaf B c' huB hc'B ⟨w, hwB, hwc'⟩ hBcl hBtype ⟨b.1.1, b.1.2, hb_not_B⟩
    -- `w ∈ B \ {c'}` has unique `H`-neighbor `c'`, so `w ∈ L`!
    have hwu : w ≠ u := fun h ↦ huB (h ▸ hwB)
    have hNw_eq : (G.neighborFinset w).erase u = {c'} := by
      have hB_eq : B = {c', w} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h3 : ({c', w, z} : Finset V).card ≤ B.card := Finset.card_le_card
            (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> assumption)
          rw [Finset.card_insert_of_notMem (by simp [hwc'.symm, Ne.symm hnot.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton] at h3
          omega
        · rw [hBcard2, Finset.card_pair hwc'.symm]
      have hcw_adj : G.Adj w c' := by
        rcases hBtype with ⟨_, w', hw'B, hw'c', hc'w'⟩ | hB2
        · rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hw'B
          exact (hw'B.resolve_left hw'c' ▸ hc'w').symm
        · have hlt := (isVertexConnected_iff.mp hB2).1
          rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype B (fun _ ↦ by simp)] at hlt
          have : 2 < B.card := by exact_mod_cast hlt
          omega
      ext z; simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hzu, hwz⟩
        have hzB := hBcl w hwB hwc' z hwz hzu
        rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hzB
        exact hzB.resolve_right hwz.ne'
      · rintro rfl; exact ⟨fun h ↦ huB (h ▸ hc'B), hcw_adj⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩,
      by rw [hNw_eq, Finset.card_singleton]⟩⟩
  -- `2 ≤ R.card` (since `F ⊆ R` and `2 * |F| ≥ n - 1 ≥ 5 ⟹ |F| ≥ 3`).
  have hF_sub_R : F ⊆ R := by
    intro a ha
    obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp ha).2
    have hau : a ≠ u := fun h ↦ by subst h; omega
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hau, Finset.mem_univ _⟩, fun haL ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hda2⟩ := hL_props a haL
    omega
  have hR_card2 : 2 ≤ R.card := by
    have h1 := Finset.card_le_card hF_sub_R
    change Fintype.card V - 1 ≤ 2 * F.card at hF
    omega
  -- `H' := G.induce R` is connected!
  have hR_conn : (G.induce (R : Set V)).Preconnected := by
    intro a b
    have hau : a.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp a.2).1).1
    have hbu : b.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp b.2).1).1
    obtain ⟨p⟩ := hH_conn ⟨a.1, hau⟩ ⟨b.1, hbu⟩
    let q := p.toPath
    -- No vertex of `q` lies in `L` (since `a, b ∈ R` and any leaf in `L` has degree 1 in `H`).
    have hq_in_R : ∀ z ∈ q.1.support, z.1 ∈ R := by
      suffices ∀ {p1 p2 : ({u}ᶜ : Set V)} (w : H.Walk p1 p2), w.IsPath →
          p1.1 ∈ R → p2.1 ∈ R → ∀ z ∈ w.support, z.1 ∈ R from
        this q.1 q.2 a.2 b.2
      intro p1 p2 w hw hp1 hp2
      induction w with
      | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hp1
      | @cons p1 p3 p2 hp13 rest ih =>
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hp1
        · have hp3R : p3.1 ∈ R := by
            by_contra hp3not
            have hp3L : p3.1 ∈ L := by
              by_contra hnotL
              exact hp3not (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨p3.2, Finset.mem_univ _⟩, hnotL⟩)
            obtain ⟨c, _, hc_eq, _, _, _, _⟩ := hL_props p3.1 hp3L
            -- `p1` is adjacent to `p3` in `H`, so `p1 = c`; and `p3 ≠ p2` (since `p2 ∈ R`),
            -- so `rest` steps from `p3` to some `p4 ≠ p1`, impossible since `N_H(p3) = {c}`!
            have hp1c : p1.1 = c := by
              have hm : p1.1 ∈ (G.neighborFinset p3.1).erase u :=
                Finset.mem_erase.mpr ⟨p1.2, (G.mem_neighborFinset p3.1 _).mpr hp13.symm⟩
              rw [hc_eq, Finset.mem_singleton] at hm; exact hm
            cases rest with
            | nil => exact hp3not hp2
            | @cons _ p4 _ hp34 rest2 =>
              have hp4c : p4.1 = c := by
                have hm : p4.1 ∈ (G.neighborFinset p3.1).erase u :=
                  Finset.mem_erase.mpr ⟨p4.2, (G.mem_neighborFinset p3.1 _).mpr hp34⟩
                rw [hc_eq, Finset.mem_singleton] at hm; exact hm
              have hnd := hw.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (List.mem_cons_of_mem _ ((Subtype.ext (hp1c.trans hp4c.symm)).symm ▸
                Walk.start_mem_support rest2))
          exact ih hw.of_cons hp3R hp2 z hz
    -- Lift `q.1` into `G.induce R`.
    suffices ∀ {p1 p2 : ({u}ᶜ : Set V)} (w : H.Walk p1 p2)
        (hwR : ∀ z ∈ w.support, z.1 ∈ R),
        (G.induce (R : Set V)).Reachable
          ⟨p1.1, hwR p1 (Walk.start_mem_support _)⟩
          ⟨p2.1, hwR p2 (Walk.end_mem_support _)⟩ from
      this q.1 hq_in_R
    intro p1 p2 w hwR
    induction w with
    | nil => exact Reachable.refl _
    | @cons p1 p3 p2 hp13 rest ih =>
      have hadj : (G.induce (R : Set V)).Adj
          ⟨p1.1, hwR p1 (Walk.start_mem_support _)⟩
          ⟨p3.1, hwR p3 (List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩ := hp13
      exact (Adj.reachable hadj).trans
        (ih fun z hz ↦ hwR z (List.mem_cons_of_mem _ hz))
  -- Extract `v ∈ R` such that `v` is NOT a cut-vertex of `G.induce R`, `∃ w₁ ∈ L, G.Adj v w₁`,
  -- AND `∃ w' ∈ L, ¬ G.Adj v w'`!
  have hex_v : ∃ (v : V) (hv : v ∈ R),
      ((G.induce (R : Set V)).induce ({(⟨v, hv⟩ : (R : Set V))}ᶜ : Set (R : Set V))).Preconnected ∧
      (∃ w₁ ∈ L, G.Adj v w₁) ∧ (∃ w' ∈ L, ¬ G.Adj v w') := by
    by_cases hR2 : (G.induce (R : Set V)).IsVertexConnected 2
    · -- `G.induce R` is `2`-connected (`|R| ≥ 3`). Pick `w₁ ∈ L`, let `v ∈ R` be its neighbor.
      obtain ⟨w₁, hw₁L⟩ := hL_ne
      obtain ⟨v, hvR, _, hw₁v, _, _, _⟩ := hL_props w₁ hw₁L
      have hv_nc : ((G.induce (R : Set V)).induce
          ({(⟨v, hvR⟩ : (R : Set V))}ᶜ : Set (R : Set V))).Preconnected :=
        (isVertexConnected_iff.mp hR2).2 (s := {(⟨v, hvR⟩ : (R : Set V))})
          (by rw [Set.encard_singleton]; decide)
      -- Must have `w' ∈ L` non-adj to `v` (else `R` is an end-block of `G - u` of size `≥ 3`).
      have hex_w' : ∃ w' ∈ L, ¬ G.Adj v w' := by
        by_contra hno'; push Not at hno'
        have huR : u ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hR_cl : ∀ a ∈ R, a ≠ v → ∀ b : V, G.Adj a b → b ≠ u → b ∈ R := by
          intro a ha hav b hab hbu
          by_contra hbnot
          have hbL : b ∈ L := by
            by_contra hnotL
            exact hbnot (Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hbu, Finset.mem_univ _⟩, hnotL⟩)
          obtain ⟨c, _, hc_eq, _, _, _, _⟩ := hL_props b hbL
          have hac : a = c := by
            have hm : a ∈ (G.neighborFinset b).erase u :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).1,
                (G.mem_neighborFinset b a).mpr hab.symm⟩
            rw [hc_eq, Finset.mem_singleton] at hm; exact hm
          have hvc : v = c := by
            have hm : v ∈ (G.neighborFinset b).erase u :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hvR).1).1,
                (G.mem_neighborFinset b v).mpr (hno' b hbL).symm⟩
            rw [hc_eq, Finset.mem_singleton] at hm; exact hm
          exact hav (hac.trans hvc.symm)
        have hR3 : 3 ≤ R.card := by
          have hlt := (isVertexConnected_iff.mp hR2).1
          rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype R (fun _ ↦ by simp)] at hlt
          have : 2 < R.card := by exact_mod_cast hlt
          omega
        obtain ⟨a, haR, hav⟩ : ∃ a ∈ R, a ≠ v := by
          have hpos : 0 < (R.erase v).card := by rw [Finset.card_erase_of_mem hvR]; omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          exact ⟨a, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩
        have hw₁_not_R : w₁ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hw₁L
        have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁L).1).1
        have ⟨hRcard2, _⟩ := hall_leaf R v huR hvR ⟨a, haR, hav⟩ hR_cl (Or.inr hR2)
          ⟨w₁, hw₁u, hw₁_not_R⟩
        omega
      exact ⟨v, hvR, hv_nc, ⟨w₁, hw₁L, hw₁v.symm⟩, hex_w'⟩
    · -- `G.induce R` is NOT `2`-connected: either `R.card = 2` or `G.induce R` has a cut-vertex.
      by_cases hRcard2 : R.card = 2
      · obtain ⟨w₁, hw₁L⟩ := hL_ne
        obtain ⟨v, hvR, _, hw₁v, _, _, _⟩ := hL_props w₁ hw₁L
        have hv'ex : ∃ v' ∈ R, v' ≠ v := by
          have hpos : 0 < (R.erase v).card := by rw [Finset.card_erase_of_mem hvR]; omega
          obtain ⟨v', hv'⟩ := Finset.card_pos.mp hpos
          exact ⟨v', (Finset.mem_erase.mp hv').2, (Finset.mem_erase.mp hv').1⟩
        obtain ⟨v', hv'R, hv'v⟩ := hv'ex
        have hR_eq : R = {v, v'} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have h3 : ({v, v', z} : Finset V).card ≤ R.card := Finset.card_le_card
              (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> assumption)
            rw [Finset.card_insert_of_notMem (by simp [hv'v.symm, Ne.symm hnot.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton] at h3
            omega
          · rw [hRcard2, Finset.card_pair hv'v.symm]
        have hv_nc : ((G.induce (R : Set V)).induce
            ({(⟨v, hvR⟩ : (R : Set V))}ᶜ : Set (R : Set V))).Preconnected := by
          intro a b
          have ha : a.1.1 = v' := by
            have h1 : a.1.1 ∈ ({v, v'} : Finset V) := hR_eq ▸ a.1.2
            rw [Finset.mem_insert, Finset.mem_singleton] at h1
            exact h1.resolve_left (fun h ↦ a.2 (Subtype.ext h))
          have hb : b.1.1 = v' := by
            have h1 : b.1.1 ∈ ({v, v'} : Finset V) := hR_eq ▸ b.1.2
            rw [Finset.mem_insert, Finset.mem_singleton] at h1
            exact h1.resolve_left (fun h ↦ b.2 (Subtype.ext h))
          have : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
          rw [this]
        -- `v' ∉ L` so `v'` has `≥ 2` neighbors in `G - u`, hence at least one leaf `w' ∈ L`!
        have hv'u : v' ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv'R).1).1
        have hv'_deg2 : 2 ≤ ((G.neighborFinset v').erase u).card := by
          have hnotL := (Finset.mem_sdiff.mp hv'R).2
          have hne1 : ((G.neighborFinset v').erase u).card ≠ 1 := fun h ↦
            hnotL (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv'u, Finset.mem_univ _⟩, h⟩)
          have hne0 : ((G.neighborFinset v').erase u).card ≠ 0 := by
            intro h0
            obtain ⟨p⟩ := hR_conn ⟨v', hv'R⟩ ⟨v, hvR⟩
            cases p with
            | nil => exact hv'v rfl
            | @cons _ b _ hvb _ =>
              have hm : b.1 ∈ (G.neighborFinset v').erase u := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp b.2).1).1,
                  (G.mem_neighborFinset v' b.1).mpr hvb⟩
              rw [Finset.card_eq_zero.mp h0] at hm
              exact Finset.notMem_empty _ hm
          omega
        obtain ⟨w', hw'_mem⟩ : ∃ w' ∈ (G.neighborFinset v').erase u, w' ≠ v := by
          have hpos : 0 < (((G.neighborFinset v').erase u).erase v).card := by
            have := Finset.pred_card_le_card_erase (s := (G.neighborFinset v').erase u) (a := v)
            omega
          obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
          exact ⟨w', (Finset.mem_erase.mp hw').2, (Finset.mem_erase.mp hw').1⟩
        obtain ⟨hw'u, hw'adj⟩ := Finset.mem_erase.mp hw'_mem.1
        rw [G.mem_neighborFinset] at hw'adj
        have hw'L : w' ∈ L := by
          by_contra hnotL
          have hw'R : w' ∈ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hw'u, Finset.mem_univ _⟩, hnotL⟩
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hw'R
          exact hw'R.elim hw'_mem.2 hw'adj.ne'
        have hnv_w' : ¬ G.Adj v w' := fun hvw' ↦ by
          obtain ⟨c, _, hc_eq, _, _, _, _⟩ := hL_props w' hw'L
          have h1 : v ∈ (G.neighborFinset w').erase u := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hvR).1).1,
              (G.mem_neighborFinset w' v).mpr hvw'.symm⟩
          have h2' : v' ∈ (G.neighborFinset w').erase u := Finset.mem_erase.mpr
            ⟨hv'u, (G.mem_neighborFinset w' v').mpr hw'adj.symm⟩
          rw [hc_eq, Finset.mem_singleton] at h1 h2'
          exact hv'v (h2'.trans h1.symm)
        exact ⟨v, hvR, hv_nc, ⟨w₁, hw₁L, hw₁v.symm⟩, ⟨w', hw'L, hnv_w'⟩⟩
      · -- `R.card ≥ 3` and `G.induce R` is separable: pick a cut-vertex `c₀` of `G.induce R`,
        -- giving two disjoint components `K₁, K₂`, hence two disjoint end-blocks `B₁, B₂` of `R`!
        have hR3 : 3 ≤ R.card := by omega
        have hex_cut : ∃ c₀ : (R : Set V),
            ¬ ((G.induce (R : Set V)).induce ({c₀}ᶜ : Set (R : Set V))).Preconnected := by
          by_contra hno'; push Not at hno'
          apply hR2; rw [isVertexConnected_iff]
          refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype R (fun _ ↦ by simp)]
                     exact_mod_cast (by omega : 2 < R.card), fun s hs a b ↦ ?_⟩
          by_cases hemp : s = ∅
          · subst hemp; obtain ⟨p⟩ := hR_conn a.1 b.1
            exact ⟨p.induce _ (fun _ _ ↦ by simp)⟩
          · obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
            have hs_eq : s = {c₀} := by
              ext z; simp only [Set.mem_singleton_iff]
              constructor
              · intro hz; by_contra hne
                have hle' : ({c₀, z} : Set (R : Set V)).encard ≤ s.encard :=
                  Set.encard_le_encard (Set.pair_subset hc₀ hz)
                rw [Set.encard_pair (Ne.symm hne)] at hle'; exact not_lt_of_ge hle' hs
              · rintro rfl; exact hc₀
            subst hs_eq; exact hno' c₀ a b
        obtain ⟨c₀, hnot_c₀⟩ := hex_cut
        have hex_unreach : ∃ a b : ({c₀}ᶜ : Set (R : Set V)),
            ¬ ((G.induce (R : Set V)).induce ({c₀}ᶜ : Set (R : Set V))).Reachable a b := by
          by_contra hno'; push Not at hno'; exact hnot_c₀ hno'
        obtain ⟨a0, b0, hab0⟩ := hex_unreach
        -- Helper: any closed nonempty `K ⊆ R \ {c₀}` contains a vertex `v ∈ K` that is NOT a
        -- cut-vertex of `G.induce R` AND has a leaf neighbor `w ∈ L`.
        have hex_in_comp : ∀ (K : Finset (R : Set V)), K.Nonempty → c₀ ∉ K →
            (∀ p ∈ K, ∀ q : (R : Set V), (G.induce (R : Set V)).Adj p q → q ≠ c₀ → q ∈ K) →
            ∃ v ∈ K, ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Preconnected ∧
              ∃ w ∈ L, G.Adj v.1 w := by
          intro K hKne hc₀K hKcl
          obtain ⟨BR, cR, hcR_BR, hBRsub, ⟨v0, hv0BR, hv0cR⟩, hBRinK, hBRcl, hBRtype⟩ :=
            exists_end_block_in_component hR_conn hKne hc₀K hKcl
          -- Some vertex `v ∈ BR \ {cR}` MUST have a leaf neighbor in `L` (else `BR` is an
          -- end-block of `G - u`, so `|BR| = 2`, making `v0 ∈ L`, contradicting `v0 ∈ R`!).
          have hex_leaf : ∃ v ∈ BR, v ≠ cR ∧ ∃ w ∈ L, G.Adj v.1 w := by
            by_contra hno'; push Not at hno'
            let BV : Finset V := BR.image Subtype.val
            have huBV : u ∉ BV := fun h ↦ by
              obtain ⟨z, _, hzu⟩ := Finset.mem_image.mp h
              exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp z.2).1).1 hzu
            have hcRBV : cR.1 ∈ BV := Finset.mem_image.mpr ⟨cR, hcR_BR, rfl⟩
            have hBVcl : ∀ p ∈ BV, p ≠ cR.1 → ∀ q : V, G.Adj p q → q ≠ u → q ∈ BV := by
              intro p hp hpc q hpq hqu
              obtain ⟨pR, hpR_BR, rfl⟩ := Finset.mem_image.mp hp
              have hpR_ne : pR ≠ cR := fun h ↦ hpc (congrArg Subtype.val h)
              have hqR : q ∈ R := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqu, Finset.mem_univ _⟩,
                  fun hqL ↦ hno' pR hpR_BR hpR_ne q hqL hpq⟩
              exact Finset.mem_image.mpr ⟨⟨q, hqR⟩, hBRcl pR hpR_BR hpR_ne ⟨q, hqR⟩ hpq, rfl⟩
            have hBVtype : (BV.card = 2 ∧ ∃ w ∈ BV, w ≠ cR.1 ∧ G.Adj cR.1 w) ∨
                (G.induce (BV : Set V)).IsVertexConnected 2 := by
              rcases hBRtype with ⟨hc2, w', hw'BR, hw'cR, hadj⟩ | hBR2
              · left
                exact ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hc2,
                  w'.1, Finset.mem_image.mpr ⟨w', hw'BR, rfl⟩,
                  fun h ↦ hw'cR (Subtype.ext h), hadj⟩
              · right
                let e : (G.induce (R : Set V)).induce (BR : Set (R : Set V)) ≃g
                    G.induce (BV : Set V) :=
                  { toFun := fun z ↦ ⟨z.1.1, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩
                    invFun := fun z ↦ by
                      have hz := Finset.mem_image.mp z.2
                      exact ⟨⟨z.1, by obtain ⟨a, _, ha⟩ := hz; exact ha ▸ a.2⟩,
                        by obtain ⟨a, haBR, ha⟩ := hz
                           change (⟨z.1, _⟩ : (R : Set V)) ∈ BR
                           convert haBR using 1; exact Subtype.ext ha.symm⟩
                    left_inv := fun z ↦ Subtype.ext (Subtype.ext rfl)
                    right_inv := fun z ↦ Subtype.ext rfl
                    map_rel_iff' := fun {_ _} ↦ Iff.rfl }
                exact isVertexConnected_two_of_iso e hBR2
            obtain ⟨w₁, hw₁L⟩ := hL_ne
            have hw₁_not_BV : w₁ ∉ BV := fun h ↦ by
              obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
              exact (Finset.mem_sdiff.mp z.2).2 (hz ▸ hw₁L)
            have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁L).1).1
            have ⟨hBVcard2, _⟩ := hall_leaf BV cR.1 huBV hcRBV
              ⟨v0.1, Finset.mem_image.mpr ⟨v0, hv0BR, rfl⟩, fun h ↦ hv0cR (Subtype.ext h)⟩
              hBVcl hBVtype ⟨w₁, hw₁u, hw₁_not_BV⟩
            -- Then `v0.1 ∈ L` (degree 1 in `G - u`), contradicting `v0.1 ∈ R`!
            have hBV_eq : BV = {cR.1, v0.1} := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz; by_contra hnot
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                have h3 : ({cR.1, v0.1, z} : Finset V).card ≤ BV.card := Finset.card_le_card
                  (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                      rcases ht with rfl | rfl | rfl
                      · exact hcRBV
                      · exact Finset.mem_image.mpr ⟨v0, hv0BR, rfl⟩
                      · exact hz)
                rw [Finset.card_insert_of_notMem (by simp [show cR.1 ≠ v0.1 from
                    fun h ↦ hv0cR (Subtype.ext h.symm), Ne.symm hnot.1]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]),
                  Finset.card_singleton] at h3
                omega
              · rw [hBVcard2, Finset.card_pair (fun h ↦ hv0cR (Subtype.ext h.symm))]
            have hvc_adj : G.Adj v0.1 cR.1 := by
              rcases hBRtype with ⟨_, w', hw'BR, hw'cR, hadj⟩ | hBR2
              · have hw'BV : w'.1 ∈ BV := Finset.mem_image.mpr ⟨w', hw'BR, rfl⟩
                rw [hBV_eq, Finset.mem_insert, Finset.mem_singleton] at hw'BV
                have hw'eq : w'.1 = v0.1 := hw'BV.resolve_left (fun h ↦ hw'cR (Subtype.ext h))
                rw [← hw'eq]; exact hadj.symm
              · have hlt := (isVertexConnected_iff.mp hBR2).1
                rw [ENat.card_eq_coe_fintype_card,
                  Fintype.card_of_subtype BR (fun _ ↦ by simp)] at hlt
                have hBRcard : BR.card = BV.card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
                have : 2 < BR.card := by exact_mod_cast hlt
                omega
            have hNv0 : (G.neighborFinset v0.1).erase u = {cR.1} := by
              ext z; simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hzu, hv0z⟩
                have hzBV := hBVcl v0.1 (Finset.mem_image.mpr ⟨v0, hv0BR, rfl⟩)
                  (fun h ↦ hv0cR (Subtype.ext h)) z hv0z hzu
                rw [hBV_eq, Finset.mem_insert, Finset.mem_singleton] at hzBV
                exact hzBV.resolve_right hv0z.ne'
              · rintro rfl; exact ⟨fun h ↦ huBV (h ▸ hcRBV), hvc_adj⟩
            exact (Finset.mem_sdiff.mp v0.2).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp v0.2).1, by rw [hNv0, Finset.card_singleton]⟩)
          obtain ⟨v, hvBR, hvcR, w, hwL, hvw⟩ := hex_leaf
          -- `v ∈ BR \ {cR}` is not a cut-vertex of `G.induce R`!
          have hv_nc : ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Preconnected := by
            suffices ∀ a : ({v}ᶜ : Set (R : Set V)),
                ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Reachable
                  a ⟨cR, hvcR.symm⟩ by
              intro a b; exact (this a).trans (this b).symm
            intro a
            by_cases haBR : a.1 ∈ BR
            · rcases hBRtype with ⟨hc2, _, _, _, _⟩ | hBR2
              · have hBR_eq : BR = {cR, v} := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro z hz; by_contra hnot
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                    have h3 : ({cR, v, z} : Finset (R : Set V)).card ≤ BR.card :=
                      Finset.card_le_card (by intro t ht; simp only [Finset.mem_insert,
                        Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption)
                    rw [Finset.card_insert_of_notMem (by simp [hvcR.symm, Ne.symm hnot.1]),
                      Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]),
                      Finset.card_singleton] at h3
                    omega
                  · rw [hc2, Finset.card_pair hvcR.symm]
                rw [hBR_eq, Finset.mem_insert, Finset.mem_singleton] at haBR
                have : a = ⟨cR, hvcR.symm⟩ := Subtype.ext (haBR.resolve_right a.2)
                rw [this]
              · have hpre := (isVertexConnected_iff.mp hBR2).2
                  (s := {(⟨v, hvBR⟩ : (BR : Set (R : Set V)))})
                  (by rw [Set.encard_singleton]; decide)
                obtain ⟨p⟩ := hpre ⟨⟨a.1, haBR⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
                  ⟨⟨cR, hcR_BR⟩, fun h ↦ hvcR (congrArg Subtype.val h).symm⟩
                let vBR : (BR : Set (R : Set V)) := ⟨v, hvBR⟩
                suffices ∀ {p1 p2 : ({vBR}ᶜ : Set (BR : Set (R : Set V)))}
                    (q : (((G.induce (R : Set V)).induce (BR : Set (R : Set V))).induce _).Walk
                      p1 p2),
                    ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Reachable
                      ⟨p1.1.1, fun h ↦ p1.2 (Subtype.ext h)⟩
                      ⟨p2.1.1, fun h ↦ p2.2 (Subtype.ext h)⟩ from
                  this p
                intro p1 p2 q
                induction q with
                | nil => exact Reachable.refl _
                | @cons p1 p3 p2 hp _ ih =>
                  have hadj : ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Adj
                      ⟨p1.1.1, fun h ↦ p1.2 (Subtype.ext h)⟩
                      ⟨p3.1.1, fun h ↦ p3.2 (Subtype.ext h)⟩ := hp
                  exact (Adj.reachable hadj).trans ih
            · obtain ⟨p⟩ := hR_conn a.1 cR
              suffices ∀ {p1 p2 : (R : Set V)} (q : (G.induce (R : Set V)).Walk p1 p2)
                  (_ : p2 = cR) (hp1BR : p1 ∉ BR),
                  ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Reachable
                    ⟨p1, fun h ↦ hp1BR (h ▸ hvBR)⟩ ⟨cR, hvcR.symm⟩ from
                this p rfl haBR
              intro p1 p2 q
              induction q with
              | nil => intro hEq hnot; exact (hnot (hEq ▸ hcR_BR)).elim
              | @cons p1 p3 p2 hp13 _ ih =>
                intro hEq hp1BR
                by_cases hp3BR : p3 ∈ BR
                · have hp3cR : p3 = cR := by
                    by_contra hne; exact hp1BR (hBRcl p3 hp3BR hne p1 hp13.symm)
                  subst hp3cR
                  have hadj : ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Adj
                      ⟨p1, fun h ↦ hp1BR (h ▸ hvBR)⟩ ⟨p3, hvcR.symm⟩ := hp13
                  exact Adj.reachable hadj
                · have hadj : ((G.induce (R : Set V)).induce ({v}ᶜ : Set (R : Set V))).Adj
                      ⟨p1, fun h ↦ hp1BR (h ▸ hvBR)⟩ ⟨p3, fun h ↦ hp3BR (h ▸ hvBR)⟩ := hp13
                  exact (Adj.reachable hadj).trans (ih hEq hp3BR)
          exact ⟨v, hBRinK v hvBR hvcR, hv_nc, w, hwL, hvw⟩
        let K₁ : Finset (R : Set V) := Finset.univ.filter fun z ↦
          ∃ (hzc : z ≠ c₀), ((G.induce (R : Set V)).induce ({c₀}ᶜ : Set (R : Set V))).Reachable
            a0 ⟨z, hzc⟩
        let K₂ : Finset (R : Set V) := (Finset.univ.erase c₀) \ K₁
        have hK₁_ne : K₁.Nonempty := ⟨a0.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, a0.2, Reachable.refl _⟩⟩
        have hK₂_ne : K₂.Nonempty := ⟨b0.1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨b0.2, Finset.mem_univ _⟩, fun h ↦ by
            obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2; exact hab0 hr⟩⟩
        have hK₁_cl : ∀ p ∈ K₁, ∀ q : (R : Set V),
            (G.induce (R : Set V)).Adj p q → q ≠ c₀ → q ∈ K₁ := by
          intro p hp q hpq hqc
          obtain ⟨hpc, hrp⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqc,
            hrp.trans (Adj.reachable (show ((G.induce (R : Set V)).induce _).Adj _ _ from hpq))⟩
        have hK₂_cl : ∀ p ∈ K₂, ∀ q : (R : Set V),
            (G.induce (R : Set V)).Adj p q → q ≠ c₀ → q ∈ K₂ := by
          intro p hp q hpq hqc
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqc, Finset.mem_univ _⟩, fun hqK₁ ↦ ?_⟩
          exact (Finset.mem_sdiff.mp hp).2 (hK₁_cl q hqK₁ p hpq.symm
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).1)
        obtain ⟨v, hvK₁, hv_nc, w₁, hw₁L, hvw₁⟩ :=
          hex_in_comp K₁ hK₁_ne (fun h ↦ (Finset.mem_filter.mp h).2.1 rfl) hK₁_cl
        obtain ⟨v₂, hv₂K₂, _, w', hw'L, hv₂w'⟩ :=
          hex_in_comp K₂ hK₂_ne
            (fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl) hK₂_cl
        have hvv₂ : v ≠ v₂ := fun h ↦ (Finset.mem_sdiff.mp hv₂K₂).2 (h ▸ hvK₁)
        have hnv_w' : ¬ G.Adj v.1 w' := fun hvw' ↦ by
          obtain ⟨c, _, hc_eq, _, _, _, _⟩ := hL_props w' hw'L
          have h1 : v.1 ∈ (G.neighborFinset w').erase u := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp v.2).1).1,
              (G.mem_neighborFinset w' v.1).mpr hvw'.symm⟩
          have h2' : v₂.1 ∈ (G.neighborFinset w').erase u := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp v₂.2).1).1,
              (G.mem_neighborFinset w' v₂.1).mpr hv₂w'.symm⟩
          rw [hc_eq, Finset.mem_singleton] at h1 h2'
          exact hvv₂ (Subtype.ext (h1.trans h2'.symm))
        exact ⟨v.1, v.2, hv_nc, ⟨w₁, hw₁L, hvw₁⟩, ⟨w', hw'L, hnv_w'⟩⟩
  obtain ⟨v, hvR, hv_nc, ⟨w₁, hw₁L, hvw₁⟩, ⟨w', hw'L, hnvw'⟩⟩ := hex_v
  have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvR).1).1
  obtain ⟨cv₁, _, hcv₁_eq, _, huw₁, hucv₁, _⟩ := hL_props w₁ hw₁L
  have hcv₁_eq_v : cv₁ = v := by
    have hm : v ∈ (G.neighborFinset w₁).erase u :=
      Finset.mem_erase.mpr ⟨hvu, (G.mem_neighborFinset w₁ v).mpr hvw₁.symm⟩
    rw [hcv₁_eq, Finset.mem_singleton] at hm; exact hm.symm
  have huv : G.Adj u v := hcv₁_eq_v ▸ hucv₁
  obtain ⟨_, _, _, _, huw', _, _⟩ := hL_props w' hw'L
  let Lv : Finset V := L.filter fun w ↦ G.Adj v w
  have hw₁Lv : w₁ ∈ Lv := Finset.mem_filter.mpr ⟨hw₁L, hvw₁⟩
  -- For every `w ∈ Lv`, `N_G(w) = {u, v}`.
  have hLv_nbrs : ∀ w ∈ Lv, ∀ a : V, G.Adj w a → a = u ∨ a = v := by
    intro w hw a hwa
    obtain ⟨hwL, hvw⟩ := Finset.mem_filter.mp hw
    obtain ⟨c, _, hc_eq, _, _, _, _⟩ := hL_props w hwL
    have hvc : v = c := by
      have hm : v ∈ (G.neighborFinset w).erase u :=
        Finset.mem_erase.mpr ⟨hvu, (G.mem_neighborFinset w v).mpr hvw.symm⟩
      rw [hc_eq, Finset.mem_singleton] at hm; exact hm
    by_cases hau : a = u
    · exact Or.inl hau
    · have hm : a ∈ (G.neighborFinset w).erase u :=
        Finset.mem_erase.mpr ⟨hau, (G.mem_neighborFinset w a).mpr hwa⟩
      rw [hc_eq, Finset.mem_singleton] at hm
      exact Or.inr (hm.trans hvc.symm)
  -- `G - ({u, v} ∪ Lv)` is connected!
  let S : Finset V := (Finset.univ.erase u) \ Lv
  have hvS : v ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩,
      fun h ↦ (Finset.mem_sdiff.mp hvR).2 (Finset.mem_filter.mp h).1⟩
  have hR_sub_S : R ⊆ S := fun a ha ↦ Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp ha).1, fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp h).1⟩
  have hSv_conn : ((G.induce (S : Set V)).induce
      ({(⟨v, hvS⟩ : (S : Set V))}ᶜ : Set (S : Set V))).Preconnected := by
    -- Pick a basepoint `r₀ ∈ R \ {v}` (since `2 ≤ R.card`); every vertex of `S \ {v}` reaches `r₀`.
    have hpos : 0 < (R.erase v).card := by rw [Finset.card_erase_of_mem hvR]; omega
    obtain ⟨r₀, hr₀_er⟩ := Finset.card_pos.mp hpos
    obtain ⟨hr₀v, hr₀R⟩ := Finset.mem_erase.mp hr₀_er
    suffices ∀ a : ({(⟨v, hvS⟩ : (S : Set V))}ᶜ : Set (S : Set V)),
        ((G.induce (S : Set V)).induce ({(⟨v, hvS⟩ : (S : Set V))}ᶜ : Set (S : Set V))).Reachable
          a ⟨⟨r₀, hR_sub_S hr₀R⟩, fun h ↦ hr₀v (congrArg Subtype.val h)⟩ by
      intro a b; exact (this a).trans (this b).symm
    intro a
    have hR_to_r0 : ∀ (r : V) (hrR : r ∈ R) (hrv : r ≠ v),
        ((G.induce (S : Set V)).induce ({(⟨v, hvS⟩ : (S : Set V))}ᶜ : Set (S : Set V))).Reachable
          ⟨⟨r, hR_sub_S hrR⟩, fun h ↦ hrv (congrArg Subtype.val h)⟩
          ⟨⟨r₀, hR_sub_S hr₀R⟩, fun h ↦ hr₀v (congrArg Subtype.val h)⟩ := by
      intro r hrR hrv
      obtain ⟨p⟩ := hv_nc ⟨⟨r, hrR⟩, fun h ↦ hrv (congrArg Subtype.val h)⟩
        ⟨⟨r₀, hr₀R⟩, fun h ↦ hr₀v (congrArg Subtype.val h)⟩
      suffices ∀ {p1 p2 : ({(⟨v, hvR⟩ : (R : Set V))}ᶜ : Set (R : Set V))}
          (q : ((G.induce (R : Set V)).induce _).Walk p1 p2),
          ((G.induce (S : Set V)).induce ({(⟨v, hvS⟩ : (S : Set V))}ᶜ : Set (S : Set V))).Reachable
            ⟨⟨p1.1.1, hR_sub_S p1.1.2⟩, fun h ↦ by
              have h1 := Set.mem_singleton_iff.mp h
              have h2 : p1.1.1 = v := congrArg Subtype.val h1
              exact p1.2 (Subtype.ext h2)⟩
            ⟨⟨p2.1.1, hR_sub_S p2.1.2⟩, fun h ↦ by
              have h1 := Set.mem_singleton_iff.mp h
              have h2 : p2.1.1 = v := congrArg Subtype.val h1
              exact p2.2 (Subtype.ext h2)⟩ from
        this p
      intro p1 p2 q
      induction q with
      | nil => exact Reachable.refl _
      | @cons p1 p3 p2 hp _ ih =>
        exact (Adj.reachable (show ((G.induce (S : Set V)).induce _).Adj _ _ from hp)).trans ih
    by_cases haR : a.1.1 ∈ R
    · exact hR_to_r0 a.1.1 haR (fun h ↦ a.2 (Subtype.ext h))
    · have haL : a.1.1 ∈ L := by
        by_contra hnotL
        exact haR (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp a.1.2).1, hnotL⟩)
      obtain ⟨c, hcR, _, hac, _, _, _⟩ := hL_props a.1.1 haL
      have hcv : c ≠ v := fun h ↦ (Finset.mem_sdiff.mp a.1.2).2
        (Finset.mem_filter.mpr ⟨haL, h ▸ hac.symm⟩)
      exact (Adj.reachable (show ((G.induce (S : Set V)).induce _).Adj
        a ⟨⟨c, hR_sub_S hcR⟩, fun h ↦ hcv (congrArg Subtype.val h)⟩ from hac)).trans
        (hR_to_r0 c hcR hcv)
  -- Step 1: `v` must be feasible (`v ∈ F`), otherwise `G - uv` is `2`-connected → contradiction!
  have hvF : v ∈ F := by
    by_contra hv_not_F
    let G' := G.deleteEdges {s(u, v)}
    have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
    have hG'2 : G'.IsVertexConnected 2 := by
      -- For every vertex `c ∈ V`, `G' - c` is connected!
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < Fintype.card V),
        fun s hs a b ↦ ?_⟩
      by_cases hemp : s = ∅
      · subst hemp
        -- `G'` is connected since `u — w₁ — v` replaces edge `u v`!
        obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 (s := ∅) (by simp) a b
        suffices ∀ {p1 p2 : (∅ᶜ : Set V)} (q : (G.induce (∅ : Set V)ᶜ).Walk p1 p2),
            (G'.induce (∅ : Set V)ᶜ).Reachable p1 p2 from this p
        intro p1 p2 q
        induction q with
        | nil => exact Reachable.refl _
        | @cons p1 p3 p2 hp _ ih =>
          by_cases hEq : s(p1.1, p3.1) = s(u, v)
          · have h13 : (G'.induce (∅ : Set V)ᶜ).Reachable p1 p3 := by
              rcases Sym2.eq_iff.mp hEq with ⟨h1, h3⟩ | ⟨h1, h3⟩
              · exact (Adj.reachable (show (G'.induce _).Adj p1 ⟨w₁, by simp⟩ from
                  SimpleGraph.deleteEdges_adj.mpr
                    ⟨h1 ▸ huw₁, by simp [h1, hvw₁.ne', huv.ne]⟩)).trans
                  (Adj.reachable (show (G'.induce _).Adj ⟨w₁, by simp⟩ p3 from
                    SimpleGraph.deleteEdges_adj.mpr
                      ⟨h3 ▸ hvw₁.symm, by simp [h3, huw₁.ne', huv.ne']⟩))
              · exact (Adj.reachable (show (G'.induce _).Adj p1 ⟨w₁, by simp⟩ from
                  SimpleGraph.deleteEdges_adj.mpr
                    ⟨h1 ▸ hvw₁, by simp [h1, huw₁.ne', huv.ne']⟩)).trans
                  (Adj.reachable (show (G'.induce _).Adj ⟨w₁, by simp⟩ p3 from
                    SimpleGraph.deleteEdges_adj.mpr
                      ⟨h3 ▸ huw₁.symm, by simp [h3, hvw₁.ne', huv.ne]⟩))
            exact h13.trans ih
          · exact (Adj.reachable (show (G'.induce _).Adj p1 p3 from
              SimpleGraph.deleteEdges_adj.mpr ⟨hp, hEq⟩)).trans ih
      · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hs_eq : s = {c} := by
          ext z; simp only [Set.mem_singleton_iff]
          constructor
          · intro hz; by_contra hne
            have hle' : ({c, z} : Set V).encard ≤ s.encard :=
              Set.encard_le_encard (Set.pair_subset hc hz)
            rw [Set.encard_pair (Ne.symm hne)] at hle'; exact not_lt_of_ge hle' hs
          · rintro rfl; exact hc
        subst hs_eq
        by_cases hcw₁ : c = w₁
        · -- `c = w₁`: `S` is connected in `G' - w₁` (contains `v` and `w'`), `u` is adj to `w'`,
          -- and every `w ∈ Lv \ {w₁}` is adj to `v`!
          subst c
          have hw'S : w' ∈ S := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hw'L).1, fun h ↦ hnvw' (Finset.mem_filter.mp h).2⟩
          have hw'v : w' ≠ v := fun h ↦ (Finset.mem_sdiff.mp hvR).2 (h ▸ hw'L)
          have hS_conn : (G.induce (S : Set V)).Preconnected := by
            -- `v` has a neighbor in `R \ {v}`, and `S \ {v}` is connected (`hSv_conn`).
            have hpos : 0 < (R.erase v).card := by rw [Finset.card_erase_of_mem hvR]; omega
            obtain ⟨r₀, hr₀_er⟩ := Finset.card_pos.mp hpos
            obtain ⟨hr₀v, hr₀R⟩ := Finset.mem_erase.mp hr₀_er
            obtain ⟨p⟩ := hR_conn ⟨v, hvR⟩ ⟨r₀, hr₀R⟩
            cases p with
            | nil => exact (hr₀v rfl).elim
            | @cons _ r₁ _ hvr₁ _ =>
              have hto : ∀ t : (S : Set V),
                  (G.induce (S : Set V)).Reachable t ⟨r₁.1, hR_sub_S r₁.2⟩ := fun t ↦ by
                by_cases htv : t.1 = v
                · have : t = ⟨v, hvS⟩ := Subtype.ext htv; rw [this]
                  exact Adj.reachable hvr₁
                · obtain ⟨q⟩ := hSv_conn ⟨t, fun h ↦ htv (congrArg Subtype.val h)⟩
                    ⟨⟨r₁.1, hR_sub_S r₁.2⟩, fun h ↦ by
                      have h1 := Set.mem_singleton_iff.mp h
                      have h2 : r₁.1 = v := congrArg Subtype.val h1
                      exact hvr₁.ne' (Subtype.ext h2)⟩
                  exact ⟨q.map (Embedding.induce _).toHom⟩
              intro t1 t2; exact (hto t1).trans (hto t2).symm
          have hto_v : ∀ t : ({w₁}ᶜ : Set V),
              (G'.induce ({w₁}ᶜ : Set V)).Reachable t ⟨v, hvw₁.ne⟩ := fun t ↦ by
            have hS_lift : ∀ (z : V) (hzS : z ∈ S),
                (G'.induce ({w₁}ᶜ : Set V)).Reachable
                  ⟨z, fun h ↦ (Finset.mem_sdiff.mp hzS).2 (h ▸ hw₁Lv)⟩ ⟨v, hvw₁.ne⟩ := by
              intro z hzS
              obtain ⟨q⟩ := hS_conn ⟨z, hzS⟩ ⟨v, hvS⟩
              suffices ∀ {p1 p2 : (S : Set V)} (q' : (G.induce (S : Set V)).Walk p1 p2),
                  (G'.induce ({w₁}ᶜ : Set V)).Reachable
                    ⟨p1.1, fun h ↦ (Finset.mem_sdiff.mp p1.2).2 (h ▸ hw₁Lv)⟩
                    ⟨p2.1, fun h ↦ (Finset.mem_sdiff.mp p2.2).2 (h ▸ hw₁Lv)⟩ from this q
              intro p1 p2 q'
              induction q' with
              | nil => exact Reachable.refl _
              | @cons p1 p3 p2 hp _ ih =>
                have hp1u : p1.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp p1.2).1).1
                have hp3u : p3.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp p3.2).1).1
                have hadj : (G'.induce ({w₁}ᶜ : Set V)).Adj
                    ⟨p1.1, fun h ↦ (Finset.mem_sdiff.mp p1.2).2 (h ▸ hw₁Lv)⟩
                    ⟨p3.1, fun h ↦ (Finset.mem_sdiff.mp p3.2).2 (h ▸ hw₁Lv)⟩ :=
                  SimpleGraph.deleteEdges_adj.mpr ⟨hp, by simp [hp1u, hp3u]⟩
                exact (Adj.reachable hadj).trans ih
            by_cases htu : t.1 = u
            · have : t = ⟨u, huw₁.ne⟩ := Subtype.ext htu; rw [this]
              exact (Adj.reachable (show (G'.induce ({w₁}ᶜ : Set V)).Adj
                ⟨u, huw₁.ne⟩ ⟨w', fun h ↦ hnvw' (h ▸ hvw₁)⟩ from
                  SimpleGraph.deleteEdges_adj.mpr ⟨huw',
                    by simp [hw'v, huv.ne]⟩)).trans
                (hS_lift w' hw'S)
            · by_cases htLv : t.1 ∈ Lv
              · have hvt : G.Adj v t.1 := (Finset.mem_filter.mp htLv).2
                exact Adj.reachable (show (G'.induce ({w₁}ᶜ : Set V)).Adj t ⟨v, hvw₁.ne⟩ from
                  SimpleGraph.deleteEdges_adj.mpr ⟨hvt.symm, by simp [htu, hvu]⟩)
              · exact hS_lift t.1 (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩, htLv⟩)
          exact (hto_v a).trans (hto_v b).symm
        · -- `c ≠ w₁`: `u — w₁ — v` is available in `G' - c`!
          obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 (s := {c})
            (by rw [Set.encard_singleton]; decide) a b
          suffices ∀ {p1 p2 : ({c}ᶜ : Set V)} (q : (G.induce ({c}ᶜ : Set V)).Walk p1 p2),
              (G'.induce ({c}ᶜ : Set V)).Reachable p1 p2 from this p
          intro p1 p2 q
          induction q with
          | nil => exact Reachable.refl _
          | @cons p1 p3 p2 hp _ ih =>
            by_cases hEq : s(p1.1, p3.1) = s(u, v)
            · have h13 : (G'.induce ({c}ᶜ : Set V)).Reachable p1 p3 := by
                rcases Sym2.eq_iff.mp hEq with ⟨h1, h3⟩ | ⟨h1, h3⟩
                · exact (Adj.reachable
                    (show (G'.induce ({c}ᶜ : Set V)).Adj p1 ⟨w₁, Ne.symm hcw₁⟩ from
                      SimpleGraph.deleteEdges_adj.mpr
                        ⟨by change G.Adj p1.1 w₁; rw [h1]; exact huw₁,
                          by simp [h1, hvw₁.ne', huv.ne]⟩)).trans
                    (Adj.reachable (show (G'.induce ({c}ᶜ : Set V)).Adj ⟨w₁, Ne.symm hcw₁⟩ p3 from
                      SimpleGraph.deleteEdges_adj.mpr
                        ⟨by change G.Adj w₁ p3.1; rw [h3]; exact hvw₁.symm,
                          by simp [h3, huw₁.ne', huv.ne']⟩))
                · exact (Adj.reachable
                    (show (G'.induce ({c}ᶜ : Set V)).Adj p1 ⟨w₁, Ne.symm hcw₁⟩ from
                      SimpleGraph.deleteEdges_adj.mpr
                        ⟨by change G.Adj p1.1 w₁; rw [h1]; exact hvw₁,
                          by simp [h1, huw₁.ne', huv.ne']⟩)).trans
                    (Adj.reachable (show (G'.induce ({c}ᶜ : Set V)).Adj ⟨w₁, Ne.symm hcw₁⟩ p3 from
                      SimpleGraph.deleteEdges_adj.mpr
                        ⟨by change G.Adj w₁ p3.1; rw [h3]; exact huw₁.symm,
                          by simp [h3, hvw₁.ne', huv.ne]⟩))
              exact h13.trans ih
            · exact (Adj.reachable (show (G'.induce ({c}ᶜ : Set V)).Adj p1 p3 from
                SimpleGraph.deleteEdges_adj.mpr ⟨hp, hEq⟩)).trans ih
    have hE_lt : (G'.edgeFinset.erase s(x, y)).card < (G.edgeFinset.erase s(x, y)).card := by
      have huv_ne_xy : s(u, v) ≠ s(x, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hux h1
        · exact huy h1
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩)
      · rw [Finset.mem_erase, G'.mem_edgeFinset] at he
        rw [Finset.mem_erase, G.mem_edgeFinset]
        exact ⟨he.1, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he.2⟩
      · have hm : s(u, v) ∈ G.edgeFinset.erase s(x, y) :=
          Finset.mem_erase.mpr ⟨huv_ne_xy, G.mem_edgeFinset.mpr huv⟩
        rw [← hEq, Finset.mem_erase, G'.mem_edgeFinset] at hm
        have h1 : G'.Adj u v := hm.2
        rw [SimpleGraph.deleteEdges_adj] at h1
        exact h1.2 (Set.mem_singleton _)
    have hF_sub : F ⊆ Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G'.degree a := by
      intro a ha
      obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp ha).2
      have hau : a ≠ u := fun h ↦ by subst h; omega
      have hav : a ≠ v := fun h ↦ hv_not_F (h ▸ ha)
      have hdeg_eq : G'.degree a = G.degree a := by
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        congr 1; ext t
        simp only [G'.mem_neighborFinset, G.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
        rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hau rfl
        · exact hav rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hax, hay, hdeg_eq ▸ hda⟩
    have hF'_le : Fintype.card V - 1 ≤
        2 * (Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G'.degree a).card := by
      have := Finset.card_le_card hF_sub
      change Fintype.card V - 1 ≤ 2 * F.card at hF
      omega
    obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hE_lt)))
    exact hno ⟨P'.map (Hom.ofLE hG'_le), hP'p.map Function.injective_id,
      by rw [Walk.length_map]; exact hP'l⟩
  obtain ⟨hvx, hvy, hdv⟩ := (Finset.mem_filter.mp hvF).2
  -- Every `w ∈ Lv` avoids `{x, y}` (since `G.Adj x y` and `N_G(w) = {u, v}` with `u, v ∉ {x, y}`).
  have hxS : x ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨hux.symm, Finset.mem_univ _⟩, fun hxLv ↦
      (hLv_nbrs x hxLv y hxy_adj).elim (fun h ↦ huy h.symm) (fun h ↦ hvy h.symm)⟩
  have hyS : y ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨huy.symm, Finset.mem_univ _⟩, fun hyLv ↦
      (hLv_nbrs y hyLv x hxy_adj.symm).elim (fun h ↦ hux h.symm) (fun h ↦ hvx h.symm)⟩
  -- Step 2: Kelmans graph `G' := kelmansGraph G u v` and `G'[S]`.
  let G' := kelmansGraph G u v
  have hnot_xy : ¬ (u = x ∧ v = y ∨ u = y ∧ v = x) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hux h
    · exact huy h
  -- `G'.induce S` is `2`-connected by Lemma 3.2(ii)!
  have hG'S_2 : (G'.induce (S : Set V)).IsVertexConnected 2 := by
    have hS3 : 3 ≤ Fintype.card (S : Set V) := by
      rw [Fintype.card_of_subtype S (fun _ ↦ by simp)]
      have hsub : ({x, y, v} : Finset V) ⊆ S := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hxS
        · exact hyS
        · exact hvS
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxy, hvx.symm]),
        Finset.card_insert_of_notMem (by simp [hvy.symm]), Finset.card_singleton] at h1
      omega
    have hS_conn : (G.induce (S : Set V)).Preconnected := by
      have hpos : 0 < (R.erase v).card := by rw [Finset.card_erase_of_mem hvR]; omega
      obtain ⟨r₀, hr₀_er⟩ := Finset.card_pos.mp hpos
      obtain ⟨hr₀v, hr₀R⟩ := Finset.mem_erase.mp hr₀_er
      obtain ⟨p⟩ := hR_conn ⟨v, hvR⟩ ⟨r₀, hr₀R⟩
      cases p with
      | nil => exact (hr₀v rfl).elim
      | @cons _ r₁ _ hvr₁ _ =>
        have hto : ∀ t : (S : Set V),
            (G.induce (S : Set V)).Reachable t ⟨r₁.1, hR_sub_S r₁.2⟩ := fun t ↦ by
          by_cases htv : t.1 = v
          · have : t = ⟨v, hvS⟩ := Subtype.ext htv; rw [this]
            exact Adj.reachable hvr₁
          · obtain ⟨q⟩ := hSv_conn ⟨t, fun h ↦ htv (congrArg Subtype.val h)⟩
              ⟨⟨r₁.1, hR_sub_S r₁.2⟩, fun h ↦ by
                have h1 := Set.mem_singleton_iff.mp h
                have h2 : r₁.1 = v := congrArg Subtype.val h1
                exact hvr₁.ne' (Subtype.ext h2)⟩
            exact ⟨q.map (Embedding.induce _).toHom⟩
        intro t1 t2; exact (hto t1).trans (hto t2).symm
    have hle : G.induce (S : Set V) ≤ G'.induce (S : Set V) := by
      intro a b hab
      change G'.Adj a.1 b.1
      change G.Adj a.1 b.1 at hab
      have hau : a.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp a.2).1).1
      have hbu : b.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp b.2).1).1
      by_cases hav : a.1 = v
      · rw [hav] at hab ⊢
        exact (kelmansGraph_adj_v_iff huv.ne hbu hab.ne').mpr (Or.inl hab)
      · by_cases hbv : b.1 = v
        · rw [hbv] at hab ⊢
          exact ((kelmansGraph_adj_v_iff huv.ne hau hav).mpr (Or.inl hab.symm)).symm
        · exact (kelmansGraph_adj_other_iff hau hav hbu hbv).mpr hab
    refine isVertexConnected_two_of_adj_components hS3 hS_conn hle hSv_conn ?_
    intro c' t hc'v htc'
    by_cases hr : ((G.induce (S : Set V)).induce ({c'}ᶜ : Set (S : Set V))).Reachable
        ⟨t, htc'⟩ ⟨⟨v, hvS⟩, hc'v.symm⟩
    · exact Or.inl hr
    · right
      let K : Finset V := Finset.univ.filter fun a ↦
        ∃ (haS : a ∈ S) (hac' : (⟨a, haS⟩ : (S : Set V)) ≠ c'),
          ((G.induce (S : Set V)).induce ({c'}ᶜ : Set (S : Set V))).Reachable
            ⟨t, htc'⟩ ⟨⟨a, haS⟩, hac'⟩
      have hK_ne : K.Nonempty := ⟨t.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, t.2, htc', Reachable.refl _⟩⟩
      have huK : u ∉ K := fun h ↦ by
        obtain ⟨haS, _, _⟩ := (Finset.mem_filter.mp h).2
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp haS).1).1 rfl
      have hc'K : c'.1 ∉ K := fun h ↦ by
        obtain ⟨_, hac', _⟩ := (Finset.mem_filter.mp h).2; exact hac' (Subtype.ext rfl)
      have hvK : v ∉ K := fun h ↦ by
        obtain ⟨_, _, hrv⟩ := (Finset.mem_filter.mp h).2; exact hr hrv
      have hK_cl : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c'.1 → b ∈ K := by
        intro a ha b hab hbu hbc'
        obtain ⟨haS, hac', hra⟩ := (Finset.mem_filter.mp ha).2
        have hbS : b ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbu, Finset.mem_univ _⟩,
          fun hbLv ↦ (hLv_nbrs b hbLv a hab.symm).elim
            (fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp haS).1).1 h)
            (fun h ↦ hvK (h ▸ ha))⟩
        have hbc'S : (⟨b, hbS⟩ : (S : Set V)) ≠ c' := fun h ↦ hbc' (congrArg Subtype.val h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS, hbc'S,
          hra.trans (Adj.reachable (show ((G.induce (S : Set V)).induce _).Adj _ _ from hab))⟩
      have hc'u : c'.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp c'.2).1).1
      obtain ⟨BK, cK, huBK, hcKBK, _, hBK2, hBK_inK, hBK_cl, _⟩ :=
        exists_end_block_of_erase_component h2 hc'u hK_ne huK hc'K hK_cl
      obtain ⟨q, hqBK, hqcK, huq⟩ := exists_adj_inner_of_end_block_erase h2 huBK hcKBK hBK2 hBK_cl
      have hqK : q ∈ K := hBK_inK q hqBK hqcK
      obtain ⟨hqS, hqc', hrq⟩ := (Finset.mem_filter.mp hqK).2
      have hqv : q ≠ v := fun h ↦ hvK (h ▸ hqK)
      exact ⟨⟨q, hqS⟩, hqc', hrq,
        (kelmansGraph_adj_v_iff huv.ne huq.ne' hqv).mpr (Or.inr huq)⟩
  -- Split on whether `u, v` have a common neighbor `a ∈ S \ {v}`!
  by_cases hex_common : ∃ a ∈ S, a ≠ v ∧ G.Adj u a ∧ G.Adj v a
  · -- `G'` is `2`-connected with strictly larger `∑ deg^2`!
    obtain ⟨a₀, ha₀S, ha₀v, hua₀, hva₀⟩ := hex_common
    have hG'2 : G'.IsVertexConnected 2 := by
      -- First `G'.induce (insert u S)` is `2`-connected (since `G'.induce S` is `2`-connected and
      -- `u` has 2 neighbors `v, a₀` in `S`), then each `w ∈ Lv` has 2 neighbors `{u, v}`!
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < Fintype.card V),
        fun s hs p1 p2 ↦ ?_⟩
      -- Helper: any vertex `z ∉ s` can reach some vertex in `S \ s` in `G' - s`, and `S \ s`
      -- is connected in `G' - s` (since `G'.induce S` is `2`-connected and `|s| ≤ 1`).
      have hS_reach : ∀ (z1 z2 : (sᶜ : Set V)), z1.1 ∈ S → z2.1 ∈ S →
          (G'.induce sᶜ).Reachable z1 z2 := by
        intro z1 z2 hz1S hz2S
        let sS : Set (S : Set V) := {w : (S : Set V) | w.1 ∈ s}
        have hsS : sS.encard < 2 := by
          have hle : sS.encard ≤ s.encard := by
            have := Subtype.val_injective.encard_image sS
            rw [← this]; exact Set.encard_le_encard (fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hw)
          exact lt_of_le_of_lt hle hs
        obtain ⟨p⟩ := (isVertexConnected_iff.mp hG'S_2).2 hsS
          ⟨⟨z1.1, hz1S⟩, z1.2⟩ ⟨⟨z2.1, hz2S⟩, z2.2⟩
        suffices ∀ {q1 q2 : (sSᶜ : Set (S : Set V))}
            (r : ((G'.induce (S : Set V)).induce sSᶜ).Walk q1 q2),
            (G'.induce sᶜ).Reachable ⟨q1.1.1, q1.2⟩ ⟨q2.1.1, q2.2⟩ from this p
        intro q1 q2 r
        induction r with
        | nil => exact Reachable.refl _
        | @cons q1 q3 q2 hp _ ih =>
          have hadj : (G'.induce sᶜ).Adj ⟨q1.1.1, q1.2⟩ ⟨q3.1.1, q3.2⟩ := hp
          exact (Adj.reachable hadj).trans ih
      have hto_S : ∀ z : (sᶜ : Set V), ∃ z' : (sᶜ : Set V), z'.1 ∈ S ∧
          (G'.induce sᶜ).Reachable z z' := by
        intro z
        by_cases hzS : z.1 ∈ S
        · exact ⟨z, hzS, Reachable.refl _⟩
        · have huv' : G'.Adj u v := kelmansGraph_adj_uv huv
          have hua₀' : G'.Adj u a₀ :=
            (kelmansGraph_adj_u_iff huv.ne hua₀.ne' ha₀v).mpr ⟨hua₀, hva₀⟩
          by_cases hzu : z.1 = u
          · have h1 : v ∉ s ∨ a₀ ∉ s := by
              by_contra hboth; push Not at hboth
              have hle' : ({v, a₀} : Set V).encard ≤ s.encard :=
                Set.encard_le_encard (Set.pair_subset hboth.1 hboth.2)
              rw [Set.encard_pair ha₀v.symm] at hle'; exact not_lt_of_ge hle' hs
            rcases h1 with hv_ns | ha₀_ns
            · exact ⟨⟨v, hv_ns⟩, hvS, Adj.reachable (by
                change G'.Adj z.1 v; rw [hzu]; exact huv')⟩
            · exact ⟨⟨a₀, ha₀_ns⟩, ha₀S, Adj.reachable (by
                change G'.Adj z.1 a₀; rw [hzu]; exact hua₀')⟩
          · have hzLv : z.1 ∈ Lv := by
              by_contra hnotLv
              exact hzS (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩, hnotLv⟩)
            have hzv' : G'.Adj z.1 v := by
              have h1 := (Finset.mem_filter.mp hzLv).2
              exact ((kelmansGraph_adj_v_iff huv.ne hzu h1.ne').mpr (Or.inl h1)).symm
            have hzu' : G'.Adj z.1 u := by
              have h1 := (Finset.mem_filter.mp hzLv).2
              obtain ⟨_, _, _, _, huz, _, _⟩ := hL_props z.1 (Finset.mem_filter.mp hzLv).1
              exact ((kelmansGraph_adj_u_iff huv.ne hzu h1.ne').mpr ⟨huz, h1⟩).symm
            by_cases hv_ns : v ∉ s
            · exact ⟨⟨v, hv_ns⟩, hvS,
                Adj.reachable (show (G'.induce sᶜ).Adj z ⟨v, hv_ns⟩ from hzv')⟩
            · push Not at hv_ns
              have hu_ns : u ∉ s := fun hu_s ↦ by
                have hle' : ({u, v} : Set V).encard ≤ s.encard :=
                  Set.encard_le_encard (Set.pair_subset hu_s hv_ns)
                rw [Set.encard_pair huv.ne] at hle'; exact not_lt_of_ge hle' hs
              have ha₀_ns : a₀ ∉ s := fun ha₀_s ↦ by
                have hle' : ({a₀, v} : Set V).encard ≤ s.encard :=
                  Set.encard_le_encard (Set.pair_subset ha₀_s hv_ns)
                rw [Set.encard_pair ha₀v] at hle'; exact not_lt_of_ge hle' hs
              exact ⟨⟨a₀, ha₀_ns⟩, ha₀S,
                (Adj.reachable (show (G'.induce sᶜ).Adj z ⟨u, hu_ns⟩ from hzu')).trans
                  (Adj.reachable (show (G'.induce sᶜ).Adj ⟨u, hu_ns⟩ ⟨a₀, ha₀_ns⟩ from hua₀'))⟩
      obtain ⟨z1, hz1S, hr1⟩ := hto_S p1
      obtain ⟨z2, hz2S, hr2⟩ := hto_S p2
      exact hr1.trans ((hS_reach z1 z2 hz1S hz2S).trans hr2.symm)
    -- `N_G[v] ⊈ N_G[u]` (from `deg_G(u) < k ≤ deg_G(v)`) and `N_G[u] ⊈ N_G[v]` (witness `w'`).
    have hw'v : w' ≠ v := fun h ↦ (Finset.mem_sdiff.mp hvR).2 (h ▸ hw'L)
    have hex_y0 : ∃ y₀ : V, G.Adj v y₀ ∧ y₀ ≠ u ∧ ¬ G.Adj u y₀ := by
      by_contra hno'; push Not at hno'
      have hsub : (G.neighborFinset v).erase u ⊆ ((G.neighborFinset u).erase v).erase w' :=
        fun t ht ↦ by
          obtain ⟨htu, hvt⟩ := Finset.mem_erase.mp ht
          rw [G.mem_neighborFinset] at hvt
          refine Finset.mem_erase.mpr ⟨fun h ↦ hnvw' (h ▸ hvt),
            Finset.mem_erase.mpr ⟨hvt.ne', (G.mem_neighborFinset u t).mpr (hno' t hvt htu)⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hw'v, (G.mem_neighborFinset u w').mpr huw'⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h1
      omega
    have hsum_gt : ∑ a : V, G.degree a ^ 2 < ∑ a : V, G'.degree a ^ 2 :=
      kelmansGraph_sum_sq_degree_gt huv ⟨w', huw', hw'v, hnvw'⟩ hex_y0
    have hsum_le : ∑ a : V, G'.degree a ^ 2 ≤ Fintype.card V ^ 3 := sum_sq_degree_le_cube
    have hE_eq : (G'.edgeFinset.erase s(x, y)).card = (G.edgeFinset.erase s(x, y)).card :=
      kelmans_card_edgeFinset_erase_eq hxy_adj hux huy huv
    have hF_sub : F ⊆ Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G'.degree a := by
      intro a ha
      obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp ha).2
      have hau : a ≠ u := fun h ↦ by subst h; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hax, hay, ?_⟩
      by_cases hav : a = v
      · subst hav
        have hsub : G.neighborFinset a ⊆ G'.neighborFinset a := fun t ht ↦ by
          rw [G.mem_neighborFinset] at ht
          rw [G'.mem_neighborFinset]
          by_cases htu : t = u
          · subst htu; exact (kelmansGraph_adj_uv huv).symm
          · exact (kelmansGraph_adj_v_iff huv.ne htu ht.ne').mpr (Or.inl ht)
        have hle := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hle
        omega
      · rw [kelmansGraph_degree_eq_of_ne huv hau hav]; exact hda
    have hF'_le : Fintype.card V - 1 ≤
        2 * (Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G'.degree a).card := by
      have := Finset.card_le_card hF_sub
      change Fintype.card V - 1 ≤ 2 * F.card at hF
      omega
    obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.right _ (Prod.Lex.right _ (by rw [hE_eq]; exact Prod.Lex.right _ (by omega))))
    exact hno (exists_isPath_of_kelmansGraph hux huy huv P' hP'p hP'l)
  · -- No common neighbor of `u, v` in `S \ {v}`: `G'[S]` is `2`-connected on `n - |Lv| - 1 ≤ n - 2`
    -- vertices, and every `a ∈ F \ {v}` keeps `deg_{G'[S]}(a) = deg_G(a) ≥ k`!
    push Not at hex_common
    let G'' := G'.induce (S : Set V)
    let xS : (S : Set V) := ⟨x, hxS⟩
    let yS : (S : Set V) := ⟨y, hyS⟩
    have hS_card : Fintype.card (S : Set V) ≤ Fintype.card V - 2 := by
      rw [Fintype.card_of_subtype S (fun _ ↦ by simp)]
      have hLv_sub : Lv ⊆ Finset.univ.erase u := fun w hw ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
      rw [Finset.card_sdiff_of_subset hLv_sub,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hLv_pos : 1 ≤ Lv.card := Finset.card_pos.mpr ⟨w₁, hw₁Lv⟩
      omega
    have hF'' : (F.erase v).card ≤
        (Finset.univ.filter fun a : (S : Set V) ↦ a ≠ xS ∧ a ≠ yS ∧ k ≤ G''.degree a).card := by
      refine Finset.card_le_card_of_injOn
        (fun a ↦ if h : a ∈ S then ⟨a, h⟩ else xS)
        (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
      · obtain ⟨hav, haF⟩ := Finset.mem_erase.mp ha
        obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp haF).2
        have haS : a ∈ S := hR_sub_S (hF_sub_R haF)
        have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haS).1).1
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true haS)]
        refine ⟨fun h ↦ hax (congrArg Subtype.val h), fun h ↦ hay (congrArg Subtype.val h), ?_⟩
        -- Every `G'`-neighbor of `a` lies in `S` (since `a ≠ u, v`, no `w ∈ Lv` is adj to `a`,
        -- and `¬ G'.Adj u a` by `hex_common`).
        have hdeg_eq : G''.degree ⟨a, haS⟩ = G'.degree a := by
          rw [← G''.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun t ht ↦ ?_)
          · exact (G'.mem_neighborFinset a t.1).mpr ((G''.mem_neighborFinset _ _).mp ht)
          · have hat' : G'.Adj a t := (G'.mem_neighborFinset a t).mp ht
            have htu : t ≠ u := fun h ↦ by
              subst h
              have ⟨hua, hva⟩ := (kelmansGraph_adj_u_iff huv.ne hau hav).mp hat'.symm
              exact hex_common a haS hav hua hva
            have htS : t ∈ S := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩, fun htLv ↦ by
                have htv : t ≠ v := fun h ↦ (Finset.mem_sdiff.mp hvR).2
                  (h ▸ (Finset.mem_filter.mp htLv).1)
                have hat : G.Adj a t := (kelmansGraph_adj_other_iff hau hav htu htv).mp hat'
                exact (hLv_nbrs t htLv a hat.symm).elim hau hav⟩
            exact ⟨⟨t, htS⟩, (G''.mem_neighborFinset _ _).mpr hat', rfl⟩
        rw [hdeg_eq, kelmansGraph_degree_eq_of_ne huv hau hav]; exact hda
      · have ha1S : a1 ∈ S := hR_sub_S (hF_sub_R (Finset.mem_erase.mp ha1).2)
        have ha2S : a2 ∈ S := hR_sub_S (hF_sub_R (Finset.mem_erase.mp ha2).2)
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true ha1S), dite_eq_left_of_eq_true (eq_true ha2S)] at hEq
        exact congrArg Subtype.val hEq
    have hF''_le : Fintype.card (S : Set V) - 1 ≤
        2 * (Finset.univ.filter fun a : (S : Set V) ↦ a ≠ xS ∧ a ≠ yS ∧ k ≤ G''.degree a).card := by
      have h1 := Finset.pred_card_le_card_erase (s := F) (a := v)
      change Fintype.card V - 1 ≤ 2 * F.card at hF
      omega
    obtain ⟨P'', hP''p, hP''l⟩ :=
      hIH G'' xS yS (fun h ↦ hxy (congrArg Subtype.val h)) k hG'S_2 hF''_le
        (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))
    let Pm : G'.Walk x y := P''.map (Embedding.induce (G := G') (S : Set V)).toHom
    have hPm_len : Pm.length = P''.length := Walk.length_map _ _
    exact hno (exists_isPath_of_kelmansGraph hux huy huv Pm
      (hP''p.map Subtype.val_injective) (hPm_len ▸ hP''l))

/-! ### 5. Full Claim 3: `N_G(u)` is a clique for every non-feasible `u` -/

/-- **Claim 3 (Li & Ning 2021, Theorem 1.1)**: in a minimal counterexample `G` with `G.Adj x y`,
`5 ≤ k`, and `2 * |F| ≥ |V| - 1`, every non-feasible vertex `u ∉ {x, y}` (`G.degree u < k`) has
a clique neighborhood `N_G(u)`. -/
theorem liNing_claim3 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    {u : V} (hux : u ≠ x) (huy : u ≠ y) (hdu : G.degree u < k) :
    ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b := by
  classical
  by_cases h2u : (G.induce ({u}ᶜ : Set V)).IsVertexConnected 2
  · exact liNing_claim3_caseA h2 hxy hxy_adj hF hno hIH hux huy hdu h2u
  · exfalso
    by_cases hex_B1a : ∃ (B : Finset V) (c : V), u ∉ B ∧ c ∈ B ∧ (∃ w ∈ B, w ≠ c) ∧
        (∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B) ∧
        ((B.card = 2 ∧ ∃ w ∈ B, w ≠ c ∧ G.Adj c w) ∨
          (G.induce (B : Set V)).IsVertexConnected 2) ∧
        (∃ z : V, z ≠ u ∧ z ∉ B) ∧ (∃ w₀ ∈ B, ¬ G.Adj u w₀)
    · obtain ⟨B, c, huB, hcB, hB2, hBcl, hBtype, hBnotall, hBnotsub⟩ := hex_B1a
      exact liNing_claim3_caseB1a h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
        huB hcB hB2 hBcl hBtype hBnotall hBnotsub
    · push Not at hex_B1a
      by_cases hex_B1b : ∃ (B : Finset V) (c : V), u ∉ B ∧ c ∈ B ∧ 3 ≤ B.card ∧
          (∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B) ∧
          (G.induce (B : Set V)).IsVertexConnected 2 ∧ (∃ z : V, z ≠ u ∧ z ∉ B)
      · obtain ⟨B, c, huB, hcB, hB3, hBcl, hB2, hBnotall⟩ := hex_B1b
        have hBex : ∃ w ∈ B, w ≠ c := by
          have hpos : 0 < (B.erase c).card := by rw [Finset.card_erase_of_mem hcB]; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
        exact liNing_claim3_caseB1b h2 hxy hk5 hno hIH hF hux huy hdu
          huB hcB hB3 hBcl hB2 hBnotall (hex_B1a B c huB hcB hBex hBcl (Or.inr hB2) hBnotall)
      · push Not at hex_B1b
        refine liNing_claim3_caseB2 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu h2u ?_
        intro B c huB hcB hBex hBcl hBtype hBnotall
        refine ⟨?_, hex_B1a B c huB hcB hBex hBcl hBtype hBnotall⟩
        rcases hBtype with ⟨hcard2, _⟩ | hB2
        · exact hcard2
        · exfalso
          have hB3 : 3 ≤ B.card := by
            have hlt := (isVertexConnected_iff.mp hB2).1
            rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype B (fun _ ↦ by simp)] at hlt
            have : 2 < B.card := by exact_mod_cast hlt
            omega
          exact hBnotall.choose_spec.2
            (hex_B1b B c huB hcB hB3 hBcl hB2 hBnotall.choose hBnotall.choose_spec.1)

end PaperLib.SimpleGraph
