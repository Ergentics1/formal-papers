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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath4a
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath4
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath5

/-!
# Li–Ning (2021) Theorem 1.1: Long `(x, y)`-Paths from Feasible Vertices

This module completes the proof of Li and Ning's 2021 Theorem 1.1 (*J. Combin. Theory Ser. B*
**149**, 166–195, arXiv:2002.04198): in any `2`-connected finite graph `G` on `n` vertices and
distinct vertices `x, y`, if at least `(n - 1) / 2` vertices outside `{x, y}` have degree at least
`k`, then `G` contains a simple `(x, y)`-path of length at least `k`.

## Main declarations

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

/-! ### 3. Final Step: `2 ≤ Y.card` -/

/-- **Li–Ning Final Step**: in the block decomposition `(B, Y, S)` of `G - {x, x'}` around `y`,
having `2 ≤ Y.card` also contradicts the minimal counterexample hypotheses. -/
theorem liNing_final_step [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    {x' : V} (hxx' : G.Adj x x')
    {B Y : Finset ({x, x'}ᶜ : Set V)} {S : ({x, x'}ᶜ : Set V) → Finset ({x, x'}ᶜ : Set V)}
    (hy_mem : y ∈ ({x, x'}ᶜ : Set V))
    (hyB : ⟨y, hy_mem⟩ ∈ B)
    (hYsub : Y ⊆ B.erase ⟨y, hy_mem⟩)
    (hB2 : 3 ≤ B.card → ((G.induce ({x, x'}ᶜ : Set V)).induce (B : Set _)).IsVertexConnected 2)
    (hS_prop : ∀ c ∈ Y, (S c).Nonempty ∧ (∀ z ∈ S c, z ∉ B) ∧
      (∀ a ∈ S c, ∀ b : ({x, x'}ᶜ : Set V), (G.induce ({x, x'}ᶜ : Set V)).Adj a b →
        b ≠ c → b ∈ S c))
    (hS_disj : ∀ c1 ∈ Y, ∀ c2 ∈ Y, c1 ≠ c2 → Disjoint (S c1) (S c2))
    (hcover : ∀ z : ({x, x'}ᶜ : Set V), z ∉ B → ∃ c ∈ Y, z ∈ S c)
    (hY2 : 2 ≤ Y.card) : False := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
  have hcl3 : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b :=
    fun u hux huy hdu ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
  -- `|B| ≥ |Y| + 1 ≥ 3`, so `G[B]` is `2`-connected!
  have hB3 : 3 ≤ B.card := by
    have h1 := Finset.card_le_card hYsub
    rw [Finset.card_erase_of_mem hyB] at h1; omega
  let BV : Finset V := B.image Subtype.val
  have hBV_card : BV.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hyBV : y ∈ BV := Finset.mem_image.mpr ⟨⟨y, hy_mem⟩, hyB, rfl⟩
  have hxBV : x ∉ BV := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inl hz)
  have hx'BV : x' ∉ BV := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inr hz)
  have hGB2 : (G.induce (BV : Set V)).IsVertexConnected 2 := by
    let e : ((G.induce ({x, x'}ᶜ : Set V)).induce (B : Set ({x, x'}ᶜ : Set V))) ≃g
        (G.induce (BV : Set V)) :=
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
    exact isVertexConnected_two_of_iso e (hB2 hB3)
  -- Helper: for any `c ∈ Y`, `G[B]` has a `(c.1, y)`-path of length `≥ 2`, AND `G - x` has an
  -- `(x', c.1)`-path of length `≥ 2` through `S c`.
  have hbranch_bound : ∀ c ∈ Y,
      ((S c).card = 1 → ((S c).image Subtype.val).filter (fun w ↦ w ∈ F) = ∅) ∧
      (2 ≤ (S c).card → 2 * (((S c).image Subtype.val).filter fun w ↦ w ∈ F).card ≤
        (S c).card - 2) := by
    intro c hcY
    obtain ⟨hSc_ne, hSc_disj, hSc_cl⟩ := hS_prop c hcY
    let ScV : Finset V := (S c).image Subtype.val
    have hScV_card : ScV.card = (S c).card := Finset.card_image_of_injective _ Subtype.val_injective
    have hScV_ne : ScV.Nonempty := hSc_ne.image _
    have hcB : c ∈ B := (Finset.mem_erase.mp (hYsub hcY)).2
    have hcy_H : c ≠ ⟨y, hy_mem⟩ := (Finset.mem_erase.mp (hYsub hcY)).1
    have hcx : c.1 ≠ x := fun h ↦ c.2 (Or.inl h)
    have hcx' : c.1 ≠ x' := fun h ↦ c.2 (Or.inr h)
    have hcy : c.1 ≠ y := fun h ↦ hcy_H (Subtype.ext h)
    have hxSc : x ∉ ScV := fun h ↦ by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inl hz)
    have hx'Sc : x' ∉ ScV := fun h ↦ by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inr hz)
    have hSc_disj_BV : ∀ z ∈ ScV, z ∉ BV := fun z hzS hzB ↦ by
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hzS
      obtain ⟨b, hbB, hab⟩ := Finset.mem_image.mp hzB
      exact hSc_disj a haS ((Subtype.ext hab) ▸ hbB)
    have hcBV : c.1 ∈ BV := Finset.mem_image.mpr ⟨c, hcB, rfl⟩
    have hcSc : c.1 ∉ ScV := fun h ↦ hSc_disj_BV c.1 h hcBV
    have hSc_clV : ∀ a ∈ ScV, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ c.1 → b ∈ ScV := by
      intro a ha b hab hbx hbx' hbc
      obtain ⟨aH, haH, rfl⟩ := Finset.mem_image.mp ha
      have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
      exact Finset.mem_image.mpr ⟨⟨b, hbM⟩, hSc_cl aH haH ⟨b, hbM⟩ hab
        (fun h ↦ hbc (congrArg Subtype.val h)), rfl⟩
    refine ⟨?_, ?_⟩
    · intro hcard1
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwSc, hwF⟩ := Finset.mem_filter.mp hw
      have hScV1 : ScV.card = 1 := by omega
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hScV1
      have hww0 : w = w0 := Finset.mem_singleton.mp (hw0 ▸ hwSc)
      subst hww0
      have hdw3 : G.degree w ≤ 3 := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsubN : G.neighborFinset w ⊆ {x, x', c.1} := fun b hb ↦ by
          rw [G.mem_neighborFinset] at hb
          by_cases hbx : b = x
          · exact Finset.mem_insert.mpr (Or.inl hbx)
          · by_cases hbx' : b = x'
            · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbx'))
            · by_cases hbc : b = c.1
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hbc))
              · exfalso
                have hbSc := hSc_clV w hwSc b hb hbx hbx' hbc
                rw [hw0, Finset.mem_singleton] at hbSc; exact hb.ne' hbSc
        have h1 := Finset.card_le_card hsubN
        have h2 := Finset.card_insert_le x {x', c.1}
        have h3 := Finset.card_insert_le x' {c.1}
        simp at h3; omega
      have := (Finset.mem_filter.mp hwF).2.2.2; omega
    · intro hcard2
      by_contra hgt; push Not at hgt
      -- `G[BV]` is `2`-connected, so it has a `(c.1, y)`-path `Q` of length `≥ 2`!
      obtain ⟨Q, hQp, hQl⟩ := exists_isPath_length_ge_two_of_isVertexConnected_two hGB2
        (show (⟨c.1, hcBV⟩ : (BV : Set V)) ≠ ⟨y, hyBV⟩ from fun h ↦ hcy (congrArg Subtype.val h))
      let QG : G.Walk c.1 y := Q.map (Embedding.induce (G := G) (BV : Set V)).toHom
      have hQGp : QG.IsPath := hQp.map Subtype.val_injective
      have hQGlen : QG.length = Q.length := Walk.length_map _ _
      -- `Gc = G[ScV ∪ {x', c.1}] + x'c.1` is `2`-connected!
      have hGc2 := isVertexConnected_two_two_cut_in_Gx hGx2 hxx'.ne' hcx hcx'.symm
        hScV_ne hxSc hx'Sc hcSc hSc_clV
      let Uc : Finset V := insert x' (insert c.1 ScV)
      let Gc : SimpleGraph (Uc : Set V) := (G.induce (Uc : Set V)) ⊔ SimpleGraph.fromEdgeSet
        {s(⟨x', Finset.mem_insert_self _ _⟩,
          ⟨c.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
      have hUc_card : Uc.card = ScV.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hcx'.symm, hx'Sc]),
          Finset.card_insert_of_notMem hcSc]
      -- Helper: glue an `(x', c.1)`-path `P1` in `G[Uc]` of length `≥ k - 3` with `x — x'` & `QG`!
      have hglue : ∀ P1 : (G.induce (Uc : Set V)).Walk ⟨x', Finset.mem_insert_self _ _⟩
          ⟨c.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
          P1.IsPath → k - 3 ≤ P1.length → False := by
        intro P1 hP1p hP1l
        let PG : G.Walk x' c.1 := P1.map (Embedding.induce (G := G) (Uc : Set V)).toHom
        have hPGp : PG.IsPath := hP1p.map Subtype.val_injective
        have hPGlen : PG.length = P1.length := Walk.length_map _ _
        have hdisj : ∀ z ∈ PG.support, z ∈ QG.support → z = c.1 := by
          intro z hzP hzQ
          have hm1 : z ∈ (P1.map (Embedding.induce (G := G) (Uc : Set V)).toHom).support := hzP
          rw [Walk.support_map, List.mem_map] at hm1; obtain ⟨u1, _, rfl⟩ := hm1
          have hm2 : u1.1 ∈ (Q.map (Embedding.induce (G := G) (BV : Set V)).toHom).support := hzQ
          rw [Walk.support_map, List.mem_map] at hm2; obtain ⟨u2, _, huEq⟩ := hm2
          have hu1B : u1.1 ∈ BV := huEq ▸ u2.2
          rcases Finset.mem_insert.mp u1.2 with h1 | h1
          · exact (hx'BV (h1 ▸ hu1B)).elim
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact h2
            · exact (hSc_disj_BV u1.1 h2 hu1B).elim
        have hPQ_p : (PG.append QG).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hPGp.support_nodup, hQGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
          subst hEq
          have haQ : a ∈ QG.support := List.mem_of_mem_tail hb
          have hac : a = c.1 := hdisj a ha haQ
          rw [hac] at hb
          have hnd := hQGp.support_nodup
          have hsp : QG.support = c.1 :: QG.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil QG)).symm
            rwa [Walk.head_support] at h
          rw [hsp, List.nodup_cons] at hnd
          exact hnd.1 hb
        have hx_not : x ∉ (PG.append QG).support := fun h ↦ by
          rw [Walk.support_append, List.mem_append] at h
          rcases h with h1 | h1
          · have hm : x ∈ (P1.map (Embedding.induce (G := G) (Uc : Set V)).toHom).support := h1
            rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
            rcases Finset.mem_insert.mp u.2 with h2 | h2
            · exact hxx'.ne (hu.symm.trans h2)
            · rcases Finset.mem_insert.mp h2 with h3 | h3
              · exact hcx (h3.symm.trans hu)
              · exact hxSc (hu ▸ h3)
          · have hm : x ∈ (Q.map (Embedding.induce (G := G) (BV : Set V)).toHom).support :=
              List.mem_of_mem_tail h1
            rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
            exact hxBV (hu ▸ u.2)
        exact hno ⟨Walk.cons hxx' (PG.append QG), Walk.IsPath.cons hPQ_p hx_not,
          by rw [Walk.length_cons, Walk.length_append, hPGlen, hQGlen]; omega⟩
      -- Delete `T ⊆ ScV \ F` of size `min 2 |ScV \ F|` from `Gc`!
      let NF : Finset V := ScV.filter fun w ↦ w ∉ F
      change (S c).card - 2 < 2 * (ScV.filter fun w ↦ w ∈ F).card at hgt
      have hSc_split : (ScV.filter fun w ↦ w ∈ F).card + NF.card = ScV.card :=
        Finset.card_filter_add_card_filter_not _
      have hex_T : ∃ T : Finset V, T ⊆ NF ∧ T.card = min 2 NF.card := by
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right 2 NF.card)
        exact ⟨T, hTsub, hTcard⟩
      obtain ⟨T, hT_NF, hT_card⟩ := hex_T
      have hT_sub_Sc : T ⊆ ScV := fun w hw ↦ (Finset.mem_filter.mp (hT_NF hw)).1
      have hT_card_le : T.card ≤ 2 := by omega
      -- Note: `ScV.card - T.card ≥ 1` (if `ScV.card = 2` and `NF.card = 2`, then
      -- `ScV ∩ F = ∅`, contradicting `hgt`!).
      have hUc_rem3 : 3 ≤ (Uc \ T).card := by
        have hT_sub_Uc : T ⊆ Uc := fun w hw ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hT_sub_Sc hw))
        rw [Finset.card_sdiff_of_subset hT_sub_Uc, hUc_card]
        omega
      let TU : Finset (Uc : Set V) := Finset.univ.filter fun a : (Uc : Set V) ↦ a.1 ∈ T
      have hTU_card : (Finset.univ \ TU).card = (Uc \ T).card := by
        have heq : (Finset.univ \ TU).image Subtype.val = Uc \ T := by
          ext w; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_filter, TU]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
          · rintro ⟨hwU, hwT⟩; exact ⟨⟨w, hwU⟩, hwT, rfl⟩
        rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
      have hTU_cl : ∀ t ∈ TU, ∀ a b : (Uc : Set V),
          Gc.Adj t a → Gc.Adj t b → a ≠ b → Gc.Adj a b := by
        intro t ht a b hta htb hab
        have htT : t.1 ∈ T := (Finset.mem_filter.mp ht).2
        have htSc : t.1 ∈ ScV := hT_sub_Sc htT
        have htNF : t.1 ∉ F := (Finset.mem_filter.mp (hT_NF htT)).2
        have htx : t.1 ≠ x := fun h ↦ hxSc (h ▸ htSc)
        have hty : t.1 ≠ y := fun h ↦ hSc_disj_BV t.1 htSc (h ▸ hyBV)
        have hdt : G.degree t.1 < k := by
          by_contra hge; push Not at hge
          exact htNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx, hty, hge⟩)
        have htaG : G.Adj t.1 a.1 := hta.resolve_right fun ⟨hm, _⟩ ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h1' : t.1 = x' := congrArg Subtype.val h1; exact hx'Sc (h1' ▸ htSc)
          · have h1' : t.1 = c.1 := congrArg Subtype.val h1; exact hcSc (h1' ▸ htSc)
        have htbG : G.Adj t.1 b.1 := htb.resolve_right fun ⟨hm, _⟩ ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h1' : t.1 = x' := congrArg Subtype.val h1; exact hx'Sc (h1' ▸ htSc)
          · have h1' : t.1 = c.1 := congrArg Subtype.val h1; exact hcSc (h1' ▸ htSc)
        exact Or.inl (hcl3 t.1 htx hty hdt a.1 ((G.mem_neighborFinset t.1 a.1).mpr htaG)
          b.1 ((G.mem_neighborFinset t.1 b.1).mpr htbG) (fun h ↦ hab (Subtype.ext h)))
      have hGc'_raw := isVertexConnected_two_erase_clique_subset hGc2 TU hTU_cl (by omega)
      let Uc' : Finset V := Uc \ T
      have hx'Uc' : x' ∈ Uc' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_self _ _, fun h ↦ hx'Sc (hT_sub_Sc h)⟩
      have hcUc' : c.1 ∈ Uc' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun h ↦ hcSc (hT_sub_Sc h)⟩
      let Gc' : SimpleGraph (Uc' : Set V) :=
        (G.induce (Uc' : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(⟨x', hx'Uc'⟩, ⟨c.1, hcUc'⟩)}
      have hGc'2 : Gc'.IsVertexConnected 2 := by
        let e : Gc.induce ((Finset.univ \ TU : Finset (Uc : Set V)) : Set (Uc : Set V)) ≃g Gc' :=
          { toFun := fun a ↦ ⟨a.1.1, Finset.mem_sdiff.mpr
              ⟨a.1.2, fun h ↦
                (Finset.mem_sdiff.mp a.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
            invFun := fun a ↦ ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.mem_filter.mp h).2⟩⟩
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
                    have h2' : b.1.1 = c.1 := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = c.1 := congrArg Subtype.val h1
                    have h2' : b.1.1 = x' := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩))
              · rintro (hG | ⟨hm, hne⟩)
                · exact Or.inl hG
                · right
                  refine ⟨?_, fun h ↦ hne (Subtype.ext (show a.1.1 = b.1.1 from
                    congrArg (fun z : (Uc' : Set V) ↦ z.1) h))⟩
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' : a.1.1 = x' := congrArg Subtype.val h1
                    have h2' : b.1.1 = c.1 := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = c.1 := congrArg Subtype.val h1
                    have h2' : b.1.1 = x' := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) }
        exact isVertexConnected_two_of_iso e hGc'_raw
      have hF'_le : Fintype.card (Uc' : Set V) - 1 ≤
          2 * (Finset.univ.filter fun a : (Uc' : Set V) ↦
            a ≠ ⟨x', hx'Uc'⟩ ∧ a ≠ ⟨c.1, hcUc'⟩ ∧ k - 3 ≤ Gc'.degree a).card := by
        have hsub : (ScV.filter fun w ↦ w ∈ F).card ≤
            (Finset.univ.filter fun a : (Uc' : Set V) ↦
              a ≠ ⟨x', hx'Uc'⟩ ∧ a ≠ ⟨c.1, hcUc'⟩ ∧ k - 3 ≤ Gc'.degree a).card := by
          refine Finset.card_le_card_of_injOn
            (fun w ↦ if h : w ∈ Uc' then ⟨w, h⟩ else ⟨x', hx'Uc'⟩)
            (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
          · obtain ⟨hwSc, hwF⟩ := Finset.mem_filter.mp hw
            have hwT : w ∉ T := fun h ↦ (Finset.mem_filter.mp (hT_NF h)).2 hwF
            have hwUc' : w ∈ Uc' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwSc), hwT⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dite_eq_left_of_eq_true (eq_true hwUc')]
            refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'Sc (h1 ▸ hwSc),
              fun h ↦ by have h1 : w = c.1 := congrArg Subtype.val h; exact hcSc (h1 ▸ hwSc), ?_⟩
            have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
            have hdeg : G.degree w - 3 ≤ Gc'.degree ⟨w, hwUc'⟩ := by
              rw [← G.card_neighborFinset_eq_degree, ← Gc'.card_neighborFinset_eq_degree]
              have h1 : ((G.neighborFinset w \ insert x T)).card ≤
                  (Gc'.neighborFinset ⟨w, hwUc'⟩).card := by
                refine Finset.card_le_card_of_injOn
                  (fun b ↦ if h : b ∈ Uc' then ⟨b, h⟩ else ⟨x', hx'Uc'⟩)
                  (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
                · obtain ⟨hwb, hbnot⟩ := Finset.mem_sdiff.mp hb
                  rw [G.mem_neighborFinset] at hwb
                  have hbx : b ≠ x := fun h ↦ hbnot (Finset.mem_insert.mpr (Or.inl h))
                  have hbT : b ∉ T := fun h ↦ hbnot (Finset.mem_insert_of_mem h)
                  have hbUc' : b ∈ Uc' := Finset.mem_sdiff.mpr ⟨by
                    by_cases hbx' : b = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hbc : b = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSc_clV w hwSc b hwb hbx hbx' hbc)), hbT⟩
                  simp only [Finset.mem_coe, Gc'.mem_neighborFinset]
                  rw [dite_eq_left_of_eq_true (eq_true hbUc')]; exact Or.inl hwb
                · obtain ⟨hwb1, hb1not⟩ := Finset.mem_sdiff.mp hb1
                  obtain ⟨hwb2, hb2not⟩ := Finset.mem_sdiff.mp hb2
                  rw [G.mem_neighborFinset] at hwb1 hwb2
                  have hb1Uc' : b1 ∈ Uc' := Finset.mem_sdiff.mpr ⟨by
                    by_cases hbx' : b1 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hbc : b1 = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSc_clV w hwSc b1 hwb1
                            (fun h ↦ hb1not (Finset.mem_insert.mpr (Or.inl h)))
                            hbx' hbc)),
                    fun h ↦ hb1not (Finset.mem_insert_of_mem h)⟩
                  have hb2Uc' : b2 ∈ Uc' := Finset.mem_sdiff.mpr ⟨by
                    by_cases hbx' : b2 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hbc : b2 = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSc_clV w hwSc b2 hwb2
                            (fun h ↦ hb2not (Finset.mem_insert.mpr (Or.inl h)))
                            hbx' hbc)),
                    fun h ↦ hb2not (Finset.mem_insert_of_mem h)⟩
                  dsimp only at hEq
                  rw [dite_eq_left_of_eq_true (eq_true hb1Uc'),
                    dite_eq_left_of_eq_true (eq_true hb2Uc')] at hEq
                  exact congrArg Subtype.val hEq
              have h2 := Finset.le_card_sdiff (insert x T) (G.neighborFinset w)
              have h3 := Finset.card_insert_le x T
              omega
            omega
          · obtain ⟨ha1Sc, ha1F⟩ := Finset.mem_filter.mp ha1
            obtain ⟨ha2Sc, ha2F⟩ := Finset.mem_filter.mp ha2
            have h1Uc' : a1 ∈ Uc' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1Sc),
                fun h ↦ (Finset.mem_filter.mp (hT_NF h)).2 ha1F⟩
            have h2Uc' : a2 ∈ Uc' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2Sc),
                fun h ↦ (Finset.mem_filter.mp (hT_NF h)).2 ha2F⟩
            dsimp only at hEq
            rw [dite_eq_left_of_eq_true (eq_true h1Uc'),
              dite_eq_left_of_eq_true (eq_true h2Uc')] at hEq
            exact congrArg Subtype.val hEq
        have hT_sub_Uc : T ⊆ Uc := fun w hw ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hT_sub_Sc hw))
        rw [Fintype.card_of_subtype Uc' (fun _ ↦ by simp),
          Finset.card_sdiff_of_subset hT_sub_Uc, hUc_card]
        omega
      obtain ⟨P, hPp, hPl⟩ := hIH Gc' ⟨x', hx'Uc'⟩ ⟨c.1, hcUc'⟩
        (fun h ↦ hcx'.symm (congrArg Subtype.val h)) (k - 3) hGc'2 hF'_le
        (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
          Prod.Lex.left _ _ (by omega))
      obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 3) P hPp hPl
      let fUc : G.induce (Uc' : Set V) →g G.induce (Uc : Set V) :=
        ⟨fun z ↦ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩, fun {_ _} h ↦ h⟩
      let P1' : (G.induce (Uc : Set V)).Walk ⟨x', Finset.mem_insert_self _ _⟩
          ⟨c.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ := P1.map fUc
      have hlen' : P1'.length = P1.length := Walk.length_map _ _
      exact hglue P1' (hP1p.map fun _ _ h ↦
        Subtype.ext (congrArg (fun z : (Uc : Set V) ↦ z.1) h)) (by omega)
  -- Now apply `hIH` to `G[BV]` at threshold `k - 3` with endpoint `c0 ∈ Y` and `y`,
  -- then prepend `x — x'` + `R` (`x' — S c0 — c0`, length `≥ 2`) → length `≥ k`!
  let Y2 : Finset ({x, x'}ᶜ : Set V) := Y.filter fun c ↦ 2 ≤ (S c).card
  have hex_c0 : ∃ c0 ∈ Y, (Y2.Nonempty → c0 ∈ Y2) := by
    by_cases hY2ne : Y2.Nonempty
    · obtain ⟨c0, hc0⟩ := hY2ne
      exact ⟨c0, (Finset.mem_filter.mp hc0).1, fun _ ↦ hc0⟩
    · obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      exact ⟨c0, hc0, fun h ↦ (hY2ne h).elim⟩
  obtain ⟨c0, hc0Y, hc0_pref⟩ := hex_c0
  have hc0B : c0 ∈ B := (Finset.mem_erase.mp (hYsub hc0Y)).2
  have hc0BV : c0.1 ∈ BV := Finset.mem_image.mpr ⟨c0, hc0B, rfl⟩
  have hc0y : c0.1 ≠ y := fun h ↦ (Finset.mem_erase.mp (hYsub hc0Y)).1 (Subtype.ext h)
  have hc0x : c0.1 ≠ x := fun h ↦ c0.2 (Or.inl h)
  have hc0x' : c0.1 ≠ x' := fun h ↦ c0.2 (Or.inr h)
  -- Degree bound in `G[BV]`: every `w ∈ BV \ ({y} ∪ Y2.image Subtype.val)` with `w ∈ F`
  -- has `deg_{G[BV]}(w) ≥ k - 3`!
  have hdeg_BV : ∀ (w : V) (hwBV : w ∈ BV), w ∈ F → (∀ c ∈ Y2, w ≠ c.1) →
      k - 3 ≤ (G.induce (BV : Set V)).degree ⟨w, hwBV⟩ := by
    intro w hwBV hwF hw_notY2
    have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
    obtain ⟨wH, hwHB, hwEq⟩ := Finset.mem_image.mp hwBV
    -- Neighbors of `w` outside `BV` lie in `{x, x'}` plus (if `wH ∈ Y \ Y2`) the vertex of `S wH`.
    by_cases hwY : wH ∈ Y
    · have hcard1 : (S wH).card = 1 := by
        have hnot2 : ¬ 2 ≤ (S wH).card := fun h2 ↦
          hw_notY2 wH (Finset.mem_filter.mpr ⟨hwY, h2⟩) hwEq.symm
        have hpos := (hS_prop wH hwY).1.card_pos; omega
      obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hcard1
      have hN_sub : (((G.neighborFinset w).erase x).erase x').erase s0.1 ⊆
          ((G.induce (BV : Set V)).neighborFinset ⟨w, hwBV⟩).image Subtype.val := by
        intro b hb
        obtain ⟨hbs0, hb1⟩ := Finset.mem_erase.mp hb
        obtain ⟨hbx', hb2⟩ := Finset.mem_erase.mp hb1
        obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb2
        rw [G.mem_neighborFinset] at hwb
        have hbBV : b ∈ BV := by
          by_contra hnotBV
          have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
          have hbB : (⟨b, hbM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
            hnotBV (Finset.mem_image.mpr ⟨⟨b, hbM⟩, h, rfl⟩)
          obtain ⟨c, hcY, hbc⟩ := hcover ⟨b, hbM⟩ hbB
          have hcw : c = wH := by
            by_contra hne
            have hwS := (hS_prop c hcY).2.2 ⟨b, hbM⟩ hbc wH
              (show G.Adj b wH.1 from hwEq ▸ hwb.symm) (Ne.symm hne)
            exact (hS_prop c hcY).2.1 wH hwS hwHB
          subst hcw
          rw [hs0, Finset.mem_singleton] at hbc
          exact hbs0 (congrArg Subtype.val hbc)
        exact Finset.mem_image.mpr ⟨⟨b, hbBV⟩,
          ((G.induce (BV : Set V)).mem_neighborFinset _ _).mpr hwb, rfl⟩
      have h1 := Finset.card_le_card hN_sub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        (G.induce (BV : Set V)).card_neighborFinset_eq_degree] at h1
      have h2 := Finset.pred_card_le_card_erase (s := ((G.neighborFinset w).erase x).erase x')
        (a := s0.1)
      have h3 := Finset.pred_card_le_card_erase (s := (G.neighborFinset w).erase x) (a := x')
      have h4 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
      rw [G.card_neighborFinset_eq_degree] at h4
      omega
    · have hN_sub : ((G.neighborFinset w).erase x).erase x' ⊆
          ((G.induce (BV : Set V)).neighborFinset ⟨w, hwBV⟩).image Subtype.val := by
        intro b hb
        obtain ⟨hbx', hb1⟩ := Finset.mem_erase.mp hb
        obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb1
        rw [G.mem_neighborFinset] at hwb
        have hbBV : b ∈ BV := by
          by_contra hnotBV
          have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
          have hbB : (⟨b, hbM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
            hnotBV (Finset.mem_image.mpr ⟨⟨b, hbM⟩, h, rfl⟩)
          obtain ⟨c, hcY, hbc⟩ := hcover ⟨b, hbM⟩ hbB
          have hne : wH ≠ c := fun h ↦ hwY (h ▸ hcY)
          have hwS := (hS_prop c hcY).2.2 ⟨b, hbM⟩ hbc wH
            (show G.Adj b wH.1 from hwEq ▸ hwb.symm) hne
          exact (hS_prop c hcY).2.1 wH hwS hwHB
        exact Finset.mem_image.mpr ⟨⟨b, hbBV⟩,
          ((G.induce (BV : Set V)).mem_neighborFinset _ _).mpr hwb, rfl⟩
      have h1 := Finset.card_le_card hN_sub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        (G.induce (BV : Set V)).card_neighborFinset_eq_degree] at h1
      have h3 := Finset.pred_card_le_card_erase (s := (G.neighborFinset w).erase x) (a := x')
      have h4 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
      rw [G.card_neighborFinset_eq_degree] at h4
      omega
  -- Count `F''` in `BV` to get `BV.card - 1 ≤ 2 * |F_BV|`!
  have hF_BV : Fintype.card (BV : Set V) - 1 ≤
      2 * (Finset.univ.filter fun a : (BV : Set V) ↦
        a ≠ ⟨c0.1, hc0BV⟩ ∧ a ≠ ⟨y, hyBV⟩ ∧
        k - 3 ≤ (G.induce (BV : Set V)).degree a).card := by
    let FB : Finset (BV : Set V) := Finset.univ.filter fun a : (BV : Set V) ↦
      a ≠ ⟨c0.1, hc0BV⟩ ∧ a ≠ ⟨y, hyBV⟩ ∧ k - 3 ≤ (G.induce (BV : Set V)).degree a
    change Fintype.card (BV : Set V) - 1 ≤ 2 * FB.card
    rw [Fintype.card_of_subtype BV (fun _ ↦ by simp)]
    -- Partition `V \ {x, x'}` into `BV` and `⨆_{c ∈ Y} (S c).image Subtype.val`.
    have hV_part : BV.card + ∑ c ∈ Y, (S c).card = Fintype.card V - 2 := by
      have h1 : B.card + (Y.biUnion S).card = Fintype.card ({x, x'}ᶜ : Set V) := by
        have hdisj : Disjoint B (Y.biUnion S) := Finset.disjoint_left.mpr fun z hzB hzU ↦ by
          obtain ⟨c, hcY, hzc⟩ := Finset.mem_biUnion.mp hzU
          exact (hS_prop c hcY).2.1 z hzc hzB
        rw [← Finset.card_union_of_disjoint hdisj]
        have huniv : B ∪ Y.biUnion S = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_biUnion]
          by_cases hzB : z ∈ B
          · exact Or.inl hzB
          · exact Or.inr (hcover z hzB)
        rw [huniv, Finset.card_univ]
      rw [Finset.card_biUnion (fun c1 hc1 c2 hc2 hne ↦ hS_disj c1 hc1 c2 hc2 hne)] at h1
      rw [Fintype.card_of_subtype ((Finset.univ.erase x).erase x') (by simp [and_comm]),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
      omega
    by_cases hY2ne : Y2.Nonempty
    · -- Case 1: `Y2.Nonempty` (so `c0 ∈ Y2`).
      have hc0Y2 : c0 ∈ Y2 := hc0_pref hY2ne
      have hF_sub : F ⊆ insert x' ((FB.image Subtype.val) ∪ (Y2.image Subtype.val) ∪
          Y2.biUnion (fun c ↦ ((S c).image Subtype.val).filter fun w ↦ w ∈ F)) := by
        intro w hw
        obtain ⟨hwx, hwy, _⟩ := (Finset.mem_filter.mp hw).2
        by_cases hwx' : w = x'
        · exact Finset.mem_insert.mpr (Or.inl hwx')
        · refine Finset.mem_insert_of_mem ?_
          by_cases hwBV : w ∈ BV
          · by_cases hwY2 : ∃ c ∈ Y2, w = c.1
            · obtain ⟨c, hcY2, rfl⟩ := hwY2
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨c, hcY2, rfl⟩))
            · push Not at hwY2
              refine Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨w, hwBV⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, fun h ↦ hwY2 c0 hc0Y2 (congrArg Subtype.val h),
                    fun h ↦ hwy (congrArg Subtype.val h), hdeg_BV w hwBV hw hwY2⟩, rfl⟩))
          · have hwM : w ∈ ({x, x'}ᶜ : Set V) := by simp [hwx, hwx']
            have hwB : (⟨w, hwM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
              hwBV (Finset.mem_image.mpr ⟨⟨w, hwM⟩, h, rfl⟩)
            obtain ⟨c, hcY, hwc⟩ := hcover ⟨w, hwM⟩ hwB
            have hwScV : w ∈ (S c).image Subtype.val := Finset.mem_image.mpr ⟨⟨w, hwM⟩, hwc, rfl⟩
            have hcY2 : c ∈ Y2 := by
              refine Finset.mem_filter.mpr ⟨hcY, ?_⟩
              by_contra hlt
              have hcard1 : (S c).card = 1 := by have := (hS_prop c hcY).1.card_pos; omega
              have hemp := (hbranch_bound c hcY).1 hcard1
              have hmem : w ∈ ((S c).image Subtype.val).filter fun z ↦ z ∈ F :=
                Finset.mem_filter.mpr ⟨hwScV, hw⟩
              rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨c, hcY2, Finset.mem_filter.mpr ⟨hwScV, hw⟩⟩)
      have h1 := Finset.card_le_card hF_sub
      have h2' := Finset.card_insert_le x' ((FB.image Subtype.val) ∪ (Y2.image Subtype.val) ∪
        Y2.biUnion (fun c ↦ ((S c).image Subtype.val).filter fun w ↦ w ∈ F))
      have h3 := Finset.card_union_le ((FB.image Subtype.val) ∪ (Y2.image Subtype.val))
        (Y2.biUnion (fun c ↦ ((S c).image Subtype.val).filter fun w ↦ w ∈ F))
      have h4 := Finset.card_union_le (FB.image Subtype.val) (Y2.image Subtype.val)
      have h5 := Finset.card_biUnion_le (s := Y2)
        (t := fun c ↦ ((S c).image Subtype.val).filter fun w ↦ w ∈ F)
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective] at h4
      have hsum_Y2 : 2 * Y2.card + 2 * ∑ c ∈ Y2,
          (((S c).image Subtype.val).filter fun w ↦ w ∈ F).card ≤ ∑ c ∈ Y2, (S c).card := by
        have hsum_step : ∑ c ∈ Y2,
            (2 + 2 * (((S c).image Subtype.val).filter fun w ↦ w ∈ F).card) ≤
            ∑ c ∈ Y2, (S c).card := Finset.sum_le_sum fun c hc ↦ by
          have hcY := (Finset.mem_filter.mp hc).1
          have hc2 := (Finset.mem_filter.mp hc).2
          have hb := (hbranch_bound c hcY).2 hc2
          omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_step
        omega
      have hY2_sum_le : ∑ c ∈ Y2, (S c).card ≤ ∑ c ∈ Y, (S c).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hcard3 : 3 ≤ Fintype.card V := by
        have h := (isVertexConnected_iff.mp h2).1
        rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
      omega
    · -- Case 2: `Y2 = ∅` (every `c ∈ Y` has `(S c).card = 1` and `S c ∩ F = ∅`).
      have hF_sub : F ⊆ insert x' (insert c0.1 (FB.image Subtype.val)) := by
        intro w hw
        obtain ⟨hwx, hwy, _⟩ := (Finset.mem_filter.mp hw).2
        by_cases hwx' : w = x'
        · exact Finset.mem_insert.mpr (Or.inl hwx')
        · refine Finset.mem_insert_of_mem ?_
          by_cases hwc0 : w = c0.1
          · exact Finset.mem_insert.mpr (Or.inl hwc0)
          · refine Finset.mem_insert_of_mem ?_
            have hwBV : w ∈ BV := by
              by_contra hnotBV
              have hwM : w ∈ ({x, x'}ᶜ : Set V) := by simp [hwx, hwx']
              have hwB : (⟨w, hwM⟩ : ({x, x'}ᶜ : Set V)) ∉ B := fun h ↦
                hnotBV (Finset.mem_image.mpr ⟨⟨w, hwM⟩, h, rfl⟩)
              obtain ⟨c, hcY, hwc⟩ := hcover ⟨w, hwM⟩ hwB
              have hcard1 : (S c).card = 1 := by
                have hnot2 : ¬ 2 ≤ (S c).card := fun h2 ↦
                  hY2ne ⟨c, Finset.mem_filter.mpr ⟨hcY, h2⟩⟩
                have hpos := (hS_prop c hcY).1.card_pos; omega
              have hemp := (hbranch_bound c hcY).1 hcard1
              have hmem : w ∈ ((S c).image Subtype.val).filter fun z ↦ z ∈ F :=
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨w, hwM⟩, hwc, rfl⟩, hw⟩
              rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
            exact Finset.mem_image.mpr ⟨⟨w, hwBV⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun h ↦ hwc0 (congrArg Subtype.val h),
                fun h ↦ hwy (congrArg Subtype.val h),
                hdeg_BV w hwBV hw (fun c hc ↦ (hY2ne ⟨c, hc⟩).elim)⟩, rfl⟩
      have h1 := Finset.card_le_card hF_sub
      have h2' := Finset.card_insert_le x' (insert c0.1 (FB.image Subtype.val))
      have h3 := Finset.card_insert_le c0.1 (FB.image Subtype.val)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h3
      have hsum_ge2 : 2 ≤ ∑ c ∈ Y, (S c).card := by
        have hge1 : Y.card ≤ ∑ c ∈ Y, (S c).card := by
          calc Y.card = ∑ _c ∈ Y, 1 := by simp
            _ ≤ ∑ c ∈ Y, (S c).card := Finset.sum_le_sum fun c hc ↦ (hS_prop c hc).1.card_pos
        omega
      have hcard3 : 3 ≤ Fintype.card V := by
        have h := (isVertexConnected_iff.mp h2).1
        rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
      omega
  -- Apply `hIH` to `G[BV]` at `k - 3`, get `(c0.1, y)`-path `P` of length `≥ k - 3`,
  -- and prepend `x — x'` + `R` (`x' — S c0 — c0`, length `≥ 2`)!
  obtain ⟨P, hPp, hPl⟩ := hIH (G.induce (BV : Set V)) ⟨c0.1, hc0BV⟩ ⟨y, hyBV⟩
    (fun h ↦ hc0y (congrArg Subtype.val h)) (k - 3) hGB2 hF_BV
    (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
      Prod.Lex.left _ _ (by omega))
  obtain ⟨hSc0_ne, hSc0_disj, hSc0_cl⟩ := hS_prop c0 hc0Y
  let Sc0V : Finset V := (S c0).image Subtype.val
  have hxSc0 : x ∉ Sc0V := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inl hz)
  have hx'Sc0 : x' ∉ Sc0V := fun h ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact z.2 (Or.inr hz)
  have hSc0_disj_BV : ∀ z ∈ Sc0V, z ∉ BV := fun z hzS hzB ↦ by
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨b, hbB, hab⟩ := Finset.mem_image.mp hzB
    exact hSc0_disj a haS ((Subtype.ext hab) ▸ hbB)
  have hc0Sc0 : c0.1 ∉ Sc0V := fun h ↦ hSc0_disj_BV c0.1 h hc0BV
  have hSc0_clV : ∀ a ∈ Sc0V, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ c0.1 → b ∈ Sc0V := by
    intro a ha b hab hbx hbx' hbc
    obtain ⟨aH, haH, rfl⟩ := Finset.mem_image.mp ha
    have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
    exact Finset.mem_image.mpr ⟨⟨b, hbM⟩, hSc0_cl aH haH ⟨b, hbM⟩ hab
      (fun h ↦ hbc (congrArg Subtype.val h)), rfl⟩
  obtain ⟨R, hRp, hRl, hR_in⟩ := exists_isPath_ge_two_in_closed_component_Gx hGx2
    hxx'.ne' hc0x hc0x'.symm (hSc0_ne.image _) hxSc0 hx'Sc0 hc0Sc0 hSc0_clV
  let PG : G.Walk c0.1 y := P.map (Embedding.induce (G := G) (BV : Set V)).toHom
  have hPGp : PG.IsPath := hPp.map Subtype.val_injective
  have hPGlen : PG.length = P.length := Walk.length_map _ _
  have hdisj : ∀ z ∈ R.support, z ∈ PG.support → z = c0.1 := by
    intro z hzR hzP
    have hm : z ∈ (P.map (Embedding.induce (G := G) (BV : Set V)).toHom).support := hzP
    rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm
    by_contra hzc0
    exact hSc0_disj_BV u.1 (hR_in u.1 hzR (fun h ↦ hx'BV (h ▸ u.2)) hzc0) u.2
  have hRP_p : (R.append PG).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hRp.support_nodup, hPGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
    subst hEq
    have haP : a ∈ PG.support := List.mem_of_mem_tail hb
    have hac0 : a = c0.1 := hdisj a ha haP
    rw [hac0] at hb
    have hnd := hPGp.support_nodup
    have hsp : PG.support = c0.1 :: PG.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil PG)).symm
      rwa [Walk.head_support] at h
    rw [hsp, List.nodup_cons] at hnd
    exact hnd.1 hb
  have hx_not : x ∉ (R.append PG).support := fun h ↦ by
    rw [Walk.support_append, List.mem_append] at h
    rcases h with h1 | h1
    · exact hxSc0 (hR_in x h1 hxx'.ne hc0x.symm)
    · have hm : x ∈ (P.map (Embedding.induce (G := G) (BV : Set V)).toHom).support :=
        List.mem_of_mem_tail h1
      rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u, _, hu⟩ := hm
      exact hxBV (hu ▸ u.2)
  exact hno ⟨Walk.cons hxx' (R.append PG), Walk.IsPath.cons hRP_p hx_not,
    by rw [Walk.length_cons, Walk.length_append, hPGlen]; omega⟩

/-! ### 4. Main Theorem: Li–Ning (2021) Theorem 1.1 -/

/-- **Li–Ning (2021) Theorem 1.1**: in any `2`-connected finite simple graph `G` on `n` vertices
and distinct vertices `x, y`, if at least `(n - 1) / 2` vertices outside `{x, y}` have degree at
least `k`, then `G` contains a simple `(x, y)`-path of length at least `k`. -/
theorem exists_isPath_length_ge_of_card_degree_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) {k : ℕ}
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card) :
    ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length := by
  classical
  let rel : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → Prop :=
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
  have hwf : WellFounded rel :=
    WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex wellFounded_lt
        (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  suffices ∀ (m : ℕ × ℕ × ℕ × ℕ),
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
        (x y : W), x ≠ y → ∀ (k : ℕ), G.IsVertexConnected 2 →
        Fintype.card W - 1 ≤
          2 * (Finset.univ.filter fun z : W ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card →
        m = (k, Fintype.card W, (G.edgeFinset.erase s(x, y)).card,
          Fintype.card W ^ 3 - ∑ w : W, G.degree w ^ 2) →
        ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length from
    this (k, Fintype.card V, (G.edgeFinset.erase s(x, y)).card,
        Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2)
      G x y hxy k h2 hF rfl
  intro m
  induction m using hwf.induction with
  | h m ih =>
    intro W _ _ G _ x y hxy k h2 hF hm
    subst hm
    by_contra hno
    -- Base case `k ≤ 1`: `G` is connected, so any simple `(x, y)`-path has length `≥ 1`.
    by_cases hk1 : k ≤ 1
    · have hconn := (isVertexConnected_iff.mp h2).2 (by simp : (∅ : Set W).encard < 2)
      obtain ⟨p⟩ := hconn ⟨x, by simp⟩ ⟨y, by simp⟩
      let q := p.toPath
      let QG : G.Walk x y := q.1.map (Embedding.induce (G := G) (∅ᶜ : Set W)).toHom
      have hlen : QG.length = q.1.length := Walk.length_map _ _
      have hpos : 1 ≤ q.1.length := by
        by_contra h0
        exact hxy (congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := q.1) (by omega)))
      exact hno ⟨QG, q.2.map Subtype.val_injective, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hIH : LiNingIH.{u} k (Fintype.card W) (G.edgeFinset.erase s(x, y)).card
        (Fintype.card W ^ 3 - ∑ w : W, G.degree w ^ 2) :=
      fun {W'} _ _ G' _ x' y' hxy' k' h2' hF' hlt ↦
        ih _ hlt G' x' y' hxy' k' h2' hF' rfl
    have hconn_xy : (G.induce ({x, y}ᶜ : Set W)).Preconnected :=
      liNing_claim1 h2 hxy hk2 hF hno hIH
    -- Base case `k ≤ 4`: discharged by `exists_isPath_length_ge_of_le_four`.
    by_cases hk4 : k ≤ 4
    · exact hno (exists_isPath_length_ge_of_le_four h2 hxy hconn_xy hk4 hF)
    have hk5 : 5 ≤ k := by omega
    -- If `¬ G.Adj x y`, add edge `xy` (strictly decreases `n^3 - ∑ deg^2`) and apply `hIH`.
    by_cases hxy_adj : G.Adj x y
    · -- Minimal counterexample with `G.Adj x y` and `5 ≤ k`: apply Claims 5–9 + Final step!
      let F := Finset.univ.filter fun z : W ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
      change Fintype.card W - 1 ≤ 2 * F.card at hF
      have hGx2 : (G.induce ({x}ᶜ : Set W)).IsVertexConnected 2 :=
        liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
      have ⟨h2F_le, _⟩ := liNing_claim6 h2 hxy hxy_adj hk5 hF hno hIH
      change 2 * F.card ≤ Fintype.card W at h2F_le
      have hcard6 : 6 ≤ Fintype.card W := by
        have h3 : 3 ≤ Fintype.card W := by
          have h := (isVertexConnected_iff.mp h2).1
          rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
        obtain ⟨w, hwF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have := G.degree_lt_card_verts w
        have := (Finset.mem_filter.mp hwF).2.2.2; omega
      -- Since `2 * |F| ≤ n` and `6 ≤ n`, `|F| < n - 2`, so `∃` a non-feasible `u ∉ {x, y}`!
      have hex_u : ∃ u : W, u ≠ x ∧ u ≠ y ∧ G.degree u < k := by
        have hsub : F ⊆ (Finset.univ.erase x).erase y := fun z hz ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.2.1,
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, Finset.mem_univ _⟩⟩
        have hlt : F.card < ((Finset.univ.erase x).erase y).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          omega
        obtain ⟨u, hu, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨huy, huer⟩ := Finset.mem_erase.mp hu
        obtain ⟨hux, _⟩ := Finset.mem_erase.mp huer
        refine ⟨u, hux, huy, ?_⟩
        by_contra hge; push Not at hge
        exact huF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huy, hge⟩)
      obtain ⟨u, hux, huy, hdu⟩ := hex_u
      have hcomm := liNing_claim7 h2 hxy hxy_adj hk5 hF hno hIH hux huy hdu
      have hpos : 0 < ((G.neighborFinset u ∩ G.neighborFinset x).erase y).card := by
        have := Finset.pred_card_le_card_erase
          (s := G.neighborFinset u ∩ G.neighborFinset x) (a := y)
        omega
      obtain ⟨x', hx'⟩ := Finset.card_pos.mp hpos
      obtain ⟨hx'y, hx'inter⟩ := Finset.mem_erase.mp hx'
      obtain ⟨hux', hxx'⟩ := Finset.mem_inter.mp hx'inter
      rw [G.mem_neighborFinset] at hux' hxx'
      obtain ⟨hH_not2, hH_ync⟩ := liNing_claim8 h2 hxy hxy_adj hk5 hF hno hIH
        hxx' hx'y hux'.symm hux huy hdu
      -- `H = G - {x, x'}` is connected (`G - x` is `2`-connected), and `y` is not a cut-vertex!
      let H := G.induce ({x, x'}ᶜ : Set W)
      have hH_conn : H.Preconnected := by
        have hGx_conn := (isVertexConnected_iff.mp hGx2).2
          (by simp : ({⟨x', hxx'.ne'⟩} : Set ({x}ᶜ : Set W)).encard < 2)
        intro a b
        have ha_ne : (⟨a.1, fun h ↦ a.2 (Or.inl h)⟩ : ({x}ᶜ : Set W)) ∈
            ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set W)) :=
          fun h ↦ a.2 (Or.inr (congrArg Subtype.val h))
        have hb_ne : (⟨b.1, fun h ↦ b.2 (Or.inl h)⟩ : ({x}ᶜ : Set W)) ∈
            ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set W)) :=
          fun h ↦ b.2 (Or.inr (congrArg Subtype.val h))
        obtain ⟨p⟩ := hGx_conn ⟨⟨a.1, fun h ↦ a.2 (Or.inl h)⟩, ha_ne⟩
          ⟨⟨b.1, fun h ↦ b.2 (Or.inl h)⟩, hb_ne⟩
        let f : (G.induce ({x}ᶜ : Set W)).induce ({⟨x', hxx'.ne'⟩}ᶜ : Set ({x}ᶜ : Set W)) →g H :=
          ⟨fun z ↦ ⟨z.1.1, by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩⟩, fun {_ _} h ↦ h⟩
        exact ⟨p.map f⟩
      have hy_mem : y ∈ ({x, x'}ᶜ : Set W) := by simp [hxy.symm, hx'y.symm]
      have hy_nc : (H.induce ({(⟨y, hy_mem⟩ : ({x, x'}ᶜ : Set W))}ᶜ :
          Set ({x, x'}ᶜ : Set W))).Preconnected := by
        intro a b
        have haM : a.1.1 ∈ ({x, x', y}ᶜ : Set W) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ a.1.2 (Or.inl h), fun h ↦ a.1.2 (Or.inr h), fun h ↦ a.2 (Subtype.ext h)⟩
        have hbM : b.1.1 ∈ ({x, x', y}ᶜ : Set W) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ b.1.2 (Or.inl h), fun h ↦ b.1.2 (Or.inr h), fun h ↦ b.2 (Subtype.ext h)⟩
        obtain ⟨p⟩ := hH_ync ⟨a.1.1, haM⟩ ⟨b.1.1, hbM⟩
        let f : G.induce ({x, x', y}ᶜ : Set W) →g
            H.induce ({(⟨y, hy_mem⟩ : ({x, x'}ᶜ : Set W))}ᶜ : Set ({x, x'}ᶜ : Set W)) :=
          ⟨fun z ↦ ⟨⟨z.1, by
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h ↦ z.2 (Or.inl h), fun h ↦ z.2 (Or.inr (Or.inl h))⟩⟩,
            fun h ↦ z.2 (Or.inr (Or.inr (congrArg Subtype.val h)))⟩, fun {_ _} h ↦ h⟩
        exact ⟨p.map f⟩
      obtain ⟨B, Y, S, hyB, hNyB, hYsub, hB2, hS_prop, hS_disj, hcover, hYne⟩ :=
        exists_block_decomposition_of_non_cut hH_conn hy_nc
      have hH_card3 : 3 ≤ Fintype.card ({x, x'}ᶜ : Set W) := by
        rw [Fintype.card_of_subtype ((Finset.univ.erase x).erase x') (by simp [and_comm]),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        omega
      have hY_pos : 1 ≤ Y.card := (hYne hH_not2 hH_card3).card_pos
      by_cases hY1 : Y.card = 1
      · exact liNing_claim9_case_singleton h2 hxy hxy_adj hk5 hF hno hIH hxx' hx'y
          hy_mem hyB hNyB hYsub hB2 hS_prop hcover hY1
      · exact liNing_final_step h2 hxy hxy_adj hk5 hF hno hIH hxx'
          hy_mem hyB hYsub hB2 hS_prop hS_disj hcover (by omega)
    · -- `¬ G.Adj x y`: add edge `xy` and apply `hIH`!
      let G' : SimpleGraph W := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      have hG'2 : G'.IsVertexConnected 2 := by
        rw [isVertexConnected_iff] at h2 ⊢
        refine ⟨h2.1, fun K hK a b ↦ ?_⟩
        obtain ⟨p⟩ := h2.2 hK a b
        exact ⟨p.map ⟨id, fun {_ _} h ↦ Or.inl h⟩⟩
      have hdeg_eq : ∀ z : W, z ≠ x → z ≠ y → G'.degree z = G.degree z := by
        intro z hzx hzy
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        congr 1; ext w
        simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        tauto
      have hF' : Fintype.card W - 1 ≤
          2 * (Finset.univ.filter fun z : W ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z).card := by
        have heq : (Finset.univ.filter fun z : W ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z) =
            (Finset.univ.filter fun z : W ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hzx, hzy, hd⟩; exact ⟨hzx, hzy, by rw [hdeg_eq z hzx hzy] at hd; exact hd⟩
          · rintro ⟨hzx, hzy, hd⟩; exact ⟨hzx, hzy, by rw [hdeg_eq z hzx hzy]; exact hd⟩
        rw [heq]; exact hF
      have hedge_eq : (G'.edgeFinset.erase s(x, y)).card = (G.edgeFinset.erase s(x, y)).card := by
        congr 1; ext e
        simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset, G', SimpleGraph.edgeSet_sup,
          Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have hdeg_x : G.degree x + 1 ≤ G'.degree x := by
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        have hsub : insert y (G.neighborFinset x) ⊆ G'.neighborFinset x := fun w hw ↦ by
          rw [G'.mem_neighborFinset]
          rcases Finset.mem_insert.mp hw with rfl | hwG
          · exact Or.inr ⟨Set.mem_singleton _, hxy⟩
          · exact Or.inl ((G.mem_neighborFinset x w).mp hwG)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h ↦ hxy_adj ((G.mem_neighborFinset x y).mp h))] at h1
        exact h1
      have hdeg_le : ∀ w : W, G.degree w ≤ G'.degree w := fun w ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun z hz ↦ (G'.mem_neighborFinset w z).mpr
          (Or.inl ((G.mem_neighborFinset w z).mp hz))
      have hsum_lt : ∑ w : W, G.degree w ^ 2 < ∑ w : W, G'.degree w ^ 2 :=
        Finset.sum_lt_sum (fun w _ ↦ Nat.pow_le_pow_left (hdeg_le w) 2)
          ⟨x, Finset.mem_univ _, by nlinarith⟩
      have hsum_ub : ∑ w : W, G'.degree w ^ 2 ≤ Fintype.card W ^ 3 := by
        calc ∑ w : W, G'.degree w ^ 2
            ≤ ∑ _w : W, Fintype.card W ^ 2 := Finset.sum_le_sum fun w _ ↦
              Nat.pow_le_pow_left (le_of_lt (G'.degree_lt_card_verts w)) 2
          _ = Fintype.card W * Fintype.card W ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = Fintype.card W ^ 3 := by ring
      have hlt_lex :
          Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
            (k, Fintype.card W, (G'.edgeFinset.erase s(x, y)).card,
              Fintype.card W ^ 3 - ∑ w : W, G'.degree w ^ 2)
            (k, Fintype.card W, (G.edgeFinset.erase s(x, y)).card,
              Fintype.card W ^ 3 - ∑ w : W, G.degree w ^ 2) := by
        rw [hedge_eq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (by omega)))
      obtain ⟨P, hPp, hPl⟩ := hIH G' x y hxy k hG'2 hF' (by convert hlt_lex)
      obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge hk2 P hPp hPl
      exact hno ⟨P1, hP1p, hP1l⟩

end PaperLib.SimpleGraph
