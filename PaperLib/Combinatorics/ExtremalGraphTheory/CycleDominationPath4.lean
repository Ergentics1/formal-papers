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
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath4a

/-!
# Li–Ning Theorem 1.1: Claims 6, 7, and 8

Formalizes Claims 6, 7, and 8 of Li and Ning (2021), Theorem 1.1
(*J. Combin. Theory Ser. B* **149**, 166–195).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

variable {V : Type u}

/-! ### 4. Claim 6: Exact Feasible Count and Feasibility of `N_G(x) \ {y}` -/

/-- **Li–Ning Claim 6**: in a minimal counterexample `G` (`G.Adj x y`, `5 ≤ k`),
`2 * |F| ≤ |V|` (so `|F| = ⌈(|V| - 1)/2⌉`) and every vertex in `N_G(x) \ {y}` is feasible. -/
theorem liNing_claim6 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2)) :
    2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card ≤ Fintype.card V ∧
      ∀ x' : V, G.Adj x x' → x' ≠ y → k ≤ G.degree x' := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
  -- Helper: if `x' ∈ N_G(x) \ {y}` and `Fintype.card V - 2 ≤ 2 * (F.erase x').card`, contradiction!
  have hbad : ∀ x' : V, G.Adj x x' → x' ≠ y →
      Fintype.card V - 2 ≤ 2 * (F.erase x').card → False := by
    intro x' hxx' hx'y hcount
    let G' := G.induce ({x}ᶜ : Set V)
    have hF' : Fintype.card ({x}ᶜ : Set V) - 1 ≤
        2 * (Finset.univ.filter fun a : ({x}ᶜ : Set V) ↦
          a ≠ ⟨x', hxx'.ne'⟩ ∧ a ≠ ⟨y, hxy.symm⟩ ∧ k - 1 ≤ G'.degree a).card := by
      have hsub : (F.erase x').card ≤
          (Finset.univ.filter fun a : ({x}ᶜ : Set V) ↦
            a ≠ ⟨x', hxx'.ne'⟩ ∧ a ≠ ⟨y, hxy.symm⟩ ∧ k - 1 ≤ G'.degree a).card := by
        refine Finset.card_le_card_of_injOn
          (fun a ↦ if h : a ≠ x then ⟨a, h⟩ else ⟨y, hxy.symm⟩)
          (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
        · obtain ⟨hax', haF⟩ := Finset.mem_erase.mp ha
          obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp haF).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hax)]
          refine ⟨fun h ↦ hax' (congrArg Subtype.val h), fun h ↦ hay (congrArg Subtype.val h), ?_⟩
          have hdeg : G.degree a - 1 ≤ G'.degree ⟨a, hax⟩ := by
            rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
            have h1 : ((G.neighborFinset a).erase x).card ≤ (G'.neighborFinset ⟨a, hax⟩).card := by
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ≠ x then ⟨b, h⟩ else ⟨y, hxy.symm⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbx, hab⟩ := Finset.mem_erase.mp hb
                rw [G.mem_neighborFinset] at hab
                simp only [Finset.mem_coe, G'.mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbx)]; exact hab
              · obtain ⟨hb1x, _⟩ := Finset.mem_erase.mp hb1
                obtain ⟨hb2x, _⟩ := Finset.mem_erase.mp hb2
                dsimp only at hEq
                rw [dite_eq_left_of_eq_true (eq_true hb1x),
                  dite_eq_left_of_eq_true (eq_true hb2x)] at hEq
                exact congrArg Subtype.val hEq
            have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := x)
            omega
          omega
        · obtain ⟨_, ha1F⟩ := Finset.mem_erase.mp ha1
          obtain ⟨_, ha2F⟩ := Finset.mem_erase.mp ha2
          have h1x := (Finset.mem_filter.mp ha1F).2.1
          have h2x := (Finset.mem_filter.mp ha2F).2.1
          dsimp only at hEq
          rw [dite_eq_left_of_eq_true (eq_true h1x), dite_eq_left_of_eq_true (eq_true h2x)] at hEq
          exact congrArg Subtype.val hEq
      rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    obtain ⟨P, hPp, hPl⟩ := hIH G' ⟨x', hxx'.ne'⟩ ⟨y, hxy.symm⟩
      (fun h ↦ hx'y (congrArg Subtype.val h)) (k - 1) hGx2 hF'
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.left _ _ (by omega))
    let PG : G.Walk x' y := P.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom
    have hx_not : x ∉ PG.support := fun h ↦ by
      have hm : x ∈ (P.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom).support := h
      rw [Walk.support_map, List.mem_map] at hm
      obtain ⟨z, _, hz⟩ := hm; exact z.2 hz
    have hlen : PG.length = P.length := Walk.length_map _ _
    exact hno ⟨Walk.cons hxx' PG, Walk.IsPath.cons (hPp.map Subtype.val_injective) hx_not,
      by rw [Walk.length_cons, hlen]; omega⟩
  refine ⟨?_, ?_⟩
  · by_contra hgt; push Not at hgt
    change Fintype.card V < 2 * F.card at hgt
    have hcl4 : 2 ≤ ((G.neighborFinset x).erase y).card :=
      liNing_claim4 h2 hxy hxy_adj hk5 hF hno hIH
        (fun u hux huy hdu ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu)
    obtain ⟨x', hx'⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
    obtain ⟨hx'y, hxx'⟩ := Finset.mem_erase.mp hx'
    rw [G.mem_neighborFinset] at hxx'
    have h1 := Finset.pred_card_le_card_erase (s := F) (a := x')
    exact hbad x' hxx' hx'y (by omega)
  · intro x' hxx' hx'y
    by_contra hlt; push Not at hlt
    have hx'_notF : x' ∉ F := fun h ↦ by have := (Finset.mem_filter.mp h).2.2.2; omega
    rw [← Finset.erase_eq_of_notMem hx'_notF] at hF
    exact hbad x' hxx' hx'y (by omega)

/-! ### 5. Claim 7: Every Non-Feasible Vertex Has `≥ 2` Common Neighbors with `x` -/

/-- **Li–Ning Claim 7**: in a minimal counterexample `G` (`G.Adj x y`, `5 ≤ k`), every
non-feasible vertex `u ∉ {x, y}` has at least `2` common neighbors with `x`. -/
theorem liNing_claim7 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    {u : V} (hux : u ≠ x) (huy : u ≠ y) (hdu : G.degree u < k) :
    2 ≤ (G.neighborFinset u ∩ G.neighborFinset x).card := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
  have hcl3 := liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
  have ⟨_, hNxF⟩ := liNing_claim6 h2 hxy hxy_adj hk5 hF hno hIH
  have hNyF : ∀ y' : V, G.Adj y y' → y' ≠ x → k ≤ G.degree y' := by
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
    exact (liNing_claim6 h2 hxy.symm hxy_adj.symm hk5 hF' hno' hIH').2
  have hnu_x : ¬ G.Adj x u := fun h ↦ by have := hNxF u h huy; omega
  have hnu_y : ¬ G.Adj y u := fun h ↦ by have := hNyF u h hux; omega
  by_contra hlt; push Not at hlt
  -- Choose `x' ∈ N_G(x) \ {y}` containing the unique common neighbor of `u` and `x` (if any).
  have hex_x' : ∃ x' : V, G.Adj x x' ∧ x' ≠ y ∧
      ∀ z : V, G.Adj u z → G.Adj x z → z = x' := by
    by_cases hne : (G.neighborFinset u ∩ G.neighborFinset x).Nonempty
    · obtain ⟨x', hx'⟩ := hne
      obtain ⟨hux', hxx'⟩ := Finset.mem_inter.mp hx'
      rw [G.mem_neighborFinset] at hux' hxx'
      have hx'y : x' ≠ y := fun h ↦ hnu_y (h ▸ hux'.symm)
      refine ⟨x', hxx', hx'y, fun z huz hxz ↦ ?_⟩
      have hcard1 : (G.neighborFinset u ∩ G.neighborFinset x).card = 1 := by
        have := Finset.card_pos.mpr ⟨x', hx'⟩; omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
      have h1 : x' ∈ ({t} : Finset V) := ht ▸ hx'
      have h2 : z ∈ ({t} : Finset V) := ht ▸ Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u z).mpr huz, (G.mem_neighborFinset x z).mpr hxz⟩
      rw [Finset.mem_singleton] at h1 h2; exact h2.trans h1.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcl4 := liNing_claim4 h2 hxy hxy_adj hk5 hF hno hIH
        (fun w hwx hwy hdw ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hwx hwy hdw)
      obtain ⟨x', hx'⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
      obtain ⟨hx'y, hxx'⟩ := Finset.mem_erase.mp hx'
      rw [G.mem_neighborFinset] at hxx'
      refine ⟨x', hxx', hx'y, fun z huz hxz ↦ ?_⟩
      have hm : z ∈ G.neighborFinset u ∩ G.neighborFinset x := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u z).mpr huz, (G.mem_neighborFinset x z).mpr hxz⟩
      rw [hne] at hm; exact (Finset.notMem_empty _ hm).elim
  obtain ⟨x', hxx', hx'y, huniq⟩ := hex_x'
  -- `G' = G - {x, u}` is `2`-connected by Lemma 3.2(v) on `G - x`!
  have hcard6 : 6 ≤ Fintype.card V := by
    have h1 := Finset.card_le_card (show F ⊆ (Finset.univ.erase x).erase y from fun w hw ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.2.1,
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩⟩)
    have hFne : F.Nonempty := Finset.card_pos.mp (by
      have h3 : 3 ≤ Fintype.card V := by
        have h := (isVertexConnected_iff.mp h2).1
        rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
      omega)
    obtain ⟨w, hwF⟩ := hFne
    have := G.degree_lt_card_verts w
    have := (Finset.mem_filter.mp hwF).2.2.2; omega
  have hGx_card4 : 4 ≤ Fintype.card ({x}ᶜ : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  let Gx := G.induce ({x}ᶜ : Set V)
  have hu_cl_Gx : ∀ a ∈ Gx.neighborFinset ⟨u, hux⟩, ∀ b ∈ Gx.neighborFinset ⟨u, hux⟩,
      a ≠ b → Gx.Adj a b := fun a ha b hb hab ↦ by
    rw [Gx.mem_neighborFinset] at ha hb
    exact hcl3 a.1 ((G.mem_neighborFinset u a.1).mpr ha)
      b.1 ((G.mem_neighborFinset u b.1).mpr hb) (fun h ↦ hab (Subtype.ext h))
  have hGxu_2_raw :
      (Gx.induce ({(⟨u, hux⟩ : ({x}ᶜ : Set V))}ᶜ : Set ({x}ᶜ : Set V))).IsVertexConnected 2 :=
    isVertexConnected_two_erase_of_isClique_neighborFinset hGx2 hGx_card4 hu_cl_Gx
  let U : Finset V := (Finset.univ.erase x).erase u
  let G' := G.induce (U : Set V)
  have hG'2 : G'.IsVertexConnected 2 := by
    let e : Gx.induce ({(⟨u, hux⟩ : ({x}ᶜ : Set V))}ᶜ : Set ({x}ᶜ : Set V)) ≃g G' :=
      { toFun := fun a ↦ ⟨a.1.1, Finset.mem_erase.mpr
          ⟨fun h ↦ a.2 (Subtype.ext h), Finset.mem_erase.mpr ⟨a.1.2, Finset.mem_univ _⟩⟩⟩
        invFun := fun a ↦ ⟨⟨a.1, (Finset.mem_erase.mp (Finset.mem_erase.mp a.2).2).1⟩,
          fun h ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact isVertexConnected_two_of_iso e hGxu_2_raw
  have hx'U : x' ∈ U := Finset.mem_erase.mpr ⟨fun h ↦ hnu_x (h ▸ hxx'),
    Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩⟩
  have hyU : y ∈ U := Finset.mem_erase.mpr ⟨huy.symm,
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩
  -- Every `a ∈ F.erase x'` has at most ONE neighbor in `{x, u}`, so `deg_{G'}(a) ≥ k - 1`!
  have hF'_le : Fintype.card (U : Set V) - 1 ≤
      2 * (Finset.univ.filter fun a : (U : Set V) ↦
        a ≠ ⟨x', hx'U⟩ ∧ a ≠ ⟨y, hyU⟩ ∧ k - 1 ≤ G'.degree a).card := by
    have hsub : (F.erase x').card ≤
        (Finset.univ.filter fun a : (U : Set V) ↦
          a ≠ ⟨x', hx'U⟩ ∧ a ≠ ⟨y, hyU⟩ ∧ k - 1 ≤ G'.degree a).card := by
      refine Finset.card_le_card_of_injOn
        (fun a ↦ if h : a ∈ U then ⟨a, h⟩ else ⟨y, hyU⟩)
        (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
      · obtain ⟨hax', haF⟩ := Finset.mem_erase.mp ha
        obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp haF).2
        have hau : a ≠ u := fun h ↦ by subst h; omega
        have haU : a ∈ U :=
          Finset.mem_erase.mpr ⟨hau, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true haU)]
        refine ⟨fun h ↦ hax' (congrArg Subtype.val h), fun h ↦ hay (congrArg Subtype.val h), ?_⟩
        -- Either `¬ G.Adj a x` or `¬ G.Adj a u` (by `huniq` and `a ≠ x'`)!
        have hnot_both : ¬ G.Adj a x ∨ ¬ G.Adj a u := by
          by_contra hboth; push Not at hboth
          exact hax' (huniq a hboth.2.symm hboth.1.symm)
        have hdeg : G.degree a - 1 ≤ G'.degree ⟨a, haU⟩ := by
          rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
          rcases hnot_both with hnx | hnu'
          · have h1 : ((G.neighborFinset a).erase u).card ≤ (G'.neighborFinset ⟨a, haU⟩).card := by
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ∈ U then ⟨b, h⟩ else ⟨y, hyU⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbu, hab⟩ := Finset.mem_erase.mp hb
                rw [G.mem_neighborFinset] at hab
                have hbx : b ≠ x := fun h ↦ hnx (h ▸ hab)
                have hbU : b ∈ U := Finset.mem_erase.mpr
                  ⟨hbu, Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩⟩
                simp only [Finset.mem_coe, G'.mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbU)]; exact hab
              · obtain ⟨hb1u, hab1⟩ := Finset.mem_erase.mp hb1
                obtain ⟨hb2u, hab2⟩ := Finset.mem_erase.mp hb2
                rw [G.mem_neighborFinset] at hab1 hab2
                have hb1U : b1 ∈ U := Finset.mem_erase.mpr
                  ⟨hb1u, Finset.mem_erase.mpr ⟨fun h ↦ hnx (h ▸ hab1), Finset.mem_univ _⟩⟩
                have hb2U : b2 ∈ U := Finset.mem_erase.mpr
                  ⟨hb2u, Finset.mem_erase.mpr ⟨fun h ↦ hnx (h ▸ hab2), Finset.mem_univ _⟩⟩
                dsimp only at hEq
                rw [dite_eq_left_of_eq_true (eq_true hb1U),
                  dite_eq_left_of_eq_true (eq_true hb2U)] at hEq
                exact congrArg Subtype.val hEq
            have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := u)
            omega
          · have h1 : ((G.neighborFinset a).erase x).card ≤ (G'.neighborFinset ⟨a, haU⟩).card := by
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ∈ U then ⟨b, h⟩ else ⟨y, hyU⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbx, hab⟩ := Finset.mem_erase.mp hb
                rw [G.mem_neighborFinset] at hab
                have hbu : b ≠ u := fun h ↦ hnu' (h ▸ hab)
                have hbU : b ∈ U := Finset.mem_erase.mpr
                  ⟨hbu, Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩⟩
                simp only [Finset.mem_coe, G'.mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbU)]; exact hab
              · obtain ⟨hb1x, hab1⟩ := Finset.mem_erase.mp hb1
                obtain ⟨hb2x, hab2⟩ := Finset.mem_erase.mp hb2
                rw [G.mem_neighborFinset] at hab1 hab2
                have hb1U : b1 ∈ U := Finset.mem_erase.mpr
                  ⟨fun h ↦ hnu' (h ▸ hab1), Finset.mem_erase.mpr ⟨hb1x, Finset.mem_univ _⟩⟩
                have hb2U : b2 ∈ U := Finset.mem_erase.mpr
                  ⟨fun h ↦ hnu' (h ▸ hab2), Finset.mem_erase.mpr ⟨hb2x, Finset.mem_univ _⟩⟩
                dsimp only at hEq
                rw [dite_eq_left_of_eq_true (eq_true hb1U),
                  dite_eq_left_of_eq_true (eq_true hb2U)] at hEq
                exact congrArg Subtype.val hEq
            have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := x)
            omega
        omega
      · obtain ⟨_, ha1F⟩ := Finset.mem_erase.mp ha1
        obtain ⟨_, ha2F⟩ := Finset.mem_erase.mp ha2
        have h1u : a1 ≠ u := fun h ↦ by subst h; have := (Finset.mem_filter.mp ha1F).2.2.2; omega
        have h2u : a2 ≠ u := fun h ↦ by subst h; have := (Finset.mem_filter.mp ha2F).2.2.2; omega
        have h1U : a1 ∈ U := Finset.mem_erase.mpr
          ⟨h1u, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha1F).2.1, Finset.mem_univ _⟩⟩
        have h2U : a2 ∈ U := Finset.mem_erase.mpr
          ⟨h2u, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha2F).2.1, Finset.mem_univ _⟩⟩
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true h1U), dite_eq_left_of_eq_true (eq_true h2U)] at hEq
        exact congrArg Subtype.val hEq
    rw [Fintype.card_of_subtype U (fun _ ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have h1 := Finset.pred_card_le_card_erase (s := F) (a := x')
    omega
  obtain ⟨P, hPp, hPl⟩ := hIH G' ⟨x', hx'U⟩ ⟨y, hyU⟩ (fun h ↦ hx'y (congrArg Subtype.val h))
    (k - 1) hG'2 hF'_le
    (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
      Prod.Lex.left _ _ (by omega))
  let PG : G.Walk x' y := P.map (Embedding.induce (G := G) (U : Set V)).toHom
  have hx_not : x ∉ PG.support := fun h ↦ by
    have hm : x ∈ (P.map (Embedding.induce (G := G) (U : Set V)).toHom).support := h
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨z, _, hz⟩ := hm
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp z.2).2).1 hz
  have hlen : PG.length = P.length := Walk.length_map _ _
  exact hno ⟨Walk.cons hxx' PG, Walk.IsPath.cons (hPp.map Subtype.val_injective) hx_not,
    by rw [Walk.length_cons, hlen]; omega⟩

/-! ### 6. Claim 8: `G - {x, x'}` is Separable and `y` is Not a Cut-Vertex -/

/-- **Li–Ning Claim 8**: if `x' ∈ N_G(x) \ {y}` has a non-feasible neighbor `x''`, then
`G - {x, x'}` is separable and `y` is not a cut-vertex of `G - {x, x'}`. -/
theorem liNing_claim8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    {x' x'' : V} (hxx' : G.Adj x x') (hx'y : x' ≠ y)
    (hx'x'' : G.Adj x' x'') (hx''x : x'' ≠ x) (hx''y : x'' ≠ y) (hdx'' : G.degree x'' < k) :
    ¬ (G.induce ({x, x'}ᶜ : Set V)).IsVertexConnected 2 ∧
      (G.induce ({x, x', y}ᶜ : Set V)).Preconnected := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hGx2 : (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 :=
    liNing_claim5 h2 hxy hxy_adj hk5 hF hno hIH
  have hcl3 : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b :=
    fun u hux huy hdu ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
  have hNyF : ∀ y' : V, G.Adj y y' → y' ≠ x → k ≤ G.degree y' := by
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
    exact (liNing_claim6 h2 hxy.symm hxy_adj.symm hk5 hF' hno' hIH').2
  refine ⟨?_, ?_⟩
  · -- Part 1: `G' = G - {x, x'}` cannot be `2`-connected!
    intro hG'2
    let G' := G.induce ({x, x'}ᶜ : Set V)
    have hx''_mem : x'' ∈ ({x, x'}ᶜ : Set V) := by
      simp [hx''x, hx'x''.ne']
    have hy_mem : y ∈ ({x, x'}ᶜ : Set V) := by
      simp [hxy.symm, hx'y.symm]
    have hF'_le : Fintype.card ({x, x'}ᶜ : Set V) - 1 ≤
        2 * (Finset.univ.filter fun a : ({x, x'}ᶜ : Set V) ↦
          a ≠ ⟨x'', hx''_mem⟩ ∧ a ≠ ⟨y, hy_mem⟩ ∧ k - 2 ≤ G'.degree a).card := by
      have hsub : (F.erase x').card ≤
          (Finset.univ.filter fun a : ({x, x'}ᶜ : Set V) ↦
            a ≠ ⟨x'', hx''_mem⟩ ∧ a ≠ ⟨y, hy_mem⟩ ∧ k - 2 ≤ G'.degree a).card := by
        refine Finset.card_le_card_of_injOn
          (fun a ↦ if h : a ∈ ({x, x'}ᶜ : Set V) then ⟨a, h⟩ else ⟨y, hy_mem⟩)
          (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
        · obtain ⟨hax', haF⟩ := Finset.mem_erase.mp ha
          obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp haF).2
          have haM : a ∈ ({x, x'}ᶜ : Set V) := by simp [hax, hax']
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true haM)]
          refine ⟨fun h ↦ by have : a = x'' := congrArg Subtype.val h; subst this; omega,
            fun h ↦ hay (congrArg Subtype.val h), ?_⟩
          have hdeg : G.degree a - 2 ≤ G'.degree ⟨a, haM⟩ := by
            rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
            have h1 : (((G.neighborFinset a).erase x).erase x').card ≤
                (G'.neighborFinset ⟨a, haM⟩).card := by
              refine Finset.card_le_card_of_injOn
                (fun b ↦ if h : b ∈ ({x, x'}ᶜ : Set V) then ⟨b, h⟩ else ⟨y, hy_mem⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
              · obtain ⟨hbx', hber⟩ := Finset.mem_erase.mp hb
                obtain ⟨hbx, hab⟩ := Finset.mem_erase.mp hber
                rw [G.mem_neighborFinset] at hab
                have hbM : b ∈ ({x, x'}ᶜ : Set V) := by simp [hbx, hbx']
                simp only [Finset.mem_coe, G'.mem_neighborFinset]
                rw [dite_eq_left_of_eq_true (eq_true hbM)]; exact hab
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
          rw [dite_eq_left_of_eq_true (eq_true h1M), dite_eq_left_of_eq_true (eq_true h2M)] at hEq
          exact congrArg Subtype.val hEq
      rw [Fintype.card_of_subtype ((Finset.univ.erase x).erase x') (by simp [and_comm]),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      have h1 := Finset.pred_card_le_card_erase (s := F) (a := x')
      omega
    obtain ⟨P, hPp, hPl⟩ := hIH G' ⟨x'', hx''_mem⟩ ⟨y, hy_mem⟩
      (fun h ↦ hx''y (congrArg Subtype.val h)) (k - 2) hG'2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.left _ _ (by omega))
    let PG : G.Walk x'' y := P.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom
    have hx'_not : x' ∉ PG.support := fun h ↦ by
      have hm : x' ∈ (P.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support := h
      rw [Walk.support_map, List.mem_map] at hm
      obtain ⟨z, _, hz⟩ := hm; exact z.2 (Or.inr hz)
    have hx_not : x ∉ (Walk.cons hx'x'' PG).support := fun h ↦ by
      rw [Walk.support_cons, List.mem_cons] at h
      rcases h with h1 | h1
      · exact hxx'.ne h1
      · have hm : x ∈ (P.map (Embedding.induce (G := G) ({x, x'}ᶜ : Set V)).toHom).support := h1
        rw [Walk.support_map, List.mem_map] at hm
        obtain ⟨z, _, hz⟩ := hm; exact z.2 (Or.inl hz)
    have hlen : PG.length = P.length := Walk.length_map _ _
    exact hno ⟨Walk.cons hxx' (Walk.cons hx'x'' PG),
      Walk.IsPath.cons (Walk.IsPath.cons (hPp.map Subtype.val_injective) hx'_not) hx_not,
      by rw [Walk.length_cons, Walk.length_cons, hlen]; omega⟩
  · -- Part 2: `G - {x, x', y}` is connected!
    by_contra hdisc
    have hex : ∃ a b : ({x, x', y}ᶜ : Set V),
        ¬ (G.induce ({x, x', y}ᶜ : Set V)).Reachable a b := by
      by_contra hall; push Not at hall; exact hdisc hall
    obtain ⟨a0, b0, hab0⟩ := hex
    -- Partition `V \ {x, x', y}` into two nonempty closed unions of components `S₁, S₂`!
    let S₁ : Finset V := Finset.univ.filter fun z ↦
      ∃ (hz : z ∈ ({x, x', y}ᶜ : Set V)), (G.induce ({x, x', y}ᶜ : Set V)).Reachable a0 ⟨z, hz⟩
    let S₂ : Finset V := (((Finset.univ.erase x).erase x').erase y) \ S₁
    have hS_basic : ∀ (Si : Finset V), (Si = S₁ ∨ Si = S₂) →
        Si.Nonempty ∧ x ∉ Si ∧ x' ∉ Si ∧ y ∉ Si ∧
        (∀ a ∈ Si, ∀ b : V, G.Adj a b → b ≠ x → b ≠ x' → b ≠ y → b ∈ Si) := by
      rintro Si (rfl | rfl)
      · refine ⟨⟨a0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a0.2, Reachable.refl _⟩⟩,
          fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inl rfl),
          fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inr (Or.inl rfl)),
          fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inr (Or.inr rfl)),
          fun a ha b hab hbx hbx' hby ↦ ?_⟩
        obtain ⟨haM, hra⟩ := (Finset.mem_filter.mp ha).2
        have hbM : b ∈ ({x, x', y}ᶜ : Set V) := by simp [hbx, hbx', hby]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbM,
          hra.trans (Adj.reachable
            (show (G.induce ({x, x', y}ᶜ : Set V)).Adj ⟨a, haM⟩ ⟨b, hbM⟩ from hab))⟩
      · refine ⟨⟨b0.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ b0.2 (Or.inr (Or.inr h)), Finset.mem_erase.mpr
              ⟨fun h ↦ b0.2 (Or.inr (Or.inl h)), Finset.mem_erase.mpr
                ⟨fun h ↦ b0.2 (Or.inl h), Finset.mem_univ _⟩⟩⟩,
            fun h ↦ hab0 (Finset.mem_filter.mp h).2.2⟩⟩,
          fun h ↦ by have := (Finset.mem_sdiff.mp h).1; simp at this,
          fun h ↦ by have := (Finset.mem_sdiff.mp h).1; simp at this,
          fun h ↦ by have := (Finset.mem_sdiff.mp h).1; simp at this,
          fun a ha b hab hbx hbx' hby ↦ ?_⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr
          ⟨hbx', Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩⟩⟩, fun hbS₁ ↦ ?_⟩
        obtain ⟨hbM, hrb⟩ := (Finset.mem_filter.mp hbS₁).2
        have haM : a ∈ ({x, x', y}ᶜ : Set V) := by
          have := (Finset.mem_sdiff.mp ha).1; simp at this ⊢; tauto
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haM,
          hrb.trans (Adj.reachable
            (show (G.induce ({x, x', y}ᶜ : Set V)).Adj ⟨b, hbM⟩ ⟨a, haM⟩ from hab.symm))⟩)
    -- Step A: each `Si` (`i = 1, 2`) has a non-feasible vertex `vi ∈ Si`, AND therefore an
    -- `(x, x')`-path of length `≥ 2` with all internal vertices in `Si`!
    have hSi_props : ∀ (Si : Finset V), (Si = S₁ ∨ Si = S₂) →
        (∃ v ∈ Si, v ∉ F) ∧
        (∃ Q : G.Walk x x', Q.IsPath ∧ 2 ≤ Q.length ∧
          ∀ z ∈ Q.support, z ≠ x → z ≠ x' → z ∈ Si) := by
      intro Si hSi
      obtain ⟨hSi_ne, hxSi, hx'Si, hySi, hSi_cl⟩ := hS_basic Si hSi
      -- First: `Si` contains a non-feasible vertex `v ∈ Si` (else `Gi = G[Si ∪ {x', y}] + x'y`
      -- gives an `(x', y)`-path of length `≥ k - 1`, so `xx'P` has length `≥ k`!).
      have hex_nf : ∃ v ∈ Si, v ∉ F := by
        by_contra hall; push Not at hall
        have hSi2 : 2 ≤ Si.card := by
          by_contra hlt
          have h1 : Si.card = 1 := by have := hSi_ne.card_pos; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
          have hwF : w ∈ F := hall w (hw ▸ Finset.mem_singleton_self _)
          have hdw3 : G.degree w ≤ 3 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsubN : G.neighborFinset w ⊆ {x, x', y} := fun b hb ↦ by
              rw [G.mem_neighborFinset] at hb
              by_cases hbx : b = x
              · exact hbx ▸ Finset.mem_insert_self _ _
              · by_cases hbx' : b = x'
                · exact hbx' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · by_cases hby : b = y
                  · exact Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hby))
                  · exfalso
                    have hbSi := hSi_cl w (hw ▸ Finset.mem_singleton_self _) b hb hbx hbx' hby
                    rw [hw, Finset.mem_singleton] at hbSi; exact hb.ne' hbSi
            have h1' := Finset.card_le_card hsubN
            have h2' := Finset.card_insert_le x {x', y}
            have h3' := Finset.card_insert_le x' {y}
            simp at h3'; omega
          have := (Finset.mem_filter.mp hwF).2.2.2; omega
        -- `G - x` is `2`-connected, so `Gi = (G - x)[Si ∪ {x', y}] + x'y` is `2`-connected!
        let SiH : Finset ({x}ᶜ : Set V) := Si.attach.image fun a ↦
          ⟨a.1, fun h ↦ hxSi (h ▸ a.2)⟩
        have hSiH_ne : SiH.Nonempty := by
          obtain ⟨w, hw⟩ := hSi_ne
          exact ⟨⟨w, fun h ↦ hxSi (h ▸ hw)⟩,
            Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hx'SiH : (⟨x', hxx'.ne'⟩ : ({x}ᶜ : Set V)) ∉ SiH := fun h ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
          have h1 : a.1 = x' := congrArg Subtype.val ha
          exact hx'Si (h1 ▸ a.2)
        have hySiH : (⟨y, hxy.symm⟩ : ({x}ᶜ : Set V)) ∉ SiH := fun h ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
          have h1 : a.1 = y := congrArg Subtype.val ha
          exact hySi (h1 ▸ a.2)
        have hSiH_cl : ∀ a ∈ SiH, ∀ b : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Adj a b →
            b ≠ ⟨x', hxx'.ne'⟩ → b ≠ ⟨y, hxy.symm⟩ → b ∈ SiH := by
          intro a ha b hab hbx' hby
          obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp ha
          have hbSi := hSi_cl a0.1 a0.2 b.1 hab b.2
            (fun h ↦ hbx' (Subtype.ext h)) (fun h ↦ hby (Subtype.ext h))
          exact Finset.mem_image.mpr ⟨⟨b.1, hbSi⟩, Finset.mem_attach _ _, rfl⟩
        let Ui : Finset V := insert x' (insert y Si)
        let Gi : SimpleGraph (Ui : Set V) :=
          (G.induce (Ui : Set V)) ⊔ SimpleGraph.fromEdgeSet
            {s(⟨x', Finset.mem_insert_self _ _⟩,
              ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
        have hGi2 : Gi.IsVertexConnected 2 := by
          have hraw := isVertexConnected_two_of_two_cut_add_edge hGx2
            (fun h ↦ hx'y (congrArg Subtype.val h)) hSiH_ne hx'SiH hySiH hSiH_cl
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
                · exact fun h ↦ hxx'.ne' (h1.symm.trans h)
                · rcases Finset.mem_insert.mp h1 with h2 | h2
                  · exact fun h ↦ hxy.symm (h2.symm.trans h)
                  · exact fun h ↦ hxSi (h ▸ h2)⟩, by
                rcases Finset.mem_insert.mp a.2 with h1 | h1
                · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
                · rcases Finset.mem_insert.mp h1 with h2 | h2
                  · exact Finset.mem_insert_of_mem
                      (Finset.mem_insert.mpr (Or.inl (Subtype.ext h2)))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨⟨a.1, h2⟩, Finset.mem_attach _ _,
                        Subtype.ext rfl⟩))⟩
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
                      have h2' : b.1.1 = y := congrArg Subtype.val h2
                      exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                        (Or.inl ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
                    · have h1' : a.1.1 = y := congrArg Subtype.val h1
                      have h2' : b.1.1 = x' := congrArg Subtype.val h2
                      exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                        (Or.inr ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
                · rintro (hG | ⟨hm, hne⟩)
                  · exact Or.inl hG
                  · right
                    refine ⟨?_, fun h ↦ hne (Subtype.ext (Subtype.ext
                      (congrArg (fun z : (Ui : Set V) ↦ z.1) h)))⟩
                    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · have h1' : a.1.1 = x' := congrArg (fun z ↦ z.1.1) h1
                      have h2' : b.1.1 = y := congrArg (fun z ↦ z.1.1) h2
                      exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                        (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                    · have h1' : a.1.1 = y := congrArg (fun z ↦ z.1.1) h1
                      have h2' : b.1.1 = x' := congrArg (fun z ↦ z.1.1) h2
                      exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                        (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) } hraw
        have hF'_le : Fintype.card (Ui : Set V) - 1 ≤
            2 * (Finset.univ.filter fun a : (Ui : Set V) ↦
              a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
              a ≠ ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
              k - 1 ≤ Gi.degree a).card := by
          have hsub : Si.card ≤ (Finset.univ.filter fun a : (Ui : Set V) ↦
              a ≠ ⟨x', Finset.mem_insert_self _ _⟩ ∧
              a ≠ ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ ∧
              k - 1 ≤ Gi.degree a).card := by
            refine Finset.card_le_card_of_injOn
              (fun w ↦ if h : w ∈ Ui then ⟨w, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
              (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
            · have hwUi : w ∈ Ui := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [dite_eq_left_of_eq_true (eq_true hwUi)]
              refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'Si (h1 ▸ hw),
                fun h ↦ by have h1 : w = y := congrArg Subtype.val h; exact hySi (h1 ▸ hw), ?_⟩
              have hdw : k ≤ G.degree w := (Finset.mem_filter.mp (hall w hw)).2.2.2
              have hdeg : G.degree w - 1 ≤ Gi.degree ⟨w, hwUi⟩ := by
                rw [← G.card_neighborFinset_eq_degree, ← Gi.card_neighborFinset_eq_degree]
                have h1 : ((G.neighborFinset w).erase x).card ≤
                    (Gi.neighborFinset ⟨w, hwUi⟩).card := by
                  refine Finset.card_le_card_of_injOn
                    (fun b ↦ if h : b ∈ Ui then ⟨b, h⟩ else ⟨x', Finset.mem_insert_self _ _⟩)
                    (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
                  · obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb
                    rw [G.mem_neighborFinset] at hwb
                    have hbUi : b ∈ Ui := by
                      by_cases hbx' : b = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hby : b = y
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hSi_cl w hw b hwb hbx hbx' hby))
                    simp only [Finset.mem_coe, Gi.mem_neighborFinset]
                    rw [dite_eq_left_of_eq_true (eq_true hbUi)]; exact Or.inl hwb
                  · obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1
                    obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2
                    rw [G.mem_neighborFinset] at hwb1 hwb2
                    have hb1Ui : b1 ∈ Ui := by
                      by_cases hbx' : b1 = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hby : b1 = y
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hSi_cl w hw b1 hwb1 hb1x hbx' hby))
                    have hb2Ui : b2 ∈ Ui := by
                      by_cases hbx' : b2 = x'
                      · exact Finset.mem_insert.mpr (Or.inl hbx')
                      · by_cases hby : b2 = y
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (hSi_cl w hw b2 hwb2 hb2x hbx' hby))
                    dsimp only at hEq
                    rw [dite_eq_left_of_eq_true (eq_true hb1Ui),
                      dite_eq_left_of_eq_true (eq_true hb2Ui)] at hEq
                    exact congrArg Subtype.val hEq
                have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
                omega
              omega
            · have ha1Ui : a1 ∈ Ui := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1)
              have ha2Ui : a2 ∈ Ui := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2)
              dsimp only at hEq
              rw [dite_eq_left_of_eq_true (eq_true ha1Ui),
                dite_eq_left_of_eq_true (eq_true ha2Ui)] at hEq
              exact congrArg Subtype.val hEq
          rw [Fintype.card_of_subtype Ui (fun _ ↦ by simp),
            Finset.card_insert_of_notMem (by simp [hx'y, hx'Si]),
            Finset.card_insert_of_notMem hySi]
          omega
        obtain ⟨P, hPp, hPl⟩ := hIH Gi ⟨x', Finset.mem_insert_self _ _⟩
          ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          (fun h ↦ hx'y (congrArg Subtype.val h)) (k - 1) hGi2 hF'_le
          (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
            Prod.Lex.left _ _ (by omega))
        obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 1) P hPp hPl
        let PG : G.Walk x' y := P1.map (Embedding.induce (G := G) (Ui : Set V)).toHom
        have hx_not : x ∉ PG.support := fun h ↦ by
          have hm : x ∈ (P1.map (Embedding.induce (G := G) (Ui : Set V)).toHom).support := h
          rw [Walk.support_map, List.mem_map] at hm
          obtain ⟨z, _, hz⟩ := hm
          rcases Finset.mem_insert.mp z.2 with h1 | h1
          · exact hxx'.ne (hz.symm.trans h1)
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact hxy (hz.symm.trans h2)
            · exact hxSi (hz ▸ h2)
        have hlen : PG.length = P1.length := Walk.length_map _ _
        exact hno ⟨Walk.cons hxx' PG, Walk.IsPath.cons (hP1p.map Subtype.val_injective) hx_not,
          by rw [Walk.length_cons, hlen]; omega⟩
      refine ⟨hex_nf, ?_⟩
      -- Second: using `v ∈ Si \ F` and Claim 7 (`2 ≤ |N(v) ∩ N(x)|`), `x` has a neighbor `w ∈ Si`!
      obtain ⟨v, hvSi, hvNF⟩ := hex_nf
      have hvx : v ≠ x := fun h ↦ hxSi (h ▸ hvSi)
      have hvy : v ≠ y := fun h ↦ hySi (h ▸ hvSi)
      have hdv : G.degree v < k := by
        by_contra hge; push Not at hge
        exact hvNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, hvy, hge⟩)
      have hcomm := liNing_claim7 h2 hxy hxy_adj hk5 hF hno hIH hvx hvy hdv
      have hpos : 0 < ((G.neighborFinset v ∩ G.neighborFinset x).erase x').card := by
        have := Finset.pred_card_le_card_erase
          (s := G.neighborFinset v ∩ G.neighborFinset x) (a := x')
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwx', hwinter⟩ := Finset.mem_erase.mp hw
      obtain ⟨hvw, hxw⟩ := Finset.mem_inter.mp hwinter
      rw [G.mem_neighborFinset] at hvw hxw
      have hwy : w ≠ y := fun h ↦ by have := hNyF v (h ▸ hvw.symm) hvx; omega
      have hwSi : w ∈ Si := hSi_cl v hvSi w hvw hxw.ne' hwx' hwy
      -- Take a simple path from `w` to `x'` in `G - {x, y}`? Wait: `G - x` is `2`-connected, so
      -- `G - {x, y}` is connected! Take a simple path from `w` to `x'` in `G - {x, y}`!
      have hGxy_conn : (G.induce ({x, y}ᶜ : Set V)).Preconnected :=
        liNing_claim1 h2 hxy (by omega) hF hno hIH
      have hwM : w ∈ ({x, y}ᶜ : Set V) := by simp [hxw.ne', hwy]
      have hx'M : x' ∈ ({x, y}ᶜ : Set V) := by simp [hxx'.ne', hx'y]
      obtain ⟨p⟩ := hGxy_conn ⟨w, hwM⟩ ⟨x', hx'M⟩
      let q := p.toPath
      have hq_in : ∀ z ∈ q.1.support, z.1 ≠ x' → z.1 ∈ Si := by
        suffices ∀ {p1 p2 : ({x, y}ᶜ : Set V)} (r : (G.induce ({x, y}ᶜ : Set V)).Walk p1 p2),
            r.IsPath → p1.1 ∈ Si → p2.1 = x' → ∀ z ∈ r.support, z.1 ≠ x' → z.1 ∈ Si from
          this q.1 q.2 hwSi rfl
        intro p1 p2 r hr hp1 hp2
        induction r with
        | nil => intro z hz _; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hp1
        | @cons p1 p3 p2 hp rest ih =>
          intro z hz hzx'
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hp1
          · by_cases hp3x' : p3.1 = x'
            · have hp32 : p3 = p2 := Subtype.ext (hp3x'.trans hp2.symm)
              subst hp32
              have hrest0 : rest.length = 0 := by
                by_contra hpos
                cases rest with
                | nil => exact hpos rfl
                | @cons _ e _ _ rest2 =>
                  have hnd := hr.of_cons.support_nodup
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 rest2.end_mem_support
              cases rest with
              | nil =>
                rw [Walk.support_nil, List.mem_singleton] at hz
                exact (hzx' (hz ▸ hp3x')).elim
              | cons _ _ => simp at hrest0
            · have hp3x : p3.1 ≠ x := fun h ↦ p3.2 (Or.inl h)
              have hp3y : p3.1 ≠ y := fun h ↦ p3.2 (Or.inr h)
              exact ih hr.of_cons (hSi_cl p1.1 hp1 p3.1 hp hp3x hp3x' hp3y) hp2 z hz hzx'
      let qG : G.Walk w x' := q.1.map (Embedding.induce (G := G) ({x, y}ᶜ : Set V)).toHom
      have hx_not : x ∉ qG.support := fun h ↦ by
        have hm : x ∈ (q.1.map (Embedding.induce (G := G) ({x, y}ᶜ : Set V)).toHom).support := h
        rw [Walk.support_map, List.mem_map] at hm
        obtain ⟨z, _, hz⟩ := hm; exact z.2 (Or.inl hz)
      have hqlen : qG.length = q.1.length := Walk.length_map _ _
      refine ⟨Walk.cons hxw qG, Walk.IsPath.cons (q.2.map Subtype.val_injective) hx_not, ?_, ?_⟩
      · rw [Walk.length_cons, hqlen]
        have hpos : 1 ≤ q.1.length := by
          by_contra h0
          exact hwx' (congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := q.1) (by omega)))
        omega
      · intro z hz hzx hzx'
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (hzx rfl).elim
        · have hm : z ∈ (q.1.map (Embedding.induce (G := G) ({x, y}ᶜ : Set V)).toHom).support := hz
          rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u1, hu1, rfl⟩ := hm
          exact hq_in u1 hu1 hzx'
    -- Fact 2: for `i = 1, 2`, `2 * (Si ∩ F).card ≤ Si.card - 1`!
    have hFact2 : ∀ (Si Sj : Finset V), (Si = S₁ ∧ Sj = S₂ ∨ Si = S₂ ∧ Sj = S₁) →
        2 * (Si.filter fun w ↦ w ∈ F).card ≤ Si.card - 1 := by
      intro Si Sj hpair
      have hSi : Si = S₁ ∨ Si = S₂ := hpair.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
      have hSj : Sj = S₁ ∨ Sj = S₂ := hpair.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
      have hdisj_ij : Disjoint Si Sj := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_sdiff
        · exact Finset.disjoint_sdiff.symm
      obtain ⟨hSi_ne, hxSi, hx'Si, hySi, hSi_cl⟩ := hS_basic Si hSi
      obtain ⟨⟨vi, hviSi, hviNF⟩, _⟩ := hSi_props Si hSi
      obtain ⟨_, ⟨Q, hQp, hQl, hQ_in⟩⟩ := hSi_props Sj hSj
      by_contra hgt; push Not at hgt
      -- `Gi = G[Si ∪ {x', y}] + x'y`, delete `vi` (clique nbr in `G`, hence in `Gi`)!
      let SiH : Finset ({x}ᶜ : Set V) := Si.attach.image fun a ↦ ⟨a.1, fun h ↦ hxSi (h ▸ a.2)⟩
      have hSiH_ne : SiH.Nonempty := by
        obtain ⟨w, hw⟩ := hSi_ne
        exact ⟨⟨w, fun h ↦ hxSi (h ▸ hw)⟩,
          Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hx'SiH : (⟨x', hxx'.ne'⟩ : ({x}ᶜ : Set V)) ∉ SiH := fun h ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        have h1 : a.1 = x' := congrArg Subtype.val ha; exact hx'Si (h1 ▸ a.2)
      have hySiH : (⟨y, hxy.symm⟩ : ({x}ᶜ : Set V)) ∉ SiH := fun h ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        have h1 : a.1 = y := congrArg Subtype.val ha; exact hySi (h1 ▸ a.2)
      have hSiH_cl : ∀ a ∈ SiH, ∀ b : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Adj a b →
          b ≠ ⟨x', hxx'.ne'⟩ → b ≠ ⟨y, hxy.symm⟩ → b ∈ SiH := by
        intro a ha b hab hbx' hby
        obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨⟨b.1, hSi_cl a0.1 a0.2 b.1 hab b.2
          (fun h ↦ hbx' (Subtype.ext h)) (fun h ↦ hby (Subtype.ext h))⟩,
          Finset.mem_attach _ _, rfl⟩
      let Ui : Finset V := insert x' (insert y Si)
      let Gi : SimpleGraph (Ui : Set V) :=
        (G.induce (Ui : Set V)) ⊔ SimpleGraph.fromEdgeSet
          {s(⟨x', Finset.mem_insert_self _ _⟩,
            ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
      have hGi2 : Gi.IsVertexConnected 2 := by
        have hraw := isVertexConnected_two_of_two_cut_add_edge hGx2
          (fun h ↦ hx'y (congrArg Subtype.val h)) hSiH_ne hx'SiH hySiH hSiH_cl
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
              · exact fun h ↦ hxx'.ne' (h1.symm.trans h)
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact fun h ↦ hxy.symm (h2.symm.trans h)
                · exact fun h ↦ hxSi (h ▸ h2)⟩, by
              rcases Finset.mem_insert.mp a.2 with h1 | h1
              · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_insert.mpr (Or.inl (Subtype.ext h2)))
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨⟨a.1, h2⟩, Finset.mem_attach _ _,
                      Subtype.ext rfl⟩))⟩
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
                    have h2' : b.1.1 = y := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
                  · have h1' : a.1.1 = y := congrArg Subtype.val h1
                    have h2' : b.1.1 = x' := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext (Subtype.ext h1'), Subtype.ext (Subtype.ext h2')⟩))
              · rintro (hG | ⟨hm, hne⟩)
                · exact Or.inl hG
                · right
                  refine ⟨?_, fun h ↦ hne (Subtype.ext (Subtype.ext
                    (congrArg (fun z : (Ui : Set V) ↦ z.1) h)))⟩
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' : a.1.1 = x' := congrArg (fun z ↦ z.1.1) h1
                    have h2' : b.1.1 = y := congrArg (fun z ↦ z.1.1) h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = y := congrArg (fun z ↦ z.1.1) h1
                    have h2' : b.1.1 = x' := congrArg (fun z ↦ z.1.1) h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) } hraw
      have hSi2 : 2 ≤ Si.card := by
        have hpos : 1 ≤ (Si.filter fun w ↦ w ∈ F).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨hwSi, hwF⟩ := Finset.mem_filter.mp hw
        have hne : w ≠ vi := fun h ↦ hviNF (h ▸ hwF)
        have h1 : ({w, vi} : Finset V).card ≤ Si.card := Finset.card_le_card
          (by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption)
        rw [Finset.card_pair hne] at h1; exact h1
      have hUi_card : Ui.card = Si.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hx'y, hx'Si]),
          Finset.card_insert_of_notMem hySi]
      have hviUi : vi ∈ Ui := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hviSi)
      have hvi_cl : ∀ a ∈ Gi.neighborFinset ⟨vi, hviUi⟩, ∀ b ∈ Gi.neighborFinset ⟨vi, hviUi⟩,
          a ≠ b → Gi.Adj a b := fun a ha b hb hab ↦ by
        rw [Gi.mem_neighborFinset] at ha hb
        have hva : G.Adj vi a.1 := ha.resolve_right fun ⟨hm, _⟩ ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h1' : vi = x' := congrArg Subtype.val h1; exact hx'Si (h1' ▸ hviSi)
          · have h1' : vi = y := congrArg Subtype.val h1; exact hySi (h1' ▸ hviSi)
        have hvb : G.Adj vi b.1 := hb.resolve_right fun ⟨hm, _⟩ ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h1' : vi = x' := congrArg Subtype.val h1; exact hx'Si (h1' ▸ hviSi)
          · have h1' : vi = y := congrArg Subtype.val h1; exact hySi (h1' ▸ hviSi)
        have hvx : vi ≠ x := fun h ↦ hxSi (h ▸ hviSi)
        have hvy : vi ≠ y := fun h ↦ hySi (h ▸ hviSi)
        have hdv : G.degree vi < k := by
          by_contra hge; push Not at hge
          exact hviNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, hvy, hge⟩)
        exact Or.inl (hcl3 vi hvx hvy hdv a.1 ((G.mem_neighborFinset vi a.1).mpr hva)
          b.1 ((G.mem_neighborFinset vi b.1).mpr hvb) (fun h ↦ hab (Subtype.ext h)))
      have hGi'_raw := isVertexConnected_two_erase_of_isClique_neighborFinset hGi2
        (by rw [Fintype.card_of_subtype Ui (fun _ ↦ by simp), hUi_card]; omega) hvi_cl
      let Ui' : Finset V := Ui.erase vi
      have hx'Ui' : x' ∈ Ui' := Finset.mem_erase.mpr
        ⟨fun h ↦ hx'Si (h ▸ hviSi), Finset.mem_insert_self _ _⟩
      have hyUi' : y ∈ Ui' := Finset.mem_erase.mpr
        ⟨fun h ↦ hySi (h ▸ hviSi), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      let Gi' : SimpleGraph (Ui' : Set V) :=
        (G.induce (Ui' : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(⟨x', hx'Ui'⟩, ⟨y, hyUi'⟩)}
      have hGi'2 : Gi'.IsVertexConnected 2 := by
        let e : Gi.induce ({(⟨vi, hviUi⟩ : (Ui : Set V))}ᶜ : Set (Ui : Set V)) ≃g Gi' :=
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
                    have h2' : b.1.1 = y := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = y := congrArg Subtype.val h1
                    have h2' : b.1.1 = x' := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩))
              · rintro (hG | ⟨hm, hne⟩)
                · exact Or.inl hG
                · right
                  refine ⟨?_, fun h ↦ hne (Subtype.ext (show a.1.1 = b.1.1 from
                    congrArg (fun z : (Ui' : Set V) ↦ z.1) h))⟩
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' : a.1.1 = x' := congrArg Subtype.val h1
                    have h2' : b.1.1 = y := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = y := congrArg Subtype.val h1
                    have h2' : b.1.1 = x' := congrArg Subtype.val h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) }
        exact isVertexConnected_two_of_iso e hGi'_raw
      have hF'_le : Fintype.card (Ui' : Set V) - 1 ≤
          2 * (Finset.univ.filter fun a : (Ui' : Set V) ↦
            a ≠ ⟨x', hx'Ui'⟩ ∧ a ≠ ⟨y, hyUi'⟩ ∧ k - 2 ≤ Gi'.degree a).card := by
        have hsub : (Si.filter fun w ↦ w ∈ F).card ≤
            (Finset.univ.filter fun a : (Ui' : Set V) ↦
              a ≠ ⟨x', hx'Ui'⟩ ∧ a ≠ ⟨y, hyUi'⟩ ∧ k - 2 ≤ Gi'.degree a).card := by
          refine Finset.card_le_card_of_injOn
            (fun w ↦ if h : w ∈ Ui' then ⟨w, h⟩ else ⟨x', hx'Ui'⟩)
            (fun w hw ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
          · obtain ⟨hwSi, hwF⟩ := Finset.mem_filter.mp hw
            have hwvi : w ≠ vi := fun h ↦ hviNF (h ▸ hwF)
            have hwUi' : w ∈ Ui' := Finset.mem_erase.mpr
              ⟨hwvi, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwSi)⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dite_eq_left_of_eq_true (eq_true hwUi')]
            refine ⟨fun h ↦ by have h1 : w = x' := congrArg Subtype.val h; exact hx'Si (h1 ▸ hwSi),
              fun h ↦ by have h1 : w = y := congrArg Subtype.val h; exact hySi (h1 ▸ hwSi), ?_⟩
            have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
            have hdeg : G.degree w - 2 ≤ Gi'.degree ⟨w, hwUi'⟩ := by
              rw [← G.card_neighborFinset_eq_degree, ← Gi'.card_neighborFinset_eq_degree]
              have h1 : (((G.neighborFinset w).erase x).erase vi).card ≤
                  (Gi'.neighborFinset ⟨w, hwUi'⟩).card := by
                refine Finset.card_le_card_of_injOn
                  (fun b ↦ if h : b ∈ Ui' then ⟨b, h⟩ else ⟨x', hx'Ui'⟩)
                  (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 hEq ↦ ?_)
                · obtain ⟨hbvi, hber⟩ := Finset.mem_erase.mp hb
                  obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hber
                  rw [G.mem_neighborFinset] at hwb
                  have hbUi' : b ∈ Ui' := Finset.mem_erase.mpr ⟨hbvi, by
                    by_cases hbx' : b = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby : b = y
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSi_cl w hwSi b hwb hbx hbx' hby))⟩
                  simp only [Finset.mem_coe, Gi'.mem_neighborFinset]
                  rw [dite_eq_left_of_eq_true (eq_true hbUi')]; exact Or.inl hwb
                · obtain ⟨hb1vi, hb1er⟩ := Finset.mem_erase.mp hb1
                  obtain ⟨hb1x, hwb1⟩ := Finset.mem_erase.mp hb1er
                  obtain ⟨hb2vi, hb2er⟩ := Finset.mem_erase.mp hb2
                  obtain ⟨hb2x, hwb2⟩ := Finset.mem_erase.mp hb2er
                  rw [G.mem_neighborFinset] at hwb1 hwb2
                  have hb1Ui' : b1 ∈ Ui' := Finset.mem_erase.mpr ⟨hb1vi, by
                    by_cases hbx' : b1 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby : b1 = y
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSi_cl w hwSi b1 hwb1 hb1x hbx' hby))⟩
                  have hb2Ui' : b2 ∈ Ui' := Finset.mem_erase.mpr ⟨hb2vi, by
                    by_cases hbx' : b2 = x'
                    · exact Finset.mem_insert.mpr (Or.inl hbx')
                    · by_cases hby : b2 = y
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hby))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSi_cl w hwSi b2 hwb2 hb2x hbx' hby))⟩
                  dsimp only at hEq
                  rw [dite_eq_left_of_eq_true (eq_true hb1Ui'),
                    dite_eq_left_of_eq_true (eq_true hb2Ui')] at hEq
                  exact congrArg Subtype.val hEq
              have h2 := Finset.pred_card_le_card_erase
                (s := (G.neighborFinset w).erase x) (a := vi)
              have h3 := Finset.pred_card_le_card_erase (s := G.neighborFinset w) (a := x)
              omega
            omega
          · obtain ⟨ha1Si, ha1F⟩ := Finset.mem_filter.mp ha1
            obtain ⟨ha2Si, ha2F⟩ := Finset.mem_filter.mp ha2
            have h1Ui' : a1 ∈ Ui' := Finset.mem_erase.mpr ⟨fun h ↦ hviNF (h ▸ ha1F),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1Si)⟩
            have h2Ui' : a2 ∈ Ui' := Finset.mem_erase.mpr ⟨fun h ↦ hviNF (h ▸ ha2F),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha2Si)⟩
            dsimp only at hEq
            rw [dite_eq_left_of_eq_true (eq_true h1Ui'),
              dite_eq_left_of_eq_true (eq_true h2Ui')] at hEq
            exact congrArg Subtype.val hEq
        rw [Fintype.card_of_subtype Ui' (fun _ ↦ by simp),
          Finset.card_erase_of_mem hviUi, hUi_card]
        omega
      obtain ⟨P, hPp, hPl⟩ := hIH Gi' ⟨x', hx'Ui'⟩ ⟨y, hyUi'⟩
        (fun h ↦ hx'y (congrArg Subtype.val h)) (k - 2) hGi'2 hF'_le
        (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
          Prod.Lex.left _ _ (by omega))
      obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 2) P hPp hPl
      let PG : G.Walk x' y := P1.map (Embedding.induce (G := G) (Ui' : Set V)).toHom
      have hdisj_QP : ∀ z ∈ Q.support, z ∈ PG.support → z = x' := by
        intro z hzQ hzP
        have hm : z ∈ (P1.map (Embedding.induce (G := G) (Ui' : Set V)).toHom).support := hzP
        rw [Walk.support_map, List.mem_map] at hm; obtain ⟨u1, _, hz⟩ := hm
        have hu1Ui : u1.1 ∈ Ui := (Finset.mem_erase.mp u1.2).2
        by_contra hzx'
        rcases Finset.mem_insert.mp hu1Ui with h1 | h1
        · exact hzx' (hz.symm.trans h1)
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · have hzy : z = y := hz.symm.trans h2
            have := hQ_in z hzQ (hzy ▸ hxy.symm) hzx'
            exact (hS_basic Sj hSj).2.2.2.1 (hzy ▸ this)
          · have hzx : z ≠ x := fun h ↦ hxSi ((hz.trans h) ▸ h2)
            exact Finset.disjoint_left.mp hdisj_ij (hz ▸ h2) (hQ_in z hzQ hzx hzx')
      have hPGp : PG.IsPath := hP1p.map Subtype.val_injective
      have hcomb_p : (Q.append PG).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hQp.support_nodup, hPGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
        subst hEq
        have haP : a ∈ PG.support := List.mem_of_mem_tail hb
        have hax' : a = x' := hdisj_QP a ha haP
        rw [hax'] at hb
        have hnd := hPGp.support_nodup
        have hsp : PG.support = x' :: PG.support.tail := by cases PG <;> simp
        rw [hsp, List.nodup_cons] at hnd
        exact hnd.1 hb
      have hlen : PG.length = P1.length := Walk.length_map _ _
      exact hno ⟨Q.append PG, hcomb_p, by rw [Walk.length_append, hlen]; omega⟩
    -- Final contradiction: `F ⊆ {x'} ∪ (S₁ ∩ F) ∪ (S₂ ∩ F)`!
    have hF1 := hFact2 S₁ S₂ (Or.inl ⟨rfl, rfl⟩)
    have hF2 := hFact2 S₂ S₁ (Or.inr ⟨rfl, rfl⟩)
    have hF_le : F.card ≤ 1 + (S₁.filter fun w ↦ w ∈ F).card + (S₂.filter fun w ↦ w ∈ F).card := by
      have hsub : F ⊆ insert x' ((S₁.filter fun w ↦ w ∈ F) ∪ (S₂.filter fun w ↦ w ∈ F)) := by
        intro w hw
        obtain ⟨hwx, hwy, _⟩ := (Finset.mem_filter.mp hw).2
        by_cases hwx' : w = x'
        · exact hwx' ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hwS₁ : w ∈ S₁
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS₁, hw⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr
                ⟨hwx', Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩⟩⟩, hwS₁⟩, hw⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le x' ((S₁.filter fun w ↦ w ∈ F) ∪ (S₂.filter fun w ↦ w ∈ F))
      have h3 := Finset.card_union_le (S₁.filter fun w ↦ w ∈ F) (S₂.filter fun w ↦ w ∈ F)
      omega
    have hS12_sum : S₁.card + S₂.card = Fintype.card V - 3 := by
      have hsub : S₁ ⊆ ((Finset.univ.erase x).erase x').erase y := fun w hw ↦ by
        have hM := (Finset.mem_filter.mp hw).2.1
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hM
        exact Finset.mem_erase.mpr ⟨hM.2.2, Finset.mem_erase.mpr
          ⟨hM.2.1, Finset.mem_erase.mpr ⟨hM.1, Finset.mem_univ _⟩⟩⟩
      rw [Finset.card_sdiff_of_subset hsub,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hx'y.symm, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hx'y.symm, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hle
      omega
    have hS1_pos := (hS_basic S₁ (Or.inl rfl)).1.card_pos
    have hS2_pos := (hS_basic S₂ (Or.inr rfl)).1.card_pos
    omega

end PaperLib.SimpleGraph
