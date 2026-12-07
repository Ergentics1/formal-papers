/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Prod.Lex.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath2
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ENat.Basic
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1

/-!
# Claim 3 (Subcase B.1 and End-Block Helpers) of Li–Ning (2021) Theorem 1.1

This module provides end-block and Kelmans connectivity helpers on `G - u` together with Subcase
B.1 of Claim 3 in Li and Ning (2021) Theorem 1.1 (when `G - u` has an end-block `B` with
`B ⊈ N_G(u)` or `|B| ≥ 3`).

## Main results

- `PaperLib.SimpleGraph.liNing_claim3_caseB1a`: contradiction when `B ⊈ N_G(u)`.
- `PaperLib.SimpleGraph.liNing_claim3_caseB1b`: contradiction when `B ⊆ N_G(u)` and `3 ≤ B.card`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

variable {V : Type u}

/-! ### 1. End-block and Kelmans helpers on `G - u` -/

/-- Transport `IsVertexConnected 2` across a graph isomorphism. -/
theorem isVertexConnected_two_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (h2 : H₁.IsVertexConnected 2) :
    H₂.IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_iff] at h2 ⊢
  refine ⟨?_, fun s hs a b ↦ ?_⟩
  · simpa [ENat.card_congr e.toEquiv] using h2.1
  · let s' : Set W₁ := e.symm '' s
    have hs' : s'.encard < 2 := by rwa [e.symm.injective.encard_image s]
    have ha' : e.symm a ∉ s' := fun ⟨z, hzs, hza⟩ ↦ a.2 (e.symm.injective hza ▸ hzs)
    have hb' : e.symm b ∉ s' := fun ⟨z, hzs, hzb⟩ ↦ b.2 (e.symm.injective hzb ▸ hzs)
    obtain ⟨p⟩ := h2.2 hs' ⟨e.symm a, ha'⟩ ⟨e.symm b, hb'⟩
    suffices ∀ {p1 p2 : (s'ᶜ : Set W₁)} (q : (H₁.induce s'ᶜ).Walk p1 p2),
        (H₂.induce sᶜ).Reachable
          ⟨e p1.1, fun h ↦ p1.2 ⟨_, h, e.symm_apply_apply _⟩⟩
          ⟨e p2.1, fun h ↦ p2.2 ⟨_, h, e.symm_apply_apply _⟩⟩ by
      have hr := this p
      rwa [show (⟨e (e.symm a), _⟩ : (sᶜ : Set W₂)) = a from Subtype.ext (e.apply_symm_apply a),
           show (⟨e (e.symm b), _⟩ : (sᶜ : Set W₂)) = b from
             Subtype.ext (e.apply_symm_apply b)] at hr
    intro p1 p2 q
    induction q with
    | nil => exact Reachable.refl _
    | @cons p1 p3 p2 hp _ ih =>
      have hadj : (H₂.induce sᶜ).Adj
          ⟨e p1.1, fun h ↦ p1.2 ⟨_, h, e.symm_apply_apply _⟩⟩
          ⟨e p3.1, fun h ↦ p3.2 ⟨_, h, e.symm_apply_apply _⟩⟩ :=
        e.map_rel_iff.mpr hp
      exact (Adj.reachable hadj).trans ih

/-- End-block extraction inside a closed component `K ⊆ V \ {u, c}` of `(G - u) - c`,
formulated directly on `Finset V` to avoid nested subtypes. -/
theorem exists_end_block_of_erase_component [DecidableEq V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {u c : V} (hcu : c ≠ u) {K : Finset V}
    (hK_ne : K.Nonempty) (huK : u ∉ K) (hcK : c ∉ K)
    (hK_closed : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c → b ∈ K) :
    ∃ (B : Finset V) (c' : V), u ∉ B ∧ c' ∈ B ∧ B ⊆ insert c K ∧ (∃ w ∈ B, w ≠ c') ∧
      (∀ w ∈ B, w ≠ c' → w ∈ K) ∧
      (∀ a ∈ B, a ≠ c' → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B) ∧
      ((B.card = 2 ∧ ∃ w ∈ B, w ≠ c' ∧ G.Adj c' w) ∨
        (G.induce (B : Set V)).IsVertexConnected 2) := by
  classical
  let H := G.induce ({u}ᶜ : Set V)
  have hH_conn : H.Preconnected :=
    (isVertexConnected_iff.mp h2).2 (s := {u}) (by rw [Set.encard_singleton]; decide)
  let cH : ({u}ᶜ : Set V) := ⟨c, hcu⟩
  let KH : Finset ({u}ᶜ : Set V) :=
    K.attach.image fun z ↦ ⟨z.1, fun h ↦ huK (h ▸ z.2)⟩
  have hKH_mem : ∀ z : ({u}ᶜ : Set V), z ∈ KH ↔ z.1 ∈ K := fun z ↦ by
    simp only [KH, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hEq⟩; exact (congrArg Subtype.val hEq) ▸ ha
    · intro hz; exact ⟨z.1, hz, Subtype.ext rfl⟩
  have hKH_ne : KH.Nonempty := by
    obtain ⟨w, hw⟩ := hK_ne
    exact ⟨⟨w, fun h ↦ huK (h ▸ hw)⟩, (hKH_mem _).mpr hw⟩
  have hcKH : cH ∉ KH := fun h ↦ hcK ((hKH_mem cH).mp h)
  have hKH_cl : ∀ a ∈ KH, ∀ b : ({u}ᶜ : Set V), H.Adj a b → b ≠ cH → b ∈ KH := by
    intro a ha b hab hbc
    exact (hKH_mem b).mpr (hK_closed a.1 ((hKH_mem a).mp ha) b.1 hab b.2
      (fun h ↦ hbc (Subtype.ext h)))
  obtain ⟨BH, c'H, hc'BH, hBH_sub, ⟨wH, hwH_BH, hwH_ne⟩, hBH_inK, hBH_cl, hBH_type⟩ :=
    exists_end_block_in_component hH_conn hKH_ne hcKH hKH_cl
  let B : Finset V := BH.image Subtype.val
  have hB_mem : ∀ z : V, z ∈ B ↔ ∃ hz : z ≠ u, (⟨z, hz⟩ : ({u}ᶜ : Set V)) ∈ BH := fun z ↦ by
    simp only [B, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩
  refine ⟨B, c'H.1, fun huB ↦ ?_, (hB_mem _).mpr ⟨c'H.2, hc'BH⟩, ?_,
    ⟨wH.1, (hB_mem _).mpr ⟨wH.2, hwH_BH⟩, fun h ↦ hwH_ne (Subtype.ext h)⟩, ?_, ?_, ?_⟩
  · obtain ⟨hu, _⟩ := (hB_mem u).mp huB; exact hu rfl
  · intro z hz
    obtain ⟨hzu, hzBH⟩ := (hB_mem z).mp hz
    rcases Finset.mem_insert.mp (hBH_sub hzBH) with hEq | hzKH
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hEq))
    · exact Finset.mem_insert_of_mem ((hKH_mem _).mp hzKH)
  · intro w hw hwc'
    obtain ⟨hwu, hwBH⟩ := (hB_mem w).mp hw
    exact (hKH_mem _).mp (hBH_inK ⟨w, hwu⟩ hwBH (fun h ↦ hwc' (congrArg Subtype.val h)))
  · intro a ha hac' b hab hbu
    obtain ⟨hau, haBH⟩ := (hB_mem a).mp ha
    exact (hB_mem b).mpr ⟨hbu, hBH_cl ⟨a, hau⟩ haBH (fun h ↦ hac' (congrArg Subtype.val h))
      ⟨b, hbu⟩ hab⟩
  · rcases hBH_type with ⟨hcard2, w', hw'BH, hw'ne, hadj⟩ | hB2
    · left
      refine ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard2,
        w'.1, (hB_mem _).mpr ⟨w'.2, hw'BH⟩, fun h ↦ hw'ne (Subtype.ext h), hadj⟩
    · right
      let e : H.induce (BH : Set ({u}ᶜ : Set V)) ≃g G.induce (B : Set V) :=
        { toFun := fun z ↦ ⟨z.1.1, (hB_mem _).mpr ⟨z.1.2, z.2⟩⟩
          invFun := fun z ↦ ⟨⟨z.1, ((hB_mem _).mp z.2).1⟩, ((hB_mem _).mp z.2).2⟩
          left_inv := fun z ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun z ↦ Subtype.ext rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact isVertexConnected_two_of_iso e hB2

/-- If `(B, c)` is an end-block of `G - u`, `v ∈ B \ {c}`, and `G.Adj u v`, then
`kelmansGraph G u v - u` is `2`-connected. -/
private lemma isVertexConnected_two_kelmans_erase_u [Fintype V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Fintype.card V)
    {u c v : V} {B : Finset V} (huB : u ∉ B) (hcB : c ∈ B) (hvB : v ∈ B) (hvc : v ≠ c)
    (huv : G.Adj u v)
    (hB_cl : ∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B)
    (hB_type : (B.card = 2 ∧ ∃ w ∈ B, w ≠ c ∧ G.Adj c w) ∨
      (G.induce (B : Set V)).IsVertexConnected 2) :
    ((kelmansGraph G u v).induce ({u}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  let H := G.induce ({u}ᶜ : Set V)
  let G' := kelmansGraph G u v
  let H' := G'.induce ({u}ᶜ : Set V)
  have hH_conn : H.Preconnected :=
    (isVertexConnected_iff.mp h2).2 (s := {u}) (by rw [Set.encard_singleton]; decide)
  have hle : H ≤ H' := by
    intro a b hab
    change G'.Adj a.1 b.1
    change G.Adj a.1 b.1 at hab
    by_cases hav : a.1 = v
    · rw [hav] at hab ⊢
      exact (kelmansGraph_adj_v_iff huv.ne b.2 hab.ne').mpr (Or.inl hab)
    · by_cases hbv : b.1 = v
      · rw [hbv] at hab ⊢
        exact ((kelmansGraph_adj_v_iff huv.ne a.2 hav).mpr (Or.inl hab.symm)).symm
      · exact (kelmansGraph_adj_other_iff a.2 hav b.2 hbv).mpr hab
  have hvu : v ≠ u := huv.ne'
  let vH : ({u}ᶜ : Set V) := ⟨v, hvu⟩
  -- `vH` is not a cut-vertex of `H = G - u` because `v ∈ B \ {c}` in end-block `B`.
  have hv_not_cut : (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Preconnected := by
    have hcu : c ≠ u := fun h ↦ huB (h ▸ hcB)
    let cH : ({u}ᶜ : Set V) := ⟨c, hcu⟩
    have hcHv : cH ≠ vH := fun h ↦ hvc (congrArg Subtype.val h).symm
    suffices ∀ a : ({vH}ᶜ : Set ({u}ᶜ : Set V)),
        (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Reachable a ⟨cH, hcHv⟩ by
      intro a b; exact (this a).trans (this b).symm
    intro a
    by_cases haB : a.1.1 ∈ B
    · rcases hB_type with ⟨hcard2, w', hw'B, hw'c, _⟩ | hB2
      · -- `B = {c, v}`, so `a.1.1 = c`.
        have hB_eq : B = {c, v} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have h3 : ({c, v, z} : Finset V).card ≤ B.card := Finset.card_le_card
              (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> assumption)
            rw [Finset.card_insert_of_notMem (by simp [hvc.symm, Ne.symm hnot.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton] at h3
            omega
          · rw [hcard2, Finset.card_pair hvc.symm]
        rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at haB
        rcases haB with hac | hav
        · have : a = ⟨cH, hcHv⟩ := Subtype.ext (Subtype.ext hac); rw [this]
        · exact (a.2 (Subtype.ext hav)).elim
      · -- `G.induce B` is `2`-connected, so `(G.induce B) - v` is connected.
        have hpre := (isVertexConnected_iff.mp hB2).2 (s := {(⟨v, hvB⟩ : (B : Set V))})
          (by rw [Set.encard_singleton]; decide)
        obtain ⟨p⟩ := hpre
          ⟨⟨a.1.1, haB⟩, fun h ↦ by
            have h1 := Set.mem_singleton_iff.mp h
            have h2 : a.1.1 = v := Subtype.ext_iff.mp h1
            exact a.2 (Set.mem_singleton_iff.mpr (Subtype.ext h2))⟩
          ⟨⟨c, hcB⟩, fun h ↦ hvc (congrArg Subtype.val (Set.mem_singleton_iff.mp h)).symm⟩
        suffices ∀ {p1 p2 : ({(⟨v, hvB⟩ : (B : Set V))}ᶜ : Set (B : Set V))}
            (q : ((G.induce (B : Set V)).induce _).Walk p1 p2),
            (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Reachable
              ⟨⟨p1.1.1, fun h ↦ huB (h ▸ p1.1.2)⟩, fun h ↦ by
                have h1 := Set.mem_singleton_iff.mp h
                have h2 : p1.1.1 = v := Subtype.ext_iff.mp h1
                exact p1.2 (Set.mem_singleton_iff.mpr (Subtype.ext h2))⟩
              ⟨⟨p2.1.1, fun h ↦ huB (h ▸ p2.1.2)⟩, fun h ↦ by
                have h1 := Set.mem_singleton_iff.mp h
                have h2 : p2.1.1 = v := Subtype.ext_iff.mp h1
                exact p2.2 (Set.mem_singleton_iff.mpr (Subtype.ext h2))⟩ by
          exact this p
        intro p1 p2 q
        induction q with
        | nil => exact Reachable.refl _
        | @cons p1 p3 p2 hp _ ih =>
          have hadj : (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Adj
              ⟨⟨p1.1.1, fun h ↦ huB (h ▸ p1.1.2)⟩, fun h ↦ by
                have h1 := Set.mem_singleton_iff.mp h
                have h2 : p1.1.1 = v := Subtype.ext_iff.mp h1
                exact p1.2 (Set.mem_singleton_iff.mpr (Subtype.ext h2))⟩
              ⟨⟨p3.1.1, fun h ↦ huB (h ▸ p3.1.2)⟩, fun h ↦ by
                have h1 := Set.mem_singleton_iff.mp h
                have h2 : p3.1.1 = v := Subtype.ext_iff.mp h1
                exact p3.2 (Set.mem_singleton_iff.mpr (Subtype.ext h2))⟩ :=
            hp
          exact (Adj.reachable hadj).trans ih
    · -- `a.1.1 ∉ B`: take a walk in `H` from `a.1` to `cH`; its first vertex in `B` is `cH`!
      obtain ⟨p⟩ := hH_conn a.1 cH
      suffices ∀ {p1 p2 : ({u}ᶜ : Set V)} (q : H.Walk p1 p2),
          p2 = cH → ∀ (hp1B : p1.1 ∉ B),
          (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Reachable
            ⟨p1, fun h ↦ hp1B (congrArg Subtype.val (Set.mem_singleton_iff.mp h) ▸ hvB)⟩
            ⟨cH, hcHv⟩ from
        this p rfl haB
      intro p1 p2 q
      induction q with
      | nil => intro hEq hnot; exact (hnot (congrArg Subtype.val hEq ▸ hcB)).elim
      | @cons p1 p3 p2 hp13 _ ih =>
        intro hEq hp1B
        by_cases hp3B : p3.1 ∈ B
        · have hp3c : p3.1 = c := by
            by_contra hne; exact hp1B (hB_cl p3.1 hp3B hne p1.1 hp13.symm p1.2)
          have hadj : (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Adj
              ⟨p1, fun h ↦ hp1B (congrArg Subtype.val (Set.mem_singleton_iff.mp h) ▸ hvB)⟩
              ⟨cH, hcHv⟩ := show G.Adj p1.1 c from hp3c ▸ hp13
          exact Adj.reachable hadj
        · have hadj : (H.induce ({vH}ᶜ : Set ({u}ᶜ : Set V))).Adj
              ⟨p1, fun h ↦ hp1B (congrArg Subtype.val (Set.mem_singleton_iff.mp h) ▸ hvB)⟩
              ⟨p3, fun h ↦ hp3B (congrArg Subtype.val (Set.mem_singleton_iff.mp h) ▸ hvB)⟩ := hp13
          exact (Adj.reachable hadj).trans (ih hEq hp3B)
  -- Apply Lemma 3.2(ii) (`isVertexConnected_two_of_adj_components`).
  have hcardH : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  refine isVertexConnected_two_of_adj_components hcardH hH_conn hle hv_not_cut ?_
  intro c' w hc'v hwc'
  by_cases hreach : (H.induce ({c'}ᶜ : Set ({u}ᶜ : Set V))).Reachable ⟨w, hwc'⟩ ⟨vH, hc'v.symm⟩
  · exact Or.inl hreach
  · right
    -- Let `K ⊆ V \ {u, c'.1}` be the reachable component of `w` in `H - c'`.
    let K : Finset V := Finset.univ.filter fun z ↦
      ∃ (hzu : z ≠ u) (hzc : (⟨z, hzu⟩ : ({u}ᶜ : Set V)) ≠ c'),
        (H.induce ({c'}ᶜ : Set ({u}ᶜ : Set V))).Reachable ⟨w, hwc'⟩ ⟨⟨z, hzu⟩, hzc⟩
    have hK_ne : K.Nonempty := ⟨w.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, w.2, hwc', Reachable.refl _⟩⟩
    have huK : u ∉ K := fun h ↦ by
      obtain ⟨hu, _, _⟩ := (Finset.mem_filter.mp h).2; exact hu rfl
    have hcK : c'.1 ∉ K := fun h ↦ by
      obtain ⟨_, hc, _⟩ := (Finset.mem_filter.mp h).2; exact hc (Subtype.ext rfl)
    have hK_cl : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c'.1 → b ∈ K := by
      intro a ha b hab hbu hbc
      obtain ⟨hau, hac, hra⟩ := (Finset.mem_filter.mp ha).2
      have hbc' : (⟨b, hbu⟩ : ({u}ᶜ : Set V)) ≠ c' := fun h ↦ hbc (congrArg Subtype.val h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hbc',
        hra.trans (Adj.reachable (show (H.induce ({c'}ᶜ : Set ({u}ᶜ : Set V))).Adj
          ⟨⟨a, hau⟩, hac⟩ ⟨⟨b, hbu⟩, hbc'⟩ from hab))⟩
    obtain ⟨BK, cK, huBK, hcKBK, _, hBK2, hBK_inK, hBK_cl, _⟩ :=
      exists_end_block_of_erase_component h2 c'.2 hK_ne huK hcK hK_cl
    obtain ⟨q, hqBK, hqcK, huq⟩ := exists_adj_inner_of_end_block_erase h2 huBK hcKBK hBK2 hBK_cl
    have hqK : q ∈ K := hBK_inK q hqBK hqcK
    obtain ⟨hqu, hqc', hrq⟩ := (Finset.mem_filter.mp hqK).2
    have hqv : q ≠ v := fun h ↦ hreach (by
      have hEq : (⟨⟨q, hqu⟩, hqc'⟩ : ({c'}ᶜ : Set ({u}ᶜ : Set V))) = ⟨vH, hc'v.symm⟩ :=
        Subtype.ext (Subtype.ext h)
      exact hEq ▸ hrq)
    refine ⟨⟨q, hqu⟩, hqc', hrq, ?_⟩
    change G'.Adj v q
    exact (kelmansGraph_adj_v_iff huv.ne hqu hqv).mpr (Or.inr huq)

/-- If `G.Adj x y`, `u ∉ {x, y}`, and `G.Adj u v`, then `kelmansGraph G u v` has the same number of
edges outside `s(x, y)` as `G`. -/
lemma kelmans_card_edgeFinset_erase_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v : V}
    (hxy_adj : G.Adj x y) (hux : u ≠ x) (huy : u ≠ y) (huv : G.Adj u v)
    [DecidableRel (kelmansGraph G u v).Adj] :
    ((kelmansGraph G u v).edgeFinset.erase s(x, y)).card = (G.edgeFinset.erase s(x, y)).card := by
  classical
  let G' := kelmansGraph G u v
  have hxy' : G'.Adj x y := by
    by_cases hxv : x = v
    · subst hxv
      exact (kelmansGraph_adj_v_iff huv.ne huy.symm hxy_adj.ne').mpr (Or.inl hxy_adj)
    · by_cases hyv : y = v
      · subst hyv
        exact ((kelmansGraph_adj_v_iff huv.ne hux.symm hxy_adj.ne).mpr (Or.inl hxy_adj.symm)).symm
      · exact (kelmansGraph_adj_other_iff hux.symm hxv huy.symm hyv).mpr hxy_adj
  have hsum : ∑ w : V, G'.degree w = ∑ w : V, G.degree w := by
    have hsplit : ∀ f : V → ℕ, ∑ w : V, f w =
        f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := fun f ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.ne', Finset.mem_univ v⟩), add_assoc]
    rw [hsplit (fun w ↦ G'.degree w), hsplit (fun w ↦ G.degree w)]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, G'.degree w =
        ∑ w ∈ (Finset.univ.erase u).erase v, G.degree w :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hw
        exact kelmansGraph_degree_eq_of_ne huv hw.2.1 hw.1
    obtain ⟨hdu_eq, hdv_eq, hd'u_eq, hd'v_eq⟩ := kelmansGraph_degree_u_v (G := G) huv
    change G'.degree u = _ at hd'u_eq
    change G'.degree v = _ at hd'v_eq
    rw [hrest]; omega
  have hE : G'.edgeFinset.card = G.edgeFinset.card := by
    have h1 := G'.sum_degrees_eq_twice_card_edges
    have h2 := G.sum_degrees_eq_twice_card_edges
    omega
  rw [Finset.card_erase_of_mem (G'.mem_edgeFinset.mpr hxy'),
    Finset.card_erase_of_mem (G.mem_edgeFinset.mpr hxy_adj), hE]

/-- If `G - u` is `2`-connected and `u` has at least two neighbors in `G`, then `G` is
`2`-connected. -/
private lemma isVertexConnected_two_of_erase_two_connected [Finite V] {G : SimpleGraph V}
    {u : V} (h2u : (G.induce ({u}ᶜ : Set V)).IsVertexConnected 2)
    (hdeg2 : ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b) :
    G.IsVertexConnected 2 := by
  classical
  have := Fintype.ofFinite V
  have hcardH : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
    have hlt := (isVertexConnected_iff.mp h2u).1
    rw [ENat.card_eq_coe_fintype_card] at hlt
    have : 2 < Fintype.card ({u}ᶜ : Set V) := by exact_mod_cast hlt
    omega
  have hcard3 : 3 ≤ Fintype.card V := by
    have hle : Fintype.card ({u}ᶜ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hconn : (G.induce ({u}ᶜ : Set V)).Preconnected := fun a b ↦
    ((isVertexConnected_iff.mp h2u).2 (s := ∅) (by simp) ⟨a, by simp⟩ ⟨b, by simp⟩).map
      (Embedding.induce (G := G.induce ({u}ᶜ : Set V)) (∅ : Set _)ᶜ).toHom
  refine isVertexConnected_two_insert_of_adj_components hcard3 hconn hdeg2 ?_
  intro c _ hcu _ _ hnot
  exfalso
  apply hnot
  -- `(G - u) - c` is connected since `G - u` is `2`-connected!
  have hpre := (isVertexConnected_iff.mp h2u).2 (s := {(⟨c, hcu⟩ : ({u}ᶜ : Set V))})
    (by rw [Set.encard_singleton]; decide)
  intro a b
  have ha : (⟨a.1, fun h ↦ a.2 (Or.inl h)⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ :=
    fun h ↦ a.2 (Or.inr (congrArg Subtype.val h))
  have hb : (⟨b.1, fun h ↦ b.2 (Or.inl h)⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ :=
    fun h ↦ b.2 (Or.inr (congrArg Subtype.val h))
  obtain ⟨p⟩ := hpre ⟨⟨a.1, fun h ↦ a.2 (Or.inl h)⟩, ha⟩ ⟨⟨b.1, fun h ↦ b.2 (Or.inl h)⟩, hb⟩
  suffices ∀ {p1 p2 : ({(⟨c, hcu⟩ : ({u}ᶜ : Set V))}ᶜ : Set ({u}ᶜ : Set V))}
      (q : ((G.induce ({u}ᶜ : Set V)).induce _).Walk p1 p2),
      (G.induce ({u, c}ᶜ : Set V)).Reachable
        ⟨p1.1.1, by simp [show p1.1.1 ≠ u from p1.1.2,
          show p1.1.1 ≠ c from fun h ↦ p1.2 (Subtype.ext h)]⟩
        ⟨p2.1.1, by simp [show p2.1.1 ≠ u from p2.1.2,
          show p2.1.1 ≠ c from fun h ↦ p2.2 (Subtype.ext h)]⟩ from
    this p
  intro p1 p2 q
  induction q with
  | nil => exact Reachable.refl _
  | @cons p1 p3 p2 hp _ ih =>
    have hadj : (G.induce ({u, c}ᶜ : Set V)).Adj
        ⟨p1.1.1, by simp [show p1.1.1 ≠ u from p1.1.2,
          show p1.1.1 ≠ c from fun h ↦ p1.2 (Subtype.ext h)]⟩
        ⟨p3.1.1, by simp [show p3.1.1 ≠ u from p3.1.2,
          show p3.1.1 ≠ c from fun h ↦ p3.2 (Subtype.ext h)]⟩ := hp
    exact (Adj.reachable hadj).trans ih

/-! ### 2. Subcase B.1a: an end-block `B` of `G - u` with `B ⊈ N_G(u)` -/

/-- Subcase B.1a of Claim 3: if `G - u` has an end-block `(B, c)` with a vertex outside `N_G(u)`,
we derive a contradiction via the Kelmans transformation on `(u, v)`. -/
theorem liNing_claim3_caseB1a [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (hxy_adj : G.Adj x y) {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    {u c : V} (hux : u ≠ x) (huy : u ≠ y) (hdu : G.degree u < k)
    {B : Finset V} (huB : u ∉ B) (hcB : c ∈ B) (hB2 : ∃ w ∈ B, w ≠ c)
    (hB_cl : ∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B)
    (hB_type : (B.card = 2 ∧ ∃ w ∈ B, w ≠ c ∧ G.Adj c w) ∨
      (G.induce (B : Set V)).IsVertexConnected 2)
    (hB_not_all : ∃ z : V, z ≠ u ∧ z ∉ B)
    (hB_not_sub : ∃ w₀ ∈ B, ¬ G.Adj u w₀) :
    False := by
  classical
  let F : Finset V := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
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
  -- Step 1: find `v ∈ B \ {c}` and `w ∈ B` with `G.Adj u v`, `G.Adj v w`, `¬ G.Adj u w`.
  obtain ⟨v₀, hv₀B, hv₀c, huv₀⟩ := exists_adj_inner_of_end_block_erase h2 huB hcB hB2 hB_cl
  have hex_vw : ∃ v ∈ B, v ≠ c ∧ G.Adj u v ∧ ∃ w ∈ B, G.Adj v w ∧ ¬ G.Adj u w := by
    obtain ⟨w₀, hw₀B, hnuw₀⟩ := hB_not_sub
    rcases hB_type with ⟨hcard2, w', hw'B, hw'c, hcw'⟩ | hB2conn
    · -- `B = {c, v₀}`, so `w₀ = c` and `v = v₀, w = c` works!
      have hB_eq : B = {c, v₀} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h3 : ({c, v₀, z} : Finset V).card ≤ B.card := Finset.card_le_card
            (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> assumption)
          rw [Finset.card_insert_of_notMem (by simp [hv₀c.symm, Ne.symm hnot.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton] at h3
          omega
        · rw [hcard2, Finset.card_pair hv₀c.symm]
      have hw'v₀ : w' = v₀ := by
        rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hw'B
        exact hw'B.resolve_left hw'c
      rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hw₀B
      rcases hw₀B with h1 | h1
      · exact ⟨v₀, hv₀B, hv₀c, huv₀, c, hcB, (hw'v₀ ▸ hcw').symm, h1 ▸ hnuw₀⟩
      · exact (hnuw₀ (h1 ▸ huv₀)).elim
    · -- `B` is `2`-connected: if `w₀ = c`, check a neighbor `w₁ ∈ B \ {c}` of `c`;
      -- otherwise take a path in `B - c` from `v₀` to `w₀`.
      by_cases hw₀c : w₀ = c
      · rw [hw₀c] at hnuw₀
        -- `B` is `2`-connected, so `c` has a neighbor `a ∈ B \ {c}`.
        have hdeg_c : 2 ≤ (G.induce (B : Set V)).degree ⟨c, hcB⟩ := by
          have hcardB : 3 ≤ Fintype.card (B : Set V) := by
            have hlt := (isVertexConnected_iff.mp hB2conn).1
            rw [ENat.card_eq_coe_fintype_card] at hlt
            have : 2 < Fintype.card (B : Set V) := by exact_mod_cast hlt
            omega
          by_contra hlt; push Not at hlt
          have hle1 : ((G.induce (B : Set V)).neighborFinset ⟨c, hcB⟩).card ≤ 1 := by
            rw [card_neighborFinset_eq_degree]; omega
          have hpre := (isVertexConnected_iff.mp hB2conn).2
            (s := ((G.induce (B : Set V)).neighborFinset ⟨c, hcB⟩ : Set (B : Set V)))
            (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : _ < 2))
          obtain ⟨z, hz_ne, hz_not⟩ : ∃ z : (B : Set V),
              z ≠ ⟨c, hcB⟩ ∧ z ∉ (G.induce (B : Set V)).neighborFinset ⟨c, hcB⟩ := by
            by_contra hno'; push Not at hno'
            have hsub : (Finset.univ.erase (⟨c, hcB⟩ : (B : Set V))) ⊆
                (G.induce (B : Set V)).neighborFinset ⟨c, hcB⟩ := fun z hz ↦
              hno' z (Finset.mem_erase.mp hz).1
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
            change Fintype.card (B : Set V) - 1 ≤ _ at this
            omega
          obtain ⟨p⟩ := hpre ⟨⟨c, hcB⟩, by simp⟩ ⟨z, hz_not⟩
          cases p with
          | nil => exact hz_ne rfl
          | @cons _ b _ hcb _ => exact b.2 (by simpa [mem_neighborFinset] using hcb)
        have hpos : 0 < ((G.induce (B : Set V)).neighborFinset ⟨c, hcB⟩).card := by
          rw [card_neighborFinset_eq_degree]; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        rw [mem_neighborFinset] at ha
        by_cases hua : G.Adj u a.1
        · exact ⟨a.1, a.2, fun h ↦ ha.ne (Subtype.ext h.symm), hua, c, hcB, ha.symm, hnuw₀⟩
        · -- Now `a.1 ∈ B \ {c}` and `¬ G.Adj u a.1`: take a walk in `B - c` from `v₀` to `a`.
          have hpre := (isVertexConnected_iff.mp hB2conn).2 (s := {(⟨c, hcB⟩ : (B : Set V))})
            (by rw [Set.encard_singleton]; decide)
          obtain ⟨p⟩ := hpre ⟨⟨v₀, hv₀B⟩, fun h ↦ hv₀c (congrArg Subtype.val h)⟩
            ⟨a, fun h ↦ ha.ne (Subtype.ext (congrArg Subtype.val h).symm)⟩
          suffices ∀ {p1 p2 : ({(⟨c, hcB⟩ : (B : Set V))}ᶜ : Set (B : Set V))}
              (q : ((G.induce (B : Set V)).induce _).Walk p1 p2),
              G.Adj u p1.1.1 → ¬ G.Adj u p2.1.1 →
              ∃ v ∈ B, v ≠ c ∧ G.Adj u v ∧ ∃ w ∈ B, G.Adj v w ∧ ¬ G.Adj u w from
            this p huv₀ hua
          intro p1 p2 q
          induction q with
          | nil => intro h1 h2; exact (h2 h1).elim
          | @cons p1 p3 p2 hp13 _ ih =>
            intro h1 h2
            by_cases h3 : G.Adj u p3.1.1
            · exact ih h3 h2
            · exact ⟨p1.1.1, p1.1.2, fun h ↦ p1.2 (Subtype.ext h), h1, p3.1.1, p3.1.2, hp13, h3⟩
      · have hpre := (isVertexConnected_iff.mp hB2conn).2 (s := {(⟨c, hcB⟩ : (B : Set V))})
          (by rw [Set.encard_singleton]; decide)
        obtain ⟨p⟩ := hpre ⟨⟨v₀, hv₀B⟩, fun h ↦ hv₀c (congrArg Subtype.val h)⟩
          ⟨⟨w₀, hw₀B⟩, fun h ↦ hw₀c (congrArg Subtype.val h)⟩
        suffices ∀ {p1 p2 : ({(⟨c, hcB⟩ : (B : Set V))}ᶜ : Set (B : Set V))}
            (q : ((G.induce (B : Set V)).induce _).Walk p1 p2),
            G.Adj u p1.1.1 → ¬ G.Adj u p2.1.1 →
            ∃ v ∈ B, v ≠ c ∧ G.Adj u v ∧ ∃ w ∈ B, G.Adj v w ∧ ¬ G.Adj u w from
          this p huv₀ hnuw₀
        intro p1 p2 q
        induction q with
        | nil => intro h1 h2; exact (h2 h1).elim
        | @cons p1 p3 p2 hp13 _ ih =>
          intro h1 h2
          by_cases h3 : G.Adj u p3.1.1
          · exact ih h3 h2
          · exact ⟨p1.1.1, p1.1.2, fun h ↦ p1.2 (Subtype.ext h), h1, p3.1.1, p3.1.2, hp13, h3⟩
  obtain ⟨v, hvB, hvc, huv, w, hwB, hvw, hnuw⟩ := hex_vw
  -- Step 2: find `z ∉ B ∪ {u}` with `G.Adj u z` (hence `¬ G.Adj v z`).
  have hex_z : ∃ z : V, z ≠ u ∧ z ≠ v ∧ G.Adj u z ∧ ¬ G.Adj v z := by
    obtain ⟨z₀, hz₀u, hz₀B⟩ := hB_not_all
    let K : Finset V := Finset.univ.filter fun a ↦ a ≠ u ∧ a ∉ B
    have hK_ne : K.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀u, hz₀B⟩⟩
    have huK : u ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hcK : c ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.2 hcB
    have hK_cl : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c → b ∈ K := by
      intro a ha b hab hbu hbc
      have haB := (Finset.mem_filter.mp ha).2.2
      have hbB : b ∉ B := fun hb ↦ haB (hB_cl b hb hbc a hab.symm (Finset.mem_filter.mp ha).2.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hbB⟩
    have hcu : c ≠ u := fun h ↦ huB (h ▸ hcB)
    obtain ⟨B', c', huB', hc'B', _, hB'2, hB'_inK, hB'_cl, _⟩ :=
      exists_end_block_of_erase_component h2 hcu hK_ne huK hcK hK_cl
    obtain ⟨z, hzB', hzc', huz⟩ := exists_adj_inner_of_end_block_erase h2 huB' hc'B' hB'2 hB'_cl
    have hzK : z ∈ K := hB'_inK z hzB' hzc'
    have hzB : z ∉ B := (Finset.mem_filter.mp hzK).2.2
    have hzv : z ≠ v := fun h ↦ hzB (h ▸ hvB)
    exact ⟨z, huz.ne', hzv, huz, fun hvz ↦ hzB (hB_cl v hvB hvc z hvz huz.ne')⟩
  obtain ⟨z, hzu, hzv, huz, hnvz⟩ := hex_z
  -- Step 3: Kelmans graph `G' = kelmansGraph G u v`.
  let G' := kelmansGraph G u v
  have hG'u_2 : (G'.induce ({u}ᶜ : Set V)).IsVertexConnected 2 :=
    isVertexConnected_two_kelmans_erase_u h2 (by omega) huB hcB hvB hvc huv hB_cl hB_type
  by_cases hdu' : 2 ≤ G'.degree u
  · -- `G'` is `2`-connected with strictly larger `∑ deg^2`.
    have hdeg2 : ∃ a b : V, a ≠ b ∧ G'.Adj u a ∧ G'.Adj u b := by
      rw [← G'.card_neighborFinset_eq_degree] at hdu'
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (G'.neighborFinset u).card)
      exact ⟨a, b, hab, (G'.mem_neighborFinset u a).mp ha, (G'.mem_neighborFinset u b).mp hb⟩
    have hG'2 : G'.IsVertexConnected 2 :=
      isVertexConnected_two_of_erase_two_connected hG'u_2 hdeg2
    have hsum_gt : ∑ a : V, G.degree a ^ 2 < ∑ a : V, G'.degree a ^ 2 :=
      kelmansGraph_sum_sq_degree_gt huv
        ⟨z, huz, hzv, hnvz⟩ ⟨w, hvw, fun h ↦ huB (h ▸ hwB), hnuw⟩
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
      have := Finset.card_le_card hF_sub; omega
    obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
      (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
        Prod.Lex.right _ (Prod.Lex.right _ (by rw [hE_eq]; exact Prod.Lex.right _ (by omega))))
    exact hno (exists_isPath_of_kelmansGraph hux huy huv P' hP'p hP'l)
  · -- `G'.degree u < 2`, so `N_{G'}(u) = {v}` and `G'' = G' - u` is `2`-connected on `n - 1` verts.
    have hNu'_eq : G'.neighborFinset u = {v} := by
      have hv_mem : v ∈ G'.neighborFinset u :=
        (G'.mem_neighborFinset u v).mpr (kelmansGraph_adj_uv huv)
      rw [← G'.card_neighborFinset_eq_degree] at hdu'
      have hcard1 : (G'.neighborFinset u).card = 1 := by
        have hpos : 0 < (G'.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
        omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
      rw [ht, Finset.mem_singleton] at hv_mem
      rw [ht, hv_mem]
    let G'' := G'.induce ({u}ᶜ : Set V)
    let x' : ({u}ᶜ : Set V) := ⟨x, hux.symm⟩
    let y' : ({u}ᶜ : Set V) := ⟨y, huy.symm⟩
    have hcard'' : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase u) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hF'' : F.card ≤
        (Finset.univ.filter fun a : ({u}ᶜ : Set V) ↦ a ≠ x' ∧ a ≠ y' ∧ k ≤ G''.degree a).card := by
      refine Finset.card_le_card_of_injOn
        (fun a ↦ if h : a ≠ u then ⟨a, h⟩ else x')
        (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
      · obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp ha).2
        have hau : a ≠ u := fun h ↦ by subst h; omega
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true hau)]
        refine ⟨fun h ↦ hax (congrArg Subtype.val h), fun h ↦ hay (congrArg Subtype.val h), ?_⟩
        by_cases hav : a = v
        · -- `deg_{G''}(v) = deg_{G'}(v) - 1 = (deg_G(u) - 1) + (deg_G(v) - 1) ≥ deg_G(v)`.
          have hdu_ge2 : 2 ≤ G.degree u := by
            by_contra hlt2; push Not at hlt2
            have hle1 : (G.neighborFinset u).card ≤ 1 := by
              rw [G.card_neighborFinset_eq_degree]; omega
            have hpre := (isVertexConnected_iff.mp h2).2
              (s := (G.neighborFinset u : Set V))
              (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : _ < 2))
            obtain ⟨t, htu, htnot⟩ : ∃ t : V, t ≠ u ∧ t ∉ G.neighborFinset u := by
              by_contra hno'; push Not at hno'
              have hsub : Finset.univ.erase u ⊆ G.neighborFinset u := fun t ht ↦
                hno' t (Finset.mem_erase.mp ht).1
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
              omega
            obtain ⟨p⟩ := hpre ⟨u, by simp⟩ ⟨t, htnot⟩
            cases p with
            | nil => exact htu rfl
            | @cons _ b _ hub _ => exact b.2 (by simpa [mem_neighborFinset] using hub)
          have hdeg_v' : G'.degree v = G.degree u + G.degree v - 1 := by
            obtain ⟨hdu_eq, hdv_eq, hd'u_eq, hd'v_eq⟩ := kelmansGraph_degree_u_v (G := G) huv
            change G'.degree u = _ at hd'u_eq
            change G'.degree v = _ at hd'v_eq
            have hdu'1 : G'.degree u = 1 := by
              rw [← G'.card_neighborFinset_eq_degree, hNu'_eq, Finset.card_singleton]
            omega
          have hdeg_v'' : G''.degree ⟨a, hau⟩ = G'.degree a - 1 := by
            subst hav
            have h1 :
                (G''.neighborFinset ⟨a, hau⟩).card = ((G'.neighborFinset a).erase u).card := by
              refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_)
                (fun _ _ _ _ h ↦ Subtype.ext h) (fun t ht ↦ ?_)
              · rw [Finset.mem_erase, G'.mem_neighborFinset]
                exact ⟨t.2, (G''.mem_neighborFinset _ _).mp ht⟩
              · rw [Finset.mem_erase, G'.mem_neighborFinset] at ht
                exact ⟨⟨t, ht.1⟩, (G''.mem_neighborFinset _ _).mpr ht.2, rfl⟩
            rw [← G''.card_neighborFinset_eq_degree, h1,
              Finset.card_erase_of_mem ((G'.mem_neighborFinset a u).mpr
                (kelmansGraph_adj_uv huv).symm), G'.card_neighborFinset_eq_degree]
          rw [hdeg_v'', hav, hdeg_v']; rw [hav] at hda; omega
        · -- `a ∉ {u, v}`: `¬ G'.Adj u a` (since `N_{G'}(u) = {v}`), so `deg_{G''}(a) = deg_G(a)`.
          have hnua' : ¬ G'.Adj a u := fun h ↦ by
            have hm : a ∈ G'.neighborFinset u := (G'.mem_neighborFinset u a).mpr h.symm
            rw [hNu'_eq, Finset.mem_singleton] at hm; exact hav hm
          have hdeg_eq : G''.degree ⟨a, hau⟩ = G'.degree a := by
            rw [← G''.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun t ht ↦ ?_)
            · exact (G'.mem_neighborFinset a t.1).mpr ((G''.mem_neighborFinset _ _).mp ht)
            · have htu : t ≠ u := fun h ↦ hnua' (h ▸ (G'.mem_neighborFinset a t).mp ht)
              exact ⟨⟨t, htu⟩, (G''.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset a t).mp ht),
                rfl⟩
          rw [hdeg_eq, kelmansGraph_degree_eq_of_ne huv hau hav]; exact hda
      · have h1 : a1 ≠ u := fun h ↦ by
          have := (Finset.mem_filter.mp ha1).2.2.2; subst h; omega
        have h2' : a2 ≠ u := fun h ↦ by
          have := (Finset.mem_filter.mp ha2).2.2.2; subst h; omega
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2')] at hEq
        exact congrArg Subtype.val hEq
    obtain ⟨P'', hP''p, hP''l⟩ :=
      hIH G'' x' y' (fun h ↦ hxy (congrArg Subtype.val h)) k hG'u_2 (by omega)
        (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))
    let Pm : G'.Walk x y := P''.map (Embedding.induce (G := G') ({u}ᶜ : Set V)).toHom
    have hPm_len : Pm.length = P''.length := Walk.length_map _ _
    exact hno (exists_isPath_of_kelmansGraph hux huy huv Pm
      (hP''p.map Subtype.val_injective) (hPm_len ▸ hP''l))

/-! ### 3. Subcase B.1b: an end-block `B` of `G - u` with `B ⊆ N_G(u)` and `3 ≤ B.card` -/

/-- Subcase B.1b of Claim 3: if `G - u` has an end-block `(B, c)` with `B ⊆ N_G(u)` and
`3 ≤ B.card`, deleting an edge `u v` (`v ∈ B \ {c}`) yields a `2`-connected graph with strictly
fewer edges outside `s(x, y)` and the same feasible set. -/
theorem liNing_claim3_caseB1b [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    {k : ℕ} (_hk5 : 5 ≤ k)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    {u c : V} (hux : u ≠ x) (huy : u ≠ y) (hdu : G.degree u < k)
    {B : Finset V} (huB : u ∉ B) (hcB : c ∈ B) (hB3 : 3 ≤ B.card)
    (hB_cl : ∀ a ∈ B, a ≠ c → ∀ b : V, G.Adj a b → b ≠ u → b ∈ B)
    (hB_2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hB_not_all : ∃ z : V, z ≠ u ∧ z ∉ B)
    (hB_sub : ∀ w ∈ B, G.Adj u w) :
    False := by
  classical
  -- Pick two distinct inner vertices `v, v' ∈ B \ {c}` (since `3 ≤ B.card`).
  have hBer_card : 2 ≤ (B.erase c).card := by rw [Finset.card_erase_of_mem hcB]; omega
  obtain ⟨v, hv_er, v', hv'_er, hvv'⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.erase c).card)
  obtain ⟨hvc, hvB⟩ := Finset.mem_erase.mp hv_er
  obtain ⟨hv'c, hv'B⟩ := Finset.mem_erase.mp hv'_er
  have huv : G.Adj u v := hB_sub v hvB
  have huv' : G.Adj u v' := hB_sub v' hv'B
  -- Find a neighbor `z ∉ B ∪ {u}` of `u` (from another end-block outside `B`).
  have hex_z : ∃ z : V, z ≠ u ∧ z ∉ B ∧ G.Adj u z := by
    obtain ⟨z₀, hz₀u, hz₀B⟩ := hB_not_all
    let K : Finset V := Finset.univ.filter fun a ↦ a ≠ u ∧ a ∉ B
    have hK_ne : K.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀u, hz₀B⟩⟩
    have huK : u ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hcK : c ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.2 hcB
    have hK_cl : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c → b ∈ K := by
      intro a ha b hab hbu hbc
      have haB := (Finset.mem_filter.mp ha).2.2
      have hbB : b ∉ B := fun hb ↦ haB (hB_cl b hb hbc a hab.symm (Finset.mem_filter.mp ha).2.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hbB⟩
    have hcu : c ≠ u := fun h ↦ huB (h ▸ hcB)
    obtain ⟨B', c', huB', hc'B', _, hB'2, hB'_inK, hB'_cl, _⟩ :=
      exists_end_block_of_erase_component h2 hcu hK_ne huK hcK hK_cl
    obtain ⟨z, hzB', hzc', huz⟩ := exists_adj_inner_of_end_block_erase h2 huB' hc'B' hB'2 hB'_cl
    exact ⟨z, huz.ne', (Finset.mem_filter.mp (hB'_inK z hzB' hzc')).2.2, huz⟩
  obtain ⟨z, hzu, hzB, huz⟩ := hex_z
  -- `deg_G(v) ≤ |B| < |N_G(u)| < k`, so `v` is non-feasible!
  have hdv : G.degree v < k := by
    have hNv_sub : G.neighborFinset v ⊆ insert u (B.erase v) := fun a ha ↦ by
      rw [G.mem_neighborFinset] at ha
      by_cases hau : a = u
      · exact hau ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha.ne', hB_cl v hvB hvc a ha hau⟩)
    have hNu_sup : insert z B ⊆ G.neighborFinset u := fun a ha ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp ha with rfl | haB
      · exact huz
      · exact hB_sub a haB
    have h1 := Finset.card_le_card hNv_sub
    have h2' := Finset.card_le_card hNu_sup
    rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem
      (fun h ↦ huB (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem hvB] at h1
    rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hzB] at h2'
    omega
  -- Delete edge `u v`: `G' := G.deleteEdges {s(u, v)}`.
  let G' := G.deleteEdges {s(u, v)}
  have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hcard3 : 3 ≤ Fintype.card V := by
    have hlt := (isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at hlt
    have : 2 < Fintype.card V := by exact_mod_cast hlt
    omega
  -- `G'` is `2`-connected by Lemma 3.2(iii) (`isVertexConnected_two_insert_of_adj_components`).
  have hG'2 : G'.IsVertexConnected 2 := by
    have hGu_eq : G'.induce ({u}ᶜ : Set V) = G.induce ({u}ᶜ : Set V) := by
      ext a b
      simp only [SimpleGraph.induce_adj, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro _ (⟨h, _⟩ | ⟨_, h⟩)
      · exact a.2 h
      · exact b.2 h
    have hconn : (G'.induce ({u}ᶜ : Set V)).Preconnected := by
      rw [hGu_eq]
      exact (isVertexConnected_iff.mp h2).2 (s := {u}) (by rw [Set.encard_singleton]; decide)
    have hdeg2 : ∃ a b : V, a ≠ b ∧ G'.Adj u a ∧ G'.Adj u b := by
      refine ⟨c, z, fun h ↦ hzB (h ▸ hcB), ?_, ?_⟩
      · exact SimpleGraph.deleteEdges_adj.mpr
          ⟨hB_sub c hcB, by simp [hvc.symm, huv.ne]⟩
      · exact SimpleGraph.deleteEdges_adj.mpr
          ⟨huz, by simp [show z ≠ v from fun h ↦ hzB (h ▸ hvB), huv.ne]⟩
    refine isVertexConnected_two_insert_of_adj_components hcard3 hconn hdeg2 ?_
    intro c' w hc'u hwu hwc' hnot_pre
    have hGuc'_eq : G'.induce ({u, c'}ᶜ : Set V) = G.induce ({u, c'}ᶜ : Set V) := by
      ext a b
      simp only [SimpleGraph.induce_adj, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro _ (⟨h, _⟩ | ⟨_, h⟩)
      · exact a.2 (Or.inl h)
      · exact b.2 (Or.inl h)
    -- Let `K` be the component of `w` in `G - {u, c'}`.
    let K : Finset V := Finset.univ.filter fun a ↦
      ∃ (hau : a ≠ u) (hac : a ≠ c'),
        (G.induce ({u, c'}ᶜ : Set V)).Reachable
          ⟨w, by simp [hwu, hwc']⟩ ⟨a, by simp [hau, hac]⟩
    have hK_ne : K.Nonempty := ⟨w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hwu, hwc', Reachable.refl _⟩⟩
    have huK : u ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hc'K : c' ∉ K := fun h ↦ (Finset.mem_filter.mp h).2.2.1 rfl
    have hK_cl : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ≠ u → b ≠ c' → b ∈ K := by
      intro a ha b hab hbu hbc'
      obtain ⟨hau, hac', hra⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hbc',
        hra.trans (Adj.reachable (show (G.induce ({u, c'}ᶜ : Set V)).Adj _ _ from hab))⟩
    obtain ⟨BK, cK, huBK, hcKBK, _, hBK2, hBK_inK, hBK_cl, _⟩ :=
      exists_end_block_of_erase_component h2 hc'u hK_ne huK hc'K hK_cl
    obtain ⟨a, haBK, hacK, hua⟩ := exists_adj_inner_of_end_block_erase h2 huBK hcKBK hBK2 hBK_cl
    have haK : a ∈ K := hBK_inK a haBK hacK
    obtain ⟨hau, hac', hra⟩ := (Finset.mem_filter.mp haK).2
    by_cases hav : a = v
    · -- `v ∈ K`: since `B` is `2`-connected and `c'` is a cut-vertex of `G - u`, `c' ∉ B \ {c}`,
      -- so `v'` is reachable from `v` in `B - c`, hence in `G - {u, c'}`, and `G'.Adj u v'`!
      have hc'_not_B_inner : c' ∈ B → c' = c := by
        intro hc'B
        by_contra hc'ne
        -- If `c' ∈ B \ {c}`, then `(G - u) - c'` is connected (same proof as `hv_not_cut`),
        -- contradicting `hnot_pre`!
        apply hnot_pre
        rw [hGuc'_eq]
        have hcu : c ≠ u := fun h ↦ huB (h ▸ hcB)
        suffices ∀ t : ({u, c'}ᶜ : Set V),
            (G.induce ({u, c'}ᶜ : Set V)).Reachable t ⟨c, by simp [hcu, Ne.symm hc'ne]⟩ by
          intro t1 t2; exact (this t1).trans (this t2).symm
        intro t
        by_cases htB : t.1 ∈ B
        · have hpre := (isVertexConnected_iff.mp hB_2).2 (s := {(⟨c', hc'B⟩ : (B : Set V))})
            (by rw [Set.encard_singleton]; decide)
          obtain ⟨p⟩ := hpre ⟨⟨t.1, htB⟩, fun h ↦ t.2 (Or.inr (congrArg Subtype.val h))⟩
            ⟨⟨c, hcB⟩, fun h ↦ hc'ne (congrArg Subtype.val h).symm⟩
          suffices ∀ {p1 p2 : ({(⟨c', hc'B⟩ : (B : Set V))}ᶜ : Set (B : Set V))}
              (q : ((G.induce (B : Set V)).induce _).Walk p1 p2),
              (G.induce ({u, c'}ᶜ : Set V)).Reachable
                ⟨p1.1.1, by simp [show p1.1.1 ≠ u from fun h ↦ huB (h ▸ p1.1.2),
                  show p1.1.1 ≠ c' from fun h ↦ p1.2 (Subtype.ext h)]⟩
                ⟨p2.1.1, by simp [show p2.1.1 ≠ u from fun h ↦ huB (h ▸ p2.1.2),
                  show p2.1.1 ≠ c' from fun h ↦ p2.2 (Subtype.ext h)]⟩ from
            this p
          intro p1 p2 q
          induction q with
          | nil => exact Reachable.refl _
          | @cons p1 p3 p2 hp _ ih =>
            have hadj : (G.induce ({u, c'}ᶜ : Set V)).Adj
                ⟨p1.1.1, by simp [show p1.1.1 ≠ u from fun h ↦ huB (h ▸ p1.1.2),
                  show p1.1.1 ≠ c' from fun h ↦ p1.2 (Subtype.ext h)]⟩
                ⟨p3.1.1, by simp [show p3.1.1 ≠ u from fun h ↦ huB (h ▸ p3.1.2),
                  show p3.1.1 ≠ c' from fun h ↦ p3.2 (Subtype.ext h)]⟩ := hp
            exact (Adj.reachable hadj).trans ih
        · have hH_conn : (G.induce ({u}ᶜ : Set V)).Preconnected :=
            (isVertexConnected_iff.mp h2).2 (s := {u}) (by rw [Set.encard_singleton]; decide)
          let cH : ({u}ᶜ : Set V) := ⟨c, hcu⟩
          obtain ⟨p⟩ := hH_conn ⟨t.1, fun h ↦ t.2 (Or.inl h)⟩ cH
          suffices ∀ {p1 p2 : ({u}ᶜ : Set V)} (q : (G.induce ({u}ᶜ : Set V)).Walk p1 p2),
              p2 = cH → ∀ (hp1B : p1.1 ∉ B), (G.induce ({u, c'}ᶜ : Set V)).Reachable
                ⟨p1.1, by simp [show p1.1 ≠ u from p1.2,
                  show p1.1 ≠ c' from fun h ↦ hp1B (h ▸ hc'B)]⟩
                ⟨c, by simp [hcu, Ne.symm hc'ne]⟩ from
            this p rfl htB
          intro p1 p2 q
          induction q with
          | nil => intro hEq hnot; exact (hnot (congrArg Subtype.val hEq ▸ hcB)).elim
          | @cons p1 p3 p2 hp13 _ ih =>
            intro hEq hp1B
            by_cases hp3B : p3.1 ∈ B
            · have hp3c : p3.1 = c := by
                by_contra hne; exact hp1B (hB_cl p3.1 hp3B hne p1.1 hp13.symm p1.2)
              have hadj : (G.induce ({u, c'}ᶜ : Set V)).Adj
                  ⟨p1.1, by simp [show p1.1 ≠ u from p1.2,
                    show p1.1 ≠ c' from fun h ↦ hp1B (h ▸ hc'B)]⟩
                  ⟨c, by simp [hcu, Ne.symm hc'ne]⟩ := hp3c ▸ hp13
              exact Adj.reachable hadj
            · have hadj : (G.induce ({u, c'}ᶜ : Set V)).Adj
                  ⟨p1.1, by simp [show p1.1 ≠ u from p1.2,
                    show p1.1 ≠ c' from fun h ↦ hp1B (h ▸ hc'B)]⟩
                  ⟨p3.1, by simp [show p3.1 ≠ u from p3.2,
                    show p3.1 ≠ c' from fun h ↦ hp3B (h ▸ hc'B)]⟩ := hp13
              exact (Adj.reachable hadj).trans (ih hEq hp3B)
      have hv'c' : v' ≠ c' := fun h ↦ hv'c (hc'_not_B_inner (h ▸ hv'B) ▸ h)
      have hpre := (isVertexConnected_iff.mp hB_2).2 (s := {(⟨c, hcB⟩ : (B : Set V))})
        (by rw [Set.encard_singleton]; decide)
      obtain ⟨p⟩ := hpre ⟨⟨v, hvB⟩, fun h ↦ hvc (congrArg Subtype.val h)⟩
        ⟨⟨v', hv'B⟩, fun h ↦ hv'c (congrArg Subtype.val h)⟩
      have hvv'_reach : (G.induce ({u, c'}ᶜ : Set V)).Reachable
          ⟨a, by simp [hau, hac']⟩ ⟨v', by simp [huv'.ne', hv'c']⟩ := by
        subst hav
        suffices ∀ {p1 p2 : ({(⟨c, hcB⟩ : (B : Set V))}ᶜ : Set (B : Set V))}
            (q : ((G.induce (B : Set V)).induce _).Walk p1 p2),
            (G.induce ({u, c'}ᶜ : Set V)).Reachable
              ⟨p1.1.1, by simp [show p1.1.1 ≠ u from fun h ↦ huB (h ▸ p1.1.2),
                show p1.1.1 ≠ c' from
                  fun h ↦ p1.2 (Subtype.ext (hc'_not_B_inner (h ▸ p1.1.2) ▸ h))]⟩
              ⟨p2.1.1, by simp [show p2.1.1 ≠ u from fun h ↦ huB (h ▸ p2.1.2),
                show p2.1.1 ≠ c' from
                  fun h ↦ p2.2 (Subtype.ext (hc'_not_B_inner (h ▸ p2.1.2) ▸ h))]⟩ from
          this p
        intro p1 p2 q
        induction q with
        | nil => exact Reachable.refl _
        | @cons p1 p3 p2 hp _ ih =>
          have hadj : (G.induce ({u, c'}ᶜ : Set V)).Adj
              ⟨p1.1.1, by simp [show p1.1.1 ≠ u from fun h ↦ huB (h ▸ p1.1.2),
                show p1.1.1 ≠ c' from
                  fun h ↦ p1.2 (Subtype.ext (hc'_not_B_inner (h ▸ p1.1.2) ▸ h))]⟩
              ⟨p3.1.1, by simp [show p3.1.1 ≠ u from fun h ↦ huB (h ▸ p3.1.2),
                show p3.1.1 ≠ c' from
                  fun h ↦ p3.2 (Subtype.ext (hc'_not_B_inner (h ▸ p3.1.2) ▸ h))]⟩ := hp
          exact (Adj.reachable hadj).trans ih
      refine ⟨v', huv'.ne', hv'c', ?_,
        SimpleGraph.deleteEdges_adj.mpr ⟨huv', by simp [hvv'.symm, huv.ne]⟩⟩
      rw [hGuc'_eq]; exact hra.trans hvv'_reach
    · refine ⟨a, hau, hac', ?_,
        SimpleGraph.deleteEdges_adj.mpr ⟨hua, by simp [hav, huv.ne]⟩⟩
      rw [hGuc'_eq]; exact hra
  -- Strictly fewer edges outside `s(x, y)` (since `u ∉ {x, y}`).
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
  -- Same feasible set (since `u, v ∉ F`).
  have hF_sub : (Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G.degree a) ⊆
      (Finset.univ.filter fun a : V ↦ a ≠ x ∧ a ≠ y ∧ k ≤ G'.degree a) := by
    intro a ha
    obtain ⟨hax, hay, hda⟩ := (Finset.mem_filter.mp ha).2
    have hau : a ≠ u := fun h ↦ by subst h; omega
    have hav : a ≠ v := fun h ↦ by subst h; omega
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
    have := Finset.card_le_card hF_sub; omega
  obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
    (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
      Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hE_lt)))
  exact hno ⟨P'.map (Hom.ofLE hG'_le), hP'p.map Function.injective_id,
    by rw [Walk.length_map]; exact hP'l⟩


end PaperLib.SimpleGraph
