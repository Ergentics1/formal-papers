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

/-!
# Li–Ning Theorem 1.1: Block Decomposition and Claim 5

Canonical block decomposition around a non-cut-vertex and Claim 5 (`G - x` is `2`-connected) of
Li and Ning (2021), Theorem 1.1 (*J. Combin. Theory Ser. B* **149**, 166–195).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

variable {V : Type u}

/-! ### 1. Elementary Path and Connectivity Helpers -/

/-- In a `2`-connected graph `H`, any two distinct vertices `a ≠ b` are joined by a simple path of
length at least `2`. -/
theorem exists_isPath_length_ge_two_of_isVertexConnected_two [Finite V]
    {H : SimpleGraph V} (h2 : H.IsVertexConnected 2)
    {a b : V} (hab : a ≠ b) :
    ∃ P : H.Walk a b, P.IsPath ∧ 2 ≤ P.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg : 2 ≤ H.degree a := by
    have hcard3 : 3 ≤ Fintype.card V := by
      have h := (isVertexConnected_iff.mp h2).1
      rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
    by_contra hlt
    have hle1 : (H.neighborFinset a).card ≤ 1 := by
      rw [H.card_neighborFinset_eq_degree]; omega
    have hex_out : ∃ z : V, z ≠ a ∧ z ∉ H.neighborFinset a := by
      have hsub : (insert a (H.neighborFinset a)).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]
        have := Finset.card_insert_le a (H.neighborFinset a); omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
      exact ⟨z, fun h ↦ hz (h ▸ Finset.mem_insert_self _ _),
        fun h ↦ hz (Finset.mem_insert_of_mem h)⟩
    obtain ⟨z, hza, hzN⟩ := hex_out
    have hsn : (H.neighborFinset a : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : _ < 2)
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hsn
      ⟨a, fun h ↦ (H.mem_neighborFinset a a).mp h |>.ne rfl⟩ ⟨z, hzN⟩
    cases p with
    | nil => exact hza rfl
    | @cons _ w _ haw _ =>
      exact w.2 ((H.mem_neighborFinset a w.1).mpr haw)
  have hpos : 0 < ((H.neighborFinset a).erase b).card := by
    have := Finset.pred_card_le_card_erase (s := H.neighborFinset a) (a := b)
    rw [H.card_neighborFinset_eq_degree] at this; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwb, haw⟩ := Finset.mem_erase.mp hw
  rw [H.mem_neighborFinset] at haw
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 (s := {a})
    (by rw [Set.encard_singleton]; decide) ⟨w, haw.ne'⟩ ⟨b, hab.symm⟩
  let q := p.toPath
  let qH : H.Walk w b := q.1.map (Embedding.induce (G := H) ({a}ᶜ : Set V)).toHom
  have hqp : qH.IsPath := q.2.map Subtype.val_injective
  have ha_not : a ∉ qH.support := by
    intro h
    have hm : a ∈ (q.1.map (Embedding.induce (G := H) ({a}ᶜ : Set V)).toHom).support := h
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨z, _, hz⟩ := hm; exact z.2 hz
  refine ⟨Walk.cons haw qH, Walk.IsPath.cons hqp ha_not, ?_⟩
  have hlen : qH.length = q.1.length := Walk.length_map _ _
  have hq_pos : 1 ≤ q.1.length := by
    by_contra h0
    exact hwb (congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := q.1) (by omega)))
  rw [Walk.length_cons, hlen]; omega

/-- If `G` is `2`-connected, `x ≠ c`, and `S ⊆ V \ {x, c}` is nonempty and closed under adjacency
outside `{x, c}`, then there is a simple `(x, c)`-path `Q` of length `≥ 2` whose internal vertices
all lie in `S`. -/
theorem exists_isPath_ge_two_in_closed_component {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x c : V} (hxc : x ≠ c)
    {S : Finset V} (hS_ne : S.Nonempty) (hxS : x ∉ S) (hcS : c ∉ S)
    (hS_cl : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ x → b ≠ c → b ∈ S) :
    ∃ Q : G.Walk x c, Q.IsPath ∧ 2 ≤ Q.length ∧
      ∀ z ∈ Q.support, z ≠ x → z ≠ c → z ∈ S := by
  classical
  -- Step 1: `x` has a neighbor `s₁ ∈ S` (take a path in `G - c` from `s₀ ∈ S` to `x`).
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨p0⟩ := (isVertexConnected_iff.mp h2).2 (s := {c})
    (by rw [Set.encard_singleton]; decide) ⟨s₀, fun h ↦ hcS (h ▸ hs₀)⟩ ⟨x, hxc⟩
  have hex_s1 : ∃ s₁ ∈ S, G.Adj x s₁ := by
    suffices ∀ {a b : ({c}ᶜ : Set V)} (q : (G.induce ({c}ᶜ : Set V)).Walk a b),
        a.1 ∈ S → b.1 = x → ∃ s₁ ∈ S, G.Adj x s₁ from
      this p0 hs₀ rfl
    intro a b q
    induction q with
    | nil => intro haS hEq; exact (hxS (hEq ▸ haS)).elim
    | @cons a d b had rest ih =>
      intro haS hEq
      by_cases hdx : d.1 = x
      · exact ⟨a.1, haS, by rw [← hdx]; exact had.symm⟩
      · exact ih (hS_cl a.1 haS d.1 had hdx d.2) hEq
  obtain ⟨s₁, hs₁S, hxs₁⟩ := hex_s1
  -- Step 2: take a simple path `q` from `s₁` to `c` in `G - x`; all vertices before `c` lie in `S`.
  obtain ⟨p1⟩ := (isVertexConnected_iff.mp h2).2 (s := {x})
    (by rw [Set.encard_singleton]; decide) ⟨s₁, hxs₁.ne'⟩ ⟨c, hxc.symm⟩
  let q := p1.toPath
  have hq_in_S : ∀ z ∈ q.1.support, z.1 ≠ c → z.1 ∈ S := by
    suffices ∀ {a b : ({x}ᶜ : Set V)} (w : (G.induce ({x}ᶜ : Set V)).Walk a b),
        w.IsPath → a.1 ∈ S → b.1 = c → ∀ z ∈ w.support, z.1 ≠ c → z.1 ∈ S from
      this q.1 q.2 hs₁S rfl
    intro a b w hw haS hb
    induction w with
    | nil => intro z hz hzc; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ haS
    | @cons a d b had rest ih =>
      intro z hz hzc
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact haS
      · by_cases hdc : d.1 = c
        · -- `d = b` (since `b.1 = c`), so `rest` is `nil` (as `w.IsPath`), hence `z = d`, absurd!
          have hdb : d = b := Subtype.ext (hdc.trans hb.symm)
          subst hdb
          have hrest0 : rest.length = 0 := by
            by_contra hpos
            cases rest with
            | nil => exact hpos rfl
            | @cons _ e _ _ rest2 =>
              have hnd := hw.of_cons.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 rest2.end_mem_support
          cases rest with
          | nil =>
            rw [Walk.support_nil, List.mem_singleton] at hz
            exact (hzc (hz ▸ hdc)).elim
          | cons _ _ => simp at hrest0
        · exact ih hw.of_cons (hS_cl a.1 haS d.1 had d.2 hdc) hb z hz hzc
  let qG : G.Walk s₁ c := q.1.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom
  have hqGp : qG.IsPath := q.2.map Subtype.val_injective
  have hx_not : x ∉ qG.support := fun h ↦ by
    have hm : x ∈ (q.1.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom).support := h
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨z, _, hz⟩ := hm; exact z.2 hz
  refine ⟨Walk.cons hxs₁ qG, Walk.IsPath.cons hqGp hx_not, ?_, ?_⟩
  · have hlen : qG.length = q.1.length := Walk.length_map _ _
    have hpos : 1 ≤ q.1.length := by
      by_contra h0
      have h1 : s₁ = c := congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := q.1) (by omega))
      exact hcS (h1 ▸ hs₁S)
    rw [Walk.length_cons, hlen]; omega
  · intro z hz hzx hzc
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (hzx rfl).elim
    · have hm : z ∈ (q.1.map (Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom).support := hz
      rw [Walk.support_map, List.mem_map] at hm
      obtain ⟨w, hw, rfl⟩ := hm
      exact hq_in_S w hw hzc

/-- Graph obtained from `H` on `W` by adding a new vertex (`none : Option W`) adjacent to all
`some w` satisfying `P w`. -/
def optionAddGraph {W : Type u} (H : SimpleGraph W) (P : W → Prop) : SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some x, some y => H.Adj x y
    | none, some y => P y
    | some x, none => P x
    | none, none => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- Adding a new vertex (`none : Option W`) adjacent to at least two distinct vertices of a
`2`-connected graph `H` on `W` produces a `2`-connected graph on `Option W`. -/
theorem isVertexConnected_two_option_add {W : Type u} [Finite W]
    {H : SimpleGraph W} (h2 : H.IsVertexConnected 2)
    (P : W → Prop) {w₁ w₂ : W} (h12 : w₁ ≠ w₂) (hw₁ : P w₁) (hw₂ : P w₂) :
    (optionAddGraph H P).IsVertexConnected 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let H' := optionAddGraph H P
  have hcard3 : 3 ≤ Fintype.card W := by
    have h := (isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_option]
             exact_mod_cast (by omega : 2 < _),
    fun s hs a b ↦ ?_⟩
  have hW_reach : ∀ (x y : W) (hx : some x ∉ s) (hy : some y ∉ s),
      (H'.induce sᶜ).Reachable ⟨some x, hx⟩ ⟨some y, hy⟩ := by
    intro x y hx hy
    let sW : Set W := {w : W | some w ∈ s}
    have hsW : sW.encard < 2 := by
      have hle : sW.encard ≤ s.encard := by
        have := (Option.some_injective W).encard_image sW
        rw [← this]; exact Set.encard_le_encard (fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hw)
      exact lt_of_le_of_lt hle hs
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hsW ⟨x, hx⟩ ⟨y, hy⟩
    suffices ∀ {p1 p2 : (sWᶜ : Set W)} (q : (H.induce sWᶜ).Walk p1 p2),
        (H'.induce sᶜ).Reachable ⟨some p1.1, p1.2⟩ ⟨some p2.1, p2.2⟩ from this p
    intro p1 p2 q
    induction q with
    | nil => exact Reachable.refl _
    | @cons p1 p3 p2 hp _ ih =>
      have hadj : (H'.induce sᶜ).Adj ⟨some p1.1, p1.2⟩ ⟨some p3.1, p3.2⟩ := hp
      exact (Adj.reachable hadj).trans ih
  have hto_W : ∀ z : (sᶜ : Set (Option W)), ∃ (w : W) (hw : some w ∉ s),
      (H'.induce sᶜ).Reachable z ⟨some w, hw⟩ := by
    intro z
    cases hz : z.1 with
    | some w =>
      have hw : some w ∉ s := hz ▸ z.2
      have : z = ⟨some w, hw⟩ := Subtype.ext hz
      exact ⟨w, hw, this ▸ Reachable.refl _⟩
    | none =>
      have h1 : some w₁ ∉ s ∨ some w₂ ∉ s := by
        by_contra hboth; push Not at hboth
        have hle : ({some w₁, some w₂} : Set (Option W)).encard ≤ s.encard :=
          Set.encard_le_encard (Set.pair_subset hboth.1 hboth.2)
        rw [Set.encard_pair (fun h ↦ h12 (Option.some.inj h))] at hle
        exact not_lt_of_ge hle hs
      rcases h1 with hns | hns
      · exact ⟨w₁, hns, Adj.reachable (by change H'.Adj z.1 (some w₁); rw [hz]; exact hw₁)⟩
      · exact ⟨w₂, hns, Adj.reachable (by change H'.Adj z.1 (some w₂); rw [hz]; exact hw₂)⟩
  obtain ⟨wa, hwa, hra⟩ := hto_W a
  obtain ⟨wb, hwb, hrb⟩ := hto_W b
  exact hra.trans ((hW_reach wa wb hwa hwb).trans hrb.symm)

/-- Repeated Lemma 3.2(v): deleting any set `T` of vertices with clique neighborhoods from a
`2`-connected graph `H` (leaving at least `3` vertices) preserves `2`-connectedness. -/
theorem isVertexConnected_two_erase_clique_subset {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (h2 : H.IsVertexConnected 2)
    (T : Finset W)
    (hcl : ∀ t ∈ T, ∀ a b : W, H.Adj t a → H.Adj t b → a ≠ b → H.Adj a b)
    (h3 : 3 ≤ (Finset.univ \ T).card) :
    (H.induce ((Finset.univ \ T : Finset W) : Set W)).IsVertexConnected 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    let e : H ≃g H.induce ((Finset.univ \ ∅ : Finset W) : Set W) :=
      { toFun := fun a ↦ ⟨a, by simp⟩
        invFun := fun a ↦ a.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact isVertexConnected_two_of_iso e h2
  | @insert t T1 htT1 ih =>
    have hT1_cl : ∀ s ∈ T1, ∀ a b : W, H.Adj s a → H.Adj s b → a ≠ b → H.Adj a b :=
      fun s hs ↦ hcl s (Finset.mem_insert_of_mem hs)
    have ht_mem : t ∈ Finset.univ \ T1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htT1⟩
    have hcard_eq : (Finset.univ \ insert t T1).card + 1 = (Finset.univ \ T1).card := by
      have h1 : Finset.univ \ insert t T1 = (Finset.univ \ T1).erase t := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      rw [h1, Finset.card_erase_add_one ht_mem]
    have h1_2 := ih hT1_cl (by omega)
    let H1 := H.induce ((Finset.univ \ T1 : Finset W) : Set W)
    have hcl_t : ∀ a ∈ H1.neighborFinset ⟨t, ht_mem⟩, ∀ b ∈ H1.neighborFinset ⟨t, ht_mem⟩,
        a ≠ b → H1.Adj a b := fun a ha b hb hab ↦ by
      rw [H1.mem_neighborFinset] at ha hb
      exact hcl t (Finset.mem_insert_self _ _) a.1 b.1 ha hb (fun h ↦ hab (Subtype.ext h))
    have h1_er := isVertexConnected_two_erase_of_isClique_neighborFinset h1_2
      (by rw [Fintype.card_of_subtype (Finset.univ \ T1) (fun _ ↦ by simp)]; omega) hcl_t
    let e : H1.induce ({(⟨t, ht_mem⟩ : ((Finset.univ \ T1 : Finset W) : Set W))}ᶜ :
          Set ((Finset.univ \ T1 : Finset W) : Set W)) ≃g
        H.induce ((Finset.univ \ insert t T1 : Finset W) : Set W) :=
      { toFun := fun a ↦ ⟨a.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          rcases Finset.mem_insert.mp h with hEq | h1
          · exact a.2 (Subtype.ext hEq)
          · exact (Finset.mem_sdiff.mp a.1.2).2 h1⟩⟩
        invFun := fun a ↦ ⟨⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_sdiff.mp a.2).2 (Finset.mem_insert_of_mem h)⟩⟩,
          fun h ↦ (Finset.mem_sdiff.mp a.2).2
            ((congrArg Subtype.val h) ▸ Finset.mem_insert_self _ _)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact isVertexConnected_two_of_iso e h1_er

/-! ### 2. Canonical Block Decomposition Around a Non-Cut-Vertex -/

/-- Canonical block decomposition of a finite connected graph `H` around a non-cut-vertex `y`:
- `B` is the unique block of `H` containing `y` (`N_H(y) ⊆ B`, `2`-connected if `|B| ≥ 3`);
- `Y ⊆ B \ {y}` is the set of cut-vertices of `H` lying in `B`;
- `S c` (`c ∈ Y`) are pairwise disjoint nonempty closed branches partitioning `V \ B`. -/
theorem exists_block_decomposition_of_non_cut {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W}
    (hH_conn : H.Preconnected) {y : W}
    (hy_nc : (H.induce ({y}ᶜ : Set W)).Preconnected) :
    ∃ (B Y : Finset W) (S : W → Finset W),
      y ∈ B ∧
      (∀ w : W, H.Adj y w → w ∈ B) ∧
      Y ⊆ B.erase y ∧
      (3 ≤ B.card → (H.induce (B : Set W)).IsVertexConnected 2) ∧
      (∀ c ∈ Y, (S c).Nonempty ∧ (∀ z ∈ S c, z ∉ B) ∧
        (∀ a ∈ S c, ∀ b : W, H.Adj a b → b ≠ c → b ∈ S c)) ∧
      (∀ c1 ∈ Y, ∀ c2 ∈ Y, c1 ≠ c2 → Disjoint (S c1) (S c2)) ∧
      (∀ z : W, z ∉ B → ∃ c ∈ Y, z ∈ S c) ∧
      (¬ H.IsVertexConnected 2 → 3 ≤ Fintype.card W → Y.Nonempty) := by
  classical
  -- `w ∈ B` iff no vertex `c ∉ {y, w}` separates `w` from `y` in `H`.
  let B : Finset W := Finset.univ.filter fun w ↦
    ∀ (c : W) (hcy : c ≠ y) (hcw : c ≠ w),
      (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ ⟨w, hcw.symm⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun c hcy _ ↦ Reachable.refl (⟨y, hcy.symm⟩ : ({c}ᶜ : Set W))⟩
  have hNyB : ∀ w : W, H.Adj y w → w ∈ B := fun w hyw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hcy hcw ↦
      Adj.reachable (show (H.induce ({c}ᶜ : Set W)).Adj ⟨y, hcy.symm⟩ ⟨w, hcw.symm⟩ from hyw)⟩
  -- For any `c ≠ y`, `S c` is the set of vertices separated from `y` by `c`.
  let S : W → Finset W := fun c ↦ Finset.univ.filter fun z ↦
    ∃ (hcy : c ≠ y) (hcz : c ≠ z),
      ¬ (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ ⟨z, hcz.symm⟩
  let Y : Finset W := (B.erase y).filter fun c ↦ (S c).Nonempty
  have hYsub : Y ⊆ B.erase y := Finset.filter_subset _ _
  -- Helper: any simple walk `w` in `H` from `a ∈ B` to `b ∈ B` stays inside `B`!
  have hpath_in_B : ∀ {a b : W} (w : H.Walk a b), w.IsPath → a ∈ B → b ∈ B →
      ∀ z ∈ w.support, z ∈ B := by
    intro a b w hw haB hbB z hz
    by_contra hznot
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hznot
    obtain ⟨d, hdy, hdz, hsep⟩ := hznot
    -- `w` visits `z` (not reachable from `y` in `H - d`), while `a, b ∈ B` are either `= d` or
    -- reachable from `y` in `H - d`. Thus both `w.takeUntil z hz` and `w.dropUntil z hz` must
    -- contain `d`!
    have hd_take : d ∈ (w.takeUntil z hz).support := by
      by_contra hdnot
      have had : a ≠ d := fun h ↦ hdnot (h ▸ (w.takeUntil z hz).start_mem_support)
      have hrya : (H.induce ({d}ᶜ : Set W)).Reachable ⟨y, hdy.symm⟩ ⟨a, had⟩ :=
        (Finset.mem_filter.mp haB).2 d hdy had.symm
      suffices ∀ {p1 p2 : W} (q : H.Walk p1 p2) (hp1 : p1 ≠ d) (hp2 : p2 ≠ d),
          d ∉ q.support → (H.induce ({d}ᶜ : Set W)).Reachable ⟨p1, hp1⟩ ⟨p2, hp2⟩ from
        hsep (hrya.trans (this (w.takeUntil z hz) had hdz.symm hdnot))
      intro p1 p2 q
      induction q with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons p1 p3 p2 hp rest ih =>
        intro hp1 hp2 hdn
        have hp3 : p3 ≠ d := fun h ↦ hdn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        exact (Adj.reachable (show (H.induce ({d}ᶜ : Set W)).Adj ⟨p1, hp1⟩ ⟨p3, hp3⟩ from hp)).trans
          (ih hp3 hp2 (fun h ↦ hdn (List.mem_cons_of_mem _ h)))
    have hd_drop : d ∈ (w.dropUntil z hz).support := by
      by_contra hdnot
      have hbd : b ≠ d := fun h ↦ hdnot (h ▸ (w.dropUntil z hz).end_mem_support)
      have hryb : (H.induce ({d}ᶜ : Set W)).Reachable ⟨y, hdy.symm⟩ ⟨b, hbd⟩ :=
        (Finset.mem_filter.mp hbB).2 d hdy hbd.symm
      suffices ∀ {p1 p2 : W} (q : H.Walk p1 p2) (hp1 : p1 ≠ d) (hp2 : p2 ≠ d),
          d ∉ q.support → (H.induce ({d}ᶜ : Set W)).Reachable ⟨p1, hp1⟩ ⟨p2, hp2⟩ from
        hsep (hryb.trans (this (w.dropUntil z hz) hdz.symm hbd hdnot).symm)
      intro p1 p2 q
      induction q with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons p1 p3 p2 hp rest ih =>
        intro hp1 hp2 hdn
        have hp3 : p3 ≠ d := fun h ↦ hdn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        exact (Adj.reachable (show (H.induce ({d}ᶜ : Set W)).Adj ⟨p1, hp1⟩ ⟨p3, hp3⟩ from hp)).trans
          (ih hp3 hp2 (fun h ↦ hdn (List.mem_cons_of_mem _ h)))
    -- Since `d ≠ z`, `d` appears in `(w.dropUntil z hz).support.tail`, contradicting `w.IsPath`!
    have hnd := hw.support_nodup
    rw [← Walk.take_spec w hz, Walk.support_append, List.nodup_append] at hnd
    have hd_tail : d ∈ (w.dropUntil z hz).support.tail := by
      have hsp : (w.dropUntil z hz).support = z :: (w.dropUntil z hz).support.tail := by
        cases w.dropUntil z hz <;> simp
      rw [hsp, List.mem_cons] at hd_drop
      exact hd_drop.resolve_left hdz
    exact hnd.2.2 d hd_take d hd_tail rfl
  -- Property 4: `3 ≤ B.card → (H.induce B).IsVertexConnected 2`.
  have hB2 : 3 ≤ B.card → (H.induce (B : Set W)).IsVertexConnected 2 := by
    intro hB3
    rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_of_subtype B (fun _ ↦ by simp)]
               exact_mod_cast (by omega : 2 < B.card), fun s hs a b ↦ ?_⟩
    by_cases hemp : s = ∅
    · subst hemp
      obtain ⟨p⟩ := hH_conn a.1.1 b.1.1
      let q := p.toPath
      have hqB : ∀ z ∈ q.1.support, z ∈ B := hpath_in_B q.1 q.2 a.1.2 b.1.2
      suffices ∀ {p1 p2 : W} (w : H.Walk p1 p2) (hwB : ∀ z ∈ w.support, z ∈ B),
          ((H.induce (B : Set W)).induce (∅ : Set (B : Set W))ᶜ).Reachable
            ⟨⟨p1, hwB p1 w.start_mem_support⟩, by simp⟩
            ⟨⟨p2, hwB p2 w.end_mem_support⟩, by simp⟩ from this q.1 hqB
      intro p1 p2 w hwB
      induction w with
      | nil => exact Reachable.refl _
      | @cons p1 p3 p2 hp _ ih =>
        have hadj : ((H.induce (B : Set W)).induce (∅ : Set (B : Set W))ᶜ).Adj
            ⟨⟨p1, hwB p1 (Walk.start_mem_support _)⟩, by simp⟩
            ⟨⟨p3, hwB p3 (List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩, by simp⟩ := hp
        exact (Adj.reachable hadj).trans (ih fun z hz ↦ hwB z (List.mem_cons_of_mem _ hz))
    · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hs_eq : s = {c} := by
        ext z; simp only [Set.mem_singleton_iff]
        constructor
        · intro hz; by_contra hne
          have hle : ({c, z} : Set (B : Set W)).encard ≤ s.encard :=
            Set.encard_le_encard (Set.pair_subset hc hz)
          rw [Set.encard_pair (Ne.symm hne)] at hle; exact not_lt_of_ge hle hs
        · rintro rfl; exact hc
      have hac : a.1.1 ≠ c.1 := fun h ↦ a.2 ((Subtype.ext h : a.1 = c).symm ▸ hc)
      have hbc : b.1.1 ≠ c.1 := fun h ↦ b.2 ((Subtype.ext h : b.1 = c).symm ▸ hc)
      have hr : (H.induce ({c.1}ᶜ : Set W)).Reachable ⟨a.1.1, hac⟩ ⟨b.1.1, hbc⟩ := by
        by_cases hcy : c.1 = y
        · obtain ⟨p⟩ := hy_nc ⟨a.1.1, fun h ↦ hac (h.trans hcy.symm)⟩
            ⟨b.1.1, fun h ↦ hbc (h.trans hcy.symm)⟩
          suffices ∀ {p1 p2 : ({y}ᶜ : Set W)} (w : (H.induce ({y}ᶜ : Set W)).Walk p1 p2),
              (H.induce ({c.1}ᶜ : Set W)).Reachable
                ⟨p1.1, fun h ↦ p1.2 (h.trans hcy)⟩ ⟨p2.1, fun h ↦ p2.2 (h.trans hcy)⟩ from this p
          intro p1 p2 w
          induction w with
          | nil => exact Reachable.refl _
          | @cons p1 p3 p2 hp _ ih =>
            have hadj : (H.induce ({c.1}ᶜ : Set W)).Adj
                ⟨p1.1, fun h ↦ p1.2 (h.trans hcy)⟩ ⟨p3.1, fun h ↦ p3.2 (h.trans hcy)⟩ := hp
            exact (Adj.reachable hadj).trans ih
        · exact ((Finset.mem_filter.mp a.1.2).2 c.1 hcy hac.symm).symm.trans
            ((Finset.mem_filter.mp b.1.2).2 c.1 hcy hbc.symm)
      obtain ⟨p⟩ := hr
      let q := p.toPath
      let qH : H.Walk a.1.1 b.1.1 := q.1.map (Embedding.induce (G := H) ({c.1}ᶜ : Set W)).toHom
      have hqB : ∀ z ∈ q.1.support, z.1 ∈ B := fun z hz ↦
        hpath_in_B qH (q.2.map Subtype.val_injective) a.1.2 b.1.2 z.1
          (by change z.1 ∈ (q.1.map (Embedding.induce (G := H) ({c.1}ᶜ : Set W)).toHom).support
              rw [Walk.support_map]; exact List.mem_map.mpr ⟨z, hz, rfl⟩)
      suffices ∀ {p1 p2 : ({c.1}ᶜ : Set W)} (w : (H.induce ({c.1}ᶜ : Set W)).Walk p1 p2)
          (hwB : ∀ z ∈ w.support, z.1 ∈ B),
          ((H.induce (B : Set W)).induce sᶜ).Reachable
            ⟨⟨p1.1, hwB p1 w.start_mem_support⟩, fun h ↦ by
              rw [hs_eq] at h
              exact p1.2 (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp h))⟩
            ⟨⟨p2.1, hwB p2 w.end_mem_support⟩, fun h ↦ by
              rw [hs_eq] at h
              exact p2.2 (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp h))⟩ from
        this q.1 hqB
      intro p1 p2 w hwB
      induction w with
      | nil => exact Reachable.refl _
      | @cons p1 p3 p2 hp _ ih =>
        have hadj : ((H.induce (B : Set W)).induce sᶜ).Adj
            ⟨⟨p1.1, hwB p1 (Walk.start_mem_support _)⟩, fun h ↦ by
              rw [hs_eq] at h
              exact p1.2 (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp h))⟩
            ⟨⟨p3.1, hwB p3 (List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩, fun h ↦ by
              rw [hs_eq] at h
              exact p3.2 (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp h))⟩ := hp
        exact (Adj.reachable hadj).trans (ih fun z hz ↦ hwB z (List.mem_cons_of_mem _ hz))
  -- Property 5: properties of `S c` for `c ∈ Y`.
  have hS_props : ∀ c ∈ Y, (S c).Nonempty ∧ (∀ z ∈ S c, z ∉ B) ∧
      (∀ a ∈ S c, ∀ b : W, H.Adj a b → b ≠ c → b ∈ S c) := by
    intro c hcY
    obtain ⟨_, hSc_ne⟩ := Finset.mem_filter.mp hcY
    refine ⟨hSc_ne, fun z hzS hzB ↦ ?_, fun a haS b hab hbc ↦ ?_⟩
    · obtain ⟨hcy, hcz, hnotr⟩ := (Finset.mem_filter.mp hzS).2
      exact hnotr ((Finset.mem_filter.mp hzB).2 c hcy hcz)
    · obtain ⟨hcy, hca, hnotr⟩ := (Finset.mem_filter.mp haS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy, hbc.symm, fun hr ↦ hnotr ?_⟩
      exact hr.trans (Adj.reachable
        (show (H.induce ({c}ᶜ : Set W)).Adj ⟨b, hbc⟩ ⟨a, hca.symm⟩ from hab.symm))
  -- Property 6: pairwise disjointness of `S c1` and `S c2`.
  have hS_disj : ∀ c1 ∈ Y, ∀ c2 ∈ Y, c1 ≠ c2 → Disjoint (S c1) (S c2) := by
    intro c1 hc1 c2 hc2 h12
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨hc1y, hc1z, hnot1⟩ := (Finset.mem_filter.mp hz1).2
    obtain ⟨hc2y, hc2z, hnot2⟩ := (Finset.mem_filter.mp hz2).2
    have hc1B : c1 ∈ B := (Finset.mem_erase.mp (hYsub hc1)).2
    have hc2B : c2 ∈ B := (Finset.mem_erase.mp (hYsub hc2)).2
    obtain ⟨p⟩ := hH_conn y z
    let q := p.toPath
    -- Both `c1` and `c2` must lie on `q`!
    have hmem_of_sep : ∀ {c : W} (hcy : c ≠ y) (hcz : c ≠ z),
        ¬ (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ ⟨z, hcz.symm⟩ → c ∈ q.1.support := by
      intro c hcy hcz hnot
      by_contra hcn
      suffices ∀ {p1 p2 : W} (w : H.Walk p1 p2) (hp1 : p1 ≠ c) (hp2 : p2 ≠ c),
          c ∉ w.support → (H.induce ({c}ᶜ : Set W)).Reachable ⟨p1, hp1⟩ ⟨p2, hp2⟩ from
        hnot (this q.1 hcy.symm hcz.symm hcn)
      intro p1 p2 w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons p1 p3 p2 hp rest ih =>
        intro hp1 hp2 hcn
        have hp3 : p3 ≠ c := fun h ↦ hcn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        exact (Adj.reachable (show (H.induce ({c}ᶜ : Set W)).Adj ⟨p1, hp1⟩ ⟨p3, hp3⟩ from hp)).trans
          (ih hp3 hp2 (fun h ↦ hcn (List.mem_cons_of_mem _ h)))
    have hc1q : c1 ∈ q.1.support := hmem_of_sep hc1y hc1z hnot1
    have hc2q : c2 ∈ q.1.support := hmem_of_sep hc2y hc2z hnot2
    have hlift_avoid : ∀ {c a b : W} (w : H.Walk a b) (ha : a ≠ c) (hb : b ≠ c),
        c ∉ w.support → (H.induce ({c}ᶜ : Set W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro c a b w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons a d b had rest ih =>
        intro ha hb hcn
        have hd : d ≠ c := fun h ↦ hcn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        exact (Adj.reachable (show (H.induce ({c}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨d, hd⟩ from had)).trans
          (ih hd hb (fun h ↦ hcn (List.mem_cons_of_mem _ h)))
    -- Either `c2 ∉ (q.1.dropUntil c1 hc1q).support` or `c1 ∉ (q.1.dropUntil c2 hc2q).support`!
    have hdrop_dich : ∀ {a b : W} (w : H.Walk a b), w.IsPath →
        ∀ (hc1w : c1 ∈ w.support) (hc2w : c2 ∈ w.support),
        c2 ∉ (w.dropUntil c1 hc1w).support ∨ c1 ∉ (w.dropUntil c2 hc2w).support := by
      intro a b w hw
      induction w with
      | nil =>
        intro hc1w hc2w
        rw [Walk.support_nil, List.mem_singleton] at hc1w hc2w
        exact (h12 (hc1w.trans hc2w.symm)).elim
      | @cons a d b had rest ih =>
        intro hc1w hc2w
        have hnd := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        by_cases ha1 : a = c1
        · subst ha1
          have hc2r : c2 ∈ rest.support :=
            (List.mem_cons.mp (by rwa [Walk.support_cons] at hc2w)).resolve_left h12.symm
          right
          simp only [Walk.dropUntil, h12, ↓reduceDIte]
          exact fun h ↦ hnd.1 (Walk.support_dropUntil_subset_support rest hc2r h)
        · by_cases ha2 : a = c2
          · subst ha2
            have hc1r : c1 ∈ rest.support :=
              (List.mem_cons.mp (by rwa [Walk.support_cons] at hc1w)).resolve_left h12
            left
            simp only [Walk.dropUntil, h12.symm, ↓reduceDIte]
            exact fun h ↦ hnd.1 (Walk.support_dropUntil_subset_support rest hc1r h)
          · have hc1r : c1 ∈ rest.support :=
              (List.mem_cons.mp (by rwa [Walk.support_cons] at hc1w)).resolve_left (Ne.symm ha1)
            have hc2r : c2 ∈ rest.support :=
              (List.mem_cons.mp (by rwa [Walk.support_cons] at hc2w)).resolve_left (Ne.symm ha2)
            simp only [Walk.dropUntil, ha1, ha2, ↓reduceDIte]
            exact ih hw.of_cons hc1r hc2r
    rcases hdrop_dich q.1 q.2 hc1q hc2q with hc2_not | hc1_not
    · exact hnot2 (((Finset.mem_filter.mp hc1B).2 c2 hc2y h12.symm).trans
        (hlift_avoid (q.1.dropUntil c1 hc1q) h12 hc2z.symm hc2_not))
    · exact hnot1 (((Finset.mem_filter.mp hc2B).2 c1 hc1y h12).trans
        (hlift_avoid (q.1.dropUntil c2 hc2q) h12.symm hc1z.symm hc1_not))
  -- Property 7: every `z ∉ B` belongs to `S c` for some `c ∈ Y`.
  have hcover : ∀ z : W, z ∉ B → ∃ c ∈ Y, z ∈ S c := by
    intro z hznot
    -- Take a simple path `q` from `y` to `z`, and pick the FIRST vertex `c` on `q` that separates
    -- `z` from `y` in `H`!
    obtain ⟨p⟩ := hH_conn y z
    let q := p.toPath
    have hsep_ex : ∃ c ∈ q.1.support, ∃ (hcy : c ≠ y) (hcz : c ≠ z),
        ¬ (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ ⟨z, hcz.symm⟩ := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hznot
      obtain ⟨d, hdy, hdz, hnot⟩ := hznot
      refine ⟨d, ?_, hdy, hdz, hnot⟩
      by_contra hdn
      suffices ∀ {p1 p2 : W} (w : H.Walk p1 p2) (hp1 : p1 ≠ d) (hp2 : p2 ≠ d),
          d ∉ w.support → (H.induce ({d}ᶜ : Set W)).Reachable ⟨p1, hp1⟩ ⟨p2, hp2⟩ from
        hnot (this q.1 hdy.symm hdz.symm hdn)
      intro p1 p2 w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons p1 p3 p2 hp rest ih =>
        intro hp1 hp2 hdn
        have hp3 : p3 ≠ d := fun h ↦ hdn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
        exact (Adj.reachable (show (H.induce ({d}ᶜ : Set W)).Adj ⟨p1, hp1⟩ ⟨p3, hp3⟩ from hp)).trans
          (ih hp3 hp2 (fun h ↦ hdn (List.mem_cons_of_mem _ h)))
    -- Pick `c ∈ q.1.support` minimizing `(q.1.takeUntil c hc).length`!
    let P_sep : W → Prop := fun c ↦
      ∃ (hc : c ∈ q.1.support) (hcy : c ≠ y) (hcz : c ≠ z),
        ¬ (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ ⟨z, hcz.symm⟩
    let Cset : Finset W := Finset.univ.filter P_sep
    have hCne : Cset.Nonempty := by
      obtain ⟨c, hc, hcy, hcz, hnot⟩ := hsep_ex
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hcy, hcz, hnot⟩⟩
    obtain ⟨c, hcC, hc_min⟩ := Cset.exists_min_image
      (fun w ↦ if h : w ∈ q.1.support then (q.1.takeUntil w h).length else 0) hCne
    obtain ⟨hcq, hcy, hcz, hnot⟩ := (Finset.mem_filter.mp hcC).2
    have hzSc : z ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy, hcz, hnot⟩
    -- Prove `c ∈ B`! If not, some `d ≠ y, c` separates `c` from `y`; then `d` also separates `z`
    -- from `y` AND lies strictly earlier on `q.takeUntil c`, contradicting minimality of `c`!
    have hcB : c ∈ B := by
      by_contra hcnot
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hcnot
      obtain ⟨d, hdy, hdc, hnot_dc⟩ := hcnot
      -- `d` must lie on `q.takeUntil c hcq`!
      have hd_take : d ∈ (q.1.takeUntil c hcq).support := by
        by_contra hdn
        suffices ∀ {p1 p2 : W} (w : H.Walk p1 p2) (hp1 : p1 ≠ d) (hp2 : p2 ≠ d),
            d ∉ w.support → (H.induce ({d}ᶜ : Set W)).Reachable ⟨p1, hp1⟩ ⟨p2, hp2⟩ from
          hnot_dc (this (q.1.takeUntil c hcq) hdy.symm hdc.symm hdn)
        intro p1 p2 w
        induction w with
        | nil => intro _ _ _; exact Reachable.refl _
        | @cons p1 p3 p2 hp rest ih =>
          intro hp1 hp2 hdn
          have hp3 : p3 ≠ d := fun h ↦ hdn (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
          have hadj : (H.induce ({d}ᶜ : Set W)).Adj ⟨p1, hp1⟩ ⟨p3, hp3⟩ := hp
          exact (Adj.reachable hadj).trans (ih hp3 hp2 (fun h ↦ hdn (List.mem_cons_of_mem _ h)))
      have hdq : d ∈ q.1.support := Walk.support_takeUntil_subset_support q.1 hcq hd_take
      have hdz : d ≠ z := fun h ↦ by
        subst h
        -- `z ∈ (q.takeUntil c).support`, contradicting `q.IsPath` since `c ≠ z`!
        have hnd := q.2.support_nodup
        rw [← Walk.take_spec q.1 hcq, Walk.support_append, List.nodup_append] at hnd
        have hz_tail : d ∈ (q.1.dropUntil c hcq).support.tail := by
          have hsp : (q.1.dropUntil c hcq).support = c :: (q.1.dropUntil c hcq).support.tail := by
            cases q.1.dropUntil c hcq <;> simp
          have hmem : d ∈ (q.1.dropUntil c hcq).support := Walk.end_mem_support _
          rw [hsp, List.mem_cons] at hmem
          exact hmem.resolve_left hdc
        exact hnd.2.2 d hd_take d hz_tail rfl
      -- `d` separates `z` from `y` in `H`: any path from `y` to `z` avoiding `d` must hit `c`!
      have hnot_dz : ¬ (H.induce ({d}ᶜ : Set W)).Reachable ⟨y, hdy.symm⟩ ⟨z, hdz.symm⟩ := by
        rintro ⟨r⟩
        have hc_in_r : (⟨c, hdc.symm⟩ : ({d}ᶜ : Set W)) ∈ r.support := by
          by_contra hcn
          suffices ∀ {p1 p2 : ({d}ᶜ : Set W)} (w : (H.induce ({d}ᶜ : Set W)).Walk p1 p2)
              (hp1 : p1.1 ≠ c) (hp2 : p2.1 ≠ c),
              (⟨c, hdc.symm⟩ : ({d}ᶜ : Set W)) ∉ w.support →
              (H.induce ({c}ᶜ : Set W)).Reachable ⟨p1.1, hp1⟩ ⟨p2.1, hp2⟩ from
            hnot (this r hcy.symm hcz.symm hcn)
          intro p1 p2 w
          induction w with
          | nil => intro _ _ _; exact Reachable.refl _
          | @cons p1 p3 p2 hp rest ih =>
            intro hp1 hp2 hcn
            have hp3 : p3.1 ≠ c := fun h ↦ by
              have hp3eq : p3 = ⟨c, hdc.symm⟩ := Subtype.ext h
              exact hcn (List.mem_cons_of_mem _ (hp3eq ▸ rest.start_mem_support))
            have hadj : (H.induce ({c}ᶜ : Set W)).Adj ⟨p1.1, hp1⟩ ⟨p3.1, hp3⟩ := hp
            exact (Adj.reachable hadj).trans
              (ih hp3 hp2 (fun h ↦ hcn (List.mem_cons_of_mem _ h)))
        exact hnot_dc ⟨r.takeUntil ⟨c, hdc.symm⟩ hc_in_r⟩
      have hdC : d ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdq, hdy, hdz, hnot_dz⟩
      have hle := hc_min d hdC
      rw [dite_eq_left_of_eq_true (eq_true hcq), dite_eq_left_of_eq_true (eq_true hdq)] at hle
      have hlt : (q.1.takeUntil d hdq).length < (q.1.takeUntil c hcq).length := by
        have hsub_gen : ∀ {a b : W} (w0 : H.Walk a b) (hc0 : c ∈ w0.support)
            (hd0 : d ∈ (w0.takeUntil c hc0).support),
            (w0.takeUntil d (Walk.support_takeUntil_subset_support w0 hc0 hd0)).length <
              (w0.takeUntil c hc0).length := by
          intro a b w0
          induction w0 with
          | nil =>
            intro hc0 hd0
            have h1 := Walk.support_takeUntil_subset_support Walk.nil hc0 hd0
            rw [Walk.support_nil, List.mem_singleton] at hc0 h1
            exact (hdc (h1.trans hc0.symm)).elim
          | @cons a e b hae rest ih =>
            intro hc0 hd0
            by_cases hac : a = c
            · subst hac
              simp only [Walk.takeUntil, ↓reduceDIte, Walk.support_nil, List.mem_singleton] at hd0
              exact (hdc hd0).elim
            · by_cases had : a = d
              · subst had
                simp only [Walk.takeUntil, ↓reduceDIte, hac, Walk.length_nil, Walk.length_cons]
                omega
              · have hc_rest : c ∈ rest.support :=
                  (List.mem_cons.mp (by rwa [Walk.support_cons] at hc0)).resolve_left (Ne.symm hac)
                have hd_rest : d ∈ (rest.takeUntil c hc_rest).support := by
                  simp only [Walk.takeUntil, hac, ↓reduceDIte, Walk.support_cons,
                    List.mem_cons] at hd0
                  exact hd0.resolve_left (Ne.symm had)
                have h1 := ih hc_rest hd_rest
                simp only [Walk.takeUntil, had, hac, ↓reduceDIte, Walk.length_cons]
                omega
        exact hsub_gen q.1 hcq hd_take
      omega
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcy, hcB⟩, ⟨z, hzSc⟩⟩, hzSc⟩
  -- Property 8: if `H` is separable and `3 ≤ |W|`, then `Y` is nonempty.
  have hY_ne : ¬ H.IsVertexConnected 2 → 3 ≤ Fintype.card W → Y.Nonempty := by
    intro hsep hcard3
    have hex_cut : ∃ c : W, ¬ (H.induce ({c}ᶜ : Set W)).Preconnected := by
      by_contra hno; push Not at hno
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
            have hle : ({c, z} : Set W).encard ≤ s.encard :=
              Set.encard_le_encard (Set.pair_subset hc hz)
            rw [Set.encard_pair (Ne.symm hne)] at hle; exact not_lt_of_ge hle hs
          · rintro rfl; exact hc
        subst hs_eq; exact hno c a b
    obtain ⟨c, hnot_c⟩ := hex_cut
    have hcy : c ≠ y := fun h ↦ hnot_c (h ▸ hy_nc)
    have hex_z : ∃ z : ({c}ᶜ : Set W),
        ¬ (H.induce ({c}ᶜ : Set W)).Reachable ⟨y, hcy.symm⟩ z := by
      by_contra hno; push Not at hno
      exact hnot_c (fun a b ↦ (hno a).symm.trans (hno b))
    obtain ⟨z, hznot⟩ := hex_z
    have hz_not_B : z.1 ∉ B := fun hzB ↦ hznot ((Finset.mem_filter.mp hzB).2 c hcy (Ne.symm z.2))
    obtain ⟨c', hc'Y, _⟩ := hcover z.1 hz_not_B
    exact ⟨c', hc'Y⟩
  exact ⟨B, Y, S, hyB, hNyB, hYsub, hB2, hS_props, hS_disj, hcover, hY_ne⟩

/-! ### 3. Claim 5: `G - x` is `2`-Connected -/

/-- **Li–Ning Claim 5**: in a minimal counterexample `G` (`G.Adj x y`, `5 ≤ k`), `G - x` is
`2`-connected (and symmetrically `G - y` is `2`-connected). -/
theorem liNing_claim5 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2)) :
    (G.induce ({x}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hcl1 : (G.induce ({x, y}ᶜ : Set V)).Preconnected :=
    liNing_claim1 h2 hxy (by omega) hF hno hIH
  have hcl3 : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b :=
    fun u hux huy hdu ↦ liNing_claim3 h2 hxy hxy_adj hk5 hno hIH hF hux huy hdu
  have hcl4_y : 2 ≤ ((G.neighborFinset y).erase x).card := by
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
    exact liNing_claim4 h2 hxy.symm hxy_adj.symm hk5 hF' hno' hIH'
      (fun u huy hux hdu ↦ hcl3 u hux huy hdu)
  by_contra hsep
  let H := G.induce ({x}ᶜ : Set V)
  have hH_conn : H.Preconnected := (isVertexConnected_iff.mp h2).2 (s := {x})
    (by rw [Set.encard_singleton]; decide)
  have hy_nc :
      (H.induce ({(⟨y, hxy.symm⟩ : ({x}ᶜ : Set V))}ᶜ : Set ({x}ᶜ : Set V))).Preconnected := by
    intro a b
    have ha : a.1.1 ∈ ({x, y}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨a.1.2, fun h ↦ a.2 (Subtype.ext h)⟩
    have hb : b.1.1 ∈ ({x, y}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨b.1.2, fun h ↦ b.2 (Subtype.ext h)⟩
    obtain ⟨p⟩ := hcl1 ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩
    suffices ∀ {p1 p2 : ({x, y}ᶜ : Set V)} (q : (G.induce ({x, y}ᶜ : Set V)).Walk p1 p2),
        (H.induce ({(⟨y, hxy.symm⟩ : ({x}ᶜ : Set V))}ᶜ : Set ({x}ᶜ : Set V))).Reachable
          ⟨⟨p1.1, fun h ↦ p1.2 (Or.inl h)⟩, fun h ↦ p1.2 (Or.inr (congrArg Subtype.val h))⟩
          ⟨⟨p2.1, fun h ↦ p2.2 (Or.inl h)⟩, fun h ↦ p2.2 (Or.inr (congrArg Subtype.val h))⟩ from
      this p
    intro p1 p2 q
    induction q with
    | nil => exact Reachable.refl _
    | @cons p1 p3 p2 hp _ ih =>
      have hadj : (H.induce ({(⟨y, hxy.symm⟩ : ({x}ᶜ : Set V))}ᶜ : Set ({x}ᶜ : Set V))).Adj
          ⟨⟨p1.1, fun h ↦ p1.2 (Or.inl h)⟩, fun h ↦ p1.2 (Or.inr (congrArg Subtype.val h))⟩
          ⟨⟨p3.1, fun h ↦ p3.2 (Or.inl h)⟩, fun h ↦ p3.2 (Or.inr (congrArg Subtype.val h))⟩ := hp
      exact (Adj.reachable hadj).trans ih
  obtain ⟨B, Y, S, hyB, hNyB, hYsub, hB2_of3, hS_props, hS_disj, hcover, hY_ne_of⟩ :=
    exists_block_decomposition_of_non_cut hH_conn hy_nc
  -- `3 ≤ B.card` (since `y` has `≥ 2` neighbors in `G - x`, all lying in `B`).
  have hB3 : 3 ≤ B.card := by
    have hsub : ((G.neighborFinset y).erase x).card ≤ (B.erase ⟨y, hxy.symm⟩).card := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ if h : w ≠ x then ⟨w, h⟩ else ⟨y, hxy.symm⟩)
        (fun w hw ↦ ?_) (fun a ha b hb hEq ↦ ?_)
      · obtain ⟨hwx, hwy⟩ := Finset.mem_erase.mp hw
        rw [G.mem_neighborFinset] at hwy
        simp only [Finset.mem_coe, Finset.mem_erase]
        rw [dite_eq_left_of_eq_true (eq_true hwx)]
        exact ⟨fun h ↦ hwy.ne' (congrArg Subtype.val h), hNyB ⟨w, hwx⟩ hwy⟩
      · obtain ⟨hax, _⟩ := Finset.mem_erase.mp ha
        obtain ⟨hbx, _⟩ := Finset.mem_erase.mp hb
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true hax), dite_eq_left_of_eq_true (eq_true hbx)] at hEq
        exact congrArg Subtype.val hEq
    rw [Finset.card_erase_of_mem hyB] at hsub; omega
  have hB2 : (H.induce (B : Set ({x}ᶜ : Set V))).IsVertexConnected 2 := hB2_of3 hB3
  have hcardH3 : 3 ≤ Fintype.card ({x}ᶜ : Set V) := by
    have := Finset.card_le_univ B; omega
  have hY_ne : Y.Nonempty := hY_ne_of hsep hcardH3
  -- Fact 1: for every `c ∈ Y` with `2 ≤ (S c).card`, `2 * (S c ∩ F_H).card ≤ (S c).card - 2`!
  have hFact1 : ∀ c ∈ Y, 2 ≤ (S c).card →
      2 * ((S c).filter fun w ↦ w.1 ∈ F).card ≤ (S c).card - 2 := by
    intro c hcY hSc2
    by_contra hgt
    push Not at hgt
    let SV : Finset V := (S c).image Subtype.val
    have hSV_card : SV.card = (S c).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hxSV : x ∉ SV := fun h ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
    have hcSV : c.1 ∉ SV := fun h ↦ by
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp h
      exact (hS_props c hcY).2.1 w hwS (Subtype.ext hw ▸ (Finset.mem_erase.mp (hYsub hcY)).2)
    have hSV_cl : ∀ a ∈ SV, ∀ b : V, G.Adj a b → b ≠ x → b ≠ c.1 → b ∈ SV := by
      intro a ha b hab hbx hbc
      obtain ⟨aH, haS, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨⟨b, hbx⟩,
        (hS_props c hcY).2.2 aH haS ⟨b, hbx⟩ hab (fun h ↦ hbc (congrArg Subtype.val h)), rfl⟩
    have hSV_ne : SV.Nonempty := (hS_props c hcY).1.image _
    have hxc : x ≠ c.1 := Ne.symm c.2
    let U : Finset V := insert x (insert c.1 SV)
    let Gi : SimpleGraph (U : Set V) :=
      (G.induce (U : Set V)) ⊔ SimpleGraph.fromEdgeSet
        {s(⟨x, Finset.mem_insert_self _ _⟩,
          ⟨c.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)}
    have hGi2 : Gi.IsVertexConnected 2 :=
      isVertexConnected_two_of_two_cut_add_edge h2 hxc hSV_ne hxSV hcSV hSV_cl
    have hU_card : U.card = (S c).card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxc, hxSV]),
        Finset.card_insert_of_notMem hcSV, hSV_card]
    -- Every `w ∈ SV` has `w ≠ x, w ≠ y` (since `y ∈ B` and `S c ∩ B = ∅`).
    have hySV : y ∉ SV := fun h ↦ by
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp h
      have hwy : w = ⟨y, hxy.symm⟩ := Subtype.ext hw
      exact (hS_props c hcY).2.1 w hwS (hwy ▸ hyB)
    -- Non-feasible vertices in `SV` have clique neighborhoods in `G`, hence in `Gi`!
    let NF : Finset V := SV.filter fun w ↦ w ∉ F
    have hNF_clique : ∀ w ∈ NF, ∀ a ∈ G.neighborFinset w, ∀ b ∈ G.neighborFinset w,
        a ≠ b → G.Adj a b := fun w hw ↦ by
      obtain ⟨hwSV, hwNF⟩ := Finset.mem_filter.mp hw
      have hwx : w ≠ x := fun h ↦ hxSV (h ▸ hwSV)
      have hwy : w ≠ y := fun h ↦ hySV (h ▸ hwSV)
      have hdw : G.degree w < k := by
        by_contra hge; push Not at hge
        exact hwNF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy, hge⟩)
      exact hcl3 w hwx hwy hdw
    -- Choose `T ⊆ NF` of size `min 2 NF.card`: `Gi - T` is `2`-connected and satisfies `hIH` with
    -- `k' = k - 2`!
    have hex_P : ∃ P : Gi.Walk ⟨x, Finset.mem_insert_self _ _⟩
        ⟨c.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
        P.IsPath ∧ k - 2 ≤ P.length := by
      -- Let `T ⊆ NF` have size `min 2 NF.card`.
      have hT_ex : ∃ T : Finset V, T ⊆ NF ∧ T.card = min 2 NF.card := by
        rcases le_or_gt 2 NF.card with h2NF | hlt2
        · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h2NF
          exact ⟨T, hTsub, by rw [hTcard, min_eq_left h2NF]⟩
        · exact ⟨NF, Finset.Subset.rfl, by rw [min_eq_right (le_of_lt hlt2)]⟩
      obtain ⟨T, hTsub, hTcard⟩ := hT_ex
      have hT_le2 : T.card ≤ 2 := by omega
      have hSVF_eq : (SV.filter fun w ↦ w ∈ F).card = ((S c).filter fun w ↦ w.1 ∈ F).card := by
        refine Finset.card_bij (fun a ha ↦ ⟨a, fun h ↦ hxSV (h ▸ (Finset.mem_filter.mp ha).1)⟩)
          (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun a ha ↦ ?_)
        · obtain ⟨haSV, haF⟩ := Finset.mem_filter.mp ha
          obtain ⟨aH, haS, rfl⟩ := Finset.mem_image.mp haSV
          exact Finset.mem_filter.mpr ⟨haS, haF⟩
        · obtain ⟨haS, haF⟩ := Finset.mem_filter.mp ha
          exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, haF⟩,
            Subtype.ext rfl⟩
      have hNF_plus_F : NF.card + (SV.filter fun w ↦ w ∈ F).card = SV.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := SV) (p := fun w ↦ w ∈ F)
        change (SV.filter fun w ↦ w ∈ F).card + NF.card = SV.card at h1
        omega
      -- Let `U' = U \ T`. Then `x, c.1 ∈ U'` and `Gi' = Gi.induce U'` is `2`-connected!
      let U' : Finset V := U \ T
      have hxT : x ∉ T := fun h ↦ hxSV (Finset.mem_filter.mp (hTsub h)).1
      have hcT : c.1 ∉ T := fun h ↦ hcSV (Finset.mem_filter.mp (hTsub h)).1
      have hxU' : x ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hxT⟩
      have hcU' : c.1 ∈ U' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hcT⟩
      have hT_sub_U : T ⊆ U := fun w hw ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp (hTsub hw)).1)
      have hU'_card : U'.card = (S c).card + 2 - T.card := by
        rw [Finset.card_sdiff_of_subset hT_sub_U, hU_card]
      -- `3 ≤ U'.card` (since `2 * |SV ∩ F| ≥ |S c| - 1 ≥ 1`, so `|SV ∩ F| ≥ 1`, hence `|U'| ≥ 3`).
      have hSVF_pos : 1 ≤ (SV.filter fun w ↦ w ∈ F).card := by omega
      have hU'3 : 3 ≤ U'.card := by omega
      -- Helper: deleting `T` (size 0, 1, or 2) from `Gi` preserves `2`-connectedness!
      let Gi' : SimpleGraph (U' : Set V) :=
        (G.induce (U' : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(⟨x, hxU'⟩, ⟨c.1, hcU'⟩)}
      have hGi'2 : Gi'.IsVertexConnected 2 := by
        let TU : Finset (U : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ T
        have hTU_cl : ∀ t ∈ TU, ∀ a b : (U : Set V),
            Gi.Adj t a → Gi.Adj t b → a ≠ b → Gi.Adj a b := by
          intro t ht a b hta htb hab
          have htT : t.1 ∈ T := (Finset.mem_filter.mp ht).2
          have htNF : t.1 ∈ NF := hTsub htT
          have htSV : t.1 ∈ SV := (Finset.mem_filter.mp htNF).1
          have htaG : G.Adj t.1 a.1 := hta.resolve_right fun ⟨hm, _⟩ ↦ by
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h1' : t.1 = x := congrArg Subtype.val h1; exact hxSV (h1' ▸ htSV)
            · have h1' : t.1 = c.1 := congrArg Subtype.val h1; exact hcSV (h1' ▸ htSV)
          have htbG : G.Adj t.1 b.1 := htb.resolve_right fun ⟨hm, _⟩ ↦ by
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h1' : t.1 = x := congrArg Subtype.val h1; exact hxSV (h1' ▸ htSV)
            · have h1' : t.1 = c.1 := congrArg Subtype.val h1; exact hcSV (h1' ▸ htSV)
          exact Or.inl (hNF_clique t.1 htNF a.1 ((G.mem_neighborFinset t.1 a.1).mpr htaG)
            b.1 ((G.mem_neighborFinset t.1 b.1).mpr htbG) (fun h ↦ hab (Subtype.ext h)))
        have hcard3 : 3 ≤ (Finset.univ \ TU).card := by
          have heq : (Finset.univ \ TU).card = U'.card := by
            refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
            · refine Finset.mem_sdiff.mpr ⟨a.2, fun h ↦ ?_⟩
              exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            · obtain ⟨hbU, hbT⟩ := Finset.mem_sdiff.mp hb
              exact ⟨⟨b, hbU⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h ↦ hbT (Finset.mem_filter.mp h).2⟩, rfl⟩
          omega
        have hraw := isVertexConnected_two_erase_clique_subset hGi2 TU hTU_cl hcard3
        let e : Gi.induce ((Finset.univ \ TU : Finset (U : Set V)) : Set (U : Set V)) ≃g Gi' :=
          { toFun := fun a ↦ ⟨a.1.1, Finset.mem_sdiff.mpr ⟨a.1.2, fun h ↦
              (Finset.mem_sdiff.mp a.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
            invFun := fun a ↦ ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.mem_filter.mp h).2⟩⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl
            map_rel_iff' := fun {a b} ↦ by
              constructor
              · rintro (hG | ⟨hm, hne⟩)
                · exact Or.inl hG
                · right
                  refine ⟨?_, fun h ↦ by
                    have h' : a.1.1 = b.1.1 := Subtype.ext_iff.mp h
                    exact hne (Subtype.ext h')⟩
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' : a.1.1 = x := Subtype.ext_iff.mp h1
                    have h2' : b.1.1 = c.1 := Subtype.ext_iff.mp h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = c.1 := Subtype.ext_iff.mp h1
                    have h2' : b.1.1 = x := Subtype.ext_iff.mp h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩))
              · rintro (hG | ⟨hm, hne⟩)
                · exact Or.inl hG
                · right
                  refine ⟨?_, fun h ↦ by
                    have h' : a.1.1 = b.1.1 := congrArg (fun t : (U' : Set V) ↦ t.1) h
                    exact hne (Subtype.ext h')⟩
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' : a.1.1 = x := Subtype.ext_iff.mp h1
                    have h2' : b.1.1 = c.1 := Subtype.ext_iff.mp h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
                  · have h1' : a.1.1 = c.1 := Subtype.ext_iff.mp h1
                    have h2' : b.1.1 = x := Subtype.ext_iff.mp h2
                    exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                      (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) }
        exact isVertexConnected_two_of_iso e hraw
      -- Every `w ∈ SV ∩ F` lies in `U' \ {x, c.1}` and has `deg_{Gi'}(w) ≥ k - 2`!
      have hF'_le : Fintype.card (U' : Set V) - 1 ≤
          2 * (Finset.univ.filter fun a : (U' : Set V) ↦
            a ≠ ⟨x, hxU'⟩ ∧ a ≠ ⟨c.1, hcU'⟩ ∧ k - 2 ≤ Gi'.degree a).card := by
        have hsub : (SV.filter fun w ↦ w ∈ F).card ≤
            (Finset.univ.filter fun a : (U' : Set V) ↦
              a ≠ ⟨x, hxU'⟩ ∧ a ≠ ⟨c.1, hcU'⟩ ∧ k - 2 ≤ Gi'.degree a).card := by
          refine Finset.card_le_card_of_injOn
            (fun w ↦ if h : w ∈ U' then ⟨w, h⟩ else ⟨x, hxU'⟩)
            (fun w hw ↦ ?_) (fun a ha b hb hEq ↦ ?_)
          · obtain ⟨hwSV, hwF⟩ := Finset.mem_filter.mp hw
            have hwT : w ∉ T := fun h ↦ (Finset.mem_filter.mp (hTsub h)).2 hwF
            have hwU' : w ∈ U' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwSV), hwT⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dite_eq_left_of_eq_true (eq_true hwU')]
            refine ⟨fun h ↦ by have h1 : w = x := congrArg Subtype.val h; exact hxSV (h1 ▸ hwSV),
              fun h ↦ by have h1 : w = c.1 := congrArg Subtype.val h; exact hcSV (h1 ▸ hwSV), ?_⟩
            have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwF).2.2.2
            have hdeg_ge : G.degree w - T.card ≤ Gi'.degree ⟨w, hwU'⟩ := by
              rw [← G.card_neighborFinset_eq_degree, ← Gi'.card_neighborFinset_eq_degree]
              have h1 : ((G.neighborFinset w) \ T).card ≤ (Gi'.neighborFinset ⟨w, hwU'⟩).card := by
                refine Finset.card_le_card_of_injOn
                  (fun b ↦ if h : b ∈ U' then ⟨b, h⟩ else ⟨x, hxU'⟩)
                  (fun b hb ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
                · obtain ⟨hbw, hbT⟩ := Finset.mem_sdiff.mp hb
                  rw [G.mem_neighborFinset] at hbw
                  have hbU : b ∈ U := by
                    by_cases hbx : b = x
                    · exact Finset.mem_insert.mpr (Or.inl hbx)
                    · by_cases hbc : b = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSV_cl w hwSV b hbw hbx hbc))
                  have hbU' : b ∈ U' := Finset.mem_sdiff.mpr ⟨hbU, hbT⟩
                  simp only [Finset.mem_coe, Gi'.mem_neighborFinset]
                  rw [dite_eq_left_of_eq_true (eq_true hbU')]
                  exact Or.inl hbw
                · obtain ⟨ha1w, ha1T⟩ := Finset.mem_sdiff.mp ha1
                  obtain ⟨ha2w, ha2T⟩ := Finset.mem_sdiff.mp ha2
                  rw [G.mem_neighborFinset] at ha1w ha2w
                  have ha1U' : a1 ∈ U' := Finset.mem_sdiff.mpr ⟨by
                    by_cases hbx : a1 = x
                    · exact Finset.mem_insert.mpr (Or.inl hbx)
                    · by_cases hbc : a1 = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSV_cl w hwSV a1 ha1w hbx hbc)), ha1T⟩
                  have ha2U' : a2 ∈ U' := Finset.mem_sdiff.mpr ⟨by
                    by_cases hbx : a2 = x
                    · exact Finset.mem_insert.mpr (Or.inl hbx)
                    · by_cases hbc : a2 = c.1
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hbc))
                      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (hSV_cl w hwSV a2 ha2w hbx hbc)), ha2T⟩
                  dsimp only at hEq
                  rw [dite_eq_left_of_eq_true (eq_true ha1U'),
                    dite_eq_left_of_eq_true (eq_true ha2U')] at hEq
                  exact congrArg Subtype.val hEq
              have h2 := Finset.le_card_sdiff T (G.neighborFinset w)
              omega
            omega
          · obtain ⟨haSV, haF⟩ := Finset.mem_filter.mp ha
            obtain ⟨hbSV, hbF⟩ := Finset.mem_filter.mp hb
            have haU' : a ∈ U' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haSV),
                fun h ↦ (Finset.mem_filter.mp (hTsub h)).2 haF⟩
            have hbU' : b ∈ U' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbSV),
                fun h ↦ (Finset.mem_filter.mp (hTsub h)).2 hbF⟩
            dsimp only at hEq
            rw [dite_eq_left_of_eq_true (eq_true haU'),
              dite_eq_left_of_eq_true (eq_true hbU')] at hEq
            exact congrArg Subtype.val hEq
        rw [Fintype.card_of_subtype U' (fun _ ↦ by simp), hU'_card]
        omega
      obtain ⟨P', hP'p, hP'l⟩ := hIH Gi' ⟨x, hxU'⟩ ⟨c.1, hcU'⟩
        (fun h ↦ c.2 (congrArg Subtype.val h).symm) (k - 2) hGi'2 hF'_le
        (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
          Prod.Lex.left _ _ (by omega))
      -- Lift `P'` from `Gi'` to `Gi`!
      let f : Gi' →g Gi :=
        { toFun := fun a ↦ ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
          map_rel' := fun {a b} h ↦ by
            rcases h with hG | ⟨hm, hne⟩
            · exact Or.inl hG
            · right
              refine ⟨?_, fun h ↦ by
                have h' : a.1 = b.1 := congrArg (fun t : (U : Set V) ↦ t.1) h
                exact hne (Subtype.ext h')⟩
              rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h1' : a.1 = x := Subtype.ext_iff.mp h1
                have h2' : b.1 = c.1 := Subtype.ext_iff.mp h2
                exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                  (Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩))
              · have h1' : a.1 = c.1 := Subtype.ext_iff.mp h1
                have h2' : b.1 = x := Subtype.ext_iff.mp h2
                exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
                  (Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩)) }
      exact ⟨P'.map f, hP'p.map (fun _ _ h ↦ by
          have h' : _ = _ := Subtype.ext_iff.mp h; exact Subtype.ext h'),
        by rw [Walk.length_map]; exact hP'l⟩
    obtain ⟨P, hPp, hPl⟩ := hex_P
    obtain ⟨P1, hP1p, hP1l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 2) P hPp hPl
    -- `B` is `2`-connected, so there is a `(c, y)`-path `Q` in `H.induce B` of length `≥ 2`!
    obtain ⟨Q, hQp, hQl⟩ := exists_isPath_length_ge_two_of_isVertexConnected_two hB2
      (show (⟨c, (Finset.mem_erase.mp (hYsub hcY)).2⟩ : (B : Set ({x}ᶜ : Set V))) ≠
        ⟨⟨y, hxy.symm⟩, hyB⟩ from
        fun h ↦ (Finset.mem_erase.mp (hYsub hcY)).1 (congrArg Subtype.val h))
    let P1G : G.Walk x c.1 := P1.map (Embedding.induce (G := G) (U : Set V)).toHom
    let QG : G.Walk c.1 y := Q.map ((Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom.comp
      (Embedding.induce (G := H) (B : Set ({x}ᶜ : Set V))).toHom)
    have hP1Gp : P1G.IsPath := hP1p.map Subtype.val_injective
    have hQGp : QG.IsPath := hQp.map (Subtype.val_injective.comp Subtype.val_injective)
    have hdisj : ∀ z ∈ P1G.support, z ∈ QG.support → z = c.1 := by
      intro z hzP hzQ
      have hmP : z ∈ (P1.map (Embedding.induce (G := G) (U : Set V)).toHom).support := hzP
      have hmQ : z ∈ (Q.map ((Embedding.induce (G := G) ({x}ᶜ : Set V)).toHom.comp
          (Embedding.induce (G := H) (B : Set ({x}ᶜ : Set V))).toHom)).support := hzQ
      rw [Walk.support_map, List.mem_map] at hmP hmQ
      obtain ⟨u1, _, rfl⟩ := hmP
      obtain ⟨u2, _, hu2⟩ := hmQ
      rcases Finset.mem_insert.mp u1.2 with hxEq | hrest
      · exact (u2.1.2 (hu2.trans hxEq)).elim
      · rcases Finset.mem_insert.mp hrest with hcEq | hSV
        · exact hcEq
        · obtain ⟨wH, hwS, hwEq⟩ := Finset.mem_image.mp hSV
          have : wH = u2.1 := Subtype.ext (hwEq.trans hu2.symm)
          exact ((hS_props c hcY).2.1 wH hwS (this ▸ u2.2)).elim
    have hcomb_p : (P1G.append QG).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hP1Gp.support_nodup, hQGp.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
      subst hEq
      have haQ : a ∈ QG.support := List.mem_of_mem_tail hb
      have hac : a = c.1 := hdisj a ha haQ
      subst hac
      have hnd := hQGp.support_nodup
      have hsp : QG.support = c.1 :: QG.support.tail := by cases QG <;> simp
      rw [hsp, List.nodup_cons] at hnd
      exact hnd.1 hb
    have hlen1 : P1G.length = P1.length := Walk.length_map _ _
    have hlen2 : QG.length = Q.length := Walk.length_map _ _
    exact hno ⟨P1G.append QG, hcomb_p, by rw [Walk.length_append, hlen1, hlen2]; omega⟩
  -- Build `G'` on `Option B` with `none = x'` adjacent to `y` and all `c ∈ Y`!
  let P_adj (w : (B : Set ({x}ᶜ : Set V))) : Prop := w.1.1 = y ∨ w.1 ∈ Y
  obtain ⟨c0, hc0Y⟩ := hY_ne
  let G' : SimpleGraph (Option (B : Set ({x}ᶜ : Set V))) :=
    optionAddGraph (H.induce (B : Set ({x}ᶜ : Set V))) P_adj
  have hG'2 : G'.IsVertexConnected 2 :=
    isVertexConnected_two_option_add hB2 P_adj
      (w₁ := ⟨⟨y, hxy.symm⟩, hyB⟩) (w₂ := ⟨c0, (Finset.mem_erase.mp (hYsub hc0Y)).2⟩)
      (fun h ↦ (Finset.mem_erase.mp (hYsub hc0Y)).1 (congrArg Subtype.val h).symm)
      (Or.inl rfl) (Or.inr hc0Y)
  -- Count vertices of degree `≥ k - 1` in `G'`: every `w ∈ (B \ ({y} ∪ Y₂)) ∩ F` works!
  let Y₂ : Finset ({x}ᶜ : Set V) := Y.filter fun c ↦ 2 ≤ (S c).card
  let B' : Finset ({x}ᶜ : Set V) := (B.erase ⟨y, hxy.symm⟩) \ Y₂
  have hF_count : Fintype.card (Option (B : Set ({x}ᶜ : Set V))) - 1 ≤
      2 * (Finset.univ.filter fun a : Option (B : Set ({x}ᶜ : Set V)) ↦
        a ≠ none ∧ a ≠ some ⟨⟨y, hxy.symm⟩, hyB⟩ ∧ k - 1 ≤ G'.degree a).card := by
    -- First show `|B' ∩ F_H| ≤ |F'|`.
    have hB'F_le : (B'.filter fun w ↦ w.1 ∈ F).card ≤
        (Finset.univ.filter fun a : Option (B : Set ({x}ᶜ : Set V)) ↦
          a ≠ none ∧ a ≠ some ⟨⟨y, hxy.symm⟩, hyB⟩ ∧ k - 1 ≤ G'.degree a).card := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ if h : w ∈ B then some ⟨w, h⟩ else none)
        (fun w hw ↦ ?_) (fun a ha b hb hEq ↦ ?_)
      · obtain ⟨hwB', hwF⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwBer, hwY₂⟩ := Finset.mem_sdiff.mp hwB'
        obtain ⟨hwy, hwB⟩ := Finset.mem_erase.mp hwBer
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true hwB)]
        refine ⟨Option.some_ne_none _, fun h ↦ hwy (congrArg Subtype.val (Option.some.inj h)), ?_⟩
        have hdw : k ≤ G.degree w.1 := (Finset.mem_filter.mp hwF).2.2.2
        -- Compute `G'.degree (some ⟨w, hwB⟩)`!
        by_cases hwY : w ∈ Y
        · -- `w ∈ Y` and `w ∉ Y₂`, so `(S w).card = 1`; `w` loses at most `{x} ∪ S w` (size 2)
          -- and gains `none` (size 1)!
          have hSw1 : (S w).card = 1 := by
            have hpos := (hS_props w hwY).1.card_pos
            have hlt : ¬ 2 ≤ (S w).card := fun h ↦ hwY₂ (Finset.mem_filter.mpr ⟨hwY, h⟩)
            omega
          obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hSw1
          have hsub : ((G.neighborFinset w.1).erase x |>.erase s0.1).card ≤
              ((G'.neighborFinset (some ⟨w, hwB⟩)).erase none).card := by
            refine Finset.card_le_card_of_injOn
              (fun b ↦ if h : ∃ hb : b ≠ x, (⟨b, hb⟩ : ({x}ᶜ : Set V)) ∈ B then
                some ⟨⟨b, h.1⟩, h.2⟩ else none) (fun b hb ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
            · obtain ⟨hbs0, hber⟩ := Finset.mem_erase.mp hb
              obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hber
              rw [G.mem_neighborFinset] at hwb
              have hbB : (⟨b, hbx⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hbnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨b, hbx⟩ hbnot
                by_cases hc1w : c1 = w
                · subst hc1w
                  rw [hs0, Finset.mem_singleton] at hbc1
                  exact hbs0 (congrArg Subtype.val hbc1)
                · exact (hS_props c1 hc1Y).2.1 w
                    ((hS_props c1 hc1Y).2.2 ⟨b, hbx⟩ hbc1 w hwb.symm (Ne.symm hc1w)) hwB
              have hex : ∃ hb : b ≠ x, (⟨b, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨hbx, hbB⟩
              simp only [Finset.mem_coe, Finset.mem_erase, G'.mem_neighborFinset]
              rw [dite_eq_left_of_eq_true (eq_true hex)]
              exact ⟨Option.some_ne_none _, hwb⟩
            · obtain ⟨ha1s0, ha1er⟩ := Finset.mem_erase.mp ha1
              obtain ⟨ha1x, hwa1⟩ := Finset.mem_erase.mp ha1er
              obtain ⟨ha2s0, ha2er⟩ := Finset.mem_erase.mp ha2
              obtain ⟨ha2x, hwa2⟩ := Finset.mem_erase.mp ha2er
              rw [G.mem_neighborFinset] at hwa1 hwa2
              have ha1B : (⟨a1, ha1x⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨a1, ha1x⟩ hnot
                by_cases hc1w : c1 = w
                · subst hc1w; rw [hs0, Finset.mem_singleton] at hbc1
                  exact ha1s0 (congrArg Subtype.val hbc1)
                · exact (hS_props c1 hc1Y).2.1 w
                    ((hS_props c1 hc1Y).2.2 ⟨a1, ha1x⟩ hbc1 w hwa1.symm (Ne.symm hc1w)) hwB
              have ha2B : (⟨a2, ha2x⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨a2, ha2x⟩ hnot
                by_cases hc1w : c1 = w
                · subst hc1w; rw [hs0, Finset.mem_singleton] at hbc1
                  exact ha2s0 (congrArg Subtype.val hbc1)
                · exact (hS_props c1 hc1Y).2.1 w
                    ((hS_props c1 hc1Y).2.2 ⟨a2, ha2x⟩ hbc1 w hwa2.symm (Ne.symm hc1w)) hwB
              have h1 : ∃ hb : a1 ≠ x, (⟨a1, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨ha1x, ha1B⟩
              have h2 : ∃ hb : a2 ≠ x, (⟨a2, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨ha2x, ha2B⟩
              dsimp only at hEq
              rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
              exact congrArg (fun t : (B : Set ({x}ᶜ : Set V)) ↦ t.1.1) (Option.some.inj hEq)
          have hnone : none ∈ G'.neighborFinset (some ⟨w, hwB⟩) :=
            (G'.mem_neighborFinset _ _).mpr (Or.inr hwY)
          have hcard_er := Finset.card_erase_add_one hnone
          rw [G'.card_neighborFinset_eq_degree] at hcard_er
          have h1 :=
            Finset.pred_card_le_card_erase (s := (G.neighborFinset w.1).erase x) (a := s0.1)
          have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w.1) (a := x)
          rw [G.card_neighborFinset_eq_degree] at h2
          omega
        · -- `w ∉ Y`: all neighbors of `w` in `G - x` lie in `B`!
          have hsub : ((G.neighborFinset w.1).erase x).card ≤
              (G'.neighborFinset (some ⟨w, hwB⟩)).card := by
            refine Finset.card_le_card_of_injOn
              (fun b ↦ if h : ∃ hb : b ≠ x, (⟨b, hb⟩ : ({x}ᶜ : Set V)) ∈ B then
                some ⟨⟨b, h.1⟩, h.2⟩ else none) (fun b hb ↦ ?_) (fun a1 ha1 a2 ha2 hEq ↦ ?_)
            · obtain ⟨hbx, hwb⟩ := Finset.mem_erase.mp hb
              rw [G.mem_neighborFinset] at hwb
              have hbB : (⟨b, hbx⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hbnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨b, hbx⟩ hbnot
                have hc1w : c1 ≠ w := fun h ↦ hwY (h ▸ hc1Y)
                exact (hS_props c1 hc1Y).2.1 w
                  ((hS_props c1 hc1Y).2.2 ⟨b, hbx⟩ hbc1 w hwb.symm hc1w.symm) hwB
              have hex : ∃ hb : b ≠ x, (⟨b, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨hbx, hbB⟩
              simp only [Finset.mem_coe, G'.mem_neighborFinset]
              rw [dite_eq_left_of_eq_true (eq_true hex)]
              exact hwb
            · obtain ⟨ha1x, hwa1⟩ := Finset.mem_erase.mp ha1
              obtain ⟨ha2x, hwa2⟩ := Finset.mem_erase.mp ha2
              rw [G.mem_neighborFinset] at hwa1 hwa2
              have ha1B : (⟨a1, ha1x⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨a1, ha1x⟩ hnot
                exact (hS_props c1 hc1Y).2.1 w
                  ((hS_props c1 hc1Y).2.2 ⟨a1, ha1x⟩ hbc1 w hwa1.symm
                    (fun h ↦ hwY (h.symm ▸ hc1Y))) hwB
              have ha2B : (⟨a2, ha2x⟩ : ({x}ᶜ : Set V)) ∈ B := by
                by_contra hnot
                obtain ⟨c1, hc1Y, hbc1⟩ := hcover ⟨a2, ha2x⟩ hnot
                exact (hS_props c1 hc1Y).2.1 w
                  ((hS_props c1 hc1Y).2.2 ⟨a2, ha2x⟩ hbc1 w hwa2.symm
                    (fun h ↦ hwY (h.symm ▸ hc1Y))) hwB
              have h1 : ∃ hb : a1 ≠ x, (⟨a1, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨ha1x, ha1B⟩
              have h2 : ∃ hb : a2 ≠ x, (⟨a2, hb⟩ : ({x}ᶜ : Set V)) ∈ B := ⟨ha2x, ha2B⟩
              dsimp only at hEq
              rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
              exact congrArg (fun t : (B : Set ({x}ᶜ : Set V)) ↦ t.1.1) (Option.some.inj hEq)
          rw [G'.card_neighborFinset_eq_degree] at hsub
          have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w.1) (a := x)
          rw [G.card_neighborFinset_eq_degree] at h2
          omega
      · obtain ⟨haB', _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbB', _⟩ := Finset.mem_filter.mp hb
        have haB : a ∈ B := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haB').1).2
        have hbB : b ∈ B := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbB').1).2
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true haB), dite_eq_left_of_eq_true (eq_true hbB)] at hEq
        exact congrArg Subtype.val (Option.some.inj hEq)
    -- Now partition `F` across `B'`, `Y₂`, and `S c` (`c ∈ Y₂`)!
    have hF_in_H : F.card ≤ (B'.filter fun w ↦ w.1 ∈ F).card + Y₂.card +
        ∑ c ∈ Y₂, ((S c).filter fun w ↦ w.1 ∈ F).card := by
      have hsub : (Finset.univ.filter fun w : ({x}ᶜ : Set V) ↦ w.1 ∈ F) ⊆
          (B'.filter fun w ↦ w.1 ∈ F) ∪ Y₂ ∪
            Y₂.biUnion (fun c ↦ (S c).filter fun w ↦ w.1 ∈ F) := by
        intro w hw
        have hwF : w.1 ∈ F := (Finset.mem_filter.mp hw).2
        have hwy : w ≠ ⟨y, hxy.symm⟩ :=
          fun h ↦ (Finset.mem_filter.mp hwF).2.2.1 (congrArg Subtype.val h)
        by_cases hwB : w ∈ B
        · by_cases hwY₂ : w ∈ Y₂
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwY₂)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwy, hwB⟩, hwY₂⟩, hwF⟩))
        · obtain ⟨c, hcY, hwSc⟩ := hcover w hwB
          have hcY₂ : c ∈ Y₂ := by
            refine Finset.mem_filter.mpr ⟨hcY, ?_⟩
            by_contra hlt
            have hSc1 : (S c).card = 1 := by
              have := (hS_props c hcY).1.card_pos; omega
            have hdw2 : G.degree w.1 ≤ 2 := by
              rw [← G.card_neighborFinset_eq_degree]
              have hsubN : G.neighborFinset w.1 ⊆ {x, c.1} := fun b hb ↦ by
                rw [G.mem_neighborFinset] at hb
                by_cases hbx : b = x
                · exact Finset.mem_insert.mpr (Or.inl hbx)
                · by_cases hbc : b = c.1
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hbc)
                  · exfalso
                    have hbSc := (hS_props c hcY).2.2 w hwSc ⟨b, hbx⟩ hb
                      (fun h ↦ hbc (congrArg Subtype.val h))
                    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hSc1
                    rw [ht, Finset.mem_singleton] at hwSc hbSc
                    exact hb.ne (congrArg Subtype.val (hwSc.trans hbSc.symm))
              have h1 := Finset.card_le_card hsubN
              have h2 := Finset.card_insert_le x {c.1}
              simp at h2; omega
            have := (Finset.mem_filter.mp hwF).2.2.2; omega
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c, hcY₂, Finset.mem_filter.mpr ⟨hwSc, hwF⟩⟩)
      have hFH_eq : F.card = (Finset.univ.filter fun w : ({x}ᶜ : Set V) ↦ w.1 ∈ F).card := by
        refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2.1⟩)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, Subtype.ext rfl⟩)
      rw [hFH_eq]
      calc (Finset.univ.filter fun w : ({x}ᶜ : Set V) ↦ w.1 ∈ F).card
          ≤ ((B'.filter fun w ↦ w.1 ∈ F) ∪ Y₂ ∪
              Y₂.biUnion (fun c ↦ (S c).filter fun w ↦ w.1 ∈ F)).card := Finset.card_le_card hsub
        _ ≤ ((B'.filter fun w ↦ w.1 ∈ F) ∪ Y₂).card +
              (Y₂.biUnion (fun c ↦ (S c).filter fun w ↦ w.1 ∈ F)).card := Finset.card_union_le _ _
        _ ≤ (B'.filter fun w ↦ w.1 ∈ F).card + Y₂.card +
              ∑ c ∈ Y₂, ((S c).filter fun w ↦ w.1 ∈ F).card := by
            have h1 := Finset.card_union_le (B'.filter fun w ↦ w.1 ∈ F) Y₂
            have h2 := Finset.card_biUnion_le (s := Y₂) (t := fun c ↦ (S c).filter fun w ↦ w.1 ∈ F)
            omega
    -- And `B.card + ∑ c ∈ Y₂, (S c).card ≤ Fintype.card V - 1`!
    have hV_ge : B.card + ∑ c ∈ Y₂, (S c).card ≤ Fintype.card V - 1 := by
      have hdisj_B : Disjoint B (Y₂.biUnion S) := by
        rw [Finset.disjoint_right]
        intro w hw
        obtain ⟨c, hcY₂, hwSc⟩ := Finset.mem_biUnion.mp hw
        exact (hS_props c (Finset.mem_filter.mp hcY₂).1).2.1 w hwSc
      have hdisj_S : (Y₂ : Set ({x}ᶜ : Set V)).PairwiseDisjoint S := fun c1 hc1 c2 hc2 h12 ↦
        hS_disj c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 h12
      have h1 : (B ∪ Y₂.biUnion S).card ≤ Fintype.card ({x}ᶜ : Set V) := by
        rw [← Finset.card_univ]; exact Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj_B, Finset.card_biUnion hdisj_S,
        Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
      exact h1
    have hsum_F1 : 2 * Y₂.card + 2 * ∑ c ∈ Y₂, ((S c).filter fun w ↦ w.1 ∈ F).card ≤
        ∑ c ∈ Y₂, (S c).card := by
      rw [Finset.mul_sum]
      have h1 : 2 * Y₂.card = ∑ _c ∈ Y₂, 2 := by simp [mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      obtain ⟨hcY, hSc2⟩ := Finset.mem_filter.mp hc
      have := hFact1 c hcY hSc2
      omega
    rw [Fintype.card_option, Fintype.card_of_subtype B (fun _ ↦ by simp)]
    omega
  -- Apply `hIH` to `G'` with `k' = k - 1 < k`!
  obtain ⟨P, hPp, hPl⟩ := hIH G' none (some ⟨⟨y, hxy.symm⟩, hyB⟩) (Option.some_ne_none _).symm
    (k - 1) hG'2 hF_count
    (show Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) _ _ from
      Prod.Lex.left _ _ (by omega))
  -- First step of `P` is `none — some c` with `c ∈ Y` (since `P.length ≥ k - 1 ≥ 4 ≥ 2`).
  cases P with
  | @cons _ v1 _ hnone_v1 rest =>
    cases v1 with
    | none => exact hnone_v1.elim
    | some cB =>
      have hc_ne_y : cB.1.1 ≠ y := by
        intro hEq
        have h1 : cB = ⟨⟨y, hxy.symm⟩, hyB⟩ := Subtype.ext (Subtype.ext hEq)
        subst h1
        have hrest0 : rest.length = 0 := by
          by_contra hpos
          cases rest with
          | nil => exact hpos rfl
          | @cons _ e _ _ rest2 =>
            have hnd := hPp.of_cons.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 rest2.end_mem_support
        rw [Walk.length_cons, hrest0] at hPl; omega
      have hcY : cB.1 ∈ Y := hnone_v1.resolve_left hc_ne_y
      -- `rest` avoids `none` (since `P` is a simple path), so `rest` lies inside `B`!
      have hrest_no_none : none ∉ rest.support := by
        have hnd := hPp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hrest_lift : ∀ {p1 p2 : Option (B : Set ({x}ᶜ : Set V))} (w : G'.Walk p1 p2),
          none ∉ w.support → ∀ (a b : (B : Set ({x}ᶜ : Set V))),
            p1 = some a → p2 = some b →
            ∃ q : G.Walk a.1.1 b.1.1, q.support = w.support.filterMap
              (Option.map fun t ↦ t.1.1) := by
        intro p1 p2 w
        induction w with
        | nil =>
          intro _ a b h1 h2
          have hab : a = b := Option.some.inj (h1.symm.trans h2)
          subst hab; exact ⟨.nil, by simp [h1]⟩
        | @cons p1 p3 p2 hp tail ih =>
          intro hnn a b h1 h2
          cases p3 with
          | none => exact (hnn (List.mem_cons_of_mem _ tail.start_mem_support)).elim
          | some d =>
            subst h1
            obtain ⟨q, hqs⟩ := ih (fun h ↦ hnn (List.mem_cons_of_mem _ h)) d b rfl h2
            have hpG : G.Adj a.1.1 d.1.1 := hp
            refine ⟨Walk.cons hpG q, ?_⟩
            rw [Walk.support_cons, Walk.support_cons, List.filterMap_cons, Option.map_some, hqs]
      obtain ⟨P_B, hP_B_sup⟩ := hrest_lift rest hrest_no_none cB ⟨⟨y, hxy.symm⟩, hyB⟩ rfl rfl
      have hP_B_inB : ∀ z ∈ P_B.support, ∃ hzx : z ≠ x, (⟨z, hzx⟩ : ({x}ᶜ : Set V)) ∈ B := by
        intro z hz
        rw [hP_B_sup, List.mem_filterMap] at hz
        obtain ⟨o, _, ho⟩ := hz
        cases o with
        | none => simp at ho
        | some t =>
          simp only [Option.map_some, Option.some.injEq] at ho; subst ho; exact ⟨t.1.2, t.2⟩
      have hP_B_p : P_B.IsPath := by
        rw [Walk.isPath_def, hP_B_sup]
        have hnd := hPp.of_cons.support_nodup
        refine List.Nodup.filterMap (fun a b c ha hb ↦ ?_) hnd
        cases a <;> cases b <;> simp at ha hb
        exact congrArg some (Subtype.ext (Subtype.ext (ha.trans hb.symm)))
      have hP_B_len : P_B.length = rest.length := by
        have h1 := Walk.length_support P_B
        have h2 := Walk.length_support rest
        have h3 : ∀ l : List (Option (B : Set ({x}ᶜ : Set V))), none ∉ l →
            (l.filterMap (Option.map fun t ↦ t.1.1)).length = l.length := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons hd tl ih =>
            intro hnn
            cases hd with
            | none => exact (hnn List.mem_cons_self).elim
            | some t =>
              simp only [List.filterMap_cons, Option.map_some, List.length_cons]
              rw [ih (fun h ↦ hnn (List.mem_cons_of_mem _ h))]
        rw [hP_B_sup, h3 rest.support hrest_no_none] at h1; omega
      -- Now get an `(x, cB.1.1)`-path `Q` of length `≥ 2` with all internal vertices in `S cB.1`!
      let SV : Finset V := (S cB.1).image Subtype.val
      have hxSV : x ∉ SV := fun h ↦ by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
      have hcSV : cB.1.1 ∉ SV := fun h ↦ by
        obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp h
        exact (hS_props cB.1 hcY).2.1 w hwS (Subtype.ext hw ▸ cB.2)
      have hSV_cl : ∀ a ∈ SV, ∀ b : V, G.Adj a b → b ≠ x → b ≠ cB.1.1 → b ∈ SV := by
        intro a ha b hab hbx hbc
        obtain ⟨aH, haS, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨⟨b, hbx⟩,
          (hS_props cB.1 hcY).2.2 aH haS ⟨b, hbx⟩ hab (fun h ↦ hbc (congrArg Subtype.val h)), rfl⟩
      obtain ⟨Q, hQp, hQl, hQ_in⟩ := exists_isPath_ge_two_in_closed_component h2 (Ne.symm cB.1.2)
        ((hS_props cB.1 hcY).1.image _) hxSV hcSV hSV_cl
      have hdisj : ∀ z ∈ Q.support, z ∈ P_B.support → z = cB.1.1 := by
        intro z hzQ hzP
        obtain ⟨hzx, hzB⟩ := hP_B_inB z hzP
        by_contra hzc
        have hzSV := hQ_in z hzQ hzx hzc
        obtain ⟨wH, hwS, hwEq⟩ := Finset.mem_image.mp hzSV
        have : wH = ⟨z, hzx⟩ := Subtype.ext hwEq
        exact (hS_props cB.1 hcY).2.1 wH hwS (this ▸ hzB)
      have hcomb_p : (Q.append P_B).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hQp.support_nodup, hP_B_p.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
        subst hEq
        have haP : a ∈ P_B.support := List.mem_of_mem_tail hb
        have hac : a = cB.1.1 := hdisj a ha haP
        subst hac
        have hnd := hP_B_p.support_nodup
        have hsp : P_B.support = cB.1.1 :: P_B.support.tail := by cases P_B <;> simp
        rw [hsp, List.nodup_cons] at hnd
        exact hnd.1 hb
      exact hno ⟨Q.append P_B, hcomb_p, by
        rw [Walk.length_append, hP_B_len]; rw [Walk.length_cons] at hPl; omega⟩


end PaperLib.SimpleGraph
