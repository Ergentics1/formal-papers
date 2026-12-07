module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing

/-!
# Li–Ning (2021) Long-Path Theorem: Structural Helpers and Claims 1–4

This module provides the structural `2`-connectivity lemmas (Lemma 3.2(ii)–(iii) and end-block
extraction inside cut components) and Claims 1–4 of the proof of Li & Ning (2021) Theorem 1.1:
in any `2`-connected finite graph `G` on `n` vertices and `x ≠ y`, if at least `(n - 1) / 2`
vertices in `V \ {x, y}` have degree at least `k`, then `G` contains a simple `(x, y)`-path of
length at least `k`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

universe u

variable {V : Type u}

private lemma mem_support_map_induce_path {G : SimpleGraph V} {s : Set V}
    {a b : s} {p : (G.induce s).Walk a b} {z : V}
    (hz : z ∈ (p.map (Embedding.induce s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.1 = z := by
  have h : (p.map (Embedding.induce s).toHom).support =
      p.support.map (Embedding.induce s).toHom := Walk.support_map _ p
  rw [h, List.mem_map] at hz
  exact hz

private lemma exists_first_mem_walk_path [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (P : V → Prop)
    (hP : ∃ z ∈ p.support, P z) :
    ∃ (z : V) (hz : z ∈ p.support), P z ∧
      ∀ x ∈ (p.takeUntil z hz).support, P x → x = z := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := hP
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, Walk.start_mem_support _, hPz, fun x hx _ ↦ by simpa using hx⟩
  | @cons a c b hac rest ih =>
    by_cases hPa : P a
    · exact ⟨a, Walk.start_mem_support _, hPa, fun x hx _ ↦ by
        have hnil : (Walk.cons hac rest).takeUntil a (Walk.start_mem_support _) = .nil := by
          simp [Walk.takeUntil]
        rw [hnil] at hx; simpa using hx⟩
    · have hPrest : ∃ z ∈ rest.support, P z := by
        obtain ⟨z, hz, hPz⟩ := hP
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (hPa hPz).elim
        · exact ⟨z, hz, hPz⟩
      obtain ⟨z, hz, hPz, hfirst⟩ := ih hPrest
      have hz' : z ∈ (Walk.cons hac rest).support := List.mem_cons_of_mem _ hz
      have haz : a ≠ z := fun h ↦ hPa (h ▸ hPz)
      refine ⟨z, hz', hPz, fun x hx hPx ↦ ?_⟩
      have hcons : (Walk.cons hac rest).takeUntil z hz' =
          Walk.cons hac (rest.takeUntil z hz) := by simp [Walk.takeUntil, haz]
      rw [hcons, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (hPa hPx).elim
      · exact hfirst x hx hPx

/-! ### 1. Structural `2`-connectivity and end-block helpers -/

/-- **Lemma 3.2(ii)**: if `H` is connected on `≥ 3` vertices, `v` is not a cut-vertex of `H`,
`H ≤ H'`, and for every cut-vertex `c ≠ v` of `H`, every vertex `w ≠ c` can reach either `v` or a
vertex adjacent to `v` in `H'` within `H - c`, then `H'` is `2`-connected. -/
theorem isVertexConnected_two_of_adj_components [Fintype V] {H H' : SimpleGraph V}
    (hcard3 : 3 ≤ Fintype.card V) (hconn : H.Preconnected) (hle : H ≤ H')
    {v : V} (hv_not_cut : (H.induce ({v}ᶜ : Set V)).Preconnected)
    (hadj_comp : ∀ (c w : V) (hcv : c ≠ v) (hwc : w ≠ c),
      (H.induce ({c}ᶜ : Set V)).Reachable ⟨w, hwc⟩ ⟨v, hcv.symm⟩ ∨
      ∃ (a : V) (hac : a ≠ c),
        (H.induce ({c}ᶜ : Set V)).Reachable ⟨w, hwc⟩ ⟨a, hac⟩ ∧ H'.Adj v a) :
    H'.IsVertexConnected 2 := by
  classical
  have hlift : ∀ {s : Set V} {a b : (sᶜ : Set V)},
      (H.induce sᶜ).Reachable a b → (H'.induce sᶜ).Reachable a b := by
    intro s a b ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (Adj.reachable (show (H'.induce sᶜ).Adj x y from hle hxy)).trans ih
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard3, fun s hs a b ↦ ?_⟩
  by_cases hemp : s = ∅
  · subst hemp
    obtain ⟨p⟩ := hconn a.1 b.1
    exact hlift ⟨p.induce _ (fun _ _ ↦ by simp)⟩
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
    by_cases hcv : c = v
    · subst hcv; exact hlift (hv_not_cut a b)
    · have hto_v : ∀ x : ({c}ᶜ : Set V),
          (H'.induce ({c}ᶜ : Set V)).Reachable x ⟨v, Ne.symm hcv⟩ := fun x ↦ by
        rcases hadj_comp c x.1 hcv x.2 with hr | ⟨w, hwc, hr, hvw⟩
        · exact hlift hr
        · exact (hlift hr).trans (Adj.reachable (show (H'.induce ({c}ᶜ : Set V)).Adj
            ⟨w, hwc⟩ ⟨v, Ne.symm hcv⟩ from hvw.symm))
      exact (hto_v a).trans (hto_v b).symm

/-- **Lemma 3.2(iii)**: if `|V| ≥ 3`, `G - u` is connected, `u` has at least two neighbors in `G`,
and for every cut-vertex `c` of `G - u` every vertex `w ∈ V \ {u, c}` can reach a neighbor of `u`
within `G - {u, c}`, then `G` is `2`-connected. -/
theorem isVertexConnected_two_insert_of_adj_components [Fintype V] {G : SimpleGraph V}
    (hcard3 : 3 ≤ Fintype.card V) {u : V}
    (hconn : (G.induce ({u}ᶜ : Set V)).Preconnected)
    (hdeg2 : ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b)
    (hadj_comp : ∀ (c w : V) (_hcu : c ≠ u) (hwu : w ≠ u) (hwc : w ≠ c),
      ¬ (G.induce ({u, c}ᶜ : Set V)).Preconnected →
      ∃ (a : V) (hau : a ≠ u) (hac : a ≠ c),
        (G.induce ({u, c}ᶜ : Set V)).Reachable
          ⟨w, by simp [hwu, hwc]⟩ ⟨a, by simp [hau, hac]⟩ ∧ G.Adj u a) :
    G.IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard3, fun s hs a b ↦ ?_⟩
  rcases hdeg2 with ⟨a0, b0, hab0, hua0, hub0⟩
  by_cases hemp : s = ∅
  · subst hemp
    have hto_u : ∀ x : (∅ᶜ : Set V), (G.induce (∅ : Set V)ᶜ).Reachable x ⟨u, by simp⟩ := fun x ↦ by
      by_cases hxu : x.1 = u
      · have : x = ⟨u, by simp⟩ := Subtype.ext hxu; rw [this]
      · obtain ⟨p⟩ := hconn ⟨x.1, hxu⟩ ⟨a0, hua0.ne'⟩
        have h1 : (G.induce (∅ : Set V)ᶜ).Reachable x ⟨a0, by simp⟩ := by
          have : x = ⟨x.1, by simp⟩ := Subtype.ext rfl
          rw [this]
          exact ⟨(p.map (Embedding.induce (G := G) ({u}ᶜ : Set V)).toHom).induce _
            (fun _ _ ↦ by simp)⟩
        exact h1.trans (Adj.reachable (show (G.induce (∅ : Set V)ᶜ).Adj
          ⟨a0, by simp⟩ ⟨u, by simp⟩ from hua0.symm))
    exact (hto_u a).trans (hto_u b).symm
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
    by_cases hcu : c = u
    · subst hcu; exact hconn a b
    · have hlift_uc : ∀ {x y : ({u, c}ᶜ : Set V)},
          (G.induce ({u, c}ᶜ : Set V)).Reachable x y →
          (G.induce ({c}ᶜ : Set V)).Reachable
            ⟨x.1, fun h ↦ x.2 (Or.inr h)⟩ ⟨y.1, fun h ↦ y.2 (Or.inr h)⟩ := by
        intro x y ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | @cons p1 p2 p3 hp _ ih =>
          exact (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj
            ⟨p1.1, fun h ↦ p1.2 (Or.inr h)⟩ ⟨p2.1, fun h ↦ p2.2 (Or.inr h)⟩ from hp)).trans ih
      have hto_u : ∀ x : ({c}ᶜ : Set V),
          (G.induce ({c}ᶜ : Set V)).Reachable x ⟨u, Ne.symm hcu⟩ := fun x ↦ by
        by_cases hxu : x.1 = u
        · have : x = ⟨u, Ne.symm hcu⟩ := Subtype.ext hxu; rw [this]
        · by_cases hpre : (G.induce ({u, c}ᶜ : Set V)).Preconnected
          · have hnbr : ∃ d : V, d ≠ c ∧ G.Adj u d := by
              by_cases ha0c : a0 = c
              · exact ⟨b0, fun h ↦ hab0 (ha0c.trans h.symm), hub0⟩
              · exact ⟨a0, ha0c, hua0⟩
            rcases hnbr with ⟨d, hdc, hud⟩
            have hxc : x.1 ≠ c := x.2
            have h1 := hlift_uc (hpre ⟨x.1, by simp [hxu, hxc]⟩ ⟨d, by simp [hud.ne', hdc]⟩)
            exact h1.trans (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj
              ⟨d, hdc⟩ ⟨u, Ne.symm hcu⟩ from hud.symm))
          · obtain ⟨d, hdu, hdc, hrx, hud⟩ := hadj_comp c x.1 hcu hxu x.2 hpre
            have h1 := hlift_uc hrx
            exact h1.trans (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj
              ⟨d, hdc⟩ ⟨u, Ne.symm hcu⟩ from hud.symm))
      exact (hto_u a).trans (hto_u b).symm

/-- **End-block extraction inside a cut component**: given a finite connected graph `H`, a vertex
`c`, and a nonempty finset `K ⊆ V \ {c}` closed under `H`-adjacency outside `c` (e.g., a connected
component of `H - c`), there exists an end-block `B ⊆ insert c K` of `H` with cut-vertex `c' ∈ B`
such that `B \ {c'} ⊆ K` is nonempty, closed under `H`-adjacency, and either `B.card = 2` (with
`H.Adj c' w` for the other vertex `w ∈ B`) or `(H.induce (B : Set V)).IsVertexConnected 2`. -/
theorem exists_end_block_in_component [DecidableEq V] {H : SimpleGraph V}
    (hconn : H.Preconnected) {c : V} {K : Finset V}
    (hK_ne : K.Nonempty) (hcK : c ∉ K)
    (hK_closed : ∀ a ∈ K, ∀ b : V, H.Adj a b → b ≠ c → b ∈ K) :
    ∃ (B : Finset V) (c' : V), c' ∈ B ∧ B ⊆ insert c K ∧ (∃ w ∈ B, w ≠ c') ∧
      (∀ w ∈ B, w ≠ c' → w ∈ K) ∧
      (∀ a ∈ B, a ≠ c' → ∀ b : V, H.Adj a b → b ∈ B) ∧
      ((B.card = 2 ∧ ∃ w ∈ B, w ≠ c' ∧ H.Adj c' w) ∨
        (H.induce (B : Set V)).IsVertexConnected 2) := by
  classical
  -- Strong induction on `K.card`.
  suffices ∀ (m : ℕ) (c : V) (K : Finset V), K.card ≤ m → K.Nonempty → c ∉ K →
      (∀ a ∈ K, ∀ b : V, H.Adj a b → b ≠ c → b ∈ K) →
      ∃ (B : Finset V) (c' : V), c' ∈ B ∧ B ⊆ insert c K ∧ (∃ w ∈ B, w ≠ c') ∧
        (∀ w ∈ B, w ≠ c' → w ∈ K) ∧
        (∀ a ∈ B, a ≠ c' → ∀ b : V, H.Adj a b → b ∈ B) ∧
        ((B.card = 2 ∧ ∃ w ∈ B, w ≠ c' ∧ H.Adj c' w) ∨
          (H.induce (B : Set V)).IsVertexConnected 2) from
    this K.card c K le_rfl hK_ne hcK hK_closed
  intro m
  induction m with
  | zero =>
    intro _ K hm hne _ _
    have := hne.card_pos; omega
  | succ m ih =>
    intro c K hm hK_ne hcK hK_closed
    let U : Finset V := insert c K
    -- Every vertex of `K` has a path to `c` inside `U` (from `hconn` + `hK_closed`).
    have hU_conn : (H.induce (U : Set V)).Preconnected := by
      have hto_c : ∀ x : (U : Set V),
          (H.induce (U : Set V)).Reachable x ⟨c, Finset.mem_insert_self _ _⟩ := fun x ↦ by
        obtain ⟨p⟩ := hconn x.1 c
        have hq_reach : ∀ {a b : V} (w : H.Walk a b), b = c → ∀ (haU : a ∈ U),
            (H.induce (U : Set V)).Reachable ⟨a, haU⟩ ⟨c, Finset.mem_insert_self _ _⟩ := by
          intro a b w
          induction w with
          | nil =>
            rintro rfl haU; exact Reachable.refl _
          | @cons a d b had rest ihw =>
            intro hbc haU
            by_cases hac : a = c
            · subst hac; exact Reachable.refl _
            · have haK : a ∈ K := (Finset.mem_insert.mp haU).resolve_left hac
              by_cases hdc : d = c
              · subst hdc
                exact Adj.reachable (show (H.induce (U : Set V)).Adj
                  ⟨a, haU⟩ ⟨d, Finset.mem_insert_self _ _⟩ from had)
              · have hdU : d ∈ U := Finset.mem_insert_of_mem (hK_closed a haK d had hdc)
                exact (Adj.reachable (show (H.induce (U : Set V)).Adj
                  ⟨a, haU⟩ ⟨d, hdU⟩ from had)).trans (ihw hbc hdU)
        exact hq_reach p rfl x.2
      intro a b; exact (hto_c a).trans (hto_c b).symm
    by_cases hK1 : K.card = 1
    · obtain ⟨w, hKw⟩ := Finset.card_eq_one.mp hK1
      have hwc : w ≠ c := fun h ↦ hcK (hKw ▸ h ▸ Finset.mem_singleton_self w)
      have hcw : H.Adj c w := by
        obtain ⟨p⟩ := hU_conn ⟨c, Finset.mem_insert_self _ _⟩
          ⟨w, Finset.mem_insert_of_mem (hKw ▸ Finset.mem_singleton_self w)⟩
        have hpos : 1 ≤ p.length := by
          by_contra h0
          exact hwc (congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := p) (by omega))).symm
        cases p with
        | nil => simp at hpos
        | @cons _ e _ hce _ =>
          have he : e.1 = w := by
            have heU := e.2
            rw [Finset.mem_coe, Finset.mem_insert, hKw, Finset.mem_singleton] at heU
            exact heU.resolve_left (fun h ↦ hce.ne (Subtype.ext h.symm))
          exact he ▸ hce
      refine ⟨U, c, Finset.mem_insert_self _ _, Subset.rfl,
        ⟨w, Finset.mem_insert_of_mem (hKw ▸ Finset.mem_singleton_self w), hwc⟩,
        fun z hz hzc ↦ (Finset.mem_insert.mp hz).resolve_left hzc,
        fun a ha hac b hab ↦ ?_,
        Or.inl ⟨by rw [Finset.card_insert_of_notMem hcK, hK1],
          w, Finset.mem_insert_of_mem (hKw ▸ Finset.mem_singleton_self w), hwc, hcw⟩⟩
      by_cases hbc : b = c
      · exact hbc ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (hK_closed a ((Finset.mem_insert.mp ha).resolve_left hac) b hab hbc)
    · have hU_card3 : 3 ≤ U.card := by
        rw [Finset.card_insert_of_notMem hcK]
        have := hK_ne.card_pos; omega
      by_cases h2 : (H.induce (U : Set V)).IsVertexConnected 2
      · obtain ⟨w, hwK⟩ := hK_ne
        refine ⟨U, c, Finset.mem_insert_self _ _, Subset.rfl,
          ⟨w, Finset.mem_insert_of_mem hwK, fun h ↦ hcK (h ▸ hwK)⟩,
          fun z hz hzc ↦ (Finset.mem_insert.mp hz).resolve_left hzc,
          fun a ha hac b hab ↦ ?_, Or.inr h2⟩
        by_cases hbc : b = c
        · exact hbc ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hK_closed a ((Finset.mem_insert.mp ha).resolve_left hac) b hab hbc)
      · -- `H[U]` is connected on `≥ 3` vertices and not `2`-connected, so it has a cut-vertex.
        have hex_cut : ∃ x : (U : Set V),
            ¬ ((H.induce (U : Set V)).induce ({x}ᶜ : Set _)).Preconnected := by
          by_contra hall; push Not at hall
          apply h2
          rw [isVertexConnected_iff]
          refine ⟨by
            rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hU_card3,
            fun s hs ↦ ?_⟩
          by_cases hemp : s = ∅
          · subst hemp; intro a b; obtain ⟨p⟩ := hU_conn a.1 b.1
            exact ⟨p.induce _ (fun _ _ ↦ by simp)⟩
          · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
            have hs_eq : s = {x} := by
              ext z; simp only [Set.mem_singleton_iff]
              constructor
              · intro hz; by_contra hne
                have hle' : ({x, z} : Set _).encard ≤ s.encard :=
                  Set.encard_le_encard (Set.pair_subset hx hz)
                rw [Set.encard_pair (Ne.symm hne)] at hle'; exact not_lt_of_ge hle' hs
              · rintro rfl; exact hx
            subst hs_eq; exact hall x
        obtain ⟨x, hx_cut⟩ := hex_cut
        -- Pick two vertices `p, q` in different components of `H[U] - x`.
        have hex_pair : ∃ p q : ({x}ᶜ : Set (U : Set V)),
            ¬ ((H.induce (U : Set V)).induce ({x}ᶜ : Set _)).Reachable p q := by
          by_contra hall; push Not at hall; exact hx_cut hall
        obtain ⟨p, q, hpq⟩ := hex_pair
        -- Choose a component `K'` of `H[U] - x` that avoids `c` (if `x.1 ≠ c`, pick whichever of
        -- `p, q` is NOT in `c`'s component; if `x.1 = c`, pick `p`'s component!).
        let R := ((H.induce (U : Set V)).induce ({x}ᶜ : Set _)).Reachable
        have hex_comp : ∃ r : ({x}ᶜ : Set (U : Set V)),
            ∀ z : ({x}ᶜ : Set (U : Set V)), R r z → z.1.1 ≠ c := by
          by_cases hxc : x.1 = c
          · exact ⟨p, fun z _ hzc ↦ z.2 (Subtype.ext (hzc.trans hxc.symm))⟩
          · let c_sub : ({x}ᶜ : Set (U : Set V)) :=
              ⟨⟨c, Finset.mem_insert_self _ _⟩, fun h ↦ hxc (congrArg Subtype.val h).symm⟩
            by_cases hpc : R p c_sub
            · refine ⟨q, fun z hqz hzc ↦ hpq (hpc.trans (hqz.trans ?_).symm)⟩
              have : z = c_sub := Subtype.ext (Subtype.ext hzc)
              rw [this]
            · refine ⟨p, fun z hpz hzc ↦ hpc (hpz.trans ?_)⟩
              have : z = c_sub := Subtype.ext (Subtype.ext hzc)
              rw [this]
        obtain ⟨r, hr_not_c⟩ := hex_comp
        let K' : Finset V :=
          K.filter fun z ↦ ∃ (hzU : z ∈ U) (hzx : (⟨z, hzU⟩ : (U : Set V)) ≠ x),
            R r ⟨⟨z, hzU⟩, hzx⟩
        have hK'_sub : K' ⊆ K := Finset.filter_subset _ _
        have hK'_ne : K'.Nonempty := by
          have hrK : r.1.1 ∈ K :=
            (Finset.mem_insert.mp r.1.2).resolve_left (hr_not_c r (Reachable.refl r))
          exact ⟨r.1.1, Finset.mem_filter.mpr ⟨hrK, r.1.2, r.2, Reachable.refl r⟩⟩
        have hx_not_K' : x.1 ∉ K' := fun h ↦ by
          obtain ⟨_, _, hzx, _⟩ := Finset.mem_filter.mp h
          exact hzx (Subtype.ext rfl)
        have hK'_lt : K'.card < K.card := by
          by_cases hxc : x.1 = c
          · -- `x = c`, so `q` is in `K \ K'` (since `¬ R p q` and `r = p` or `r` avoids `q`!).
            -- Wait: if `x.1 = c`, `r = p`, so `q.1.1 ∈ K \ K'`!
            have hqK : q.1.1 ∈ K := (Finset.mem_insert.mp q.1.2).resolve_left
              (fun h ↦ q.2 (Subtype.ext (h.trans hxc.symm)))
            -- Check whether `q.1.1 ∈ K'` or `p.1.1 ∈ K'`: `R r p` and `R r q` cannot both hold!
            have hnot_both : ¬ (p.1.1 ∈ K' ∧ q.1.1 ∈ K') := by
              rintro ⟨hp', hq'⟩
              obtain ⟨_, _, _, hrp⟩ := Finset.mem_filter.mp hp'
              obtain ⟨_, _, _, hrq⟩ := Finset.mem_filter.mp hq'
              exact hpq (hrp.symm.trans hrq)
            have hpK : p.1.1 ∈ K := (Finset.mem_insert.mp p.1.2).resolve_left
              (fun h ↦ p.2 (Subtype.ext (h.trans hxc.symm)))
            have hex_diff : ∃ z ∈ K, z ∉ K' := by
              by_cases hp' : p.1.1 ∈ K'
              · exact ⟨q.1.1, hqK, fun hq' ↦ hnot_both ⟨hp', hq'⟩⟩
              · exact ⟨p.1.1, hpK, hp'⟩
            rcases hex_diff with ⟨z, hzK, hzK'⟩
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hK'_sub, fun hEq ↦ hzK' (hEq ▸ hzK)⟩)
          · have hxK : x.1 ∈ K := (Finset.mem_insert.mp x.2).resolve_left hxc
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hK'_sub, fun hEq ↦ hx_not_K' (hEq ▸ hxK)⟩)
        have hK'_closed : ∀ a ∈ K', ∀ b : V, H.Adj a b → b ≠ x.1 → b ∈ K' := by
          intro a ha b hab hbx
          obtain ⟨haK, haU, hax, hra⟩ := Finset.mem_filter.mp ha
          have hbc : b ≠ c := by
            intro hEq; subst hEq
            have hcx : (⟨b, Finset.mem_insert_self _ _⟩ : (U : Set V)) ≠ x :=
              fun h ↦ hbx (congrArg Subtype.val h)
            have hadj : ((H.induce (U : Set V)).induce ({x}ᶜ : Set _)).Adj
                ⟨⟨a, haU⟩, hax⟩ ⟨⟨b, Finset.mem_insert_self _ _⟩, hcx⟩ := hab
            exact hr_not_c ⟨⟨b, Finset.mem_insert_self _ _⟩, hcx⟩ (hra.trans hadj.reachable) rfl
          have hbK : b ∈ K := hK_closed a haK b hab hbc
          have hbU : b ∈ U := Finset.mem_insert_of_mem hbK
          have hbx' : (⟨b, hbU⟩ : (U : Set V)) ≠ x := fun h ↦ hbx (congrArg Subtype.val h)
          have hadj : ((H.induce (U : Set V)).induce ({x}ᶜ : Set _)).Adj
              ⟨⟨a, haU⟩, hax⟩ ⟨⟨b, hbU⟩, hbx'⟩ := hab
          exact Finset.mem_filter.mpr ⟨hbK, hbU, hbx', hra.trans hadj.reachable⟩
        obtain ⟨B, c', hc'B, hB_sub, hB_ne, hB_in_K', hB_cl, hB_2c⟩ :=
          ih x.1 K' (by omega) hK'_ne hx_not_K' hK'_closed
        refine ⟨B, c', hc'B, ?_, hB_ne, fun w hw hwc' ↦ hK'_sub (hB_in_K' w hw hwc'), hB_cl, hB_2c⟩
        intro z hz
        have hz' := hB_sub hz
        rw [Finset.mem_insert] at hz'
        rcases hz' with rfl | hzK'
        · exact x.2
        · exact Finset.mem_insert_of_mem (hK'_sub hzK')

/-- **Base case `k ≤ 4` of Li & Ning (2021) Theorem 1.1** (Claim 2): in any `2`-connected finite
graph `G` on `n` vertices and `x ≠ y`, if `k ≤ 4` and `n - 1 ≤ 2 * |{z ∉ {x, y} | k ≤ deg z}|`,
then `G` has a simple `(x, y)`-path of length at least `k`. -/
theorem exists_isPath_length_ge_of_le_four [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (hconn_xy : (G.induce ({x, y}ᶜ : Set V)).Preconnected) {k : ℕ} (hk4 : k ≤ 4)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card) :
    ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    by_contra hlt
    have hlt2 : (G.neighborFinset v).card < 2 := by
      rw [G.card_neighborFinset_eq_degree]; omega
    let s : Set V := (G.neighborFinset v : Set V)
    have hs_lt : s.encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt2
    have hne_other : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
      have hsub : (Finset.univ \ insert v (G.neighborFinset v)).Nonempty :=
        Finset.card_pos.mp (by
          have h1 := Finset.card_sdiff_add_card_eq_card
            (Finset.subset_univ (insert v (G.neighborFinset v)))
          have h2' := Finset.card_insert_le v (G.neighborFinset v)
          rw [Finset.card_univ] at h1; omega)
      obtain ⟨w, hw⟩ := hsub
      rw [Finset.mem_sdiff, Finset.mem_insert] at hw
      exact ⟨w, fun h ↦ hw.2 (Or.inl h), fun h ↦ hw.2 (Or.inr h)⟩
    obtain ⟨w, hwv, hwn⟩ := hne_other
    have hv_not_s : v ∉ s := fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hs_lt ⟨v, hv_not_s⟩ ⟨w, hwn⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ e _ hve _ => exact e.2 ((G.mem_neighborFinset v e.1).mpr hve)
  by_cases hk2 : k ≤ 2
  · obtain ⟨P, hPp, hPl⟩ :=
      exists_isPath_length_ge_of_isVertexConnected_two_except_one h2 x (d := 2) le_rfl
        (fun v _ ↦ hdeg2 v) hxy
    exact ⟨P, hPp, by omega⟩
  · -- `k = 3` or `k = 4`:
    let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
    change Fintype.card V - 1 ≤ 2 * F.card at hF
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hk3 : k = 3
    · obtain ⟨u, huF⟩ := hF_ne
      obtain ⟨hux, huy, hdu⟩ := (Finset.mem_filter.mp huF).2
      -- `u` has degree `≥ 3`, so `u` has a neighbor `w ∉ {x, y}`!
      have hex_w : ∃ w : V, G.Adj u w ∧ w ≠ x ∧ w ≠ y := by
        have hsub : ((G.neighborFinset u).erase x).erase y |>.Nonempty :=
          Finset.card_pos.mp (by
            have h1 := Finset.card_erase_le (s := G.neighborFinset u) (a := x)
            have h2' := Finset.card_erase_le (s := (G.neighborFinset u).erase x) (a := y)
            have h3 : (G.neighborFinset u).card = G.degree u := G.card_neighborFinset_eq_degree u
            -- More directly: `((N u).erase x).erase y` has card `≥ deg u - 2 ≥ 1`!
            have h4 : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase x).card :=
              Finset.pred_card_le_card_erase
            have h5 : ((G.neighborFinset u).erase x).card - 1 ≤
                (((G.neighborFinset u).erase x).erase y).card := Finset.pred_card_le_card_erase
            omega)
        obtain ⟨w, hw⟩ := hsub
        rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hw
        exact ⟨w, hw.2.2, hw.2.1, hw.1⟩
      obtain ⟨w, huw, hwx, hwy⟩ := hex_w
      -- Two disjoint paths from `{u, w}` to `{x, y}` in `2`-connected `G`!
      have hA2 : 2 ≤ ({u, w} : Finset V).card := by rw [Finset.card_pair huw.ne]
      have hB2 : 2 ≤ ({x, y} : Finset V).card := by rw [Finset.card_pair hxy]
      obtain ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ :=
        exists_two_disjoint_paths_between_sets h2 hA2 hB2
      -- `a 0 ≠ a 1` and `b 0 ≠ b 1`, so `{a 0, a 1} = {u, w}` and `{b 0, b 1} = {x, y}`!
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have ha_ne : a 0 ≠ a 1 := fun h ↦
        (hdisj h01) (P 0).start_mem_support (by rw [h]; exact (P 1).start_mem_support)
      have hb_ne : b 0 ≠ b 1 := fun h ↦
        (hdisj h01) (P 0).end_mem_support (by rw [h]; exact (P 1).end_mem_support)
      have hadj_a : G.Adj (a 0) (a 1) := by
        have h0 := Finset.mem_insert.mp (ha 0)
        have h1 := Finset.mem_insert.mp (ha 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact (ha_ne (h0.trans h1.symm)).elim
        · rw [Finset.mem_singleton] at h1; rw [h0, h1]; exact huw
        · rw [Finset.mem_singleton] at h0; rw [h0, h1]; exact huw.symm
        · rw [Finset.mem_singleton] at h0 h1; exact (ha_ne (h0.trans h1.symm)).elim
      have hP_pos : ∀ i : Fin 2, 1 ≤ (P i).length := fun i ↦ by
        by_contra h0
        have hEq : a i = b i := Walk.eq_of_length_eq_zero (p := P i) (by omega)
        have ha' := ha i; have hb' := hb i
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · exact hux (ha'.symm.trans (hEq.trans hb'))
        · exact huy (ha'.symm.trans (hEq.trans hb'))
        · exact hwx (ha'.symm.trans (hEq.trans hb'))
        · exact hwy (ha'.symm.trans (hEq.trans hb'))
      -- Glue `(P 0).reverse — (a 0, a 1) — P 1` (and reverse if `b 0 = y`).
      let W : G.Walk (b 0) (b 1) := ((P 0).reverse).append (Walk.cons hadj_a (P 1))
      have hWp : W.IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨(hP 0).reverse.support_nodup, ?_, fun z hz1 w' hw2 hzw ↦ ?_⟩
        · simp only [Walk.support_cons, List.tail_cons]; exact (hP 1).support_nodup
        · subst hzw
          simp only [Walk.support_cons, List.tail_cons] at hw2
          rw [Walk.support_reverse, List.mem_reverse] at hz1
          exact (hdisj h01) hz1 hw2
      have hWl : 3 ≤ W.length := by
        have h1 := hP_pos 0; have h2' := hP_pos 1
        simp only [W, Walk.length_append, Walk.length_reverse, Walk.length_cons]; omega
      have hb0 := Finset.mem_insert.mp (hb 0)
      have hb1 := Finset.mem_insert.mp (hb 1)
      rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1
      · exact (hb_ne (hb0.trans hb1.symm)).elim
      · rw [Finset.mem_singleton] at hb1
        exact ⟨W.copy hb0 hb1, by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.support_nodup,
          by rw [Walk.length_copy]; omega⟩
      · rw [Finset.mem_singleton] at hb0
        exact ⟨W.reverse.copy hb1 hb0,
          by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.reverse.support_nodup,
          by rw [Walk.length_copy, Walk.length_reverse]; omega⟩
      · rw [Finset.mem_singleton] at hb0 hb1; exact (hb_ne (hb0.trans hb1.symm)).elim
    · -- `k = 4`:
      have hk_eq : k = 4 := by omega
      subst hk_eq
      -- Since `F` is nonempty, `∃ u ∈ F` with `4 ≤ G.degree u`, so `5 ≤ |V|` and `2 ≤ F.card`.
      have hcard5 : 5 ≤ Fintype.card V := by
        obtain ⟨u, huF⟩ := hF_ne
        have hdu := (Finset.mem_filter.mp huF).2.2.2
        have hlt := G.degree_lt_card_verts u
        omega
      have hF2 : 2 ≤ F.card := by omega
      -- If any `z ∉ {x, y}` is non-adjacent to both `x` and `y`, a path through `z` has length ≥ 4.
      by_cases hex_far : ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ G.Adj z x ∧ ¬ G.Adj z y
      · obtain ⟨z, hzx, hzy, hnzx, hnzy⟩ := hex_far
        -- Take two neighbors `w1 ≠ w2` of `z` and two disjoint paths from `{w1, w2}` to `{x, y}`.
        have hNz2 : 2 ≤ (G.neighborFinset z).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg2 z
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset z).card)
        have hA2 : 2 ≤ ({w1, w2} : Finset V).card := by rw [Finset.card_pair hw12]
        have hB2 : 2 ≤ ({x, y} : Finset V).card := by rw [Finset.card_pair hxy]
        obtain ⟨a, b, P, ha, hb, hP, _, hdisj⟩ := exists_two_disjoint_paths_between_sets h2 hA2 hB2
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have hb_ne : b 0 ≠ b 1 := fun h ↦
          (hdisj h01) (P 0).end_mem_support (by rw [h]; exact (P 1).end_mem_support)
        have hza : ∀ i : Fin 2, G.Adj z (a i) := fun i ↦ by
          have hi := Finset.mem_insert.mp (ha i)
          rcases hi with h | h
          · exact (G.mem_neighborFinset z _).mp (h ▸ hw1)
          · rw [Finset.mem_singleton] at h; exact (G.mem_neighborFinset z _).mp (h ▸ hw2)
        -- For each `i`, take `Q i : z → b i`: if `z ∈ (P i).support`, use `(P i).dropUntil z`;
        -- else use `Walk.cons (hza i) (P i)`. Since `P 0` and `P 1` are disjoint, `Q 0` and `Q 1`
        -- meet ONLY at `z`!
        let Q : ∀ i : Fin 2, G.Walk z (b i) := fun i ↦
          if h : z ∈ (P i).support then (P i).dropUntil z h else Walk.cons (hza i) (P i)
        have hQp : ∀ i : Fin 2, (Q i).IsPath := fun i ↦ by
          dsimp only [Q]; split_ifs with h
          · exact (hP i).dropUntil h
          · exact Walk.IsPath.cons (hP i) h
        have hQ_sub : ∀ (i : Fin 2) (v : V), v ∈ (Q i).support →
            v = z ∨ v ∈ (P i).support := fun i v hv ↦ by
          dsimp only [Q] at hv; split_ifs at hv with h
          · exact Or.inr (Walk.support_dropUntil_subset_support (P i) h hv)
          · rw [Walk.support_cons, List.mem_cons] at hv; exact hv
        have hQ_len2 : ∀ i : Fin 2, 2 ≤ (Q i).length := fun i ↦ by
          have hbi : b i = x ∨ b i = y := by
            have := hb i; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
          have hne_zb : z ≠ b i := hbi.elim (fun h ↦ h ▸ hzx) (fun h ↦ h ▸ hzy)
          have hnadj_zb : ¬ G.Adj z (b i) := hbi.elim (fun h ↦ h ▸ hnzx) (fun h ↦ h ▸ hnzy)
          by_contra hlt
          have hlen1 : (Q i).length = 0 ∨ (Q i).length = 1 := by omega
          rcases hlen1 with h0 | h1
          · exact hne_zb (Walk.eq_of_length_eq_zero h0)
          · cases hq : Q i with
            | nil => simp [hq] at h1
            | @cons _ e _ hze rest =>
              rw [hq, Walk.length_cons] at h1
              have he : e = b i := Walk.eq_of_length_eq_zero (p := rest) (by omega)
              exact hnadj_zb (he ▸ hze)
        let W : G.Walk (b 0) (b 1) := (Q 0).reverse.append (Q 1)
        have hWp : W.IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨(hQp 0).reverse.support_nodup, (hQp 1).support_nodup.tail,
            fun v hv1 w hw2 hvw ↦ ?_⟩
          subst hvw
          rw [Walk.support_reverse, List.mem_reverse] at hv1
          have hv2 : v ∈ (Q 1).support := List.mem_of_mem_tail hw2
          have hvz : v ≠ z := by
            intro hEq
            have hnd := (hQp 1).support_nodup
            have h1 : (Q 1).support = z :: (Q 1).support.tail := by
              have h := (List.cons_head_tail (Walk.support_ne_nil (Q 1))).symm
              rwa [Walk.head_support] at h
            rw [h1, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hw2)
          exact (hdisj h01) ((hQ_sub 0 v hv1).resolve_left hvz) ((hQ_sub 1 v hv2).resolve_left hvz)
        have hWl : 4 ≤ W.length := by
          have h1 := hQ_len2 0; have h2' := hQ_len2 1
          simp only [W, Walk.length_append, Walk.length_reverse]; omega
        have hb0 := Finset.mem_insert.mp (hb 0)
        have hb1 := Finset.mem_insert.mp (hb 1)
        rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1
        · exact (hb_ne (hb0.trans hb1.symm)).elim
        · rw [Finset.mem_singleton] at hb1
          exact ⟨W.copy hb0 hb1,
            by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.support_nodup,
            by rw [Walk.length_copy]; omega⟩
        · rw [Finset.mem_singleton] at hb0
          exact ⟨W.reverse.copy hb1 hb0,
            by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.reverse.support_nodup,
            by rw [Walk.length_copy, Walk.length_reverse]; omega⟩
        · rw [Finset.mem_singleton] at hb0 hb1; exact (hb_ne (hb0.trans hb1.symm)).elim
      · -- Every vertex `z ∉ {x, y}` is adjacent to `x` or `y`!
        push Not at hex_far
        have hall_xy : ∀ z : V, z ≠ x → z ≠ y → G.Adj z x ∨ G.Adj z y := fun z hzx hzy ↦ by
          by_cases h1 : G.Adj z x
          · exact Or.inl h1
          · exact Or.inr (hex_far z hzx hzy h1)
        -- Helper: if `G - {x, y}` has a path `p : a → b` of length `≥ 2`, check endpoints!
        -- In fact, pick `u, v ∈ F` (`u ≠ v`). Both have `≥ 2` neighbors in `V \ {x, y}`!
        -- Since `|F| ≥ 2`, pick `u ∈ F` and `v ∈ F` with `u ≠ v`.
        obtain ⟨u, huF, v, hvF, huv_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        obtain ⟨hux, huy, hdu⟩ := (Finset.mem_filter.mp huF).2
        obtain ⟨hvx, hvy, hdv⟩ := (Finset.mem_filter.mp hvF).2
        -- Helper: if `G - {x, y}` has a `K_3` `{a, b, c}` (pairwise distinct, all `∉ {x, y}`),
        -- we get an `(x, y)`-path of length `4`!
        have htri : ∀ a b c : V, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y →
            G.Adj a b → G.Adj b c → G.Adj c a →
            ∃ P : G.Walk x y, P.IsPath ∧ 4 ≤ P.length := by
          intro a b c hax hay hbx hby hcx hcy hab hbc hca
          have hA2 : 2 ≤ ({a, b, c} : Finset V).card := by
            have hsub : ({a, b} : Finset V) ⊆ {a, b, c} := by intro z hz; simp at hz ⊢; tauto
            have := Finset.card_le_card hsub; rw [Finset.card_pair hab.ne] at this; exact this
          have hB2 : 2 ≤ ({x, y} : Finset V).card := by rw [Finset.card_pair hxy]
          obtain ⟨p, q, P, hp, hq, hP, hint, hdisj⟩ :=
            exists_two_disjoint_paths_between_sets h2 hA2 hB2
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          have hp_ne : p 0 ≠ p 1 := fun h ↦
            (hdisj h01) (P 0).start_mem_support (by rw [h]; exact (P 1).start_mem_support)
          have hq_ne : q 0 ≠ q 1 := fun h ↦
            (hdisj h01) (P 0).end_mem_support (by rw [h]; exact (P 1).end_mem_support)
          -- The third vertex `m ∈ {a, b, c} \ {p 0, p 1}` is adjacent to both `p 0` and `p 1`
          -- and avoids `P 0` and `P 1` (by `hint`, `P i` meets `{a, b, c}` only at `p i`)!
          have hex_m : ∃ m : V, m ∈ ({a, b, c} : Finset V) ∧ m ≠ p 0 ∧ m ≠ p 1 ∧
              G.Adj (p 0) m ∧ G.Adj m (p 1) := by
            have h0 := hp 0; have h1 := hp 1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
            rcases h0 with rfl | rfl | rfl <;> rcases h1 with h1 | h1 | h1
            · exact (hp_ne h1.symm).elim
            · subst h1; exact ⟨c, by simp, hca.ne, hbc.ne', hca.symm, hbc.symm⟩
            · subst h1; exact ⟨b, by simp, hab.ne', hbc.ne, hab, hbc⟩
            · subst h1; exact ⟨c, by simp, hbc.ne', hca.ne, hbc, hca⟩
            · exact (hp_ne h1.symm).elim
            · subst h1; exact ⟨a, by simp, hab.ne, hca.ne', hab.symm, hca.symm⟩
            · subst h1; exact ⟨b, by simp, hbc.ne, hab.ne', hbc.symm, hab.symm⟩
            · subst h1; exact ⟨a, by simp, hca.ne', hab.ne, hca, hab⟩
            · exact (hp_ne h1.symm).elim
          obtain ⟨m, hmA, hmp0, hmp1, hp0m, hmp1_adj⟩ := hex_m
          have hm_not_xy : m ≠ x ∧ m ≠ y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmA
            rcases hmA with rfl | rfl | rfl
            · exact ⟨hax, hay⟩
            · exact ⟨hbx, hby⟩
            · exact ⟨hcx, hcy⟩
          have hm_not0 : m ∉ (P 0).support := fun h ↦ by
            have hmq0 : m ≠ q 0 := by
              have h0 := hq 0; simp only [Finset.mem_insert, Finset.mem_singleton] at h0
              exact h0.elim (fun e ↦ e ▸ hm_not_xy.1) (fun e ↦ e ▸ hm_not_xy.2)
            exact (hint 0 m h hmp0 hmq0).1 hmA
          have hm_not1 : m ∉ (P 1).support := fun h ↦ by
            have hmq1 : m ≠ q 1 := by
              have h1 := hq 1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              exact h1.elim (fun e ↦ e ▸ hm_not_xy.1) (fun e ↦ e ▸ hm_not_xy.2)
            exact (hint 1 m h hmp1 hmq1).1 hmA
          have hP_pos : ∀ i : Fin 2, 1 ≤ (P i).length := fun i ↦ by
            by_contra h0
            have hEq : p i = q i := Walk.eq_of_length_eq_zero (p := P i) (by omega)
            have hi := hp i; have hqi := hq i
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hqi
            rcases hi with rfl | rfl | rfl <;> rcases hqi with hqi | hqi <;>
              first | exact hax (hEq.trans hqi) | exact hay (hEq.trans hqi) |
                exact hbx (hEq.trans hqi) | exact hby (hEq.trans hqi) |
                exact hcx (hEq.trans hqi) | exact hcy (hEq.trans hqi)
          let W : G.Walk (q 0) (q 1) :=
            (P 0).reverse.append (Walk.cons hp0m (Walk.cons hmp1_adj (P 1)))
          have hWp : W.IsPath := by
            rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
            refine ⟨(hP 0).reverse.support_nodup, ?_, fun z hz1 w hw2 hzw ↦ ?_⟩
            · simp only [Walk.support_cons, List.tail_cons, List.nodup_cons]
              exact ⟨hm_not1, (hP 1).support_nodup⟩
            · subst hzw
              rw [Walk.support_reverse, List.mem_reverse] at hz1
              simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hw2
              rcases hw2 with rfl | hw2
              · exact hm_not0 hz1
              · exact (hdisj h01) hz1 hw2
          have hWl : 4 ≤ W.length := by
            have h1 := hP_pos 0; have h2' := hP_pos 1
            simp only [W, Walk.length_append, Walk.length_reverse, Walk.length_cons]; omega
          have hq0 := Finset.mem_insert.mp (hq 0)
          have hq1 := Finset.mem_insert.mp (hq 1)
          rcases hq0 with hq0 | hq0 <;> rcases hq1 with hq1 | hq1
          · exact (hq_ne (hq0.trans hq1.symm)).elim
          · rw [Finset.mem_singleton] at hq1
            exact ⟨W.copy hq0 hq1,
              by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.support_nodup,
              by rw [Walk.length_copy]; omega⟩
          · rw [Finset.mem_singleton] at hq0
            exact ⟨W.reverse.copy hq1 hq0,
              by rw [Walk.isPath_def, Walk.support_copy]; exact hWp.reverse.support_nodup,
              by rw [Walk.length_copy, Walk.length_reverse]; omega⟩
          · rw [Finset.mem_singleton] at hq0 hq1; exact (hq_ne (hq0.trans hq1.symm)).elim
        -- Helper: if `G - {x, y}` has a path `a — b — c — d` of length 3 (`a, b, c, d` distinct,
        -- all `∉ {x, y}`), then `G` has an `(x, y)`-path of length `≥ 4`!
        have hp3 : ∀ a b c d : V, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y → d ≠ x → d ≠ y →
            a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
            G.Adj a b → G.Adj b c → G.Adj c d →
            ∃ P : G.Walk x y, P.IsPath ∧ 4 ≤ P.length := by
          intro a b c d hax hay hbx hby hcx hcy hdx hdy hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
            hab hbc hcd
          -- If both `a, d` attach to `s ∈ {x, y}`, route from `s` around the 5-cycle to the last
          -- hit `z ∈ {a, b, c, d}` of a path to `t` in `G - s`.
          have hsame : ∀ (s t : V), s ≠ t →
              a ≠ s → a ≠ t → b ≠ s → b ≠ t → c ≠ s → c ≠ t → d ≠ s → d ≠ t →
              G.Adj s a → G.Adj s d →
              ∃ P : G.Walk s t, P.IsPath ∧ 4 ≤ P.length := by
            intro s t hst has hat hbs hbt hcs hct hds hdt hsa hsd
            obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 (s := {s})
              (by rw [Set.encard_singleton]; decide) ⟨a, has⟩ ⟨t, hst.symm⟩
            let pG : G.Walk a t := p.toPath.1.map (Embedding.induce (G := G) ({s}ᶜ : Set V)).toHom
            have hpG_p : pG.IsPath := p.toPath.2.map Subtype.val_injective
            have hs_not : s ∉ pG.support := fun h ↦ by
              obtain ⟨z, _, hzs⟩ := mem_support_map_induce_path h; exact z.2 hzs
            -- Take the LAST vertex `z` of `pG` in `{a, b, c, d}` (i.e. first of `pG.reverse`).
            let A4 : Finset V := {a, b, c, d}
            have hex : ∃ z ∈ pG.reverse.support, z ∈ A4 :=
              ⟨a, pG.reverse.end_mem_support, by simp [A4]⟩
            obtain ⟨z, hz_rev, hzA, hz_first⟩ := exists_first_mem_walk_path pG.reverse (· ∈ A4) hex
            let Q : G.Walk z t := (pG.reverse.takeUntil z hz_rev).reverse
            have hQp : Q.IsPath := (hpG_p.reverse.takeUntil hz_rev).reverse
            have hQ_not_s : s ∉ Q.support := fun h ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at h
              exact hs_not (by
                have h1 := Walk.support_takeUntil_subset_support pG.reverse hz_rev h
                rwa [Walk.support_reverse, List.mem_reverse] at h1)
            have hQ_meet : ∀ w ∈ Q.support, w ∈ A4 → w = z := fun w hw hwA ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact hz_first w hw hwA
            have hQ_pos : 1 ≤ Q.length := by
              by_contra h0
              have hEq : z = t := Walk.eq_of_length_eq_zero (p := Q) (by omega)
              simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hzA
              rcases hzA with rfl | rfl | rfl | rfl
              · exact hat hEq
              · exact hbt hEq
              · exact hct hEq
              · exact hdt hEq
            have hglue : ∀ (R : G.Walk s z), R.IsPath → 3 ≤ R.length →
                (∀ w ∈ R.support, w = s ∨ w ∈ A4) →
                ∃ P : G.Walk s t, P.IsPath ∧ 4 ≤ P.length := fun R hRp hRl hR_in ↦ by
              refine ⟨R.append Q, ?_, by rw [Walk.length_append]; omega⟩
              rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
              refine ⟨hRp.support_nodup, hQp.support_nodup.tail, fun w hw1 w' hw2 hww' ↦ ?_⟩
              subst hww'
              have hwQ : w ∈ Q.support := List.mem_of_mem_tail hw2
              have hwz : w ≠ z := fun hEq ↦ by
                have hnd := hQp.support_nodup
                have h1 : Q.support = z :: Q.support.tail := by
                  have h := (List.cons_head_tail (Walk.support_ne_nil Q)).symm
                  rwa [Walk.head_support] at h
                rw [h1, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hw2)
              rcases hR_in w hw1 with rfl | hwA
              · exact hQ_not_s hwQ
              · exact hwz (hQ_meet w hwQ hwA)
            simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hzA
            rcases hzA with rfl | rfl | rfl | rfl
            · exact hglue
                (Walk.cons hsd (Walk.cons hcd.symm (Walk.cons hbc.symm (Walk.cons hab.symm .nil))))
                (by simp [Walk.isPath_def, hds.symm, hcs.symm, hbs.symm, has.symm,
                  hcd_ne.symm, hbd_ne.symm, had_ne.symm, hbc_ne.symm, hac_ne.symm, hab_ne.symm])
                (by simp) (by simp [A4])
            · exact hglue (Walk.cons hsd (Walk.cons hcd.symm (Walk.cons hbc.symm .nil)))
                (by simp [Walk.isPath_def, hds.symm, hcs.symm, hbs.symm,
                  hcd_ne.symm, hbd_ne.symm, hbc_ne.symm])
                (by simp) (by simp [A4])
            · exact hglue (Walk.cons hsa (Walk.cons hab (Walk.cons hbc .nil)))
                (by simp [Walk.isPath_def, has.symm, hbs.symm, hcs.symm,
                  hab_ne, hac_ne, hbc_ne])
                (by simp) (by simp [A4])
            · exact hglue (Walk.cons hsa (Walk.cons hab (Walk.cons hbc (Walk.cons hcd .nil))))
                (by simp [Walk.isPath_def, has.symm, hbs.symm, hcs.symm, hds.symm,
                  hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne])
                (by simp) (by simp [A4])
          rcases hall_xy a hax hay with hax_adj | hay_adj <;>
            rcases hall_xy d hdx hdy with hdx_adj | hdy_adj
          · exact hsame x y hxy hax hay hbx hby hcx hcy hdx hdy hax_adj.symm hdx_adj.symm
          · exact ⟨Walk.cons hax_adj.symm (Walk.cons hab (Walk.cons hbc (Walk.cons hcd
              (Walk.cons hdy_adj .nil)))),
              by simp [Walk.isPath_def, hax.symm, hbx.symm, hcx.symm, hdx.symm, hxy,
                hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne, hay, hby, hcy, hdy], by simp⟩
          · exact ⟨(Walk.cons hdx_adj.symm (Walk.cons hcd.symm (Walk.cons hbc.symm
              (Walk.cons hab.symm (Walk.cons hay_adj .nil))))),
              by simp [Walk.isPath_def, hdx.symm, hcx.symm, hbx.symm, hax.symm, hxy,
                hcd_ne.symm, hbd_ne.symm, had_ne.symm, hbc_ne.symm, hac_ne.symm, hab_ne.symm,
                hdy, hcy, hby, hay], by simp⟩
          · obtain ⟨P, hPp, hPl⟩ :=
              hsame y x hxy.symm hay hax hby hbx hcy hcx hdy hdx hay_adj.symm hdy_adj.symm
            exact ⟨P.reverse, hPp.reverse, by rw [Walk.length_reverse]; exact hPl⟩
        -- Now both `u, v ∈ F` (`u ≠ v`) have `≥ 2` neighbors in `V \ {x, y}`!
        have hNu2 : 2 ≤ (((G.neighborFinset u).erase x).erase y).card := by
          have h1 : (G.neighborFinset u).card = G.degree u := G.card_neighborFinset_eq_degree u
          have h2' : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase x).card :=
            Finset.pred_card_le_card_erase
          have h3 : ((G.neighborFinset u).erase x).card - 1 ≤
              (((G.neighborFinset u).erase x).erase y).card := Finset.pred_card_le_card_erase
          omega
        have hNv2 : 2 ≤ (((G.neighborFinset v).erase x).erase y).card := by
          have h1 : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
          have h2' : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase x).card :=
            Finset.pred_card_le_card_erase
          have h3 : ((G.neighborFinset v).erase x).card - 1 ≤
              (((G.neighborFinset v).erase x).erase y).card := Finset.pred_card_le_card_erase
          omega
        by_cases huv_adj : G.Adj u v
        · -- `u` has a neighbor `a ∉ {x, y, v}` and `v` has a neighbor `b ∉ {x, y, u}`.
          have hex_a : ∃ a : V, G.Adj u a ∧ a ≠ x ∧ a ≠ y ∧ a ≠ v := by
            have hne : ((((G.neighborFinset u).erase x).erase y).erase v).Nonempty :=
              Finset.card_pos.mp (by
                have := Finset.pred_card_le_card_erase
                  (s := ((G.neighborFinset u).erase x).erase y) (a := v); omega)
            obtain ⟨a, ha⟩ := hne
            simp only [Finset.mem_erase, mem_neighborFinset] at ha
            exact ⟨a, ha.2.2.2, ha.2.2.1, ha.2.1, ha.1⟩
          have hex_b : ∃ b : V, G.Adj v b ∧ b ≠ x ∧ b ≠ y ∧ b ≠ u := by
            have hne : ((((G.neighborFinset v).erase x).erase y).erase u).Nonempty :=
              Finset.card_pos.mp (by
                have := Finset.pred_card_le_card_erase
                  (s := ((G.neighborFinset v).erase x).erase y) (a := u); omega)
            obtain ⟨b, hb⟩ := hne
            simp only [Finset.mem_erase, mem_neighborFinset] at hb
            exact ⟨b, hb.2.2.2, hb.2.2.1, hb.2.1, hb.1⟩
          obtain ⟨a, hua, hax, hay, hav⟩ := hex_a
          obtain ⟨b, hvb, hbx, hby, hbu⟩ := hex_b
          by_cases hab : a = b
          · subst hab; exact htri u v a hux huy hvx hvy hax hay huv_adj hvb hua.symm
          · exact hp3 a u v b hax hay hux huy hvx hvy hbx hby
              hua.ne' hav hab huv_adj.ne hbu.symm hvb.ne hua.symm huv_adj hvb
        · -- `¬ G.Adj u v`: take a simple path `Q : u → v` in `G - {x, y}` (`2 ≤ Q.length`).
          obtain ⟨q⟩ := hconn_xy ⟨u, by simp [hux, huy]⟩ ⟨v, by simp [hvx, hvy]⟩
          let Q : G.Walk u v := q.toPath.1.map (Embedding.induce (G := G) ({x, y}ᶜ : Set V)).toHom
          have hQp : Q.IsPath := q.toPath.2.map Subtype.val_injective
          have hQ_xy : ∀ z ∈ Q.support, z ≠ x ∧ z ≠ y := fun z hz ↦ by
            obtain ⟨w, _, rfl⟩ := mem_support_map_induce_path hz
            exact ⟨fun h ↦ w.2 (Or.inl h), fun h ↦ w.2 (Or.inr h)⟩
          have hQ_len2 : 2 ≤ Q.length := by
            by_contra hlt
            have h01 : Q.length = 0 ∨ Q.length = 1 := by omega
            rcases h01 with h0 | h1
            · exact huv_ne (Walk.eq_of_length_eq_zero h0)
            · cases hQdef : Q with
              | nil => simp [hQdef] at h1
              | @cons _ e _ hue rest =>
                rw [hQdef, Walk.length_cons] at h1
                have he : e = v := Walk.eq_of_length_eq_zero (p := rest) (by omega)
                exact huv_adj (he ▸ hue)
          by_cases hQ3 : 3 ≤ Q.length
          · -- First 3 edges of `Q` form a `P_4` in `G - {x, y}`!
            have hv0 := hQ_xy (Q.getVert 0) (Walk.getVert_mem_support Q 0)
            have hv1 := hQ_xy (Q.getVert 1) (Walk.getVert_mem_support Q 1)
            have hv2 := hQ_xy (Q.getVert 2) (Walk.getVert_mem_support Q 2)
            have hv3 := hQ_xy (Q.getVert 3) (Walk.getVert_mem_support Q 3)
            have hinj : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → i ≠ j → Q.getVert i ≠ Q.getVert j :=
              fun i j hi hj hij hEq ↦ hij (hQp.getVert_injOn
                (Set.mem_ofPred.mpr (by omega)) (Set.mem_ofPred.mpr (by omega)) hEq)
            exact hp3 (Q.getVert 0) (Q.getVert 1) (Q.getVert 2) (Q.getVert 3)
              hv0.1 hv0.2 hv1.1 hv1.2 hv2.1 hv2.2 hv3.1 hv3.2
              (hinj 0 1 (by omega) (by omega) (by omega))
              (hinj 0 2 (by omega) (by omega) (by omega))
              (hinj 0 3 (by omega) (by omega) (by omega))
              (hinj 1 2 (by omega) (by omega) (by omega))
              (hinj 1 3 (by omega) (by omega) (by omega))
              (hinj 2 3 (by omega) (by omega) (by omega))
              (Q.adj_getVert_succ (by omega))
              (Q.adj_getVert_succ (by omega))
              (Q.adj_getVert_succ (by omega))
          · -- `Q.length = 2`: `u — m — v`, and `u` has a neighbor `a ∉ {x, y, m}` (`a ≠ v`)!
            have hQ2 : Q.length = 2 := by omega
            let m := Q.getVert 1
            have hm_xy := hQ_xy m (Walk.getVert_mem_support Q 1)
            have hum : G.Adj u m := by
              have h := Q.adj_getVert_succ (i := 0) (by omega)
              rwa [Walk.getVert_zero] at h
            have hmv : G.Adj m v := by
              have h := Q.adj_getVert_succ (i := 1) (by omega)
              have h2' : Q.getVert 2 = v := by rw [← hQ2, Walk.getVert_length]
              rwa [h2'] at h
            have hex_a : ∃ a : V, G.Adj u a ∧ a ≠ x ∧ a ≠ y ∧ a ≠ m := by
              have hne : ((((G.neighborFinset u).erase x).erase y).erase m).Nonempty :=
                Finset.card_pos.mp (by
                  have := Finset.pred_card_le_card_erase
                    (s := ((G.neighborFinset u).erase x).erase y) (a := m); omega)
              obtain ⟨a, ha⟩ := hne
              simp only [Finset.mem_erase, mem_neighborFinset] at ha
              exact ⟨a, ha.2.2.2, ha.2.2.1, ha.2.1, ha.1⟩
            obtain ⟨a, hua, hax, hay, ham⟩ := hex_a
            have hav : a ≠ v := fun h ↦ huv_adj (h ▸ hua)
            exact hp3 a u m v hax hay hux huy hm_xy.1 hm_xy.2 hvx hvy
              hua.ne' ham hav hum.ne huv_ne hmv.ne hua.symm hum hmv

end PaperLib.SimpleGraph
