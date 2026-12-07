module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing

/-!
# Boundary `t = 2 * q - 2` Helpers for Empty Reachable Exterior (`Q = ∅`)

This module provides reusable walk-splitting helpers and sharpened cyclic spacing / bridge lemmas
used by `CycleDominationEmptyQ` to extend `exists_menger_matching_and_empty_Q_of_threshold` to the
boundary cycle length `t = 2 * q - 2`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-! ### 1. Walk-splitting and induced-subgraph helpers -/

/-- Lifting support membership across an induced-subgraph walk embedding. -/
theorem mem_support_map_induce_menger {s : Set V}
    {u v : s} {p : (B.induce s).Walk u v} {z : V}
    (hz : z ∈ (p.map (Embedding.induce s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.1 = z := by
  have h : (p.map (Embedding.induce s).toHom).support =
      p.support.map (Embedding.induce s).toHom := Walk.support_map _ p
  rw [h, List.mem_map] at hz
  exact hz

/-- Splitting a simple walk at its first vertex satisfying a predicate `P`. -/
theorem exists_first_mem_walk [DecidableEq V] {u w : V} (p : B.Walk u w)
    (P : V → Prop) (h : ∃ z ∈ p.support, P z) :
    ∃ (z : V) (hz : z ∈ p.support), P z ∧
      ∀ x ∈ (p.takeUntil z hz).support, P x → x = z := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨_, Walk.start_mem_support _, hPz, fun x hx _ ↦ by
      simpa [Walk.takeUntil] using hx⟩
  | @cons a b c hab rest ih =>
    by_cases hPa : P a
    · refine ⟨a, Walk.start_mem_support _, hPa, fun x hx _ ↦ ?_⟩
      simpa [Walk.takeUntil] using hx
    · have hrest : ∃ z ∈ rest.support, P z := by
        obtain ⟨z, hz, hPz⟩ := h
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact (hPa hPz).elim
        · exact ⟨z, hz', hPz⟩
      obtain ⟨z, hz, hPz, hmin⟩ := ih hrest
      have haz : a ≠ z := fun hEq ↦ hPa (hEq.symm ▸ hPz)
      have hz' : z ∈ (Walk.cons hab rest).support := by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz
      refine ⟨z, hz', hPz, fun x hx hPx ↦ ?_⟩
      simp only [Walk.takeUntil, haz, ↓reduceDIte, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact (hPa hPx).elim
      · exact hmin x hx' hPx

/-- Peeling the first edge of a walk of positive length. -/
theorem walk_cons_of_pos {s t : V} (w : B.Walk s t) (h : 1 ≤ w.length) :
    ∃ (u : V) (hsu : B.Adj s u) (tail : B.Walk u t), w = Walk.cons hsu tail := by
  cases w with
  | nil => simp at h
  | cons hsu tail => exact ⟨_, hsu, tail, rfl⟩

/-- Concatenating two simple paths that meet only at their shared junction vertex yields a simple
path. -/
theorem walk_append_isPath {a b c : V} {p : B.Walk a b} {q : B.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (hmeet : ∀ z ∈ p.support, z ∈ q.support → z = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun z hzp w hwq hzw ↦ ?_⟩
  subst hzw
  have hzb : z = b := hmeet z hzp (List.mem_of_mem_tail hwq)
  have hq_eq : q.support = b :: q.support.tail := by
    have h := (List.cons_head_tail (Walk.support_ne_nil q)).symm
    rwa [Walk.head_support] at h
  have hnd := hq.support_nodup; rw [hq_eq, List.nodup_cons] at hnd
  exact hnd.1 (hzb ▸ hwq)

/-! ### 2. Proper-end-block external path of length `≥ 2` -/

/-- If `S ⊊ Q₀` is a proper end-block of a connected component `Q₀ ⊆ Q` with cut-vertex `c₀ ∈ S`
(so no vertex of `S \ {c₀}` has a `Q₀`-neighbor outside `S`), and `B` is `2`-vertex-connected,
then there is a simple path `K_ext : B.Walk c₀ w` ending at some `w ∉ Q₀` of length at least `2`
whose internal vertices all lie in `Q₀ \ S` (hence avoiding `S \ {c₀}` and `B \ Q₀`). -/
theorem exists_proper_end_block_ext_path
    (h2 : B.IsVertexConnected 2)
    {Q₀ S : Finset V} {c₀ v₀ : V}
    (hQ₀_conn : (B.induce (Q₀ : Set V)).Connected)
    (hS_sub : S ⊆ Q₀) (hc₀S : c₀ ∈ S) (hv₀_not : v₀ ∉ Q₀)
    (hS_closed : ∀ x ∈ S, x ≠ c₀ → ∀ y ∈ Q₀, B.Adj x y → y ∈ S)
    (hproper : ∃ w ∈ Q₀, w ∉ S) :
    ∃ (w : V) (K : B.Walk c₀ w),
      K.IsPath ∧ 2 ≤ K.length ∧ w ∉ Q₀ ∧
      ∀ z ∈ K.support, z ≠ c₀ → z ≠ w → z ∈ Q₀ ∧ z ∉ S := by
  classical
  obtain ⟨w_out, hw_Q₀, hw_notS⟩ := hproper
  have hc₀_Q₀ : c₀ ∈ Q₀ := hS_sub hc₀S
  -- Step 1: path inside `Q₀` from `c₀` to `w_out`, trimmed after its last vertex in `S`.
  obtain ⟨pQ_raw⟩ := hQ₀_conn ⟨c₀, hc₀_Q₀⟩ ⟨w_out, hw_Q₀⟩
  let pQ : B.Walk c₀ w_out := pQ_raw.toPath.1.map (Embedding.induce (Q₀ : Set V)).toHom
  have hpQ_path : pQ.IsPath := pQ_raw.toPath.2.map Subtype.val_injective
  have hpQ_in : ∀ z ∈ pQ.support, z ∈ Q₀ := fun z hz ↦ by
    obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger hz; exact hy ▸ y.2
  have hex_S : ∃ z ∈ pQ.reverse.support, z ∈ S :=
    ⟨c₀, by rw [Walk.support_reverse, List.mem_reverse]; exact pQ.start_mem_support, hc₀S⟩
  obtain ⟨s_last, hs_rev, hs_S, hs_first⟩ :=
    exists_first_mem_walk pQ.reverse (fun z ↦ z ∈ S) hex_S
  let p1 : B.Walk s_last w_out := (pQ.reverse.takeUntil s_last hs_rev).reverse
  have hp1_path : p1.IsPath := (hpQ_path.reverse.takeUntil _).reverse
  have hp1_in : ∀ z ∈ p1.support, z ∈ Q₀ := fun z hz ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have hz' := Walk.support_takeUntil_subset_support _ _ hz
    rw [Walk.support_reverse, List.mem_reverse] at hz'
    exact hpQ_in z hz'
  have hp1_meetS : ∀ z ∈ p1.support, z ∈ S → z = s_last := fun z hz hzS ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hs_first z hz hzS
  have hp1_pos : 1 ≤ p1.length := by
    by_contra h0
    have heq : s_last = w_out := Walk.eq_of_length_eq_zero (p := p1) (by omega)
    exact hw_notS (heq ▸ hs_S)
  obtain ⟨u1, hsu1, p1_tail, hp1_def⟩ := walk_cons_of_pos p1 hp1_pos
  have hu1_notS : u1 ∉ S := fun hu1S ↦ by
    have hu1_supp : u1 ∈ p1.support := by
      rw [hp1_def, Walk.support_cons]; exact List.mem_cons_of_mem _ p1_tail.start_mem_support
    have heq : u1 = s_last := hp1_meetS u1 hu1_supp hu1S
    exact hsu1.ne heq.symm
  have hu1_Q₀ : u1 ∈ Q₀ := hp1_in u1 (by
    rw [hp1_def, Walk.support_cons]; exact List.mem_cons_of_mem _ p1_tail.start_mem_support)
  have hs_eq_c₀ : s_last = c₀ := by
    by_contra hne
    exact hu1_notS (hS_closed s_last hs_S hne u1 hu1_Q₀ hsu1)
  subst s_last
  -- Step 2: path in `B - {c₀}` from `w_out` to `v₀`.
  have hw_ne_c₀ : w_out ≠ c₀ := fun h ↦ hw_notS (h ▸ hc₀S)
  have hv₀_ne_c₀ : v₀ ≠ c₀ := fun h ↦ hv₀_not (h ▸ hc₀_Q₀)
  obtain ⟨p2_raw⟩ := (isVertexConnected_iff.mp h2).2 (s := {c₀}) (by simp)
    ⟨w_out, by simp [hw_ne_c₀]⟩ ⟨v₀, by simp [hv₀_ne_c₀]⟩
  let p2 : B.Walk w_out v₀ := p2_raw.toPath.1.map (Embedding.induce ({c₀} : Set V)ᶜ).toHom
  have hp2_path : p2.IsPath := p2_raw.toPath.2.map Subtype.val_injective
  have hp2_no_c₀ : c₀ ∉ p2.support := fun h ↦ by
    obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger h
    exact y.2 (by simpa using hy)
  -- Step 3: stop `p2` at its first vertex `w` outside `Q₀`.
  have hex_out : ∃ z ∈ p2.support, z ∉ Q₀ := ⟨v₀, p2.end_mem_support, hv₀_not⟩
  obtain ⟨w, hw_supp, hw_notQ₀, hw_first⟩ := exists_first_mem_walk p2 (fun z ↦ z ∉ Q₀) hex_out
  let p2' : B.Walk w_out w := p2.takeUntil w hw_supp
  have hp2'_path : p2'.IsPath := hp2_path.takeUntil _
  have hp2'_no_c₀ : c₀ ∉ p2'.support := fun h ↦
    hp2_no_c₀ (Walk.support_takeUntil_subset_support _ _ h)
  have hp2'_in : ∀ z ∈ p2'.support, z ≠ w → z ∈ Q₀ := fun z hz hzw ↦ by
    by_contra hnot; exact hzw (hw_first z hz hnot)
  -- No vertex of `p2'` can lie in `S`: prove by induction along the simple path `p2'`.
  have hp2'_noS : ∀ z ∈ p2'.support, z ∉ S := by
    have haux : ∀ {a b : V} (q : B.Walk a b), q.IsPath → a ∈ Q₀ → a ∉ S →
        (∀ x ∈ q.support, x ≠ b → x ∈ Q₀) → c₀ ∉ q.support →
        b ∉ Q₀ → ∀ z ∈ q.support, z ∉ S := by
      intro a b q
      induction q with
      | nil =>
        intro _ _ haS _ _ _ z hz
        rw [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ haS
      | @cons x y t hxy rest ih =>
        intro hqpath hxQ hxS hrestQ hnoc₀ hbQ z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hxS
        · by_cases hyb : y = t
          · subst hyb
            have hrest_nil : rest = .nil := by
              cases rest with
              | nil => rfl
              | cons _ rest' =>
                have hnd := hqpath.of_cons.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact (hnd.1 rest'.end_mem_support).elim
            rw [hrest_nil, Walk.support_nil, List.mem_singleton] at hz'
            exact fun hzS ↦ hbQ (hS_sub (hz' ▸ hzS))
          · have hy_supp : y ∈ (Walk.cons hxy rest).support := by
              rw [Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support
            exact ih hqpath.of_cons (hrestQ y hy_supp hyb)
              (fun hyS ↦ by
                have hyne : y ≠ c₀ := fun h ↦ hnoc₀ (h ▸ hy_supp)
                exact hxS (hS_closed y hyS hyne x hxQ hxy.symm))
              (fun u hu hut ↦
                hrestQ u (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hu) hut)
              (fun h ↦ hnoc₀ (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h))
              hbQ z hz'
    exact haux p2' hp2'_path hw_Q₀ hw_notS hp2'_in hp2'_no_c₀ hw_notQ₀
  -- Step 4: stitch `p1` and `p2'` at the FIRST vertex `m` of `p1` lying on `p2'`.
  have hex_m : ∃ z ∈ p1.support, z ∈ p2'.support :=
    ⟨w_out, p1.end_mem_support, p2'.start_mem_support⟩
  obtain ⟨m, hm_p1, hm_p2', hm_first⟩ :=
    exists_first_mem_walk p1 (fun z ↦ z ∈ p2'.support) hex_m
  let K1 : B.Walk c₀ m := p1.takeUntil m hm_p1
  let K2 : B.Walk m w := p2'.dropUntil m hm_p2'
  let K : B.Walk c₀ w := K1.append K2
  have hK1_path : K1.IsPath := hp1_path.takeUntil _
  have hK2_path : K2.IsPath := hp2'_path.dropUntil _
  have hK_path : K.IsPath := walk_append_isPath hK1_path hK2_path fun z hz1 hz2 ↦
    hm_first z hz1 (Walk.support_dropUntil_subset_support _ _ hz2)
  have hm_ne_c₀ : m ≠ c₀ := fun h ↦ hp2'_no_c₀ (h ▸ hm_p2')
  have hm_ne_w : m ≠ w := fun h ↦ hw_notQ₀ (h ▸ hp1_in m hm_p1)
  have hK1_pos : 1 ≤ K1.length := by
    by_contra h0; exact hm_ne_c₀ (Walk.eq_of_length_eq_zero (p := K1) (by omega)).symm
  have hK2_pos : 1 ≤ K2.length := by
    by_contra h0; exact hm_ne_w (Walk.eq_of_length_eq_zero (p := K2) (by omega))
  have hK_len : 2 ≤ K.length := by rw [Walk.length_append]; omega
  refine ⟨w, K, hK_path, hK_len, hw_notQ₀, fun z hz hzc hzw ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hz
  rcases hz with hz1 | hz2
  · have hzp1 := Walk.support_takeUntil_subset_support _ _ hz1
    exact ⟨hp1_in z hzp1, fun hzS ↦ hzc (hp1_meetS z hzp1 hzS)⟩
  · have hzp2' := Walk.support_dropUntil_subset_support _ _ (List.mem_of_mem_tail hz2)
    exact ⟨hp2'_in z hzp2' hzw, hp2'_noS z hzp2'⟩

/-! ### 3. Sharpened cyclic spacing with one extra-spaced hit vertex `h0 ∈ H` -/

/-- If `H, N, Z ⊆ ZMod t` satisfy the standard `(d + 2)`-spacing hypotheses and a distinguished
element `h0 ∈ H` has `+1` extra distance to every other element of `H`, every element of `N`, and
every element of `Z`, then:
1. when `2 ≤ H.card`, `H.card * (d + 2) + 2 ≤ t`;
2. when `2 ≤ d` and `N ∪ Z` is nonempty, `2 * (N.card + Z.card) + 2 * d + 4 * H.card ≤ t`. -/
theorem card_hit_extra_core {t d : ℕ} [NeZero t]
    (hd : 2 ≤ d) (htd : 2 * d + 4 ≤ t) (H N Z : Finset (ZMod t))
    {h0 : ZMod t} (hh0 : h0 ∈ H)
    (hHH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHH_ex : ∀ h2 ∈ H, h2 ≠ h0 → d + 3 ≤ (h2 - h0).val ∧ d + 3 ≤ (h0 - h2).val)
    (hHN : ∀ h ∈ H, ∀ p ∈ N, d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHN_ex : ∀ p ∈ N, d + 3 ≤ (p - h0).val ∧ d + 3 ≤ (h0 - p).val)
    (hHZ : ∀ h ∈ H, ∀ q ∈ Z, d + 3 ≤ (q - h).val ∧ d + 3 ≤ (h - q).val)
    (hHZ_ex : ∀ q ∈ Z, d + 4 ≤ (q - h0).val ∧ d + 4 ≤ (h0 - q).val)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    (2 ≤ H.card → H.card * (d + 2) + 2 ≤ t) ∧
    ((N.Nonempty ∨ Z.Nonempty) → 2 * (N.card + Z.card) + 2 * d + 4 * H.card ≤ t) := by
  classical
  have hshift_eq : ∀ (a x : ZMod t), a + ((x - a).val : ZMod t) = x := fun a x ↦ by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hshift_add : ∀ (a x : ZMod t) (s : ℕ), (x - a).val + s < t →
      ((x + (s : ZMod t)) - a).val = (x - a).val + s := fun a x s hlt ↦ by
    have heq : (x + (s : ZMod t)) - a = (x - a) + (s : ZMod t) := by ring
    rw [heq, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hlt]
  by_cases hH1 : H.card = 1
  · refine ⟨fun h2 ↦ by omega, fun hNZ ↦ ?_⟩
    have hH_eq : H = {h0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hh0, fun x hx ↦ by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hH1
        rw [hy, Finset.mem_singleton] at hx hh0; exact hx.trans hh0.symm⟩
    by_cases htd' : 2 * (d + 1) + 4 ≤ t
    · have hb := card_add_card_add_hit_le_sub_two_mul (d := d + 1) (by omega) htd' H N Z
        ⟨h0, hh0⟩
        (fun h1 hh1 h2 hh2 hne ↦ by
          rw [hH_eq, Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
        (fun h hh p hp ↦ by rw [hH_eq, Finset.mem_singleton] at hh; subst h; exact hHN_ex p hp)
        (fun h hh q hq ↦ by rw [hH_eq, Finset.mem_singleton] at hh; subst h; exact hHZ_ex q hq)
        hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
      rw [hH1] at hb ⊢; omega
    · exfalso
      have hneg_val : ∀ x : ZMod t, x ≠ h0 → (x - h0).val + (h0 - x).val = t := fun x hx ↦ by
        have hne0 : x - h0 ≠ 0 := sub_ne_zero.mpr hx
        have hlt : (x - h0).val < t := ZMod.val_lt _
        have hpos : 0 < (x - h0).val := Nat.pos_of_ne_zero fun h ↦ by
          have h0' := ZMod.natCast_zmod_val (x - h0)
          rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
        have hneg : h0 - x = -(x - h0) := by ring
        rw [hneg, ZMod.neg_val]; simp [hne0]; omega
      rcases hNZ with ⟨p, hp⟩ | ⟨q, hq⟩
      · have h1 := hHN_ex p hp
        have hne : p ≠ h0 := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at h1; omega
        have := hneg_val p hne; omega
      · have h1 := hHZ_ex q hq
        have hne : q ≠ h0 := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at h1; omega
        have := hneg_val q hne; omega
  · have hm2 : 2 ≤ H.card := by have := Finset.card_pos.mpr ⟨h0, hh0⟩; omega
    have : Std.Antisymm (fun x y : ZMod t ↦ x.val ≤ y.val) :=
      ⟨fun _ _ h1 h2 ↦ ZMod.val_injective t (le_antisymm h1 h2)⟩
    let Hlist : List (ZMod t) := H.sort (fun x y ↦ x.val ≤ y.val)
    have hHlist_len : Hlist.length = H.card := Finset.length_sort _
    have hHlist_nd : Hlist.Nodup := Finset.sort_nodup _ _
    have hHlist_mem : ∀ x : ZMod t, x ∈ Hlist ↔ x ∈ H := fun x ↦ Finset.mem_sort _
    have hHlist_sorted : Hlist.Pairwise (fun x y ↦ x.val ≤ y.val) := Finset.pairwise_sort _ _
    set m := H.card
    have : NeZero m := ⟨by omega⟩
    let f : Fin m → ZMod t := fun r ↦ Hlist[r.val]'(by rw [hHlist_len]; exact r.isLt)
    have hf_mem : ∀ r : Fin m, f r ∈ H := fun r ↦ (hHlist_mem _).mp (List.getElem_mem _)
    have hf_inj : Function.Injective f := fun r1 r2 heq ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hHlist_nd).mp heq)
    have hf_lt : ∀ r1 r2 : Fin m, r1.val < r2.val → (f r1).val < (f r2).val := by
      intro r1 r2 hlt
      have hle : (f r1).val ≤ (f r2).val := List.pairwise_iff_getElem.mp hHlist_sorted
        r1.val r2.val (by rw [hHlist_len]; exact r1.isLt) (by rw [hHlist_len]; exact r2.isLt) hlt
      have hne : (f r1).val ≠ (f r2).val := fun h ↦
        (Nat.ne_of_lt hlt) (congrArg Fin.val (hf_inj (ZMod.val_injective t h)))
      omega
    have h1m : (1 : Fin m).val = 1 := by
      have hm1 : 1 < m := by omega
      exact Nat.mod_eq_of_lt hm1
    have hnext_val : ∀ r : Fin m,
        (f (r + 1) - f r).val =
          if hlt : r.val + 1 < m then (f ⟨r.val + 1, hlt⟩).val - (f r).val
          else t + (f ⟨0, by omega⟩).val - (f r).val := by
      intro r
      have hlt_fr : (f r).val < t := ZMod.val_lt _
      split_ifs with hlt
      · have hr1 : (r + 1 : Fin m) = ⟨r.val + 1, hlt⟩ := by
          ext; rw [Fin.val_add, h1m]; exact Nat.mod_eq_of_lt hlt
        rw [hr1]
        have hlt_v := hf_lt r ⟨r.val + 1, hlt⟩ (by simp)
        have hlt_f1 : (f ⟨r.val + 1, hlt⟩).val < t := ZMod.val_lt _
        have hdiff_lt : (f ⟨r.val + 1, hlt⟩).val - (f r).val < t := by omega
        have hEq : f ⟨r.val + 1, hlt⟩ - f r =
            (((f ⟨r.val + 1, hlt⟩).val - (f r).val : ℕ) : ZMod t) := by
          have h1 := ZMod.natCast_zmod_val (f ⟨r.val + 1, hlt⟩)
          have h2 := ZMod.natCast_zmod_val (f r)
          rw [Nat.cast_sub (le_of_lt hlt_v), h1, h2]
        rw [hEq, ZMod.val_natCast_of_lt hdiff_lt]
      · have hr_last : r.val + 1 = m := by omega
        have hr1 : (r + 1 : Fin m) = ⟨0, by omega⟩ := by
          ext; rw [Fin.val_add, h1m, hr_last, Nat.mod_self]
        rw [hr1]
        have hlt_v := hf_lt ⟨0, by omega⟩ r (by change 0 < r.val; omega)
        have hdiff_lt : t + (f ⟨0, by omega⟩).val - (f r).val < t := by omega
        have hEq : f ⟨0, by omega⟩ - f r =
            ((t + (f ⟨0, by omega⟩).val - (f r).val : ℕ) : ZMod t) := by
          have h1 := ZMod.natCast_zmod_val (f ⟨0, by omega⟩)
          have h2 := ZMod.natCast_zmod_val (f r)
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, h1, h2]
        rw [hEq, ZMod.val_natCast_of_lt hdiff_lt]
    let L : Fin m → ℕ := fun r ↦ (f (r + 1) - f r).val
    have hL_ge : ∀ r : Fin m, d + 2 ≤ L r := fun r ↦
      hHH (f r) (hf_mem r) (f (r + 1)) (hf_mem (r + 1)) fun h ↦ by
        have hr := hf_inj h
        have h10 : (1 : Fin m) = 0 := by
          have := congrArg (· - r) hr.symm; simpa using this
        have := congrArg Fin.val h10; simp only [Fin.val_zero, h1m] at this; omega
    have hL_sum : ∑ r : Fin m, L r = t := by
      have htel : ∀ k : ℕ, (hk : k < m) →
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < k), L r =
            (f ⟨k, hk⟩).val - (f ⟨0, by omega⟩).val := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k < m := by omega
          let rk : Fin m := ⟨k, hk'⟩
          have hsplit : Finset.univ.filter (fun r : Fin m ↦ r.val < k + 1) =
              insert rk (Finset.univ.filter (fun r : Fin m ↦ r.val < k)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, rk]; omega
          rw [hsplit, Finset.sum_insert (by simp [rk]), ih hk']
          have hLrk : L rk = (f ⟨k + 1, hk⟩).val - (f rk).val := by
            dsimp only [L]; rw [hnext_val rk, dite_eq_left hk]
          have hle1 : (f ⟨0, by omega⟩).val ≤ (f rk).val := by
            by_cases hk0 : k = 0
            · subst hk0; exact le_refl _
            · exact le_of_lt (hf_lt ⟨0, by omega⟩ rk (by simp [rk]; omega))
          have hle2 : (f rk).val ≤ (f ⟨k + 1, hk⟩).val :=
            le_of_lt (hf_lt rk ⟨k + 1, hk⟩ (by simp [rk]))
          rw [hLrk]; dsimp only [rk] at hle1 hle2 ⊢; omega
      let rlast : Fin m := ⟨m - 1, by omega⟩
      have hsplit_all : (Finset.univ : Finset (Fin m)) =
          insert rlast (Finset.univ.filter (fun r : Fin m ↦ r.val < m - 1)) := by
        ext r; have hrlt := r.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, rlast]; omega
      rw [hsplit_all, Finset.sum_insert (by simp [rlast]), htel (m - 1) (by omega)]
      have hLlast : L rlast = t + (f ⟨0, by omega⟩).val - (f rlast).val := by
        dsimp only [L]; rw [hnext_val rlast, dite_eq_right (by change ¬ (m - 1 + 1 < m); omega)]
      have hle0 : (f ⟨0, by omega⟩).val ≤ (f rlast).val :=
        le_of_lt (hf_lt ⟨0, by omega⟩ rlast (by dsimp only [rlast]; omega))
      have hlt_last : (f rlast).val < t := ZMod.val_lt _
      rw [hLlast]; dsimp only [rlast] at hle0 hlt_last ⊢; omega
    -- Locate `r₀ : Fin m` with `f r₀ = h0`, and `r₁ := r₀ - 1 ≠ r₀`.
    obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.mem_iff_getElem.mp ((hHlist_mem h0).mpr hh0)
    let r0 : Fin m := ⟨idx0, by omega⟩
    have hr0_eq : f r0 = h0 := hidx0_eq
    let r1 : Fin m := r0 - 1
    have hr1_add : r1 + 1 = r0 := sub_add_cancel r0 1
    have hr1_ne_r0 : r1 ≠ r0 := by
      intro hEq
      have h10 : (1 : Fin m) = 0 := sub_eq_self.mp hEq
      have := congrArg Fin.val h10; simp only [Fin.val_zero, h1m] at this; omega
    have hr0_add_ne : r0 + 1 ≠ r0 := by
      intro hEq
      have h10 : (1 : Fin m) = 0 := by
        have := congrArg (· - r0) hEq; simpa using this
      have := congrArg Fin.val h10; simp only [Fin.val_zero, h1m] at this; omega
    have hL_r0 : d + 3 ≤ L r0 := by
      dsimp only [L]; rw [hr0_eq]
      exact (hHH_ex (f (r0 + 1)) (hf_mem _) fun h ↦ hr0_add_ne (hf_inj (h.trans hr0_eq.symm))).1
    have hL_r1 : d + 3 ≤ L r1 := by
      dsimp only [L]; rw [hr1_add, hr0_eq]
      exact (hHH_ex (f r1) (hf_mem _) fun h ↦ hr1_ne_r0 (hf_inj (h.trans hr0_eq.symm))).2
    -- Part 1: `m * (d + 2) + 2 ≤ t`.
    have hpart1 : m * (d + 2) + 2 ≤ t := by
      let S2 : Finset (Fin m) := {r0, r1}
      have hS2_card : S2.card = 2 := Finset.card_pair hr1_ne_r0.symm
      have hsplit : ∑ r ∈ S2, L r + ∑ r ∈ Finset.univ \ S2, L r = t := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S2), hL_sum]
      have hsum_S2 : 2 * (d + 2) + 2 ≤ ∑ r ∈ S2, L r := by
        rw [Finset.sum_pair hr1_ne_r0.symm]; omega
      have hsum_rest : (m - 2) * (d + 2) ≤ ∑ r ∈ Finset.univ \ S2, L r := by
        calc (m - 2) * (d + 2)
            = ∑ _r ∈ Finset.univ \ S2, (d + 2) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
                Finset.card_univ, Fintype.card_fin, hS2_card]
          _ ≤ ∑ r ∈ Finset.univ \ S2, L r := Finset.sum_le_sum fun r _ ↦ hL_ge r
      have hmul : 2 * (d + 2) + (m - 2) * (d + 2) = m * (d + 2) := by
        rw [← add_mul, Nat.add_sub_of_le hm2]
      omega
    refine ⟨fun _ ↦ hpart1, fun hNZ ↦ ?_⟩
    -- Part 2: partition `N` and `Z` into the `m` open cyclic arcs `(f r, f (r + 1))`.
    let inArc : Fin m → ZMod t → Prop := fun r x ↦ 0 < (x - f r).val ∧ (x - f r).val < L r
    have hmem_arc_unique : ∀ x : ZMod t, x ∉ H → ∃! r : Fin m, inArc r x := by
      intro x hxH
      have hx_ne : ∀ r : Fin m, x ≠ f r := fun r h ↦ hxH (h ▸ hf_mem r)
      have hex : ∃ r : Fin m, inArc r x := by
        by_cases hlt0 : x.val < (f ⟨0, by omega⟩).val
        · refine ⟨⟨m - 1, by omega⟩, ?_⟩
          have hlast_eq : L ⟨m - 1, by omega⟩ =
              t + (f ⟨0, by omega⟩).val - (f ⟨m - 1, by omega⟩).val := by
            dsimp only [L]; rw [hnext_val ⟨m - 1, by omega⟩, dite_eq_right (by dsimp only; omega)]
          have hlt_last : (f ⟨m - 1, by omega⟩).val < t := ZMod.val_lt _
          have hle_0 : (f ⟨0, by omega⟩).val ≤ (f ⟨m - 1, by omega⟩).val :=
            le_of_lt (hf_lt ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by simp; omega))
          have hdiff_lt : t + x.val - (f ⟨m - 1, by omega⟩).val < t := by omega
          have hx_eq : x - f ⟨m - 1, by omega⟩ =
              ((t + x.val - (f ⟨m - 1, by omega⟩).val : ℕ) : ZMod t) := by
            have h1 := ZMod.natCast_zmod_val x
            have h2 := ZMod.natCast_zmod_val (f ⟨m - 1, by omega⟩)
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, h1, h2]
          dsimp only [inArc]; rw [hx_eq, ZMod.val_natCast_of_lt hdiff_lt, hlast_eq]; omega
        · have hS_ne : (Finset.univ.filter fun r : Fin m ↦ (f r).val ≤ x.val).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          obtain ⟨r, hr_mem, hr_max⟩ :=
            Finset.exists_max_image _ (fun r : Fin m ↦ r.val) hS_ne
          have hfr_le : (f r).val ≤ x.val := (Finset.mem_filter.mp hr_mem).2
          have hfr_lt : (f r).val < x.val := lt_of_le_of_ne hfr_le fun h ↦
            hx_ne r (ZMod.val_injective t h.symm)
          have hx_sub : (x - f r).val = x.val - (f r).val := by
            have h1 := ZMod.natCast_zmod_val x
            have h2 := ZMod.natCast_zmod_val (f r)
            have hlt_x : x.val < t := ZMod.val_lt _
            have hEq : x - f r = ((x.val - (f r).val : ℕ) : ZMod t) := by
              rw [Nat.cast_sub hfr_le, h1, h2]
            rw [hEq, ZMod.val_natCast_of_lt (by omega)]
          refine ⟨r, ?_⟩
          dsimp only [inArc]; rw [hx_sub]
          by_cases hrm : r.val + 1 < m
          · have hL_eq : L r = (f ⟨r.val + 1, hrm⟩).val - (f r).val := by
              dsimp only [L]; rw [hnext_val r, dite_eq_left hrm]
            have hnot_le : ¬ (f ⟨r.val + 1, hrm⟩).val ≤ x.val := fun hle ↦ by
              have := hr_max ⟨r.val + 1, hrm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              dsimp only at this; omega
            rw [hL_eq]; omega
          · have hL_eq : L r = t + (f ⟨0, by omega⟩).val - (f r).val := by
              dsimp only [L]; rw [hnext_val r, dite_eq_right hrm]
            have hlt_x : x.val < t := ZMod.val_lt _
            rw [hL_eq]; omega
      obtain ⟨r, hr⟩ := hex
      refine ⟨r, hr, fun r' hr' ↦ ?_⟩
      by_contra hne
      have hsum_ge : ∀ a b : Fin m, a ≠ b → (f b - f a).val ≥ L a := by
        intro a b hab
        have hsum_arc : ∀ s : ℕ, (hs : s < m) → s ≠ 0 →
            (f (a + ⟨s, hs⟩) - f a).val =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < s), L (a + j) := by
          intro s hs hs0
          induction s with
          | zero => exact (hs0 rfl).elim
          | succ s ih =>
            by_cases hs' : s = 0
            · subst hs'
              have h1 : (⟨1, hs⟩ : Fin m) = 1 := by
                ext; exact (Nat.mod_eq_of_lt hs).symm
              have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < 1) = {0} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
              rw [h1, hfilt, Finset.sum_singleton, add_zero]
            · have ihs := ih (by omega) hs'
              let js : Fin m := ⟨s, by omega⟩
              have hsplit : Finset.univ.filter (fun j : Fin m ↦ j.val < s + 1) =
                  insert js (Finset.univ.filter (fun j : Fin m ↦ j.val < s)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, js]; omega
              rw [hsplit, Finset.sum_insert (by simp [js]), ← ihs]
              have hstep : a + ⟨s + 1, hs⟩ = (a + js) + 1 := by
                ext; simp only [Fin.val_add, js]
                rw [h1m, Nat.mod_add_mod, add_assoc]
              have hsum_lt : (f (a + js) - f a).val + L (a + js) < t := by
                let Ssub : Finset (Fin m) :=
                  insert js (Finset.univ.filter (fun j : Fin m ↦ j.val < s))
                have hnotmem : (⟨s + 1, hs⟩ : Fin m) ∉ Ssub := by simp [Ssub, js]
                have hsub : Ssub ⊆ Finset.univ.erase ⟨s + 1, hs⟩ := fun j hj ↦
                  Finset.mem_erase.mpr ⟨fun hEq ↦ hnotmem (hEq ▸ hj), Finset.mem_univ j⟩
                have hle_er := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun j : Fin m ↦ L (a + j)) hsub (fun _ _ _ ↦ Nat.zero_le _)
                have hbij : ∑ j : Fin m, L (a + j) = t := by
                  rw [← hL_sum]
                  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ ↦ rfl)
                have hsplit_t : L (a + ⟨s + 1, hs⟩) +
                    ∑ j ∈ Finset.univ.erase ⟨s + 1, hs⟩, L (a + j) = t := by
                  rw [Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ L (a + j))
                    (Finset.mem_univ _), hbij]
                have hpos : 0 < L (a + ⟨s + 1, hs⟩) := by have := hL_ge (a + ⟨s + 1, hs⟩); omega
                have hSsub_eq : ∑ j ∈ Ssub, L (a + j) = L (a + js) + (f (a + js) - f a).val := by
                  dsimp only [Ssub]; rw [Finset.sum_insert (by simp [js]), ← ihs]
                omega
              have hadd : f (a + ⟨s + 1, hs⟩) - f a =
                  (f (a + js) - f a) + (f ((a + js) + 1) - f (a + js)) := by rw [hstep]; ring
              rw [hadd, ZMod.val_add, Nat.mod_eq_of_lt hsum_lt]
              dsimp only [L, js]; omega
        let diff : Fin m := b - a
        have hdiff_ne : diff.val ≠ 0 := fun h ↦
          hab (sub_eq_zero.mp (Fin.ext (by simp [diff, h]))).symm
        have hba : a + ⟨diff.val, diff.isLt⟩ = b := by
          have : (⟨diff.val, diff.isLt⟩ : Fin m) = diff := rfl
          rw [this]; exact add_sub_cancel a b
        have heq := hsum_arc diff.val diff.isLt hdiff_ne
        rw [hba] at heq; rw [heq]
        have h0_mem : (0 : Fin m) ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < diff.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < diff.val; omega⟩
        have hle := Finset.single_le_sum (f := fun j : Fin m ↦ L (a + j))
          (fun _ _ ↦ Nat.zero_le _) h0_mem
        simpa using hle
      have hge1 := hsum_ge r r' (Ne.symm hne)
      have hge2 := hsum_ge r' r hne
      have hadd1 : (x - f r).val + (f r - f r').val < t := by
        have hsum_fr : (f r - f r').val + (f r' - f r).val = t := by
          have hne0 : f r - f r' ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hf_inj h).symm)
          have hlt := ZMod.val_lt (f r - f r')
          have hpos : 0 < (f r - f r').val := Nat.pos_of_ne_zero fun h ↦ by
            have h0' := ZMod.natCast_zmod_val (f r - f r')
            rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
          have hneg : f r' - f r = -(f r - f r') := by ring
          rw [hneg, ZMod.neg_val]; simp [hne0]; omega
        have := hr.2; omega
      have hEqx : x - f r' = (x - f r) + (f r - f r') := by ring
      have hvalx : (x - f r').val = (x - f r).val + (f r - f r').val := by
        rw [hEqx, ZMod.val_add, Nat.mod_eq_of_lt hadd1]
      have := hr.1; have := hr'.2; omega
    let N_arc : Fin m → Finset (ZMod t) := fun r ↦ N.filter (inArc r)
    let Z_arc : Fin m → Finset (ZMod t) := fun r ↦ Z.filter (inArc r)
    have hN_notH : ∀ p ∈ N, p ∉ H := fun p hp hpH ↦ by
      have h1 := hHN p hpH p hp; rw [sub_self, ZMod.val_zero] at h1; omega
    have hZ_notH : ∀ q ∈ Z, q ∉ H := fun q hq hqH ↦ by
      have h1 := hHZ q hqH q hq; rw [sub_self, ZMod.val_zero] at h1; omega
    have hN_sum : ∑ r : Fin m, (N_arc r).card = N.card := by
      have hdisjN : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint N_arc := by
        intro r1 _ r2 _ hne
        change Disjoint (N_arc r1) (N_arc r2)
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨hpN, h1⟩ := Finset.mem_filter.mp hp1
        obtain ⟨_, h2⟩ := Finset.mem_filter.mp hp2
        exact hne (((hmem_arc_unique p (hN_notH p hpN)).unique h1 h2))
      have hunionN : Finset.univ.biUnion N_arc = N := by
        ext p
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨r, _, hp⟩
          exact (Finset.mem_filter.mp hp).1
        · intro hp
          obtain ⟨r, hr, _⟩ := hmem_arc_unique p (hN_notH p hp)
          exact ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hp, hr⟩⟩
      calc ∑ r : Fin m, (N_arc r).card
          = (Finset.univ.biUnion N_arc).card := (Finset.card_biUnion hdisjN).symm
        _ = N.card := congrArg Finset.card hunionN
    have hZ_sum : ∑ r : Fin m, (Z_arc r).card = Z.card := by
      have hdisjZ : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Z_arc := by
        intro r1 _ r2 _ hne
        change Disjoint (Z_arc r1) (Z_arc r2)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        obtain ⟨hqZ, h1⟩ := Finset.mem_filter.mp hq1
        obtain ⟨_, h2⟩ := Finset.mem_filter.mp hq2
        exact hne (((hmem_arc_unique q (hZ_notH q hqZ)).unique h1 h2))
      have hunionZ : Finset.univ.biUnion Z_arc = Z := by
        ext q
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨r, _, hq⟩
          exact (Finset.mem_filter.mp hq).1
        · intro hq
          obtain ⟨r, hr, _⟩ := hmem_arc_unique q (hZ_notH q hq)
          exact ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hq, hr⟩⟩
      calc ∑ r : Fin m, (Z_arc r).card
          = (Finset.univ.biUnion Z_arc).card := (Finset.card_biUnion hdisjZ).symm
        _ = Z.card := congrArg Finset.card hunionZ
    -- Per-arc spacing bound: on arc `r`, if `N_arc r ∪ Z_arc r` is nonempty, then
    -- `2 * ((N_arc r).card + (Z_arc r).card) + 2 * d + 2 + bonus r ≤ L r`,
    -- where `bonus r = 1` if `r = r0 ∨ r = r1` and `0` otherwise.
    let bonus : Fin m → ℕ := fun r ↦ if r = r0 ∨ r = r1 then 1 else 0
    have harc_bound : ∀ r : Fin m,
        ((N_arc r).Nonempty ∨ (Z_arc r).Nonempty) →
          2 * ((N_arc r).card + (Z_arc r).card) + 2 * d + 2 + bonus r ≤ L r := by
      intro r hr_ne
      let Nnat : Finset ℕ := (N_arc r).image fun p ↦ (p - f r).val
      let Znat : Finset ℕ := (Z_arc r).image fun q ↦ (q - f r).val
      have hN_card : Nnat.card = (N_arc r).card :=
        Finset.card_image_of_injective _ fun x y h ↦ by
          have := congrArg (fun n : ℕ ↦ f r + (n : ZMod t)) h
          simpa [hshift_eq] using this
      have hZ_card : Znat.card = (Z_arc r).card :=
        Finset.card_image_of_injective _ fun x y h ↦ by
          have := congrArg (fun n : ℕ ↦ f r + (n : ZMod t)) h
          simpa [hshift_eq] using this
      have hcomp_val : ∀ x : ZMod t, inArc r x → (x - f r).val + (f (r + 1) - x).val = L r := by
        intro x hx
        have hlt_L : L r < t := ZMod.val_lt _
        have hEq : f (r + 1) - x = ((L r - (x - f r).val : ℕ) : ZMod t) := by
          have h1 := ZMod.natCast_zmod_val (f (r + 1) - f r)
          have h2 := ZMod.natCast_zmod_val (x - f r)
          have hsub : f (r + 1) - x = (f (r + 1) - f r) - (x - f r) := by ring
          rw [Nat.cast_sub (le_of_lt hx.2), h1, h2, hsub]
        rw [hEq, ZMod.val_natCast_of_lt (by omega)]; omega
      let a_lo : ℕ := if r = r0 then d + 3 else d + 2
      let b_hi : ℕ := if r = r1 then L r - (d + 3) else L r - (d + 2)
      have hNsub : ∀ n ∈ Nnat, a_lo ≤ n ∧ n ≤ b_hi := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        obtain ⟨hpN, hpar⟩ := Finset.mem_filter.mp hp
        have h1 := hHN (f r) (hf_mem r) p hpN
        have h2 := hHN (f (r + 1)) (hf_mem (r + 1)) p hpN
        have hcomp := hcomp_val p hpar
        have hlo : a_lo ≤ (p - f r).val := by
          dsimp only [a_lo]; split_ifs with hrr0
          · subst hrr0; rw [hr0_eq]; exact (hHN_ex p hpN).1
          · exact h1.1
        have hhi : (p - f r).val ≤ b_hi := by
          dsimp only [b_hi]; split_ifs with hrr1
          · subst hrr1; rw [hr1_add, hr0_eq] at hcomp; have := (hHN_ex p hpN).2; omega
          · omega
        exact ⟨hlo, hhi⟩
      have hZsub : ∀ n ∈ Znat, a_lo + 1 ≤ n ∧ n + 1 ≤ b_hi := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        obtain ⟨hqZ, hqar⟩ := Finset.mem_filter.mp hq
        have h1 := hHZ (f r) (hf_mem r) q hqZ
        have h2 := hHZ (f (r + 1)) (hf_mem (r + 1)) q hqZ
        have hcomp := hcomp_val q hqar
        have hlo : a_lo + 1 ≤ (q - f r).val := by
          dsimp only [a_lo]; split_ifs with hrr0
          · subst hrr0; rw [hr0_eq]; exact (hHZ_ex q hqZ).1
          · exact h1.1
        have hhi : (q - f r).val + 1 ≤ b_hi := by
          dsimp only [b_hi]; split_ifs with hrr1
          · subst hrr1; rw [hr1_add, hr0_eq] at hcomp; have := (hHZ_ex q hqZ).2; omega
          · omega
        exact ⟨hlo, hhi⟩
      have hL_lt_t : L r < t := ZMod.val_lt _
      have hrange := card_add_card_le_half_of_range_spacing (a := a_lo) (b := b_hi)
        Nnat Znat hNsub hZsub
        (fun n hn hn1 ↦ by
          rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hn1 with ⟨p', hp', hpeq⟩
          have hpN := (Finset.mem_filter.mp hp).1
          have hp'N := (Finset.mem_filter.mp hp').1
          have hlt : (p - f r).val + 1 < t := by have := (Finset.mem_filter.mp hp).2.2; omega
          have hp'eq : p' = p + 1 := by
            have := hshift_add (f r) p 1 hlt
            rw [Nat.cast_one] at this
            have hval : (p' - f r).val = ((p + 1) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hNN p hpN (hp'eq ▸ hp'N))
        (fun n hn hn1 ↦ by
          rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hn1 with ⟨q, hq, hqeq⟩
          have hpN := (Finset.mem_filter.mp hp).1
          have hqZ := (Finset.mem_filter.mp hq).1
          have hlt : (p - f r).val + 1 < t := by have := (Finset.mem_filter.mp hp).2.2; omega
          have hq'eq : q = p + 1 := by
            have := hshift_add (f r) p 1 hlt
            rw [Nat.cast_one] at this
            have hval : (q - f r).val = ((p + 1) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hNZ1 p hpN (hq'eq ▸ hqZ))
        (fun n hn hn2 ↦ by
          rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hn2 with ⟨q, hq, hqeq⟩
          have hpN := (Finset.mem_filter.mp hp).1
          have hqZ := (Finset.mem_filter.mp hq).1
          have hlt : (p - f r).val + 2 < t := by
            have := (hNsub _ hn).2; dsimp only [b_hi] at this; split_ifs at this <;> omega
          have hq'eq : q = p + 2 := by
            have := hshift_add (f r) p 2 hlt
            rw [Nat.cast_ofNat] at this
            have hval : (q - f r).val = ((p + 2) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hNZ2 p hpN (hq'eq ▸ hqZ))
        (fun n hn hn1 ↦ by
          rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
          rcases Finset.mem_image.mp hn1 with ⟨p, hp, hpeq⟩
          have hqZ := (Finset.mem_filter.mp hq).1
          have hpN := (Finset.mem_filter.mp hp).1
          have hlt : (q - f r).val + 1 < t := by have := (Finset.mem_filter.mp hq).2.2; omega
          have hp'eq : p = q + 1 := by
            have := hshift_add (f r) q 1 hlt
            rw [Nat.cast_one] at this
            have hval : (p - f r).val = ((q + 1) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hZN1 q hqZ (hp'eq ▸ hpN))
        (fun n hn hn2 ↦ by
          rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
          rcases Finset.mem_image.mp hn2 with ⟨p, hp, hpeq⟩
          have hqZ := (Finset.mem_filter.mp hq).1
          have hpN := (Finset.mem_filter.mp hp).1
          have hlt : (q - f r).val + 2 < t := by
            have := (hZsub _ hn).2; dsimp only [b_hi] at this; split_ifs at this <;> omega
          have hp'eq : p = q + 2 := by
            have := hshift_add (f r) q 2 hlt
            rw [Nat.cast_ofNat] at this
            have hval : (p - f r).val = ((q + 2) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hZN2 q hqZ (hp'eq ▸ hpN))
        (fun n hn hn3 ↦ by
          rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
          rcases Finset.mem_image.mp hn3 with ⟨q', hq', hq'eq⟩
          have hqZ := (Finset.mem_filter.mp hq).1
          have hq'Z := (Finset.mem_filter.mp hq').1
          have hlt : (q - f r).val + 3 < t := by
            have := (hZsub _ hn).2; dsimp only [b_hi] at this; split_ifs at this <;> omega
          have hq'eq' : q' = q + 3 := by
            have := hshift_add (f r) q 3 hlt
            rw [Nat.cast_ofNat] at this
            have hval : (q' - f r).val = ((q + 3) - f r).val := by omega
            have := congrArg (fun k : ℕ ↦ f r + (k : ZMod t)) hval
            simpa [hshift_eq] using this
          exact hZZ3 q hqZ (hq'eq' ▸ hq'Z))
      have hlo_le_hi : a_lo ≤ b_hi := by
        rcases hr_ne with ⟨p, hp⟩ | ⟨q, hq⟩
        · have h := hNsub _ (Finset.mem_image_of_mem _ hp); omega
        · have h := hZsub _ (Finset.mem_image_of_mem _ hq); omega
      rw [hN_card, hZ_card] at hrange
      dsimp only [a_lo, b_hi, bonus] at hrange hlo_le_hi ⊢
      by_cases hrr0 : r = r0
      · simp only [hrr0, hr1_ne_r0.symm, ↓reduceIte, true_or] at hrange hlo_le_hi ⊢
        have := hL_r0; omega
      · by_cases hrr1 : r = r1
        · simp only [hrr1, hr1_ne_r0, ↓reduceIte, or_true] at hrange hlo_le_hi ⊢
          have := hL_r1; omega
        · simp only [hrr0, hrr1, ↓reduceIte, or_self] at hrange hlo_le_hi ⊢
          have := hL_ge r; omega
    -- Pick an arc `r_ne` with `(N_arc r_ne).Nonempty ∨ (Z_arc r_ne).Nonempty`.
    have hex_rne : ∃ r : Fin m, (N_arc r).Nonempty ∨ (Z_arc r).Nonempty := by
      rcases hNZ with ⟨p, hp⟩ | ⟨q, hq⟩
      · obtain ⟨r, hr, _⟩ := hmem_arc_unique p (hN_notH p hp)
        exact ⟨r, Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩⟩⟩
      · obtain ⟨r, hr, _⟩ := hmem_arc_unique q (hZ_notH q hq)
        exact ⟨r, Or.inr ⟨q, Finset.mem_filter.mpr ⟨hq, hr⟩⟩⟩
    obtain ⟨r_ne, hr_ne⟩ := hex_rne
    have hweak : ∀ r : Fin m, 2 * ((N_arc r).card + (Z_arc r).card) + 4 + bonus r ≤ L r := by
      intro r
      by_cases hne : (N_arc r).Nonempty ∨ (Z_arc r).Nonempty
      · have := harc_bound r hne; omega
      · have hN0 : (N_arc r).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hne (Or.inl h))
        have hZ0 : (Z_arc r).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hne (Or.inr h))
        rw [hN0, hZ0]; dsimp only [bonus]
        split_ifs with h01
        · rcases h01 with rfl | rfl
          · omega
          · omega
        · have := hL_ge r; omega
    have hbonus_sum : ∑ r : Fin m, bonus r = 2 := by
      have hfilt : Finset.univ.filter (fun r : Fin m ↦ r = r0 ∨ r = r1) = {r0, r1} := by
        ext r; simp
      dsimp only [bonus]
      rw [Finset.sum_boole, hfilt, Finset.card_pair hr1_ne_r0.symm]; simp
    have hsum_all :
        (2 * ((N_arc r_ne).card + (Z_arc r_ne).card) + 2 * d + 2 + bonus r_ne) +
          ∑ r ∈ Finset.univ.erase r_ne,
            (2 * ((N_arc r).card + (Z_arc r).card) + 4 + bonus r) ≤ t := by
      have h1 := harc_bound r_ne hr_ne
      have h2 := Finset.sum_le_sum (s := Finset.univ.erase r_ne) fun r _ ↦ hweak r
      have hL_split : L r_ne + ∑ r ∈ Finset.univ.erase r_ne, L r = t := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ r_ne), hL_sum]
      omega
    have hN_split : (N_arc r_ne).card + ∑ r ∈ Finset.univ.erase r_ne, (N_arc r).card = N.card := by
      rw [Finset.add_sum_erase Finset.univ (fun r : Fin m ↦ (N_arc r).card) (Finset.mem_univ r_ne),
        hN_sum]
    have hZ_split : (Z_arc r_ne).card + ∑ r ∈ Finset.univ.erase r_ne, (Z_arc r).card = Z.card := by
      rw [Finset.add_sum_erase Finset.univ (fun r : Fin m ↦ (Z_arc r).card) (Finset.mem_univ r_ne),
        hZ_sum]
    have hb_split : bonus r_ne + ∑ r ∈ Finset.univ.erase r_ne, bonus r = 2 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r_ne), hbonus_sum]
    have herase_card : (Finset.univ.erase r_ne).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r_ne), Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      herase_card] at hsum_all
    omega

/-! ### 4. Path-length dichotomy after deleting one vertex from a `2`-connected graph -/

/-- In a finite `2`-vertex-connected simple graph `B` of minimum degree `≥ d` (`3 ≤ d`), for any
three pairwise distinct vertices `s, u, v`, either `B` has a simple `(u, v)`-path of length at
least `d + 1`, or `B - {s}` has a simple `(u, v)`-path of length at least `d - 1`. -/
theorem exists_isPath_length_ge_sub_one_erase_or_add_one [Fintype V] [DecidableRel B.Adj]
    (h2 : B.IsVertexConnected 2) {d : ℕ} (hd : 3 ≤ d)
    (hdeg : ∀ x : V, d ≤ B.degree x)
    {s u v : V} (hsu : s ≠ u) (hsv : s ≠ v) (huv : u ≠ v) :
    (∃ P : B.Walk u v, P.IsPath ∧ d + 1 ≤ P.length) ∨
    (∃ P : B.Walk u v, P.IsPath ∧ d - 1 ≤ P.length ∧ s ∉ P.support) := by
  classical
  let V' : Set V := ({s} : Set V)ᶜ
  let G' := B.induce V'
  have hG'_conn : G'.Connected := by
    have hpre := (isVertexConnected_iff.mp h2).2 (s := {s}) (by simp)
    have : Nonempty V' := ⟨⟨u, by simp [V', hsu.symm]⟩⟩
    exact Connected.mk hpre
  have hG'_deg : ∀ x : V', d - 1 ≤ G'.degree x := by
    intro x
    have hdx := hdeg x.1
    rw [← card_neighborFinset_eq_degree] at hdx ⊢
    have hsub : (B.neighborFinset x.1).erase s ⊆
        (G'.neighborFinset x).image Subtype.val := by
      intro y hy
      obtain ⟨hys, hyN⟩ := Finset.mem_erase.mp hy
      have hyc : y ∈ V' := by simp [V', hys]
      exact Finset.mem_image.mpr
        ⟨⟨y, hyc⟩, (mem_neighborFinset G' x ⟨y, hyc⟩).mpr
          ((B.mem_neighborFinset x.1 y).mp hyN), rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    have her : (B.neighborFinset x.1).card - 1 ≤ ((B.neighborFinset x.1).erase s).card :=
      Finset.pred_card_le_card_erase
    omega
  have hG'_card3 : 3 ≤ Fintype.card V' := by
    have h1 := hG'_deg ⟨u, by simp [V', hsu.symm]⟩
    have h2' := G'.degree_lt_card_verts ⟨u, by simp [V', hsu.symm]⟩
    omega
  -- Extract an end-block `(E', cE')` of `G' = B - {s}`!
  obtain ⟨E', cE', hcE'_E', hE'_card2, hE'_closed, hE'_type⟩ :=
    exists_end_block_of_connected hG'_conn (by omega)
  let E : Finset V := E'.image Subtype.val
  have hE_card : E.card = E'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hcE_E : cE'.1 ∈ E := Finset.mem_image.mpr ⟨cE', hcE'_E', rfl⟩
  have hs_notE : s ∉ E := fun hsE ↦ by
    rcases Finset.mem_image.mp hsE with ⟨y, _, hy⟩
    exact y.2 (by simpa [V'] using hy)
  have hE_closed : ∀ x ∈ E, x ≠ cE'.1 → ∀ y : V, y ≠ s → B.Adj x y → y ∈ E := by
    intro x hx hxne y hys hxy
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    have hy' : (⟨y, by simp [V', hys]⟩ : V') ∈ E' :=
      hE'_closed x' hx' (fun h ↦ hxne (congrArg Subtype.val h)) ⟨y, by simp [V', hys]⟩ hxy
    exact Finset.mem_image.mpr ⟨⟨y, by simp [V', hys]⟩, hy', rfl⟩
  have hE_iso : (G'.induce (E' : Set V')) ≃g (B.induce (E : Set V)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hy ↦ hs_notE (hy ▸ y.2)⟩, by
        rcases Finset.mem_image.mp y.2 with ⟨z, hz, hzeq⟩
        exact (Subtype.ext hzeq : z = ⟨y.1, fun hy ↦ hs_notE (hy ▸ y.2)⟩) ▸ hz⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_rel_iff' := Iff.rfl }
  have hE_deg : ∀ x : (E : Set V), x.1 ≠ cE'.1 → d - 1 ≤ (B.induce (E : Set V)).degree x := by
    intro x hxne
    have hdx := hG'_deg ⟨x.1, fun h ↦ hs_notE (h ▸ x.2)⟩
    rw [← card_neighborFinset_eq_degree] at hdx ⊢
    have hsub : (G'.neighborFinset ⟨x.1, fun h ↦ hs_notE (h ▸ x.2)⟩).image Subtype.val ⊆
        ((B.induce (E : Set V)).neighborFinset x).image Subtype.val := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      have hadj : B.Adj x.1 y'.1 := (mem_neighborFinset G' _ y').mp hy'
      have hyne : y'.1 ≠ s := fun h ↦ y'.2 (by simpa [V'] using h)
      have hyE : y'.1 ∈ E := hE_closed x.1 x.2 hxne y'.1 hyne hadj
      exact Finset.mem_image.mpr
        ⟨⟨y'.1, hyE⟩, (mem_neighborFinset _ x ⟨y'.1, hyE⟩).mpr hadj, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective] at hle
    exact hdx.trans hle
  -- `E` cannot have size `2` (since every vertex of `E \ {cE'}` has `deg_E ≥ d - 1 ≥ 2`),
  -- so `B[E]` is `2`-connected!
  have hE_2conn : (B.induce (E : Set V)).IsVertexConnected 2 := by
    rcases hE'_type with ⟨hE'2, u', hu'E', hu'ne, _⟩ | h2E'
    · exfalso
      have hu'E : u'.1 ∈ E := Finset.mem_image.mpr ⟨u', hu'E', rfl⟩
      have h1 := hE_deg ⟨u'.1, hu'E⟩ (fun h ↦ hu'ne (Subtype.ext h))
      have h2' := (B.induce (E : Set V)).degree_lt_card_verts ⟨u'.1, hu'E⟩
      have hcard : Fintype.card (E : Set V) = E.card := by simp
      rw [hcard, hE_card, hE'2] at h2'; omega
    · exact hE_iso.symm.isVertexConnected_iff.mp h2E'
  have hE_path : ∀ a ∈ E, ∀ b ∈ E, a ≠ b →
      ∃ Qp : B.Walk a b, Qp.IsPath ∧ d - 1 ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ E := by
    intro a ha b hb hab
    obtain ⟨Qp, hQp, hQlen⟩ := exists_isPath_length_ge_of_isVertexConnected_two_except_one
      hE_2conn ⟨cE'.1, hcE_E⟩ (d := d - 1) (by omega)
      (fun x hx ↦ hE_deg x (fun h ↦ hx (Subtype.ext h)))
      (show (⟨a, ha⟩ : (E : Set V)) ≠ ⟨b, hb⟩ from fun h ↦ hab (congrArg Subtype.val h))
    let Qp' : B.Walk a b := Qp.map (Embedding.induce (E : Set V)).toHom
    have hlen_eq : Qp'.length = Qp.length := Walk.length_map _ Qp
    refine ⟨Qp', hQp.map Subtype.val_injective, hlen_eq.symm ▸ hQlen, fun z hz ↦ ?_⟩
    obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger hz; exact hy ▸ y.2
  -- Helper: from any `a ∈ E \ {cE'}` to any `b ∉ E` (`b ≠ s`), there is a path in `B - {s}` of
  -- length `≥ d - 1`.
  have hex_E_to_out : ∀ a ∈ E, a ≠ cE'.1 → ∀ b : V, b ∉ E → b ≠ s →
      ∃ P : B.Walk a b, P.IsPath ∧ d - 1 ≤ P.length ∧ s ∉ P.support := by
    intro a ha hane b hbE hbs
    obtain ⟨p_raw⟩ := hG'_conn ⟨cE'.1, cE'.2⟩ ⟨b, by simp [V', hbs]⟩
    let p : B.Walk cE'.1 b := p_raw.toPath.1.map (Embedding.induce ({s} : Set V)ᶜ).toHom
    have hp_path : p.IsPath := p_raw.toPath.2.map Subtype.val_injective
    have hp_nos : s ∉ p.support := fun h ↦ by
      obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger h; exact y.2 (by simpa using hy)
    have hex_E : ∃ z ∈ p.reverse.support, z ∈ E :=
      ⟨cE'.1, by rw [Walk.support_reverse, List.mem_reverse]; exact p.start_mem_support, hcE_E⟩
    obtain ⟨e_last, he_rev, he_E, he_first⟩ :=
      exists_first_mem_walk p.reverse (fun z ↦ z ∈ E) hex_E
    let tail : B.Walk e_last b := (p.reverse.takeUntil e_last he_rev).reverse
    have htail_path : tail.IsPath := (hp_path.reverse.takeUntil _).reverse
    have htail_nos : s ∉ tail.support := fun h ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at h
      have h' := Walk.support_takeUntil_subset_support _ _ h
      rw [Walk.support_reverse, List.mem_reverse] at h'
      exact hp_nos h'
    have htail_meetE : ∀ z ∈ tail.support, z ∈ E → z = e_last := fun z hz hzE ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact he_first z hz hzE
    have htail_pos : 1 ≤ tail.length := by
      by_contra h0; exact hbE (Walk.eq_of_length_eq_zero (p := tail) (by omega) ▸ he_E)
    obtain ⟨u1, heu1, t1, ht1_def⟩ := walk_cons_of_pos tail htail_pos
    have hu1_supp : u1 ∈ tail.support := by
      rw [ht1_def, Walk.support_cons]; exact List.mem_cons_of_mem _ t1.start_mem_support
    have hu1_notE : u1 ∉ E := fun h ↦ heu1.ne (htail_meetE u1 hu1_supp h).symm
    have hu1_nes : u1 ≠ s := fun h ↦ htail_nos (h ▸ hu1_supp)
    have he_eq : e_last = cE'.1 := by
      by_contra hne; exact hu1_notE (hE_closed e_last he_E hne u1 hu1_nes heu1)
    subst e_last
    obtain ⟨Qp, hQp, hQlen, hQE⟩ := hE_path a ha cE'.1 hcE_E hane
    refine ⟨Qp.append tail, walk_append_isPath hQp htail_path fun z hzq hzt ↦
      htail_meetE z hzt (hQE z hzq), by rw [Walk.length_append]; omega, fun hs ↦ ?_⟩
    rw [Walk.support_append, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact hs_notE (hQE s h1)
    · exact htail_nos (List.mem_of_mem_tail h2)
  -- Case split on whether `u` or `v` lies in `E \ {cE'}`!
  by_cases huE : u ∈ E ∧ u ≠ cE'.1
  · by_cases hvE : v ∈ E
    · obtain ⟨Qp, hQp, hQlen, hQE⟩ := hE_path u huE.1 v hvE huv
      exact Or.inr ⟨Qp, hQp, hQlen, fun hs ↦ hs_notE (hQE s hs)⟩
    · exact Or.inr (hex_E_to_out u huE.1 huE.2 v hvE hsv.symm)
  · by_cases hvE : v ∈ E ∧ v ≠ cE'.1
    · by_cases huE' : u ∈ E
      · obtain ⟨Qp, hQp, hQlen, hQE⟩ := hE_path u huE' v hvE.1 huv
        exact Or.inr ⟨Qp, hQp, hQlen, fun hs ↦ hs_notE (hQE s hs)⟩
      · obtain ⟨P, hP, hPlen, hPnos⟩ := hex_E_to_out v hvE.1 hvE.2 u huE' hsu.symm
        exact Or.inr ⟨P.reverse, hP.reverse, by simpa using hPlen,
          fun hs ↦ hPnos (by rwa [Walk.support_reverse, List.mem_reverse] at hs)⟩
    · -- Neither `u` nor `v` lies in `E \ {cE'}`: build a `(u, v)`-path of length `≥ d + 1`!
      left
      -- `E \ {cE'}` must contain a neighbor `wE` of `s` (by `2`-connectivity of `B`).
      have hEer_ne : (E.erase cE'.1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := Finset.card_erase_of_mem hcE_E
        rw [hemp, Finset.card_empty] at hc; omega
      obtain ⟨w0, hw0_er⟩ := hEer_ne
      obtain ⟨hw0_ne, hw0_E⟩ := Finset.mem_erase.mp hw0_er
      have hs_ne_cE : s ≠ cE'.1 := fun h ↦ hs_notE (h ▸ hcE_E)
      obtain ⟨pw_raw⟩ := (isVertexConnected_iff.mp h2).2 (s := {cE'.1}) (by simp)
        ⟨w0, by simp [hw0_ne]⟩ ⟨s, by simp [hs_ne_cE]⟩
      let pw : B.Walk w0 s := pw_raw.toPath.1.map (Embedding.induce ({cE'.1} : Set V)ᶜ).toHom
      have hpw_path : pw.IsPath := pw_raw.toPath.2.map Subtype.val_injective
      have hpw_nocE : cE'.1 ∉ pw.support := fun h ↦ by
        obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger h; exact y.2 (by simpa using hy)
      have hex_Epw : ∃ z ∈ pw.reverse.support, z ∈ E :=
        ⟨w0, by rw [Walk.support_reverse, List.mem_reverse]; exact pw.start_mem_support, hw0_E⟩
      obtain ⟨wE, hwE_rev, hwE_E, hwE_first⟩ :=
        exists_first_mem_walk pw.reverse (fun z ↦ z ∈ E) hex_Epw
      let pws : B.Walk wE s := (pw.reverse.takeUntil wE hwE_rev).reverse
      have hpws_pos : 1 ≤ pws.length := by
        by_contra h0; exact hs_notE (Walk.eq_of_length_eq_zero (p := pws) (by omega) ▸ hwE_E)
      obtain ⟨y1, hwy1, pws_t, hpws_def⟩ := walk_cons_of_pos pws hpws_pos
      have hy1_supp : y1 ∈ pws.support := by
        rw [hpws_def, Walk.support_cons]; exact List.mem_cons_of_mem _ pws_t.start_mem_support
      have hy1_notE : y1 ∉ E := fun h ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hy1_supp
        exact hwy1.ne (hwE_first y1 hy1_supp h).symm
      have hwE_ne_cE : wE ≠ cE'.1 := fun h ↦ hpw_nocE (by
        rw [Walk.support_reverse, List.mem_reverse] at hwE_rev; exact h ▸ hwE_rev)
      have hy1_eq_s : y1 = s := by
        by_contra hnes; exact hy1_notE (hE_closed wE hwE_E hwE_ne_cE y1 hnes hwy1)
      have hadj_swE : B.Adj s wE := (hy1_eq_s ▸ hwy1).symm
      -- `2` vertex-disjoint paths in `B` from `{u, v}` to `{s, cE'.1}`.
      let Aset : Finset V := {u, v}
      let Bset : Finset V := {s, cE'.1}
      obtain ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ := exists_two_disjoint_paths_between_sets h2
        (by rw [Finset.card_pair huv]) (by rw [Finset.card_pair hs_ne_cE])
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      -- Trim `P i` to `.nil` whenever `a i ∈ Bset`, so `P' i` meets `Bset` ONLY at `b' i`.
      let b' : Fin 2 → V := fun i ↦ if a i ∈ Bset then a i else b i
      let P' : ∀ i : Fin 2, B.Walk (a i) (b' i) := fun i ↦
        if h : a i ∈ Bset then Walk.copy .nil rfl (by simp [b', h])
        else Walk.copy (P i) rfl (by simp [b', h])
      have hP'_sub : ∀ (i : Fin 2) (z : V), z ∈ (P' i).support → z ∈ (P i).support :=
        fun i z hz ↦ by
        by_cases h : a i ∈ Bset
        · dsimp only [P'] at hz
          rw [dite_eq_left h, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ (P i).start_mem_support
        · dsimp only [P'] at hz; rwa [dite_eq_right h, Walk.support_copy] at hz
      have hP'_path : ∀ i : Fin 2, (P' i).IsPath := fun i ↦ by
        by_cases h : a i ∈ Bset
        · dsimp only [P']; rw [dite_eq_left h, Walk.isPath_def, Walk.support_copy]
          exact Walk.IsPath.nil.support_nodup
        · dsimp only [P']; rw [dite_eq_right h, Walk.isPath_def, Walk.support_copy]
          exact (hP i).support_nodup
      have hP'_meet_B : ∀ (i : Fin 2) (z : V), z ∈ (P' i).support → z ∈ Bset → z = b' i :=
        fun i z hz hzB ↦ by
        by_cases h : a i ∈ Bset
        · dsimp only [P'] at hz
          rw [dite_eq_left h, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
          simp [b', h, hz]
        · dsimp only [P'] at hz; rw [dite_eq_right h, Walk.support_copy] at hz
          have hza : z ≠ a i := fun heq ↦ h (heq ▸ hzB)
          have hzb : z = b i := by
            by_contra hne; exact (hint i z hz hza hne).2 hzB
          simp [b', h, hzb]
      -- Neither `P' 0` nor `P' 1` can enter `E \ {cE'}` (since `a i ∉ E \ {cE'}` and `P' i`
      -- meets `{s, cE'}` only at its endpoint `b' i`).
      have hP'_noEint : ∀ (i : Fin 2) (z : V), z ∈ (P' i).support → z ∈ E → z = cE'.1 := by
        intro i
        have hai_notEint : a i ∉ E ∨ a i = cE'.1 := by
          have hai := ha i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hai
          rcases hai with h | h <;> rw [h]
          · exact not_and_or.mp huE |> fun o ↦ o.imp id not_not.mp
          · exact not_and_or.mp hvE |> fun o ↦ o.imp id not_not.mp
        have haux : ∀ {x y : V} (q : B.Walk x y), (x ∉ E ∨ x = cE'.1) →
            (∀ z ∈ q.support, z ∈ Bset → z = y) → q.IsPath →
            ∀ z ∈ q.support, z ∈ E → z = cE'.1 := by
          intro x y q
          induction q with
          | nil =>
            intro hx _ _ z hz hzE
            rw [Walk.support_nil, List.mem_singleton] at hz
            rcases hx with hx1 | hx2
            · exact (hx1 (hz ▸ hzE)).elim
            · exact hz.trans hx2
          | @cons x1 x2 y h12 rest ih =>
            intro hx hmeet hqp z hz hzE
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · rcases hx with hx1 | hx2
              · exact (hx1 hzE).elim
              · exact hx2
            · by_cases hx1B : x1 ∈ Bset
              · have hxy : x1 = y := hmeet x1 (Walk.start_mem_support _) hx1B
                subst hxy
                have hnd := hqp.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact (hnd.1 rest.end_mem_support).elim
              · have hx1_notE : x1 ∉ E := by
                  rcases hx with h1 | h2
                  · exact h1
                  · exact (hx1B (by simp [Bset, h2])).elim
                have hx2_ok : x2 ∉ E ∨ x2 = cE'.1 := by
                  by_cases hx2E : x2 ∈ E
                  · by_cases hx2c : x2 = cE'.1
                    · exact Or.inr hx2c
                    · exfalso
                      have hx1s : x1 ≠ s := fun h ↦ hx1B (by simp [Bset, h])
                      exact hx1_notE (hE_closed x2 hx2E hx2c x1 hx1s h12.symm)
                  · exact Or.inl hx2E
                exact ih hx2_ok
                  (fun w hw hwB ↦ hmeet w
                    (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw) hwB)
                  hqp.of_cons z hz' hzE
        exact haux (P' i) hai_notEint (hP'_meet_B i) (hP'_path i)
      -- Stitch the two disjoint paths with `(s — wE) ++ Qp` (`Qp : wE → cE'` in `E`, len `≥ d-1`).
      obtain ⟨Qp, hQp, hQlen, hQE⟩ := hE_path wE hwE_E cE'.1 hcE_E hwE_ne_cE
      let Qs : B.Walk s cE'.1 := Walk.cons hadj_swE Qp
      have hQs_path : Qs.IsPath := Walk.IsPath.cons hQp fun hs ↦ hs_notE (hQE s hs)
      have hQs_len : d ≤ Qs.length := by rw [Walk.length_cons]; omega
      have hQs_int : ∀ z ∈ Qs.support, z = s ∨ z ∈ E := fun z hz ↦ by
        rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.imp id (hQE z)
      have hb'_mem : ∀ i : Fin 2, b' i ∈ Bset := fun i ↦ by
        by_cases h : a i ∈ Bset
        · simp only [b', ite_eq_left h]; exact h
        · simp only [b', ite_eq_right h]; exact hb i
      have ha01 : a 0 ≠ a 1 := fun h ↦ by
        have h1 : a 0 ∈ (P 1).support := by rw [h]; exact (P 1).start_mem_support
        exact List.disjoint_left.mp (hdisj h01) (P 0).start_mem_support h1
      have hb'01 : b' 0 ≠ b' 1 := fun h ↦ by
        have h1 : b' 0 ∈ (P 1).support := by rw [h]; exact hP'_sub 1 (b' 1) (P' 1).end_mem_support
        exact List.disjoint_left.mp (hdisj h01) (hP'_sub 0 (b' 0) (P' 0).end_mem_support) h1
      have hdisj' : (P' 0).support.Disjoint (P' 1).support :=
        List.disjoint_left.mpr fun z hz0 hz1 ↦
          List.disjoint_left.mp (hdisj h01) (hP'_sub 0 z hz0) (hP'_sub 1 z hz1)
      have hP's_pos : ∀ i : Fin 2, b' i = s → 1 ≤ (P' i).length := fun i hbi ↦ by
        by_contra h0
        have heq : a i = s := (Walk.eq_of_length_eq_zero (p := P' i) (by omega)).trans hbi
        have hai := ha i; simp only [Finset.mem_insert, Finset.mem_singleton] at hai
        rcases hai with h | h <;> rw [h] at heq
        · exact hsu heq.symm
        · exact hsv heq.symm
      -- Build the `(a 0, a 1)`-path of length `≥ d + 1` via `P' 0 ++ Qs ++ (P' 1).reverse`.
      have hex_a01 : ∃ R : B.Walk (a 0) (a 1), R.IsPath ∧ d + 1 ≤ R.length := by
        have hb0 := hb'_mem 0; have hb1 := hb'_mem 1
        simp only [Bset, Finset.mem_insert, Finset.mem_singleton] at hb0 hb1
        rcases hb0 with hb0s | hb0c <;> rcases hb1 with hb1s | hb1c
        · exact (hb'01 (hb0s.trans hb1s.symm)).elim
        · let R0 : B.Walk (a 0) s := (P' 0).copy rfl hb0s
          let R1 : B.Walk (a 1) cE'.1 := (P' 1).copy rfl hb1c
          let W1 : B.Walk (a 0) cE'.1 := R0.append Qs
          have hW1_p : W1.IsPath := walk_append_isPath (by simpa [R0] using hP'_path 0) hQs_path
            fun z hz0 hzq ↦ by
              rw [Walk.support_copy] at hz0
              rcases hQs_int z hzq with hzs | hzE
              · exact hzs
              · have hzc : z = cE'.1 := hP'_noEint 0 z hz0 hzE
                have hzb : z = b' 0 := hP'_meet_B 0 z hz0 (by simp [Bset, hzc])
                exact (hs_ne_cE (hb0s.symm.trans (hzb.symm.trans hzc))).elim
          refine ⟨W1.append R1.reverse, walk_append_isPath hW1_p
            (by simpa [R1] using (hP'_path 1).reverse) fun z hzw hz1 ↦ ?_, ?_⟩
          · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz1
            rw [Walk.support_append, List.mem_append] at hzw
            rcases hzw with hz0 | hzq
            · rw [Walk.support_copy] at hz0
              exact (List.disjoint_left.mp hdisj' hz0 hz1).elim
            · rcases hQs_int z (List.mem_of_mem_tail hzq) with hzs | hzE
              · have hzb : z = b' 1 := hP'_meet_B 1 z hz1 (by simp [Bset, hzs])
                exact (hs_ne_cE (hzs.symm.trans (hzb.trans hb1c))).elim
              · exact hP'_noEint 1 z hz1 hzE
          · have hpos0 := hP's_pos 0 hb0s
            rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
            simp only [R0, Walk.length_copy] at *; omega
        · let R0 : B.Walk (a 0) cE'.1 := (P' 0).copy rfl hb0c
          let R1 : B.Walk (a 1) s := (P' 1).copy rfl hb1s
          let W1 : B.Walk (a 0) s := R0.append Qs.reverse
          have hW1_p : W1.IsPath := walk_append_isPath (by simpa [R0] using hP'_path 0)
            hQs_path.reverse fun z hz0 hzq ↦ by
              rw [Walk.support_copy] at hz0
              rw [Walk.support_reverse, List.mem_reverse] at hzq
              rcases hQs_int z hzq with hzs | hzE
              · have hzb : z = b' 0 := hP'_meet_B 0 z hz0 (by simp [Bset, hzs])
                exact (hs_ne_cE (hzs.symm.trans (hzb.trans hb0c))).elim
              · exact hP'_noEint 0 z hz0 hzE
          refine ⟨W1.append R1.reverse, walk_append_isPath hW1_p
            (by simpa [R1] using (hP'_path 1).reverse) fun z hzw hz1 ↦ ?_, ?_⟩
          · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz1
            rw [Walk.support_append, List.mem_append] at hzw
            rcases hzw with hz0 | hzq
            · rw [Walk.support_copy] at hz0
              exact (List.disjoint_left.mp hdisj' hz0 hz1).elim
            · have hzq' : z ∈ Qs.support := by
                have := List.mem_of_mem_tail hzq
                rwa [Walk.support_reverse, List.mem_reverse] at this
              rcases hQs_int z hzq' with hzs | hzE
              · exact hzs
              · have hzc : z = cE'.1 := hP'_noEint 1 z hz1 hzE
                have hzb : z = b' 1 := hP'_meet_B 1 z hz1 (by simp [Bset, hzc])
                exact (hs_ne_cE (hb1s.symm.trans (hzb.symm.trans hzc))).elim
          · have hpos1 := hP's_pos 1 hb1s
            rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_reverse]
            simp only [R1, Walk.length_copy] at *; omega
        · exact (hb'01 (hb0c.trans hb1c.symm)).elim
      obtain ⟨R, hR, hRlen⟩ := hex_a01
      have ha0 := ha 0; have ha1 := ha 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha0 ha1
      rcases ha0 with h0u | h0v <;> rcases ha1 with h1u | h1v
      · exact (ha01 (h0u.trans h1u.symm)).elim
      · exact ⟨R.copy h0u h1v, by simpa using hR, by simpa using hRlen⟩
      · exact ⟨R.reverse.copy h1u h0v, by simpa using hR.reverse, by simpa using hRlen⟩
      · exact (ha01 (h0v.trans h1v.symm)).elim

/-- **Second end-block avoiding a proper end-block**: if `G` is a finite connected simple graph and
`(S₁, c₁)` is a proper end-block (`c₁ ∈ S₁`, `∃ w ∉ S₁`, and every `x ∈ S₁ \ {c₁}` has all its
neighbors in `S₁`), then `G` contains a second end-block `(S₂, c₂)` whose non-cut vertices lie
entirely outside `S₁` (`∀ x ∈ S₂, x ≠ c₂ → x ∉ S₁`). -/
theorem exists_second_end_block_of_proper [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {S₁ : Finset V} {c₁ : V} (hc₁ : c₁ ∈ S₁)
    (hS₁_closed : ∀ x ∈ S₁, x ≠ c₁ → ∀ y : V, G.Adj x y → y ∈ S₁)
    {w₀ : V} (hw₀ : w₀ ∉ S₁) :
    ∃ (S₂ : Finset V) (c₂ : V), c₂ ∈ S₂ ∧ 2 ≤ S₂.card ∧
      (∀ x ∈ S₂, x ≠ c₂ → x ∉ S₁) ∧
      (∀ x ∈ S₂, x ≠ c₂ → ∀ y : V, G.Adj x y → y ∈ S₂) ∧
      ((S₂.card = 2 ∧ ∃ u ∈ S₂, u ≠ c₂ ∧ G.Adj c₂ u) ∨
        (G.induce (S₂ : Set V)).IsVertexConnected 2) := by
  classical
  let _ := Fintype.ofFinite V
  have hw₀_ne : w₀ ≠ c₁ := fun h ↦ hw₀ (h ▸ hc₁)
  -- `CutComps` consists of nonempty connected subsets `K` disjoint from `S₁` separated by a single
  -- cut-vertex `c ∉ K`.
  let CutComps : Finset (Finset V) := Finset.univ.filter fun K : Finset V ↦
    ∃ c : V, K.Nonempty ∧ c ∉ K ∧ (∀ x ∈ K, x ∉ S₁) ∧ (G.induce (K : Set V)).Preconnected ∧
      ∀ x ∈ K, ∀ y : V, G.Adj x y → y = c ∨ y ∈ K
  have hCutComps_ne : CutComps.Nonempty := by
    let K₀ : Finset V := Finset.univ.filter fun x : V ↦
      ∃ hx : x ≠ c₁, (G.induce ({c₁}ᶜ : Set V)).Reachable ⟨w₀, hw₀_ne⟩ ⟨x, hx⟩
    have hK₀_out : ∀ x ∈ K₀, x ∉ S₁ := by
      intro x hx
      obtain ⟨hx_ne, hreach⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨p⟩ := hreach
      have hwalk : ∀ {a b : ({c₁}ᶜ : Set V)} (q : (G.induce ({c₁}ᶜ : Set V)).Walk a b),
          a.1 ∉ S₁ → b.1 ∉ S₁ := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a' b' _ hab _ ih =>
          intro ha
          exact ih fun hb ↦ ha (hS₁_closed b'.1 hb b'.2 a'.1 hab.symm)
      exact hwalk p hw₀
    refine ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_univ K₀, c₁, ?_, ?_, hK₀_out, ?_, ?_⟩⟩
    · exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_ne, Reachable.refl _⟩⟩
    · simp [K₀]
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hx_ne, hax⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hy_ne, hay⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := hax.symm.trans hay
      refine ⟨(p.map (Embedding.induce (G := G) ({c₁}ᶜ : Set V)).toHom).induce (K₀ : Set V)
        fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_support_map_induce_menger hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hax.trans ⟨p.takeUntil w hw⟩⟩
    · intro x hx y hxy
      by_cases hyc : y = c₁
      · exact Or.inl hyc
      · right
        obtain ⟨hx_ne, hax⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, ?_⟩
        exact hax.trans
          ⟨Walk.cons (show (G.induce ({c₁}ᶜ : Set V)).Adj ⟨x, hx_ne⟩ ⟨y, hyc⟩ from hxy) .nil⟩
  obtain ⟨K, hK_mem, hK_min⟩ := Finset.exists_min_image CutComps Finset.card hCutComps_ne
  obtain ⟨c, hKne, hc_notK, hK_out, hK_conn, hK_closed⟩ := (Finset.mem_filter.mp hK_mem).2
  let S₂ : Finset V := insert c K
  have hcS : c ∈ S₂ := Finset.mem_insert_self c K
  have hS_card : S₂.card = K.card + 1 := Finset.card_insert_of_notMem hc_notK
  have hS_ge2 : 2 ≤ S₂.card := by have := Finset.card_pos.mpr hKne; omega
  have hS_out : ∀ x ∈ S₂, x ≠ c → x ∉ S₁ := fun x hx hxc ↦
    hK_out x ((Finset.mem_insert.mp hx).resolve_left hxc)
  have hS_closed : ∀ x ∈ S₂, x ≠ c → ∀ y : V, G.Adj x y → y ∈ S₂ := by
    intro x hx hxc y hxy
    have hxK : x ∈ K := (Finset.mem_insert.mp hx).resolve_left hxc
    rcases hK_closed x hxK y hxy with rfl | hyK
    · exact hcS
    · exact Finset.mem_insert_of_mem hyK
  have hc_nbr : ∃ w ∈ K, G.Adj c w := by
    obtain ⟨u0, hu0⟩ := hKne
    obtain ⟨p⟩ := hconn u0 c
    have hstep : ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∉ K → ∃ w ∈ K, G.Adj w c := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a' x' _ hadj _ ih =>
        intro ha hb
        by_cases hxK : x' ∈ K
        · exact ih hxK hb
        · rcases hK_closed a' ha x' hadj with rfl | hxK'
          · exact ⟨a', ha, hadj⟩
          · exact (hxK hxK').elim
    obtain ⟨w, hwK, hwc⟩ := hstep p hu0 hc_notK
    exact ⟨w, hwK, hwc.symm⟩
  by_cases hK1 : K.card = 1
  · obtain ⟨w, hwK, hcw⟩ := hc_nbr
    exact ⟨S₂, c, hcS, hS_ge2, hS_out, hS_closed, Or.inl ⟨by omega, w, Finset.mem_insert_of_mem hwK,
      fun h ↦ hc_notK (h ▸ hwK), hcw⟩⟩
  · have hK_ge2 : 2 ≤ K.card := by have := Finset.card_pos.mpr hKne; omega
    refine ⟨S₂, c, hcS, hS_ge2, hS_out, hS_closed, Or.inr ?_⟩
    rw [isVertexConnected_iff]
    have hS_conn : (G.induce (S₂ : Set V)).Preconnected := by
      obtain ⟨w, hwK, hcw⟩ := hc_nbr
      have hreach_w : ∀ x : S₂,
          (G.induce (S₂ : Set V)).Reachable ⟨w, Finset.mem_insert_of_mem hwK⟩ x := by
        intro ⟨x, hx⟩
        by_cases hxc : x = c
        · subst hxc
          exact ⟨Walk.cons (show (G.induce (S₂ : Set V)).Adj
            ⟨w, Finset.mem_insert_of_mem hwK⟩ ⟨x, hx⟩ from hcw.symm) .nil⟩
        · have hxK : x ∈ K := (Finset.mem_insert.mp hx).resolve_left hxc
          obtain ⟨p⟩ := hK_conn ⟨w, hwK⟩ ⟨x, hxK⟩
          refine ⟨(p.map (Embedding.induce (G := G) (K : Set V)).toHom).induce (S₂ : Set V)
            fun z hz ↦ ?_⟩
          obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz
          exact Finset.mem_insert_of_mem y.2
      exact fun x y ↦ (hreach_w x).symm.trans (hreach_w y)
    refine ⟨by rw [ENat.card_eq_coe_fintype_card]; norm_cast; simp; omega, fun s hs ↦ ?_⟩
    by_cases hs_emp : s = ∅
    · subst hs_emp
      intro ⟨u, _⟩ ⟨v, _⟩
      obtain ⟨p⟩ := hS_conn u v
      exact ⟨p.induce _ fun _ _ ↦ by simp⟩
    · obtain ⟨c', hc's⟩ := Set.nonempty_iff_ne_empty.mpr hs_emp
      have hs_eq : s = {c'} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hc's⟩
        by_contra hne
        have hle : ({c', x} : Set S₂).encard ≤ s.encard :=
          Set.encard_le_encard (Set.pair_subset hc's hx)
        rw [Set.encard_pair (Ne.symm hne)] at hle
        exact not_lt_of_ge hle hs
      subst hs_eq
      by_cases hc'eq : c'.1 = c
      · intro ⟨⟨x, hxS⟩, hxc'⟩ ⟨⟨y, hyS⟩, hyc'⟩
        have hxK : x ∈ K :=
          (Finset.mem_insert.mp hxS).resolve_left fun h ↦ hxc' (Subtype.ext (h.trans hc'eq.symm))
        have hyK : y ∈ K :=
          (Finset.mem_insert.mp hyS).resolve_left fun h ↦ hyc' (Subtype.ext (h.trans hc'eq.symm))
        obtain ⟨p⟩ := hK_conn ⟨x, hxK⟩ ⟨y, hyK⟩
        let q : G.Walk x y := p.map (Embedding.induce (G := G) (K : Set V)).toHom
        have hq_in : ∀ z ∈ q.support, z ∈ K := fun z hz ↦ by
          obtain ⟨w, _, rfl⟩ := mem_support_map_induce_menger hz; exact w.2
        let q1 : (G.induce (S₂ : Set V)).Walk ⟨x, hxS⟩ ⟨y, hyS⟩ :=
          q.induce (S₂ : Set V) fun z hz ↦ Finset.mem_insert_of_mem (hq_in z hz)
        refine ⟨q1.induce _ fun z hz heq ↦ ?_⟩
        have hzK : z.1 ∈ K := by
          have hm : q1.map (Embedding.induce (G := G) (S₂ : Set V)).toHom = q :=
            Walk.map_induce (s := (S₂ : Set V)) q
              (fun z hz ↦ Finset.mem_insert_of_mem (b := c) (hq_in z hz))
          have hmem : z.1 ∈ (q1.map (Embedding.induce (G := G) (S₂ : Set V)).toHom).support := by
            rw [Walk.support_map]; exact List.mem_map.mpr ⟨z, hz, rfl⟩
          rw [hm] at hmem; exact hq_in z.1 hmem
        exact hc_notK (((congrArg Subtype.val heq).trans hc'eq) ▸ hzK)
      · by_contra hdisc
        have hc'K : c'.1 ∈ K := (Finset.mem_insert.mp c'.2).resolve_left hc'eq
        let c_in : ({c'}ᶜ : Set S₂) := ⟨⟨c, hcS⟩, fun h ↦ hc'eq (congrArg Subtype.val h).symm⟩
        have hex_unreach : ∃ a : ({c'}ᶜ : Set S₂),
            ¬ ((G.induce (S₂ : Set V)).induce ({c'}ᶜ : Set S₂)).Reachable c_in a := by
          by_contra hall; push Not at hall
          exact hdisc fun x y ↦ (hall x).symm.trans (hall y)
        rcases hex_unreach with ⟨a, ha_unreach⟩
        let K' : Finset V := Finset.univ.filter fun x : V ↦
          ∃ (hxS : x ∈ S₂) (hxne : (⟨x, hxS⟩ : S₂) ≠ c'),
            ((G.induce (S₂ : Set V)).induce ({c'}ᶜ : Set S₂)).Reachable a ⟨⟨x, hxS⟩, hxne⟩
        have hK'_ne : K'.Nonempty :=
          ⟨a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.2, a.2, Reachable.refl a⟩⟩
        have hc'_notK' : c'.1 ∉ K' := fun h ↦ by
          obtain ⟨_, hxne, _⟩ := (Finset.mem_filter.mp h).2; exact hxne (Subtype.ext rfl)
        have hc_notK' : c ∉ K' := fun h ↦ by
          obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp h).2; exact ha_unreach hreach.symm
        have hK'_sub : K' ⊆ K.erase c'.1 := fun x hx ↦ by
          obtain ⟨hxS, _, _⟩ := (Finset.mem_filter.mp hx).2
          have hxc : x ≠ c := fun h ↦ hc_notK' (h ▸ hx)
          exact Finset.mem_erase.mpr ⟨fun h ↦ hc'_notK' (h ▸ hx),
            (Finset.mem_insert.mp hxS).resolve_left hxc⟩
        have hK'_lt : K'.card < K.card := by
          have h1 := Finset.card_le_card hK'_sub
          rw [Finset.card_erase_of_mem hc'K] at h1
          have := Finset.card_pos.mpr hKne; omega
        have hK'_mem : K' ∈ CutComps := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ K', c'.1, hK'_ne, hc'_notK',
            fun x hx ↦ hK_out x (Finset.mem_of_mem_erase (hK'_sub hx)), ?_, ?_⟩
          · intro ⟨x, hx⟩ ⟨y, hy⟩
            obtain ⟨hxS, hxne, hax⟩ := (Finset.mem_filter.mp hx).2
            obtain ⟨hyS, hyne, hay⟩ := (Finset.mem_filter.mp hy).2
            obtain ⟨p⟩ := hax.symm.trans hay
            let q1 := p.map (Embedding.induce (G := G.induce (S₂ : Set V)) ({c'}ᶜ : Set S₂)).toHom
            let q : G.Walk x y := q1.map (Embedding.induce (G := G) (S₂ : Set V)).toHom
            refine ⟨q.induce (K' : Set V) fun z hz ↦ ?_⟩
            obtain ⟨w1, hw1, rfl⟩ := mem_support_map_induce_menger hz
            obtain ⟨w, hw, rfl⟩ := mem_support_map_induce_menger hw1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1.2, w.2,
              hax.trans ⟨p.takeUntil w hw⟩⟩
          · intro x hx y hxy
            by_cases hyc' : y = c'.1
            · exact Or.inl hyc'
            · right
              have hxK : x ∈ K := Finset.mem_of_mem_erase (hK'_sub hx)
              have hyS : y ∈ S₂ := hS_closed x (Finset.mem_insert_of_mem hxK)
                (fun h ↦ hc_notK (h ▸ hxK)) y hxy
              obtain ⟨hxS, hxne, hax⟩ := (Finset.mem_filter.mp hx).2
              have hyne : (⟨y, hyS⟩ : S₂) ≠ c' := fun h ↦ hyc' (congrArg Subtype.val h)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hyne,
                hax.trans ⟨Walk.cons (show ((G.induce (S₂ : Set V)).induce ({c'}ᶜ : Set S₂)).Adj
                  ⟨⟨x, hxS⟩, hxne⟩ ⟨⟨y, hyS⟩, hyne⟩ from hxy) .nil⟩⟩
        have hle := hK_min K' hK'_mem
        omega

end PaperLib.SimpleGraph
