module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Threshold Menger Matching and Empty Reachable Exterior (`Q = ∅`)

This module generalizes `CycleBridge.exists_menger_matching_and_empty_Q` from degree threshold
`t - 1` to degree threshold `q` in the regime `4 ≤ q`, `q + 2 ≤ t ≤ 2 * q - 2`:

1. `card_add_card_add_hit_le_sub_two_mul`: a pure `ZMod t` cyclic arc-partitioning inequality
   combining `CycleGap.card_add_card_le_half_of_range_spacing` across all arcs between a nonempty
   `H ⊆ ZMod t` of `(d + 2)`-spaced hit vertices, yielding
   `2 * (N.card + Z.card + H.card) ≤ t - 2 * d`.
2. `exists_menger_matching_and_empty_Q_of_threshold`: in a finite `2`-vertex-connected simple
   graph `B` with a longest simple cycle `D` of length `t` (`q + 2 ≤ t ≤ 2 * q - 2`, `4 ≤ q`),
   applying Menger's theorem in `B - U_D` between `W_D = {v ∈ D | deg_B(v) ≥ q + 1}` and
   `U_out = {v ∉ D | deg_B(v) ≤ q}` yields `k` disjoint paths and a `k`-separator `R` with empty
   reachable exterior `Q = ∅`, so every `w ∈ W_D \ R` has all its neighbors in `D ∪ (R \ W_D)`.
-/

public section

open Finset

namespace PaperLib.SimpleGraph


/-! ### 1. Cyclic `ZMod t` spacing inequality with a `(d + 2)`-spaced hit set `H` -/

section ZModHitSpacing

/-- **Cyclic arc-partitioning spacing bound**: let `t ≥ 4`, `d ≥ 1`, `2 * d + 4 ≤ t`, and let
`H, N, Z ⊆ ZMod t` with `H.Nonempty` satisfy:
- distinct elements of `H` have cyclic distance `≥ d + 2`,
- every `p ∈ N` and `h ∈ H` have cyclic distance `≥ d + 2`,
- every `q ∈ Z` and `h ∈ H` have cyclic distance `≥ d + 3`, and
- `N, Z` satisfy the 6 standard spacing exclusions (`+1` in `N`, `±1, ±2` between `N, Z`, `+3`
  in `Z`).
Then `2 * (N.card + Z.card + H.card) ≤ t - 2 * d`. -/
private theorem card_add_card_add_hit_core {t d : ℕ} [NeZero t]
    (hd : 1 ≤ d) (htd : 2 * d + 4 ≤ t) (H N Z : Finset (ZMod t))
    (hH_ne : H.Nonempty)
    (hHH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHN : ∀ h ∈ H, ∀ p ∈ N, d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHZ : ∀ h ∈ H, ∀ q ∈ Z, d + 3 ≤ (q - h).val ∧ d + 3 ≤ (h - q).val)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    2 * (N.card + Z.card + H.card) ≤ t - 2 * d ∧
    H.card * (d + 2) ≤ t ∧
    (2 ≤ d → (N.Nonempty ∨ Z.Nonempty) →
      2 * (N.card + Z.card) + 2 * d + 4 * H.card - 2 ≤ t) := by
  classical
  -- Helper: on any cyclic arc `(h1, h2)` of length `L = (h2 - h1).val` (or full circle `L = t`
  -- when `H = {h1}`), shifting elements with `0 < (x - h1).val < L` into `ℕ` gives the range bound.
  have hcast_add : ∀ (h0 : ZMod t) (n : ℕ), n < t →
      (h0 + (n : ZMod t) - h0).val = n := fun h0 n hn ↦ by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hn]
  have hshift_eq : ∀ (h0 x : ZMod t), h0 + ((x - h0).val : ZMod t) = x := fun h0 x ↦ by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hshift_add : ∀ (h0 x : ZMod t) (s : ℕ), (x - h0).val + s < t →
      ((x + (s : ZMod t)) - h0).val = (x - h0).val + s := fun h0 x s hlt ↦ by
    have heq : (x + (s : ZMod t)) - h0 = (x - h0) + (s : ZMod t) := by ring
    rw [heq, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hlt]
  -- Case 1: `H.card = 1`.
  by_cases hH1 : H.card = 1
  · obtain ⟨h0, hH_eq⟩ := Finset.card_eq_one.mp hH1
    have hh0 : h0 ∈ H := hH_eq ▸ Finset.mem_singleton_self h0
    let Nnat : Finset ℕ := N.image fun p ↦ (p - h0).val
    let Znat : Finset ℕ := Z.image fun q ↦ (q - h0).val
    have hN_card : Nnat.card = N.card :=
      Finset.card_image_of_injective N fun x y h ↦ by
        have := congrArg (fun n : ℕ ↦ h0 + (n : ZMod t)) h
        simpa [hshift_eq] using this
    have hZ_card : Znat.card = Z.card :=
      Finset.card_image_of_injective Z fun x y h ↦ by
        have := congrArg (fun n : ℕ ↦ h0 + (n : ZMod t)) h
        simpa [hshift_eq] using this
    have hneg_val : ∀ x : ZMod t, x ≠ h0 → (x - h0).val + (h0 - x).val = t := fun x hx ↦ by
      have hne0 : x - h0 ≠ 0 := sub_ne_zero.mpr hx
      have hlt : (x - h0).val < t := ZMod.val_lt _
      have hpos : 0 < (x - h0).val := Nat.pos_of_ne_zero fun h ↦ by
        have h0' := ZMod.natCast_zmod_val (x - h0)
        rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
      have hneg : h0 - x = -(x - h0) := by ring
      rw [hneg, ZMod.neg_val]; simp [hne0]; omega
    have hNsub : ∀ n ∈ Nnat, d + 2 ≤ n ∧ n ≤ t - (d + 2) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      have h1 := hHN h0 hh0 p hp
      have hne : p ≠ h0 := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at h1; omega
      have hsum := hneg_val p hne
      omega
    have hZsub : ∀ n ∈ Znat, d + 2 + 1 ≤ n ∧ n + 1 ≤ t - (d + 2) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
      have h1 := hHZ h0 hh0 q hq
      have hne : q ≠ h0 := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at h1; omega
      have hsum := hneg_val q hne
      omega
    have hrange := card_add_card_le_half_of_range_spacing (a := d + 2) (b := t - (d + 2))
      Nnat Znat hNsub hZsub
      (fun n hn hn1 ↦ by
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hn1 with ⟨p', hp', hpeq⟩
        have hlt : (p - h0).val + 1 < t := by have := (hNsub _ hn).2; omega
        have hp'eq : p' = p + 1 := by
          have := hshift_add h0 p 1 hlt
          rw [Nat.cast_one] at this
          have hval : (p' - h0).val = ((p + 1) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hNN p hp (hp'eq ▸ hp'))
      (fun n hn hn1 ↦ by
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hn1 with ⟨q, hq, hqeq⟩
        have hlt : (p - h0).val + 1 < t := by have := (hNsub _ hn).2; omega
        have hq'eq : q = p + 1 := by
          have := hshift_add h0 p 1 hlt
          rw [Nat.cast_one] at this
          have hval : (q - h0).val = ((p + 1) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hNZ1 p hp (hq'eq ▸ hq))
      (fun n hn hn2 ↦ by
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hn2 with ⟨q, hq, hqeq⟩
        have hlt : (p - h0).val + 2 < t := by have := (hNsub _ hn).2; omega
        have hq'eq : q = p + 2 := by
          have := hshift_add h0 p 2 hlt
          rw [Nat.cast_ofNat] at this
          have hval : (q - h0).val = ((p + 2) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hNZ2 p hp (hq'eq ▸ hq))
      (fun n hn hn1 ↦ by
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hn1 with ⟨p, hp, hpeq⟩
        have hlt : (q - h0).val + 1 < t := by have := (hZsub _ hn).2; omega
        have hp'eq : p = q + 1 := by
          have := hshift_add h0 q 1 hlt
          rw [Nat.cast_one] at this
          have hval : (p - h0).val = ((q + 1) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hZN1 q hq (hp'eq ▸ hp))
      (fun n hn hn2 ↦ by
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hn2 with ⟨p, hp, hpeq⟩
        have hlt : (q - h0).val + 2 < t := by have := (hZsub _ hn).2; omega
        have hp'eq : p = q + 2 := by
          have := hshift_add h0 q 2 hlt
          rw [Nat.cast_ofNat] at this
          have hval : (p - h0).val = ((q + 2) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hZN2 q hq (hp'eq ▸ hp))
      (fun n hn hn3 ↦ by
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hn3 with ⟨q', hq', hqeq⟩
        have hlt : (q - h0).val + 3 < t := by have := (hZsub _ hn).2; omega
        have hq'eq : q' = q + 3 := by
          have := hshift_add h0 q 3 hlt
          rw [Nat.cast_ofNat] at this
          have hval : (q' - h0).val = ((q + 3) - h0).val := by omega
          have := congrArg (fun k : ℕ ↦ h0 + (k : ZMod t)) hval
          simpa [hshift_eq] using this
        exact hZZ3 q hq (hq'eq ▸ hq'))
    rw [hN_card, hZ_card] at hrange
    exact ⟨by omega, by rw [hH1]; omega, fun _ _ ↦ by omega⟩
  -- Case 2: `2 ≤ H.card`. Sort `H` cyclically around `ZMod t` and sum the arc bounds.
  · have hH_ge2 : 2 ≤ H.card := by
      have := hH_ne.card_pos; omega
    let Hfin : Finset (Fin t) := H.image fun x ↦ ⟨x.val, ZMod.val_lt x⟩
    have hHfin_card : Hfin.card = H.card :=
      Finset.card_image_of_injective H fun _ _ h ↦ ZMod.val_injective t (congrArg Fin.val h)
    let hs : List (Fin t) := Hfin.sort (· ≤ ·)
    have hhs_len : hs.length = H.card := by rw [Finset.length_sort, hHfin_card]
    have hhs_sorted : hs.Pairwise (· < ·) :=
      ((Finset.pairwise_sort Hfin (· ≤ ·)).and (Finset.sort_nodup Hfin (· ≤ ·))).imp
        fun h ↦ lt_of_le_of_ne h.1 h.2
    have hhs_mem : ∀ x : Fin t, x ∈ hs ↔ x ∈ Hfin := fun _ ↦ Finset.mem_sort _
    let m := hs.length
    have hm2 : 2 ≤ m := by omega
    let idxH : Fin m → ZMod t := fun r ↦ ((hs[r.val]).val : ZMod t)
    have hidxH_val : ∀ r : Fin m, (idxH r).val = (hs[r.val]).val := fun r ↦
      ZMod.val_natCast_of_lt (hs[r.val]).isLt
    have hidxH_mem : ∀ r : Fin m, idxH r ∈ H := fun r ↦ by
      have hmem := (hhs_mem (hs[r.val])).mp (List.getElem_mem r.isLt)
      rcases Finset.mem_image.mp hmem with ⟨x, hxH, hxeq⟩
      have hxe : idxH r = x :=
        ZMod.val_injective t (by rw [hidxH_val r]; exact (congrArg Fin.val hxeq).symm)
      exact hxe ▸ hxH
    have hidxH_strict : StrictMono (fun r : Fin m ↦ (hs[r.val]).val) := fun a b hab ↦
      List.pairwise_iff_getElem.mp hhs_sorted a.val b.val a.isLt b.isLt hab
    let nxt : Fin m → Fin m := fun r ↦ ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hidxH_ne_nxt : ∀ r : Fin m, idxH r ≠ idxH (nxt r) := fun r heq ↦ by
      have hv := congrArg ZMod.val heq
      rw [hidxH_val r, hidxH_val (nxt r)] at hv
      have hr : r = nxt r := hidxH_strict.injective hv
      have hval : r.val = (r.val + 1) % m := congrArg Fin.val hr
      by_cases hlast : r.val + 1 = m
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    let L : Fin m → ℕ := fun r ↦ (idxH (nxt r) - idxH r).val
    have hL_ge : ∀ r : Fin m, d + 2 ≤ L r := fun r ↦
      hHH (idxH r) (hidxH_mem r) (idxH (nxt r)) (hidxH_mem (nxt r)) (hidxH_ne_nxt r)
    -- Compute each `L r` explicitly in terms of `(hs[r]).val` and show `∑ L r = t`.
    have hL_eq : ∀ r : Fin m, L r =
        if h : r.val + 1 < m then (hs[r.val + 1]).val - (hs[r.val]).val
        else (hs[0]'(by omega)).val + t - (hs[r.val]).val := by
      intro r
      have h1 : (idxH r + (L r : ZMod t)).val = (idxH (nxt r)).val := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have hL_lt : L r < t := ZMod.val_lt _
      rw [ZMod.val_add, hidxH_val r, hidxH_val (nxt r), ZMod.val_natCast_of_lt hL_lt] at h1
      by_cases hlt : r.val + 1 < m
      · rw [dite_eq_left hlt]
        have hnxt_eq : (nxt r).val = r.val + 1 := Nat.mod_eq_of_lt hlt
        have hltv : (hs[r.val]).val < (hs[r.val + 1]).val :=
          hidxH_strict (a := r) (b := ⟨r.val + 1, hlt⟩) (by change r.val < r.val + 1; omega)
        have h2 : (hs[(nxt r).val]).val = (hs[r.val + 1]).val := by simp [hnxt_eq]
        rw [h2] at h1
        have hi_lt := (hs[r.val]).isLt
        have hj_lt := (hs[r.val + 1]).isLt
        by_cases hsum : (hs[r.val]).val + L r < t
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have h' : (hs[r.val]).val + L r = ((hs[r.val]).val + L r - t) + t := by omega
          rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [dite_eq_right hlt]
        have hlast : r.val + 1 = m := by omega
        have hnxt0 : (nxt r).val = 0 := by simp [nxt, hlast]
        have h2 : (hs[(nxt r).val]).val = (hs[0]'(by omega)).val := by simp [hnxt0]
        rw [h2] at h1
        have h0_lt : (hs[0]'(by omega)).val < (hs[r.val]).val :=
          hidxH_strict (a := ⟨0, by omega⟩) (b := r) (by change 0 < r.val; omega)
        have hi_lt := (hs[r.val]).isLt
        by_cases hsum : (hs[r.val]).val + L r < t
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have h' : (hs[r.val]).val + L r = ((hs[r.val]).val + L r - t) + t := by omega
          rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hL_sum : ∑ r : Fin m, L r = t := by
      have htel : ∀ k : ℕ, (hk : k < m) →
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < k), L r =
            (hs[k]).val - (hs[0]'(by omega)).val := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hemp : Finset.univ.filter (fun r : Fin m ↦ r.val < 0) = ∅ := by
            ext r; simp
          rw [hemp, Finset.sum_empty, Nat.sub_self]
        | succ k ih =>
          intro hk
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ r.val < k + 1) =
              insert (⟨k, by omega⟩ : Fin m)
                (Finset.univ.filter (fun r : Fin m ↦ r.val < k)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_insert (by simp), ih (by omega), hL_eq ⟨k, by omega⟩]
          dsimp only
          rw [dite_eq_left hk]
          have h0k : (hs[0]'(by omega)).val ≤ (hs[k]'(by omega)).val :=
            hidxH_strict.monotone (a := ⟨0, by omega⟩) (b := ⟨k, by omega⟩) (by change 0 ≤ k; omega)
          have hkk1 : (hs[k]'(by omega)).val ≤ (hs[k + 1]).val :=
            hidxH_strict.monotone (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩)
              (by change k ≤ k + 1; omega)
          omega
      have hlast_eq : (Finset.univ : Finset (Fin m)) =
          insert (⟨m - 1, by omega⟩ : Fin m)
            (Finset.univ.filter (fun r : Fin m ↦ r.val < m - 1)) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]
        omega
      rw [hlast_eq, Finset.sum_insert (by simp), htel (m - 1) (by omega),
        hL_eq ⟨m - 1, by omega⟩]
      dsimp only
      rw [dite_eq_right (by omega)]
      have h0m : (hs[0]'(by omega)).val ≤ (hs[m - 1]'(by omega)).val :=
        hidxH_strict.monotone (a := ⟨0, by omega⟩) (b := ⟨m - 1, by omega⟩)
          (by change 0 ≤ m - 1; omega)
      have hmlt := (hs[m - 1]'(by omega)).isLt
      omega
    -- Partition `N` and `Z` across the `m` open arcs `(idxH r, idxH (nxt r))`.
    let N_arc (r : Fin m) : Finset (ZMod t) :=
      N.filter fun p ↦ 0 < (p - idxH r).val ∧ (p - idxH r).val < L r
    let Z_arc (r : Fin m) : Finset (ZMod t) :=
      Z.filter fun q ↦ 0 < (q - idxH r).val ∧ (q - idxH r).val < L r
    -- Every `x ∉ H` belongs to a unique open arc `A r`.
    have hex_arc : ∀ x : ZMod t, x ∉ H →
        ∃ r : Fin m, 0 < (x - idxH r).val ∧ (x - idxH r).val < L r := by
      intro x hxH
      have hnot_eq : ∀ r : Fin m, (hs[r.val]).val ≠ x.val := fun r h ↦
        hxH (by
          have : idxH r = x := ZMod.val_injective t (by rw [hidxH_val r]; exact h)
          exact this ▸ hidxH_mem r)
      by_cases hlt0 : x.val < (hs[0]'(by omega)).val
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        rw [hL_eq ⟨m - 1, by omega⟩]
        dsimp only
        rw [dite_eq_right (by omega)]
        have hsub : (x - idxH ⟨m - 1, by omega⟩).val = x.val + t - (hs[m - 1]'(by omega)).val := by
          have h1 : (idxH ⟨m - 1, by omega⟩ + ((x - idxH ⟨m - 1, by omega⟩).val : ZMod t)).val =
              x.val := by rw [hshift_eq]
          have hlt' := ZMod.val_lt (x - idxH ⟨m - 1, by omega⟩)
          rw [ZMod.val_add, hidxH_val, ZMod.val_natCast_of_lt hlt'] at h1
          have h0m : (hs[0]'(by omega)).val < (hs[m - 1]'(by omega)).val :=
            hidxH_strict (a := ⟨0, by omega⟩) (b := ⟨m - 1, by omega⟩) (by change 0 < m - 1; omega)
          have hmlt := (hs[m - 1]'(by omega)).isLt
          by_cases hsum : (hs[m - 1]'(by omega)).val + (x - idxH ⟨m - 1, by omega⟩).val < t
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have h' : (hs[m - 1]'(by omega)).val + (x - idxH ⟨m - 1, by omega⟩).val =
                ((hs[m - 1]'(by omega)).val + (x - idxH ⟨m - 1, by omega⟩).val - t) + t := by omega
            rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hmlt := (hs[m - 1]'(by omega)).isLt
        omega
      · let Sbelow : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (hs[r.val]).val < x.val
        have hSbelow_ne : Sbelow.Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hne0 : (hs[0]'(by omega)).val ≠ x.val := hnot_eq ⟨0, by omega⟩
            dsimp only; omega⟩⟩
        obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image Sbelow Fin.val hSbelow_ne
        have hrx : (hs[r.val]).val < x.val := (Finset.mem_filter.mp hr_mem).2
        have hsub : (x - idxH r).val = x.val - (hs[r.val]).val := by
          have h1 : (idxH r + ((x - idxH r).val : ZMod t)).val = x.val := by rw [hshift_eq]
          have hlt' := ZMod.val_lt (x - idxH r)
          rw [ZMod.val_add, hidxH_val, ZMod.val_natCast_of_lt hlt'] at h1
          have hxlt := ZMod.val_lt x
          by_cases hsum : (hs[r.val]).val + (x - idxH r).val < t
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have h' : (hs[r.val]).val + (x - idxH r).val =
                ((hs[r.val]).val + (x - idxH r).val - t) + t := by omega
            rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        refine ⟨r, by omega, ?_⟩
        rw [hL_eq r]
        by_cases hlt : r.val + 1 < m
        · rw [dite_eq_left hlt]
          have hge : x.val ≤ (hs[r.val + 1]).val := by
            by_contra hlt2
            have hle := hr_max ⟨r.val + 1, hlt⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            simp at hle
          have hne : (hs[r.val + 1]).val ≠ x.val := hnot_eq ⟨r.val + 1, hlt⟩
          omega
        · rw [dite_eq_right hlt]
          have hxlt := ZMod.val_lt x
          omega
    -- On each arc `r`, `2 * ((N_arc r).card + (Z_arc r).card) + 2 + d ≤ L r`, and if
    -- `N_arc r` or `Z_arc r` is nonempty, `2 * ((N_arc r).card + (Z_arc r).card) + 2*d + 2 ≤ L r`.
    have harc_bound : ∀ r : Fin m,
        2 * ((N_arc r).card + (Z_arc r).card) + 2 + d ≤ L r ∧
        ((N_arc r).Nonempty ∨ (Z_arc r).Nonempty →
          2 * ((N_arc r).card + (Z_arc r).card) + 2 * d + 2 ≤ L r) := by
      intro r
      have hLr_lt : L r < t := ZMod.val_lt _
      have hLr_ge := hL_ge r
      have hdist_r : ∀ x : ZMod t, (x - idxH r).val < L r →
          (idxH (nxt r) - x).val = L r - (x - idxH r).val := fun x hlt ↦ by
        have h1 : (x + ((L r - (x - idxH r).val : ℕ) : ZMod t)) = idxH (nxt r) := by
          have h2 : (x - idxH r) + ((L r - (x - idxH r).val : ℕ) : ZMod t) = (L r : ZMod t) := by
            nth_rw 1 [← ZMod.natCast_zmod_val (x - idxH r)]
            rw [← Nat.cast_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          calc x + ((L r - (x - idxH r).val : ℕ) : ZMod t)
              = idxH r + ((x - idxH r) + ((L r - (x - idxH r).val : ℕ) : ZMod t)) := by ring
            _ = idxH r + (L r : ZMod t) := by rw [h2]
            _ = idxH (nxt r) := hshift_eq _ _
        have h2 : idxH (nxt r) - x = ((L r - (x - idxH r).val : ℕ) : ZMod t) := by
          rw [← h1]; ring
        rw [h2, ZMod.val_natCast_of_lt (by omega)]
      by_cases hsmall : L r < 2 * d + 4
      · have hNe : N_arc r = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpN, _, hp_lt⟩ := Finset.mem_filter.mp hp
          have h1 := (hHN (idxH r) (hidxH_mem r) p hpN).1
          have h2 := (hHN (idxH (nxt r)) (hidxH_mem (nxt r)) p hpN).2
          rw [hdist_r p hp_lt] at h2
          omega
        have hZe : Z_arc r = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨hqZ, _, hq_lt⟩ := Finset.mem_filter.mp hq
          have h1 := (hHZ (idxH r) (hidxH_mem r) q hqZ).1
          have h2 := (hHZ (idxH (nxt r)) (hidxH_mem (nxt r)) q hqZ).2
          rw [hdist_r q hq_lt] at h2
          omega
        refine ⟨by rw [hNe, hZe]; simp; omega, fun hne ↦ by rw [hNe, hZe] at hne; simp at hne⟩
      · let Nnat : Finset ℕ := (N_arc r).image fun p ↦ (p - idxH r).val
        let Znat : Finset ℕ := (Z_arc r).image fun q ↦ (q - idxH r).val
        have hN_card : Nnat.card = (N_arc r).card :=
          Finset.card_image_of_injective _ fun x y h ↦ by
            have := congrArg (fun n : ℕ ↦ idxH r + (n : ZMod t)) h
            simpa [hshift_eq] using this
        have hZ_card : Znat.card = (Z_arc r).card :=
          Finset.card_image_of_injective _ fun x y h ↦ by
            have := congrArg (fun n : ℕ ↦ idxH r + (n : ZMod t)) h
            simpa [hshift_eq] using this
        have hNsub : ∀ n ∈ Nnat, d + 2 ≤ n ∧ n ≤ L r - (d + 2) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
          obtain ⟨hpN, _, hp_lt⟩ := Finset.mem_filter.mp hp
          have h1 := (hHN (idxH r) (hidxH_mem r) p hpN).1
          have h2 := (hHN (idxH (nxt r)) (hidxH_mem (nxt r)) p hpN).2
          rw [hdist_r p hp_lt] at h2
          omega
        have hZsub : ∀ n ∈ Znat, d + 2 + 1 ≤ n ∧ n + 1 ≤ L r - (d + 2) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
          obtain ⟨hqZ, _, hq_lt⟩ := Finset.mem_filter.mp hq
          have h1 := (hHZ (idxH r) (hidxH_mem r) q hqZ).1
          have h2 := (hHZ (idxH (nxt r)) (hidxH_mem (nxt r)) q hqZ).2
          rw [hdist_r q hq_lt] at h2
          omega
        have hrange := card_add_card_le_half_of_range_spacing (a := d + 2) (b := L r - (d + 2))
          Nnat Znat hNsub hZsub
          (fun n hn hn1 ↦ by
            rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hn1 with ⟨p', hp', hpeq⟩
            have hlt : (p - idxH r).val + 1 < t := by have := (hNsub _ hn).2; omega
            have hp'eq : p' = p + 1 := by
              have := hshift_add (idxH r) p 1 hlt
              rw [Nat.cast_one] at this
              have hval : (p' - idxH r).val = ((p + 1) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hNN p (Finset.mem_filter.mp hp).1 (hp'eq ▸ (Finset.mem_filter.mp hp').1))
          (fun n hn hn1 ↦ by
            rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hn1 with ⟨q, hq, hqeq⟩
            have hlt : (p - idxH r).val + 1 < t := by have := (hNsub _ hn).2; omega
            have hq'eq : q = p + 1 := by
              have := hshift_add (idxH r) p 1 hlt
              rw [Nat.cast_one] at this
              have hval : (q - idxH r).val = ((p + 1) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hNZ1 p (Finset.mem_filter.mp hp).1 (hq'eq ▸ (Finset.mem_filter.mp hq).1))
          (fun n hn hn2 ↦ by
            rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hn2 with ⟨q, hq, hqeq⟩
            have hlt : (p - idxH r).val + 2 < t := by have := (hNsub _ hn).2; omega
            have hq'eq : q = p + 2 := by
              have := hshift_add (idxH r) p 2 hlt
              rw [Nat.cast_ofNat] at this
              have hval : (q - idxH r).val = ((p + 2) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hNZ2 p (Finset.mem_filter.mp hp).1 (hq'eq ▸ (Finset.mem_filter.mp hq).1))
          (fun n hn hn1 ↦ by
            rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
            rcases Finset.mem_image.mp hn1 with ⟨p, hp, hpeq⟩
            have hlt : (q - idxH r).val + 1 < t := by have := (hZsub _ hn).2; omega
            have hp'eq : p = q + 1 := by
              have := hshift_add (idxH r) q 1 hlt
              rw [Nat.cast_one] at this
              have hval : (p - idxH r).val = ((q + 1) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hZN1 q (Finset.mem_filter.mp hq).1 (hp'eq ▸ (Finset.mem_filter.mp hp).1))
          (fun n hn hn2 ↦ by
            rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
            rcases Finset.mem_image.mp hn2 with ⟨p, hp, hpeq⟩
            have hlt : (q - idxH r).val + 2 < t := by have := (hZsub _ hn).2; omega
            have hp'eq : p = q + 2 := by
              have := hshift_add (idxH r) q 2 hlt
              rw [Nat.cast_ofNat] at this
              have hval : (p - idxH r).val = ((q + 2) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hZN2 q (Finset.mem_filter.mp hq).1 (hp'eq ▸ (Finset.mem_filter.mp hp).1))
          (fun n hn hn3 ↦ by
            rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
            rcases Finset.mem_image.mp hn3 with ⟨q', hq', hqeq⟩
            have hlt : (q - idxH r).val + 3 < t := by have := (hZsub _ hn).2; omega
            have hq'eq : q' = q + 3 := by
              have := hshift_add (idxH r) q 3 hlt
              rw [Nat.cast_ofNat] at this
              have hval : (q' - idxH r).val = ((q + 3) - idxH r).val := by omega
              have := congrArg (fun k : ℕ ↦ idxH r + (k : ZMod t)) hval
              simpa [hshift_eq] using this
            exact hZZ3 q (Finset.mem_filter.mp hq).1 (hq'eq ▸ (Finset.mem_filter.mp hq').1))
        rw [hN_card, hZ_card] at hrange
        exact ⟨by omega, fun _ ↦ by omega⟩
    -- Sum `harc_bound` over `r : Fin m`: since `N ⊆ ⋃ N_arc r` and `Z ⊆ ⋃ Z_arc r`,
    -- `N.card ≤ ∑ (N_arc r).card` and `Z.card ≤ ∑ (Z_arc r).card`.
    have hN_sub_biUnion : N ⊆ Finset.univ.biUnion N_arc := by
      intro p hp
      have hp_notH : p ∉ H := fun hpH ↦ by
        have := (hHN p hpH p hp).1; simp at this
      obtain ⟨r, hr1, hr2⟩ := hex_arc p hp_notH
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hr1, hr2⟩⟩
    have hZ_sub_biUnion : Z ⊆ Finset.univ.biUnion Z_arc := by
      intro q hq
      have hq_notH : q ∉ H := fun hqH ↦ by
        have := (hHZ q hqH q hq).1; simp at this
      obtain ⟨r, hr1, hr2⟩ := hex_arc q hq_notH
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq, hr1, hr2⟩⟩
    have hN_le_sum : N.card ≤ ∑ r : Fin m, (N_arc r).card :=
      (Finset.card_le_card hN_sub_biUnion).trans Finset.card_biUnion_le
    have hZ_le_sum : Z.card ≤ ∑ r : Fin m, (Z_arc r).card :=
      (Finset.card_le_card hZ_sub_biUnion).trans Finset.card_biUnion_le
    have hsum_le : ∑ r : Fin m, (2 * ((N_arc r).card + (Z_arc r).card) + 2 + d) ≤
        ∑ r : Fin m, L r := Finset.sum_le_sum fun r _ ↦ (harc_bound r).1
    rw [hL_sum] at hsum_le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hmd : 2 * d ≤ m * d := Nat.mul_le_mul_right d hm2
    have hhit_pack : H.card * (d + 2) ≤ t := by
      have hsum_d : ∑ _r : Fin m, (d + 2) ≤ ∑ r : Fin m, L r :=
        Finset.sum_le_sum fun r _ ↦ hL_ge r
      rw [hL_sum] at hsum_d
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_d
      have : H.card = m := hhs_len.symm
      rw [this]; exact hsum_d
    refine ⟨by omega, hhit_pack, fun hd2 hNZ_ne ↦ ?_⟩
    -- Pick an arc `r₀` containing an element of `N ∪ Z`.
    have hex_r0 : ∃ r0 : Fin m, (N_arc r0).Nonempty ∨ (Z_arc r0).Nonempty := by
      rcases hNZ_ne with ⟨p, hp⟩ | ⟨q, hq⟩
      · rcases Finset.mem_biUnion.mp (hN_sub_biUnion hp) with ⟨r0, _, hr0⟩
        exact ⟨r0, Or.inl ⟨p, hr0⟩⟩
      · rcases Finset.mem_biUnion.mp (hZ_sub_biUnion hq) with ⟨r0, _, hr0⟩
        exact ⟨r0, Or.inr ⟨q, hr0⟩⟩
    obtain ⟨r0, hr0_ne⟩ := hex_r0
    have hsum_strong :
        (2 * ((N_arc r0).card + (Z_arc r0).card) + 2 * d + 2) +
        ∑ r ∈ Finset.univ.erase r0, (2 * ((N_arc r).card + (Z_arc r).card) + 4) ≤
        L r0 + ∑ r ∈ Finset.univ.erase r0, L r := by
      refine add_le_add ((harc_bound r0).2 hr0_ne) (Finset.sum_le_sum fun r _ ↦ ?_)
      have h1 := (harc_bound r).1
      omega
    have hL_split : L r0 + ∑ r ∈ Finset.univ.erase r0, L r = t := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r0), hL_sum]
    rw [hL_split] at hsum_strong
    have hN_split : (N_arc r0).card + ∑ r ∈ Finset.univ.erase r0, (N_arc r).card =
        ∑ r : Fin m, (N_arc r).card :=
      Finset.add_sum_erase Finset.univ (fun r : Fin m ↦ (N_arc r).card) (Finset.mem_univ r0)
    have hZ_split : (Z_arc r0).card + ∑ r ∈ Finset.univ.erase r0, (Z_arc r).card =
        ∑ r : Fin m, (Z_arc r).card :=
      Finset.add_sum_erase Finset.univ (fun r : Fin m ↦ (Z_arc r).card) (Finset.mem_univ r0)
    have herase_card : (Finset.univ.erase r0).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      herase_card] at hsum_strong
    omega

/-- **Cyclic arc-partitioning spacing bound**: let `t ≥ 4`, `d ≥ 1`, `2 * d + 4 ≤ t`, and let
`H, N, Z ⊆ ZMod t` with `H.Nonempty` satisfy:
- distinct elements of `H` have cyclic distance `≥ d + 2`,
- every `p ∈ N` and `h ∈ H` have cyclic distance `≥ d + 2`,
- every `q ∈ Z` and `h ∈ H` have cyclic distance `≥ d + 3`, and
- `N, Z` satisfy the 6 standard spacing exclusions (`+1` in `N`, `±1, ±2` between `N, Z`, `+3`
  in `Z`).
Then `2 * (N.card + Z.card + H.card) ≤ t - 2 * d`. -/
theorem card_add_card_add_hit_le_sub_two_mul {t d : ℕ} [NeZero t]
    (hd : 1 ≤ d) (htd : 2 * d + 4 ≤ t) (H N Z : Finset (ZMod t))
    (hH_ne : H.Nonempty)
    (hHH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHN : ∀ h ∈ H, ∀ p ∈ N, d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHZ : ∀ h ∈ H, ∀ q ∈ Z, d + 3 ≤ (q - h).val ∧ d + 3 ≤ (h - q).val)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    2 * (N.card + Z.card + H.card) ≤ t - 2 * d :=
  (card_add_card_add_hit_core hd htd H N Z hH_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3).1

/-- **Hit-set packing bound**: under the hypotheses of `card_add_card_add_hit_le_sub_two_mul`,
`H.card * (d + 2) ≤ t`. -/
theorem card_hit_mul_le_of_spacing {t d : ℕ} [NeZero t]
    (hd : 1 ≤ d) (htd : 2 * d + 4 ≤ t) (H N Z : Finset (ZMod t))
    (hH_ne : H.Nonempty)
    (hHH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHN : ∀ h ∈ H, ∀ p ∈ N, d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHZ : ∀ h ∈ H, ∀ q ∈ Z, d + 3 ≤ (q - h).val ∧ d + 3 ≤ (h - q).val)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    H.card * (d + 2) ≤ t :=
  (card_add_card_add_hit_core hd htd H N Z hH_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3).2.1

/-- **Sharpened nonempty-interior cyclic spacing bound**: when `2 ≤ d` and `N ∪ Z` is nonempty,
at least one cyclic arc between consecutive elements of `H` absorbs `2 * d + 2` slots, yielding
`2 * (N.card + Z.card) + 2 * d + 4 * H.card - 2 ≤ t`. -/
theorem card_add_card_le_sub_of_hit_ge_two {t d : ℕ} [NeZero t]
    (hd : 2 ≤ d) (htd : 2 * d + 4 ≤ t) (H N Z : Finset (ZMod t))
    (hH_ne : H.Nonempty) (hNZ_ne : N.Nonempty ∨ Z.Nonempty)
    (hHH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHN : ∀ h ∈ H, ∀ p ∈ N, d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHZ : ∀ h ∈ H, ∀ q ∈ Z, d + 3 ≤ (q - h).val ∧ d + 3 ≤ (h - q).val)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    2 * (N.card + Z.card) + 2 * d + 4 * H.card - 2 ≤ t :=
  (card_add_card_add_hit_core (by omega) htd H N Z hH_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2
    hZZ3).2.2 hd hNZ_ne

end ZModHitSpacing

end PaperLib.SimpleGraph
