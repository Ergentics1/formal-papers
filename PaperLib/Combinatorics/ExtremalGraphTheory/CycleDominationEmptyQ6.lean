module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ2
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Tight-Threshold (`t = 2 * q - 2`) Case 2a (`d = 1`, `Ihit = {i0}`) Discharge

This module supplies `false_of_case2a_tight`, closing the `d = 1`, `Ihit = {i0}`, `S = {c₀, v}`
tight-threshold (`D.length = 2 * q - 2`) case in `CycleDominationEmptyQ`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-- **Tight-threshold (`t = 2 * q - 2`) discharge for Case 2a (`d = 1`, `Ihit = {i0}`)**: closes
the `S = {c₀, v}`, `d = 1`, `Ihit = {i0}` regime at `D.length = 2 * q - 2`. -/
theorem false_of_case2a_tight [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) [NeZero D.length]
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q : ℕ} (hq : 4 ≤ q) (ht_eq : D.length = 2 * q - 2)
    {Q₀ S : Finset V} {c₀ v : V} (hv_ne_c₀ : v ≠ c₀) (hc₀v : B.Adj c₀ v)
    (hS_pair : S = {c₀, v}) (hS_sub_Q₀ : S ⊆ Q₀)
    (hQ₀_conn : (B.induce (Q₀ : Set V)).Connected)
    (hS_closed : ∀ x ∈ S, x ≠ c₀ → ∀ y ∈ Q₀, B.Adj x y → y ∈ S)
    (hQ₀_disj_D : ∀ x ∈ Q₀, x ∉ D.support)
    {k : ℕ} {a b r : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    {Rout : Finset V}
    (hQ₀_disj_Rout : ∀ x ∈ Q₀, x ∉ Rout)
    (hRout_disj_D : ∀ x ∈ Rout, x ∉ D.support)
    (hP_path : ∀ i : Fin k, (P i).IsPath)
    (hr_supp : ∀ i : Fin k, r i ∈ (P i).support)
    (hP_meet_D : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support → z = a i)
    (hP_disj : ∀ {i j : Fin k}, i ≠ j → List.Disjoint (P i).support (P j).support)
    {idxA : Fin k → ZMod D.length}
    (hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i)
    (hidxA_inj : Function.Injective idxA)
    (hS_all_or_v2 : (∀ x ∈ Q₀, x ∈ S) ∨
      (∃ v₂ ∈ Q₀, v₂ ∉ S ∧ (B.neighborFinset v₂ ∩ Q₀).card = 1 ∧ ∃ p₂, B.Adj v₂ (dv D hD p₂)))
    (hQ₀_deg_tot : ∀ s ∈ Q₀,
      q + 1 ≤ (B.neighborFinset s ∩ Q₀).card +
        (Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)).card +
        (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)).card)
    {Nv Hset N' Z' : Finset (ZMod D.length)} {Sv Iv Ihit J : Finset (Fin k)} {i0 : Fin k}
    (hNv_def : Nv = Finset.univ.filter fun p ↦ B.Adj v (dv D hD p))
    (hSv_def : Sv = Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v (r i))
    (hIv_def : Iv = Sv.filter fun i ↦ v ∉ ((P i).takeUntil (r i) (hr_supp i)).support)
    (hIhit_eq : Ihit = {i0}) (hIhit_sub_Iv : Ihit ⊆ Iv)
    (hHset_def : Hset = Ihit.image idxA)
    (hN'_def : N' = Nv \ Hset)
    (hJ_def : J = Iv \ Ihit) (hZ'_def : Z' = J.image idxA)
    (hJ_noS : ∀ j ∈ J, ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S)
    (hv_deg_tot : q + 1 ≤ 1 + Nv.card + Sv.card)
    (hSv_le_Iv : Sv.card ≤ Iv.card + 1)
    (hHN : ∀ h ∈ Hset, ∀ p ∈ N', 3 ≤ (p - h).val ∧ 3 ≤ (h - p).val)
    (hHZ : ∀ h ∈ Hset, ∀ q' ∈ Z', 4 ≤ (q' - h).val ∧ 4 ≤ (h - q').val)
    (h6_spacing : ∀ (x : V), x ∈ Q₀ → ∀ (Nx : Finset (ZMod D.length)) (I : Finset (Fin k)),
      (∀ p ∈ Nx, B.Adj x (dv D hD p)) →
      (∀ i ∈ I, r i ∈ Rout ∧ B.Adj x (r i) ∧ x ∉ ((P i).takeUntil (r i) (hr_supp i)).support) →
      let Zx := I.image idxA
      (∀ p ∈ Nx, p + 1 ∉ Nx) ∧ (∀ p ∈ Nx, p + 1 ∉ Zx) ∧ (∀ p ∈ Nx, p + 2 ∉ Zx) ∧
      (∀ q' ∈ Zx, q' + 1 ∉ Nx) ∧ (∀ q' ∈ Zx, q' + 2 ∉ Nx) ∧ (∀ q' ∈ Zx, q' + 3 ∉ Zx))
    (hbridge_N_len : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      3 + K.length ≤ (p - h0).val ∧ 3 + K.length ≤ (h0 - p).val)
    (hbridge_J_len : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
      s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
      4 + K.length ≤ (idxA j - h0).val ∧ 4 + K.length ≤ (h0 - idxA j).val)
    (hex_hit_leg : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
      s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
      (∀ z ∈ K_i.support, z ∉ D.support) ∧ (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
      (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support))
    (hex_pref_leg : ∀ (s : V), s ∈ Q₀ → ∀ (j : Fin k), r j ∈ Rout → B.Adj s (r j) →
      s ∉ ((P j).takeUntil (r j) (hr_supp j)).support →
      ∃ (uj : V) (Lj : B.Walk s uj), Lj.IsPath ∧ 1 ≤ Lj.length ∧ B.Adj uj (a j) ∧
        ∀ z ∈ Lj.support, z ∉ D.support ∧
          (z = s ∨ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support)) : False := by
  classical
  have hc₀S : c₀ ∈ S := by rw [hS_pair]; exact Finset.mem_insert_self _ _
  have hvS : v ∈ S := by rw [hS_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc₀Q₀ : c₀ ∈ Q₀ := hS_sub_Q₀ hc₀S
  have hvQ₀ : v ∈ Q₀ := hS_sub_Q₀ hvS
  have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx ↦ hQ₀_disj_D x (hS_sub_Q₀ hx)
  have hH_eq : Hset = {idxA i0} := by rw [hHset_def, hIhit_eq, Finset.image_singleton]
  have hH_card : Hset.card = 1 := by rw [hH_eq, Finset.card_singleton]
  have hZ'_card : Z'.card = J.card := by
    rw [hZ'_def]; exact Finset.card_image_of_injective J hidxA_inj
  have hIv_split : 1 + J.card = Iv.card := by
    have := Finset.card_sdiff_add_card_eq_card hIhit_sub_Iv
    rw [← hJ_def, hIhit_eq, Finset.card_singleton] at this; omega
  have hNv_split : N'.card + (Nv ∩ Hset).card = Nv.card := by
    rw [hN'_def]; exact Finset.card_sdiff_add_card_inter Nv Hset
  have hNv_inter_le : (Nv ∩ Hset).card ≤ 1 := by
    rw [← hH_card]; exact Finset.card_le_card Finset.inter_subset_right
  have h6v := h6_spacing v hvQ₀ N' J
    (fun p hp ↦ by
      rw [hN'_def] at hp; have := (Finset.mem_sdiff.mp hp).1
      rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2)
    (fun j hj ↦ by
      rw [hJ_def] at hj; have hjIv := (Finset.mem_sdiff.mp hj).1
      rw [hIv_def] at hjIv; obtain ⟨hjSv, hnv⟩ := Finset.mem_filter.mp hjIv
      rw [hSv_def] at hjSv; obtain ⟨hr, hadj⟩ := (Finset.mem_filter.mp hjSv).2
      exact ⟨hr, hadj, hnv⟩)
  rw [← hZ'_def] at h6v
  have hbound1 := card_add_card_add_hit_le_sub_two_mul (d := 1) (by omega) (by omega) Hset N' Z'
    (by rw [hH_eq]; exact Finset.singleton_nonempty _)
    (fun h1 hh1 h2 hh2 hne ↦ by
      rw [hH_eq, Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
    hHN hHZ h6v.1 h6v.2.1 h6v.2.2.1 h6v.2.2.2.1 h6v.2.2.2.2.1 h6v.2.2.2.2.2
  have hN'J_eq : N'.card + J.card = q - 3 := by omega
  have hi0_mem_Nv : idxA i0 ∈ Nv := by
    have h1 : (Nv ∩ Hset).card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (Nv ∩ Hset).card)
    obtain ⟨hpNv, hpH⟩ := Finset.mem_inter.mp hp
    rw [hH_eq, Finset.mem_singleton] at hpH; exact hpH ▸ hpNv
  have hi0_adj_v : B.Adj v (dv D hD (idxA i0)) := by
    rw [hNv_def] at hi0_mem_Nv; exact (Finset.mem_filter.mp hi0_mem_Nv).2
  have hN'_eq : N' = Nv.erase (idxA i0) := by
    ext p; simp [hN'_def, hH_eq, and_comm]
  have hNv_card : Nv.card = N'.card + 1 := by omega
  have hi0_notJ : i0 ∉ J := by
    rw [hJ_def, hIhit_eq]; simp
  have hi0_notZ' : idxA i0 ∉ Z' := fun hm ↦ by
    rw [hZ'_def] at hm; rcases Finset.mem_image.mp hm with ⟨j, hj, hjEq⟩
    exact hi0_notJ ((hidxA_inj hjEq) ▸ hj)
  have hIv_sub_Sv : Iv ⊆ Sv := by rw [hIv_def]; exact Finset.filter_subset _ _
  obtain ⟨istar, histar⟩ : (Sv \ Iv).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card hIv_sub_Sv; omega)
  have histar_Sv : istar ∈ Sv := (Finset.mem_sdiff.mp histar).1
  have histar_notIv : istar ∉ Iv := (Finset.mem_sdiff.mp histar).2
  have hv_in_st : v ∈ ((P istar).takeUntil (r istar) (hr_supp istar)).support := by
    by_contra hnot; exact histar_notIv (by
      rw [hIv_def]; exact Finset.mem_filter.mpr ⟨histar_Sv, hnot⟩)
  have histar_ne_i0 : istar ≠ i0 := fun hEq ↦
    histar_notIv (hEq ▸ hIhit_sub_Iv (by rw [hIhit_eq]; exact Finset.mem_singleton_self _))
  have histar_notJ : istar ∉ J := fun hJ ↦ histar_notIv (by
    rw [hJ_def] at hJ; exact (Finset.mem_sdiff.mp hJ).1)
  obtain ⟨s0_i0, u_i0, K_i0, hs0_S, hs0_ne_v, hu_i0, hKi0_p, hKi0_out, hKi0_mS, hKi0_P⟩ :=
    hex_hit_leg i0 (by rw [hIhit_eq]; exact Finset.mem_singleton_self _)
  have hs0_eq_c₀ : s0_i0 = c₀ := by
    rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hs0_S
    exact hs0_S.resolve_right hs0_ne_v
  have hc₀_in_i0 : c₀ ∈ ((P i0).takeUntil (r i0) (hr_supp i0)).support :=
    hs0_eq_c₀ ▸ hKi0_P s0_i0 K_i0.end_mem_support
  -- Helper: opposite gaps on `ZMod D.length` sum to `D.length`.
  have hgap_sum : ∀ x y : ZMod D.length, x ≠ y → (x - y).val + (y - x).val = D.length :=
    fun x y hxy ↦ by
      have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hlt : (x - y).val < D.length := ZMod.val_lt _
      have hpos : 0 < (x - y).val := Nat.pos_of_ne_zero fun h ↦ by
        have h0' := ZMod.natCast_zmod_val (x - y)
        rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
      have hneg : y - x = -(x - y) := by ring
      rw [hneg, ZMod.neg_val]; simp [hne0]; omega
  -- Helper 1: a single hit `h_ex` with `d_eff = 2` dropping `≤ 1` from `Nv + J` gives `False`!
  have hclose_d2_drop1 : ∀ (h_ex : ZMod D.length) (N'' : Finset (ZMod D.length)) (J'' : Finset
    (Fin k)),
      N'' ⊆ Nv → J'' ⊆ J → Nv.card + J.card ≤ N''.card + J''.card + 1 →
      (∀ p ∈ N'', p ≠ h_ex ∧ 4 ≤ (p - h_ex).val ∧ 4 ≤ (h_ex - p).val) →
      (∀ j ∈ J'', idxA j ≠ h_ex ∧ 5 ≤ (idxA j - h_ex).val ∧ 5 ≤ (h_ex - idxA j).val) →
      False := by
    intro h_ex N'' J'' hNsub hJsub hdrop hN4 hJ5
    by_cases hq4 : q = 4
    · -- `t = 6`, `Nv.card + J.card = 2`, so `N''.card + J''.card ≥ 1`: impossible in `t = 6`!
      by_cases hNne : N''.Nonempty
      · obtain ⟨p, hp⟩ := hNne
        obtain ⟨hne, h1, h2⟩ := hN4 p hp
        have := hgap_sum p h_ex hne; omega
      · have hN0 : N''.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNne)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < J''.card)
        obtain ⟨hne, h1, h2⟩ := hJ5 j hj
        have := hgap_sum (idxA j) h_ex hne; omega
    · have h6 := h6_spacing v hvQ₀ N'' J''
        (fun p hp ↦ by have := hNsub hp; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2)
        (fun j hj ↦ by
          have hjJ := hJsub hj; rw [hJ_def] at hjJ; have hjIv := (Finset.mem_sdiff.mp hjJ).1
          rw [hIv_def] at hjIv; obtain ⟨hjSv, hnv⟩ := Finset.mem_filter.mp hjIv
          rw [hSv_def] at hjSv; obtain ⟨hr, hadj⟩ := (Finset.mem_filter.mp hjSv).2
          exact ⟨hr, hadj, hnv⟩)
      have hb := card_add_card_add_hit_le_sub_two_mul (d := 2) (by omega) (by omega)
        {h_ex} N'' (J''.image idxA) (Finset.singleton_nonempty _)
        (fun h1 hh1 h2 hh2 hne ↦ by
          rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
        (fun h hh p hp ↦ by
          rw [Finset.mem_singleton] at hh; subst h; exact ⟨(hN4 p hp).2.1, (hN4 p hp).2.2⟩)
        (fun h hh q' hq' ↦ by
          rw [Finset.mem_singleton] at hh; subst h
          rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
          exact ⟨(hJ5 j hj).2.1, (hJ5 j hj).2.2⟩)
        h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2
      rw [Finset.card_singleton, Finset.card_image_of_injective _ hidxA_inj] at hb
      omega
  -- Helper 2: a single hit `h_ex` with `d_eff = 3` dropping `≤ 2` from `Nv + J` gives `False`!
  have hclose_d3_drop2 : ∀ (h_ex : ZMod D.length) (N'' : Finset (ZMod D.length)) (J'' : Finset
    (Fin k)),
      N'' ⊆ Nv → J'' ⊆ J → Nv.card + J.card ≤ N''.card + J''.card + 2 →
      (∀ p ∈ N'', p ≠ h_ex ∧ 5 ≤ (p - h_ex).val ∧ 5 ≤ (h_ex - p).val) →
      (∀ j ∈ J'', idxA j ≠ h_ex ∧ 6 ≤ (idxA j - h_ex).val ∧ 6 ≤ (h_ex - idxA j).val) →
      (∀ p ∈ Nv.erase h_ex, p ≠ h_ex ∧ 5 ≤ (p - h_ex).val ∧ 5 ≤ (h_ex - p).val) → False := by
    intro h_ex N'' J'' hNsub hJsub hdrop hN5 hJ6 hNv5
    by_cases hq5 : q ≤ 5
    · -- `t ≤ 8`: if `N''.Nonempty` or `J''.Nonempty`, gap `5 + 5 = 10 > 8`; else `q = 4, Nv.card
      -- + J.card = 2`.
      by_cases hNne : N''.Nonempty
      · obtain ⟨p, hp⟩ := hNne
        obtain ⟨hne, h1, h2⟩ := hN5 p hp
        have := hgap_sum p h_ex hne; omega
      · by_cases hJne : J''.Nonempty
        · obtain ⟨j, hj⟩ := hJne
          obtain ⟨hne, h1, h2⟩ := hJ6 j hj
          have := hgap_sum (idxA j) h_ex hne; omega
        · have hN0 : N''.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNne)
          have hJ0 : J''.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJne)
          -- `q = 4`, `t = 6`, `Nv.card + J.card = 2`. If `Nv.erase h_ex` is nonempty, `5 + 5 > 6`!
          by_cases hNve : (Nv.erase h_ex).Nonempty
          · obtain ⟨p, hp⟩ := hNve
            obtain ⟨hne, h1, h2⟩ := hNv5 p hp
            have := hgap_sum p h_ex hne; omega
          · have hNv_le1 : Nv.card ≤ 1 := by
              have h0 : (Nv.erase h_ex).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNve)
              by_cases hm : h_ex ∈ Nv
              · rw [Finset.card_erase_of_mem hm] at h0; omega
              · rw [Finset.erase_eq_of_notMem hm] at h0; omega
            have hNv1 : Nv.card = 1 := by
              have := Finset.card_pos.mpr ⟨idxA i0, hi0_mem_Nv⟩; omega
            have hJ1 : J.card = 1 := by omega
            obtain ⟨j, hjJ⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
            have hjZ : idxA j ∈ Z' := by rw [hZ'_def]; exact Finset.mem_image_of_mem idxA hjJ
            have hb := hHZ (idxA i0) (by rw [hH_eq]; exact Finset.mem_singleton_self _) (idxA j) hjZ
            have hne : idxA j ≠ idxA i0 := fun hEq ↦ hi0_notZ' (hEq ▸ hjZ)
            have := hgap_sum (idxA j) (idxA i0) hne; omega
    · have h6 := h6_spacing v hvQ₀ N'' J''
        (fun p hp ↦ by have := hNsub hp; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2)
        (fun j hj ↦ by
          have hjJ := hJsub hj; rw [hJ_def] at hjJ; have hjIv := (Finset.mem_sdiff.mp hjJ).1
          rw [hIv_def] at hjIv; obtain ⟨hjSv, hnv⟩ := Finset.mem_filter.mp hjIv
          rw [hSv_def] at hjSv; obtain ⟨hr, hadj⟩ := (Finset.mem_filter.mp hjSv).2
          exact ⟨hr, hadj, hnv⟩)
      have hb := card_add_card_add_hit_le_sub_two_mul (d := 3) (by omega) (by omega)
        {h_ex} N'' (J''.image idxA) (Finset.singleton_nonempty _)
        (fun h1 hh1 h2 hh2 hne ↦ by
          rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
        (fun h hh p hp ↦ by
          rw [Finset.mem_singleton] at hh; subst h; exact ⟨(hN5 p hp).2.1, (hN5 p hp).2.2⟩)
        (fun h hh q' hq' ↦ by
          rw [Finset.mem_singleton] at hh; subst h
          rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
          exact ⟨(hJ6 j hj).2.1, (hJ6 j hj).2.2⟩)
        h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2
      rw [Finset.card_singleton, Finset.card_image_of_injective _ hidxA_inj] at hb
      omega
  -- Split on `S = Q₀` vs `∃ v₂ ∈ Q₀ \ S` with `deg_{Q₀}(v₂) = 1` and a `D`-neighbor.
  rcases hS_all_or_v2 with hS_all | ⟨v₂, hv₂Q₀, hv₂_notS, hv₂_deg1, p₂_ex, hv₂_adj_p₂⟩
  · -- Branch A: `Q₀ = S = {c₀, v}`, so `deg_{Q₀}(c₀) = 1` and `Nc.card + Sc.card ≥ q`.
    let Nc : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj c₀ (dv D hD p)
    let Sc : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj c₀ (r i)
    have hc₀_deg1 : (B.neighborFinset c₀ ∩ Q₀).card ≤ 1 := by
      have hsub : B.neighborFinset c₀ ∩ Q₀ ⊆ {v} := fun z hz ↦ by
        obtain ⟨hzN, hzQ⟩ := Finset.mem_inter.mp hz
        have hzS := hS_all z hzQ
        rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hzS
        rw [Finset.mem_singleton]
        exact hzS.resolve_left fun hEq ↦
          B.ne_of_adj ((SimpleGraph.mem_neighborFinset B c₀ z).mp hzN) hEq.symm
      exact (Finset.card_le_card hsub).trans (by simp)
    have hc₀_tot : q ≤ Nc.card + Sc.card := by
      have := hQ₀_deg_tot c₀ hc₀Q₀; dsimp only [Nc, Sc] at *; omega
    let Sc_clean : Finset (Fin k) := Sc.filter fun j ↦
      v ∉ ((P j).takeUntil (r j) (hr_supp j)).support ∧
      c₀ ∉ ((P j).takeUntil (r j) (hr_supp j)).support
    have hSc_bad_sub : Sc \ Sc_clean ⊆ {i0, istar} := fun j hj ↦ by
      obtain ⟨hjSc, hjnot⟩ := Finset.mem_sdiff.mp hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      refine hjnot (Finset.mem_filter.mpr ⟨hjSc, ?_, ?_⟩)
      · intro hvj
        exact List.disjoint_left.mp (hP_disj hnot.2)
          (Walk.support_takeUntil_subset_support _ _ hvj)
          (Walk.support_takeUntil_subset_support _ _ hv_in_st)
      · intro hc₀j
        exact List.disjoint_left.mp (hP_disj hnot.1)
          (Walk.support_takeUntil_subset_support _ _ hc₀j)
          (Walk.support_takeUntil_subset_support _ _ hc₀_in_i0)
    by_cases hclean_ne : Sc_clean.Nonempty
    · -- Subbranch A1: `∃ j ∈ Sc_clean`.
      obtain ⟨j, hj_cl⟩ := hclean_ne
      obtain ⟨hjSc, hj_nov, hj_noc₀⟩ := Finset.mem_filter.mp hj_cl
      obtain ⟨hjr_out, hc₀_rj⟩ := (Finset.mem_filter.mp hjSc).2
      have hj_ne_i0 : j ≠ i0 := fun hEq ↦ hj_noc₀ (hEq ▸ hc₀_in_i0)
      have hj_ne_st : j ≠ istar := fun hEq ↦ hj_nov (hEq ▸ hv_in_st)
      obtain ⟨uj, Lj, hLj_p, hLj_len, huj_adj, hLj_s⟩ :=
        hex_pref_leg c₀ hc₀Q₀ j hjr_out hc₀_rj hj_noc₀
      let Kj : B.Walk uj c₀ := Lj.reverse
      have hKj_p : Kj.IsPath := hLj_p.reverse
      have hKj_len : 1 ≤ Kj.length := by rw [Walk.length_reverse]; exact hLj_len
      have hKj_out : ∀ z ∈ Kj.support, z ∉ D.support := fun z hz ↦
        (hLj_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1
      have hKj_mS : ∀ z ∈ Kj.support, z ∈ S → z = c₀ := fun z hz hzS ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz
        rcases (hLj_s z hz).2 with rfl | hzP
        · rfl
        · rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with hzc | hzv
          · exact (hj_noc₀ (hzc ▸ hzP)).elim
          · exact (hj_nov (hzv ▸ hzP)).elim
      have hKj_disj : ∀ j' ∈ J.erase j, ∀ z ∈ Kj.support,
          z ∉ ((P j').takeUntil (r j') (hr_supp j')).support := fun j' hj' z hz hzP' ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz
        rcases (hLj_s z hz).2 with hzc | hzP
        · exact hJ_noS j' (Finset.mem_of_mem_erase hj') c₀ (hzc ▸ hzP') hc₀S
        · exact List.disjoint_left.mp (hP_disj (Finset.mem_erase.mp hj').1)
            (Walk.support_takeUntil_subset_support _ _ hzP')
            (Walk.support_takeUntil_subset_support _ _ hzP)
      by_cases hboth : idxA j ∈ Nv ∧ j ∈ J
      · -- `j ∈ Sc ∩ Sv`, so `v — r j — c₀` has length 2! Use `H' = {idxA i0, idxA j}` with `d = 2`!
        obtain ⟨hjNv, hjJ⟩ := hboth
        have hhv_rj : B.Adj v (r j) := by
          have hjIv := (Finset.mem_sdiff.mp (hJ_def ▸ hjJ)).1
          have hjSv := (Finset.mem_filter.mp (hIv_def ▸ hjIv)).1
          exact (Finset.mem_filter.mp (hSv_def ▸ hjSv)).2.2
        have hne_j0 : idxA j ≠ idxA i0 := fun hEq ↦ hj_ne_i0 (hidxA_inj hEq)
        have hdist_0j : 4 ≤ (idxA i0 - idxA j).val ∧ 4 ≤ (idxA j - idxA i0).val := by
          have hb := hbridge_N_len (idxA j) (idxA i0) c₀ uj Kj hc₀S hv_ne_c₀.symm hne_j0.symm
            hi0_adj_v ((hidxA_eq j).symm ▸ huj_adj.symm) hKj_p hKj_out hKj_mS
          omega
        by_cases hq4 : q = 4
        · have := hgap_sum (idxA i0) (idxA j) hne_j0.symm; omega
        · let H' : Finset (ZMod D.length) := {idxA i0, idxA j}
          let N'' : Finset (ZMod D.length) := N'.erase (idxA j)
          let J'' : Finset (Fin k) := J.erase j
          let Z'' : Finset (ZMod D.length) := J''.image idxA
          have hH'_card : H'.card = 2 := Finset.card_pair hne_j0.symm
          have hN''_card : N''.card = N'.card - 1 := by
            have hjN' : idxA j ∈ N' := by
              rw [hN'_eq]; exact Finset.mem_erase.mpr ⟨hne_j0, hjNv⟩
            exact Finset.card_erase_of_mem hjN'
          have hJ''_card : J''.card = J.card - 1 := Finset.card_erase_of_mem hjJ
          have hZ''_card : Z''.card = J''.card := Finset.card_image_of_injective _ hidxA_inj
          -- `P_cv := c₀ — r j — v` has length 2, avoiding `D`, `pref i0`, and `pref j'` (`j' ≠ j`)!
          let P_cv : B.Walk c₀ v := Walk.cons hc₀_rj (Walk.cons hhv_rj.symm .nil)
          have hPcv_p : P_cv.IsPath := by
            refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil fun h ↦ ?_) fun h ↦ ?_
            · rw [Walk.support_nil, List.mem_singleton] at h
              exact hQ₀_disj_Rout v hvQ₀ (h ▸ hjr_out)
            · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at h
              rcases h with h1 | h2
              · exact hQ₀_disj_Rout c₀ hc₀Q₀ (h1 ▸ hjr_out)
              · exact hv_ne_c₀ h2.symm
          have hPcv_out : ∀ z ∈ P_cv.support, z ∉ D.support := fun z hz ↦ by
            simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with h1 | h2 | h3
            · exact h1 ▸ hS_disj_D c₀ hc₀S
            · exact h2 ▸ hRout_disj_D (r j) hjr_out
            · exact h3 ▸ hS_disj_D v hvS
          have hHH' : ∀ h1 ∈ H', ∀ h2 ∈ H', h1 ≠ h2 → 4 ≤ (h2 - h1).val := by
            intro h1 hh1 h2 hh2 hne
            simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh1 hh2
            rcases hh1 with rfl | rfl <;> rcases hh2 with rfl | rfl
            · exact (hne rfl).elim
            · exact hdist_0j.2
            · exact hdist_0j.1
            · exact (hne rfl).elim
          have hHN' : ∀ h ∈ H', ∀ p ∈ N'', 4 ≤ (p - h).val ∧ 4 ≤ (h - p).val := by
            intro h hh p hp
            have hpne := (Finset.mem_erase.mp hp).1
            have hpN' := Finset.mem_of_mem_erase hp
            have hpNv : p ∈ Nv := by rw [hN'_eq] at hpN'; exact Finset.mem_of_mem_erase hpN'
            have hp_adj : B.Adj v (dv D hD p) := by
              rw [hNv_def] at hpNv; exact (Finset.mem_filter.mp hpNv).2
            simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh
            rcases hh with rfl | rfl
            · have hp_ne0 : p ≠ idxA i0 := by
                rw [hN'_eq] at hpN'; exact (Finset.mem_erase.mp hpN').1
              let L : B.Walk u_i0 v := (hs0_eq_c₀ ▸ K_i0).append P_cv
              have hL_p : L.IsPath := walk_append_isPath (by
                subst hs0_eq_c₀; exact hKi0_p) hPcv_p fun z hz1 hz2 ↦ by
                simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                have hz1' : z ∈ K_i0.support := by subst hs0_eq_c₀; exact hz1
                rcases hz2 with hzc | hzr | hzv
                · exact hzc
                · exact (List.disjoint_left.mp (hP_disj hj_ne_i0)
                    (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                      (Walk.end_mem_support _))
                    (Walk.support_takeUntil_subset_support _ _ (hzr ▸ hKi0_P z hz1'))).elim
                · exact (hs0_ne_v (hKi0_mS v (hzv ▸ hz1') hvS).symm).elim
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with h1 | h2
                · exact hKi0_out z (by subst hs0_eq_c₀; exact h1)
                · exact hPcv_out z (List.mem_of_mem_tail h2)
              have h1 := dv_forward_gap_ge hD hDmax hp_ne0.symm hu_i0 hp_adj L hL_p hL_out
              have h2 :=
                dv_forward_gap_ge hD hDmax hp_ne0 hp_adj.symm hu_i0.symm L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2
              have hPlen : P_cv.length = 2 := rfl
              omega
            · have hb := hbridge_N_len (idxA j) p c₀ uj Kj hc₀S hv_ne_c₀.symm hpne hp_adj
                ((hidxA_eq j).symm ▸ huj_adj.symm) hKj_p hKj_out hKj_mS
              omega
          have hHZ' : ∀ h ∈ H', ∀ q' ∈ Z'', 5 ≤ (q' - h).val ∧ 5 ≤ (h - q').val := by
            intro h hh q' hq'
            rcases Finset.mem_image.mp hq' with ⟨j', hj', rfl⟩
            have hj'ne := (Finset.mem_erase.mp hj').1
            have hj'J := Finset.mem_of_mem_erase hj'
            simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh
            rcases hh with rfl | rfl
            · have hj'ne0 : j' ≠ i0 := fun hEq ↦ hi0_notJ (hEq ▸ hj'J)
              have hj'Iv := (Finset.mem_sdiff.mp (hJ_def ▸ hj'J)).1
              obtain ⟨hj'Sv, hj'_nov⟩ := Finset.mem_filter.mp (hIv_def ▸ hj'Iv)
              obtain ⟨hj'r_out, hv_rj'⟩ := (Finset.mem_filter.mp (hSv_def ▸ hj'Sv)).2
              obtain ⟨uj', Lj', hLj'_p, hLj'_len, huj'_adj, hLj'_s⟩ :=
                hex_pref_leg v hvQ₀ j' hj'r_out hv_rj' hj'_nov
              let W1 : B.Walk u_i0 v := (hs0_eq_c₀ ▸ K_i0).append P_cv
              have hW1_p : W1.IsPath := walk_append_isPath (by
                subst hs0_eq_c₀; exact hKi0_p) hPcv_p fun z hz1 hz2 ↦ by
                simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                have hz1' : z ∈ K_i0.support := by subst hs0_eq_c₀; exact hz1
                rcases hz2 with hzc | hzr | hzv
                · exact hzc
                · exact (List.disjoint_left.mp (hP_disj hj_ne_i0)
                    (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                      (Walk.end_mem_support _))
                    (Walk.support_takeUntil_subset_support _ _ (hzr ▸ hKi0_P z hz1'))).elim
                · exact (hs0_ne_v (hKi0_mS v (hzv ▸ hz1') hvS).symm).elim
              let L : B.Walk u_i0 uj' := W1.append Lj'
              have hL_p : L.IsPath := walk_append_isPath hW1_p hLj'_p fun z hz1 hz2 ↦ by
                rcases (hLj'_s z hz2).2 with rfl | hzP'
                · rfl
                · rw [Walk.support_append, List.mem_append] at hz1
                  rcases hz1 with hzk | hzp
                  · exact (List.disjoint_left.mp (hP_disj hj'ne0)
                      (Walk.support_takeUntil_subset_support _ _ hzP')
                      (Walk.support_takeUntil_subset_support _ _
                        (hKi0_P z (by subst hs0_eq_c₀; exact hzk)))).elim
                  · have hm := List.mem_of_mem_tail hzp
                    simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with hzc | hzr | hzv
                    · exact (hJ_noS j' hj'J c₀ (hzc ▸ hzP') hc₀S).elim
                    · exact (List.disjoint_left.mp (hP_disj hj'ne)
                        (Walk.support_takeUntil_subset_support _ _ (hzr ▸ hzP'))
                        (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                          (Walk.end_mem_support _))).elim
                    · exact (hj'_nov (hzv ▸ hzP')).elim
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with h1 | h2
                · rw [Walk.support_append, List.mem_append] at h1
                  rcases h1 with h1a | h1b
                  · exact hKi0_out z (by subst hs0_eq_c₀; exact h1a)
                  · exact hPcv_out z (List.mem_of_mem_tail h1b)
                · exact (hLj'_s z (List.mem_of_mem_tail h2)).1
              have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne0 (hidxA_inj hEq.symm)) hu_i0
                ((hidxA_eq j').symm ▸ huj'_adj) L hL_p hL_out
              have h2 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne0 (hidxA_inj hEq))
                ((hidxA_eq j').symm ▸ huj'_adj.symm) hu_i0.symm L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_append] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_append] at h2
              have hPlen : P_cv.length = 2 := rfl
              omega
            · have hb := hbridge_J_len (idxA j) c₀ uj Kj j' hc₀S hv_ne_c₀.symm hj'J
                (fun hEq ↦ hj'ne (hidxA_inj hEq)) ((hidxA_eq j).symm ▸ huj_adj.symm) hKj_p
                hKj_out hKj_mS (hKj_disj j' hj')
              omega
          by_cases hNZ'' : N''.Nonempty ∨ Z''.Nonempty
          · have h6'' := h6_spacing v hvQ₀ N'' J''
              (fun p hp ↦ by
                have hpN' := Finset.mem_of_mem_erase hp
                rw [hN'_eq] at hpN'; have := Finset.mem_of_mem_erase hpN'
                rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2)
              (fun j' hj' ↦ by
                have hj'J := Finset.mem_of_mem_erase hj'
                have hj'Iv := (Finset.mem_sdiff.mp (hJ_def ▸ hj'J)).1
                obtain ⟨hj'Sv, hnv⟩ := Finset.mem_filter.mp (hIv_def ▸ hj'Iv)
                obtain ⟨hr, hadj⟩ := (Finset.mem_filter.mp (hSv_def ▸ hj'Sv)).2
                exact ⟨hr, hadj, hnv⟩)
            have hst := card_add_card_le_sub_of_hit_ge_two (d := 2) (by omega) (by omega)
              H' N'' Z'' (Finset.insert_nonempty _ _) hNZ'' hHH' hHN' hHZ'
              h6''.1 h6''.2.1 h6''.2.2.1 h6''.2.2.2.1 h6''.2.2.2.2.1 h6''.2.2.2.2.2
            have hN'1 : 1 ≤ N'.card := Finset.card_pos.mpr
              ⟨idxA j, by rw [hN'_eq]; exact Finset.mem_erase.mpr ⟨hne_j0, hjNv⟩⟩
            have hJ1 : 1 ≤ J.card := Finset.card_pos.mpr ⟨j, hjJ⟩
            omega
          · -- `N'' = Z'' = ∅`, so `q = 5, t = 8, Nv = {idxA i0, idxA j}, J = {j}`! Use `istar`!
            have hN''0 : N'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inl h)
            have hZ''0 : Z'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inr h)
            have hN''c : N''.card = 0 := by rw [hN''0, Finset.card_empty]
            have hZ''c : Z''.card = 0 := by rw [hZ''0, Finset.card_empty]
            have hN'1 : 1 ≤ N'.card := Finset.card_pos.mpr
              ⟨idxA j, by rw [hN'_eq]; exact Finset.mem_erase.mpr ⟨hne_j0, hjNv⟩⟩
            have hJ1 : 1 ≤ J.card := Finset.card_pos.mpr ⟨j, hjJ⟩
            have hq5 : q = 5 := by omega
            have hst_notH' : idxA istar ∉ H' := by
              simp only [H', Finset.mem_insert, Finset.mem_singleton]; push Not
              exact ⟨fun h ↦ histar_ne_i0 (hidxA_inj h), fun h ↦ hj_ne_st (hidxA_inj h).symm⟩
            have hst_notNv : idxA istar ∉ Nv := fun hm ↦ by
              have h1 : idxA istar ∈ N' := by
                rw [hN'_eq]; exact Finset.mem_erase.mpr ⟨fun h ↦ histar_ne_i0 (hidxA_inj h), hm⟩
              have h2 : idxA istar ∈ N'' :=
                Finset.mem_erase.mpr ⟨fun h ↦ hj_ne_st (hidxA_inj h).symm, h1⟩
              rw [hN''0] at h2; exact Finset.notMem_empty _ h2
            let pref_s := ((P istar).takeUntil (r istar) (hr_supp istar)).takeUntil v hv_in_st
            have hpref_s_p : pref_s.IsPath := ((hP_path istar).takeUntil _).takeUntil _
            have hpref_s_pos : 1 ≤ pref_s.length := by
              by_contra h0l
              have heq : a istar = v := Walk.eq_of_length_eq_zero (p := pref_s) (by omega)
              exact hS_disj_D v hvS (heq ▸ (hidxA_eq istar ▸ dv_mem_support hD _))
            have hlen_ne1 : pref_s.length ≠ 1 := fun h1 ↦ by
              have hav := pref_s.adj_of_length_eq_one h1
              exact hst_notNv (by
                rw [hNv_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [hidxA_eq]; exact hav.symm⟩)
            obtain ⟨u_st, hau_st, tail_st, hst_def⟩ := walk_cons_of_pos pref_s hpref_s_pos
            have htail_p : tail_st.IsPath := (hst_def ▸ hpref_s_p).of_cons
            have htail_len : 1 ≤ tail_st.length := by
              rw [hst_def, Walk.length_cons] at hlen_ne1; omega
            have htail_in : ∀ z ∈ tail_st.support, z ∈ pref_s.support ∧ z ≠ a istar := fun z hz ↦ by
              have hz1 : z ∈ pref_s.support := by
                rw [hst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
              refine ⟨hz1, fun hEq ↦ ?_⟩
              have hnd := (hst_def ▸ hpref_s_p).support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
            have htail_out : ∀ z ∈ tail_st.support, z ∉ D.support := fun z hz hzD ↦
              (htail_in z hz).2 (hP_meet_D istar z
                (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                  (Walk.support_takeUntil_subset_support _ hv_in_st (htail_in z hz).1)) hzD)
            have htail_noc₀ : c₀ ∉ tail_st.support := fun hc ↦
              List.disjoint_left.mp (hP_disj histar_ne_i0)
                (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                  (Walk.support_takeUntil_subset_support _ hv_in_st (htail_in c₀ hc).1))
                (Walk.support_takeUntil_subset_support _ _ hc₀_in_i0)
            -- `dist(idxA istar, idxA i0) ≥ 4` via `tail_st ++ (v — c₀) ++ K_i0.reverse`!
            have hd_st0 : 4 ≤ (idxA istar - idxA i0).val ∧ 4 ≤ (idxA i0 - idxA istar).val := by
              let W1 : B.Walk u_st c₀ := tail_st.append (Walk.cons hc₀v.symm .nil)
              have hW1_p : W1.IsPath := walk_append_isPath htail_p
                (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv_ne_c₀])) fun z hz1 hz2 ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hz2
                  rcases hz2 with rfl | rfl
                  · rfl
                  · exact (htail_noc₀ hz1).elim
              let K_i0' : B.Walk u_i0 c₀ := hs0_eq_c₀ ▸ K_i0
              have hKi0'_p : K_i0'.IsPath := by subst hs0_eq_c₀; exact hKi0_p
              let L : B.Walk u_st u_i0 := W1.append K_i0'.reverse
              have hL_p : L.IsPath := walk_append_isPath hW1_p hKi0'_p.reverse fun z hz1 hz2 ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz2
                have hz2' : z ∈ K_i0.support := by subst hs0_eq_c₀; exact hz2
                rw [Walk.support_append, List.mem_append] at hz1
                rcases hz1 with hzt | hzc
                · exact (List.disjoint_left.mp (hP_disj histar_ne_i0)
                    (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                      (Walk.support_takeUntil_subset_support _ hv_in_st (htail_in z hzt).1))
                    (Walk.support_takeUntil_subset_support _ _ (hKi0_P z hz2'))).elim
                · have hm := List.mem_of_mem_tail hzc
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hm
                  rcases hm with hzv | hzc
                  · exact (hs0_ne_v (hKi0_mS v (hzv ▸ hz2') hvS).symm).elim
                  · exact hzc
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with h1 | h2
                · rw [Walk.support_append, List.mem_append] at h1
                  rcases h1 with h1a | h1b
                  · exact htail_out z h1a
                  · have hm := List.mem_of_mem_tail h1b
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with hzv | hzc
                    · exact hzv ▸ hS_disj_D v hvS
                    · exact hzc ▸ hS_disj_D c₀ hc₀S
                · have hm := List.mem_of_mem_tail h2
                  rw [Walk.support_reverse, List.mem_reverse] at hm
                  exact hKi0_out z (by subst hs0_eq_c₀; exact hm)
              have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ histar_ne_i0 (hidxA_inj hEq))
                ((hidxA_eq istar).symm ▸ hau_st) hu_i0.symm L hL_p hL_out
              have h2 := dv_forward_gap_ge hD hDmax (fun hEq ↦ histar_ne_i0 (hidxA_inj hEq.symm))
                hu_i0 ((hidxA_eq istar).symm ▸ hau_st).symm L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_append, Walk.length_reverse,
                Walk.length_cons, Walk.length_nil] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                Walk.length_reverse, Walk.length_cons, Walk.length_nil] at h2
              omega
            -- `dist(idxA istar, idxA j) ≥ 4` via `tail_st ++ (v — c₀) ++ Kj.reverse`!
            have hd_stj : 4 ≤ (idxA istar - idxA j).val ∧ 4 ≤ (idxA j - idxA istar).val := by
              let W1 : B.Walk u_st c₀ := tail_st.append (Walk.cons hc₀v.symm .nil)
              have hW1_p : W1.IsPath := walk_append_isPath htail_p
                (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv_ne_c₀])) fun z hz1 hz2 ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hz2
                  rcases hz2 with rfl | rfl
                  · rfl
                  · exact (htail_noc₀ hz1).elim
              let L : B.Walk u_st uj := W1.append Kj.reverse
              have hL_p : L.IsPath := walk_append_isPath hW1_p hKj_p.reverse fun z hz1 hz2 ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz2
                have hz2' : z ∈ Lj.support := by
                  dsimp only [Kj] at hz2; rwa [Walk.support_reverse, List.mem_reverse] at hz2
                rw [Walk.support_append, List.mem_append] at hz1
                rcases hz1 with hzt | hzc
                · rcases (hLj_s z hz2').2 with rfl | hzPj
                  · exact (htail_noc₀ hzt).elim
                  · exact (List.disjoint_left.mp (hP_disj hj_ne_st.symm)
                      (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                        (Walk.support_takeUntil_subset_support _ hv_in_st (htail_in z hzt).1))
                      (Walk.support_takeUntil_subset_support _ _ hzPj)).elim
                · have hm := List.mem_of_mem_tail hzc
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hm
                  rcases hm with hzv | hzc
                  · rcases (hLj_s v (hzv ▸ hz2')).2 with hvc | hvp
                    · exact (hv_ne_c₀ hvc).elim
                    · exact (hj_nov hvp).elim
                  · exact hzc
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with h1 | h2
                · rw [Walk.support_append, List.mem_append] at h1
                  rcases h1 with h1a | h1b
                  · exact htail_out z h1a
                  · have hm := List.mem_of_mem_tail h1b
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with hzv | hzc
                    · exact hzv ▸ hS_disj_D v hvS
                    · exact hzc ▸ hS_disj_D c₀ hc₀S
                · have hm := List.mem_of_mem_tail h2
                  rw [Walk.support_reverse, List.mem_reverse] at hm
                  exact hKj_out z hm
              have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj_ne_st (hidxA_inj hEq.symm))
                ((hidxA_eq istar).symm ▸ hau_st) ((hidxA_eq j).symm ▸ huj_adj) L hL_p hL_out
              have h2 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj_ne_st (hidxA_inj hEq))
                ((hidxA_eq j).symm ▸ huj_adj.symm) ((hidxA_eq istar).symm ▸ hau_st).symm
                L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_append, Walk.length_reverse,
                Walk.length_cons, Walk.length_nil] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                Walk.length_reverse, Walk.length_cons, Walk.length_nil] at h2
              omega
            let H3 := insert (idxA istar) H'
            have hH3_card : H3.card = 3 := by
              rw [Finset.card_insert_of_notMem hst_notH', hH'_card]
            have hpack3 := card_hit_mul_le_of_spacing (d := 2) (by omega) (by omega) H3 ∅ ∅
              (Finset.insert_nonempty _ _)
              (fun h1 hh1 h2 hh2 hne ↦ by
                rw [Finset.mem_insert] at hh1 hh2
                rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
                · exact (hne rfl).elim
                · simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh2'
                  rcases hh2' with rfl | rfl
                  · exact hd_st0.2
                  · exact hd_stj.2
                · simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh1'
                  rcases hh1' with rfl | rfl
                  · exact hd_st0.1
                  · exact hd_stj.1
                · exact hHH' h1 hh1' h2 hh2' hne)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            rw [hH3_card] at hpack3; omega
      · -- `idxA j ∉ Nv ∨ j ∉ J`: `hclose_d2_drop1` closes immediately!
        have hdrop : Nv.card + J.card ≤ (Nv.erase (idxA j)).card + (J.erase j).card + 1 := by
          by_cases h1 : idxA j ∈ Nv
          · have h2 : j ∉ J := fun hjJ ↦ hboth ⟨h1, hjJ⟩
            rw [Finset.card_erase_of_mem h1, Finset.erase_eq_of_notMem h2]
            have := Finset.card_pos.mpr ⟨idxA j, h1⟩; omega
          · rw [Finset.erase_eq_of_notMem h1]
            by_cases h2 : j ∈ J
            · rw [Finset.card_erase_of_mem h2]; have := Finset.card_pos.mpr ⟨j, h2⟩; omega
            · rw [Finset.erase_eq_of_notMem h2]; omega
        refine hclose_d2_drop1 (idxA j) (Nv.erase (idxA j)) (J.erase j)
          (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdrop ?_ ?_
        · intro p hp
          have hpne := (Finset.mem_erase.mp hp).1
          have hpNv := Finset.mem_of_mem_erase hp
          have hp_adj : B.Adj v (dv D hD p) := by
            rw [hNv_def] at hpNv; exact (Finset.mem_filter.mp hpNv).2
          have hb := hbridge_N_len (idxA j) p c₀ uj Kj hc₀S hv_ne_c₀.symm hpne hp_adj
            ((hidxA_eq j).symm ▸ huj_adj.symm) hKj_p hKj_out hKj_mS
          exact ⟨hpne, by omega, by omega⟩
        · intro j' hj'
          have hj'ne := (Finset.mem_erase.mp hj').1
          have hj'J := Finset.mem_of_mem_erase hj'
          have hb := hbridge_J_len (idxA j) c₀ uj Kj j' hc₀S hv_ne_c₀.symm hj'J
            (fun hEq ↦ hj'ne (hidxA_inj hEq)) ((hidxA_eq j).symm ▸ huj_adj.symm) hKj_p
            hKj_out hKj_mS (hKj_disj j' hj')
          exact ⟨fun hEq ↦ hj'ne (hidxA_inj hEq), by omega, by omega⟩
    · -- Subbranch A2: `Sc_clean = ∅`, so `Sc ⊆ {i0, istar}`, `Sc.card ≤ 2`, `Nc.card ≥ q - 2`.
      have hSc_cl0 : Sc_clean = ∅ := Finset.not_nonempty_iff_eq_empty.mp hclean_ne
      have hSc_sub : Sc ⊆ {i0, istar} := by
        have h := hSc_bad_sub; rw [hSc_cl0, Finset.sdiff_empty] at h; exact h
      have hSc_le2 : Sc.card ≤ 2 := (Finset.card_le_card hSc_sub).trans (Finset.card_le_two)
      by_cases hNc_out : (Nc \ Nv).Nonempty
      · -- `∃ p ∈ Nc \ Nv`: if `∃ p ∈ Nc \ (Nv ∪ Z')`, `H' = {idxA i0, p}` closes; else `Sc =
        -- {i0, istar}`!
        by_cases hNc_clean : ∃ p ∈ Nc, p ∉ Nv ∧ p ∉ Z'
        · obtain ⟨p, hpNc, hp_notNv, hp_notZ'⟩ := hNc_clean
          have hcp : B.Adj c₀ (dv D hD p) := (Finset.mem_filter.mp hpNc).2
          have hp_ne0 : p ≠ idxA i0 := fun hEq ↦ hp_notNv (hEq ▸ hi0_mem_Nv)
          let H' : Finset (ZMod D.length) := {idxA i0, p}
          have hH'_card : H'.card = 2 := Finset.card_pair hp_ne0.symm
          have hdist_p : ∀ p' ∈ Nv, p' ≠ p → 3 ≤ (p' - p).val ∧ 3 ≤ (p - p').val := fun
            p' hp' hne ↦ by
            have hp'_adj : B.Adj v (dv D hD p') := by
              rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
            have hb := hbridge_N_len p p' c₀ c₀ .nil hc₀S hv_ne_c₀.symm hne hp'_adj hcp.symm
              Walk.IsPath.nil (by simp [hS_disj_D c₀ hc₀S]) (by simp)
            omega
          have hb := card_add_card_add_hit_le_sub_two_mul (d := 1) (by omega) (by omega)
            H' N' Z' (Finset.insert_nonempty _ _)
            (fun h1 hh1 h2 hh2 hne ↦ by
              simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh1 hh2
              rcases hh1 with rfl | rfl <;> rcases hh2 with rfl | rfl
              · exact (hne rfl).elim
              · exact (hdist_p (idxA i0) hi0_mem_Nv hp_ne0.symm).2
              · exact (hdist_p (idxA i0) hi0_mem_Nv hp_ne0.symm).1
              · exact (hne rfl).elim)
            (fun h hh p' hp' ↦ by
              simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with rfl | rfl
              · exact hHN (idxA i0) (by rw [hH_eq]; exact Finset.mem_singleton_self _) p' hp'
              · have hp'Nv : p' ∈ Nv := by rw [hN'_eq] at hp'; exact Finset.mem_of_mem_erase hp'
                exact hdist_p p' hp'Nv (fun hEq ↦ hp_notNv (hEq ▸ hp'Nv)))
            (fun h hh q' hq' ↦ by
              simp only [H', Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with rfl | hEq
              · exact hHZ (idxA i0) (by rw [hH_eq]; exact Finset.mem_singleton_self _) q' hq'
              · rcases Finset.mem_image.mp (hZ'_def ▸ hq') with ⟨j, hjJ, rfl⟩
                have hb' := hbridge_J_len p c₀ c₀ .nil j hc₀S hv_ne_c₀.symm hjJ
                  (fun hEq' ↦ hp_notZ' (hEq' ▸ hq')) hcp.symm Walk.IsPath.nil
                  (by simp [hS_disj_D c₀ hc₀S]) (by simp)
                  (fun z hz hzP ↦ by
                    simp only [Walk.support_nil, List.mem_singleton] at hz
                    exact hJ_noS j hjJ c₀ (hz ▸ hzP) hc₀S)
                rw [hEq]; omega)
            h6v.1 h6v.2.1 h6v.2.2.1 h6v.2.2.2.1 h6v.2.2.2.2.1 h6v.2.2.2.2.2
          rw [hH'_card] at hb; omega
        · -- Every `p ∈ Nc` lies in `Nv ∪ Z'`, so `Nc.card ≤ q - 2`, hence `Sc = {i0, istar}`!
          push Not at hNc_clean
          have hNc_sub : Nc ⊆ Nv ∪ Z' := fun p hp ↦ by
            rw [Finset.mem_union]; by_cases h : p ∈ Nv
            · exact Or.inl h
            · exact Or.inr (hNc_clean p hp h)
          have hNc_le : Nc.card ≤ Nv.card + Z'.card :=
            (Finset.card_le_card hNc_sub).trans (Finset.card_union_le _ _)
          have hSc2 : Sc.card = 2 := by omega
          have hSc_eq : Sc = {i0, istar} :=
            Finset.eq_of_subset_of_card_le hSc_sub (by
              rw [Finset.card_pair histar_ne_i0.symm]; omega)
          have hi0_Sc : i0 ∈ Sc := by rw [hSc_eq]; exact Finset.mem_insert_self _ _
          obtain ⟨hi0r_out, hc₀_ri0⟩ := (Finset.mem_filter.mp hi0_Sc).2
          have hv_ri0 : B.Adj v (r i0) := by
            have hm := hIhit_sub_Iv (by rw [hIhit_eq]; exact Finset.mem_singleton_self _)
            have hm' := (Finset.mem_filter.mp (hIv_def ▸ hm)).1
            exact (Finset.mem_filter.mp (hSv_def ▸ hm')).2.2
          obtain ⟨p, hp_out⟩ := hNc_out
          obtain ⟨hpNc, hp_notNv⟩ := Finset.mem_sdiff.mp hp_out
          have hcp : B.Adj c₀ (dv D hD p) := (Finset.mem_filter.mp hpNc).2
          have hpZ' : p ∈ Z' := hNc_clean p hpNc hp_notNv
          rcases Finset.mem_image.mp (hZ'_def ▸ hpZ') with ⟨jp, hjpJ, rfl⟩
          -- `v — r i0 — c₀` has length 2 and avoids `D` and `pref j'` for ALL `j' ∈ J`!
          let P_cv : B.Walk c₀ v := Walk.cons hc₀_ri0 (Walk.cons hv_ri0.symm .nil)
          have hPcv_p : P_cv.IsPath := by
            refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil fun h ↦ ?_) fun h ↦ ?_
            · rw [Walk.support_nil, List.mem_singleton] at h
              exact hQ₀_disj_Rout v hvQ₀ (h ▸ hi0r_out)
            · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at h
              rcases h with h1 | h2
              · exact hQ₀_disj_Rout c₀ hc₀Q₀ (h1 ▸ hi0r_out)
              · exact hv_ne_c₀ h2.symm
          have hPcv_out : ∀ z ∈ P_cv.support, z ∉ D.support := fun z hz ↦ by
            simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with h1 | h2 | h3
            · exact h1 ▸ hS_disj_D c₀ hc₀S
            · exact h2 ▸ hRout_disj_D (r i0) hi0r_out
            · exact h3 ▸ hS_disj_D v hvS
          have hdrop : Nv.card + J.card ≤ Nv.card + (J.erase jp).card + 1 := by
            rw [Finset.card_erase_of_mem hjpJ]; have := Finset.card_pos.mpr ⟨jp, hjpJ⟩; omega
          refine hclose_d2_drop1 (idxA jp) Nv (J.erase jp) (Finset.Subset.refl _)
            (Finset.erase_subset _ _) hdrop ?_ ?_
          · intro p' hp'
            have hne : p' ≠ idxA jp := fun hEq ↦ hp_notNv (hEq ▸ hp')
            have hp'_adj : B.Adj v (dv D hD p') := by
              rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
            have h1 := dv_forward_gap_ge hD hDmax hne.symm hcp.symm hp'_adj P_cv hPcv_p hPcv_out
            have h2 := dv_forward_gap_ge hD hDmax hne hp'_adj.symm hcp P_cv.reverse hPcv_p.reverse
              (fun z hz ↦ hPcv_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            have hPlen : P_cv.length = 2 := rfl
            rw [Walk.length_reverse] at h2
            exact ⟨hne, by omega, by omega⟩
          · intro j' hj'
            have hj'ne := (Finset.mem_erase.mp hj').1
            have hj'J := Finset.mem_of_mem_erase hj'
            have hj'ne0 : j' ≠ i0 := fun hEq ↦ hi0_notJ (hEq ▸ hj'J)
            have hj'Iv := (Finset.mem_sdiff.mp (hJ_def ▸ hj'J)).1
            obtain ⟨hj'Sv, hj'_nov⟩ := Finset.mem_filter.mp (hIv_def ▸ hj'Iv)
            obtain ⟨hj'r_out, hv_rj'⟩ := (Finset.mem_filter.mp (hSv_def ▸ hj'Sv)).2
            obtain ⟨uj', Lj', hLj'_p, hLj'_len, huj'_adj, hLj'_s⟩ :=
              hex_pref_leg v hvQ₀ j' hj'r_out hv_rj' hj'_nov
            let L : B.Walk c₀ uj' := P_cv.append Lj'
            have hL_p : L.IsPath := walk_append_isPath hPcv_p hLj'_p fun z hz1 hz2 ↦ by
              rcases (hLj'_s z hz2).2 with rfl | hzP'
              · rfl
              · simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz1
                rcases hz1 with hzc | hzr | hzv
                · exact (hJ_noS j' hj'J c₀ (hzc ▸ hzP') hc₀S).elim
                · exact (List.disjoint_left.mp (hP_disj hj'ne0)
                    (Walk.support_takeUntil_subset_support _ _ (hzr ▸ hzP'))
                    (Walk.support_takeUntil_subset_support (P i0) (hr_supp i0)
                      (Walk.end_mem_support _))).elim
                · exact (hj'_nov (hzv ▸ hzP')).elim
            have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with h1 | h2
              · exact hPcv_out z h1
              · exact (hLj'_s z (List.mem_of_mem_tail h2)).1
            have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne (hidxA_inj hEq.symm))
              hcp.symm ((hidxA_eq j').symm ▸ huj'_adj) L hL_p hL_out
            have h2 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne (hidxA_inj hEq))
              ((hidxA_eq j').symm ▸ huj'_adj.symm) hcp L.reverse hL_p.reverse
              (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2
            have hPlen : P_cv.length = 2 := rfl
            exact ⟨fun hEq ↦ hj'ne (hidxA_inj hEq), by omega, by omega⟩
      · -- `Nc ⊆ Nv`: pairwise `dist ≥ 3` forces `q = 4, Nc.card = 2, Sc = {i0, istar}` → `dist ≥
        -- 4`!
        have hNc_sub_Nv : Nc ⊆ Nv := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hNc_out)
        have hNc_le : Nc.card ≤ Nv.card := Finset.card_le_card hNc_sub_Nv
        have hNc_ge : q - 2 ≤ Nc.card := by omega
        have hpack := card_hit_mul_le_of_spacing (d := 1) (by omega) (by omega) Nc ∅ ∅
          (Finset.card_pos.mp (by omega))
          (fun h1 hh1 h2 hh2 hne ↦ by
            have h1c : B.Adj c₀ (dv D hD h1) := (Finset.mem_filter.mp hh1).2
            have h2v : B.Adj v (dv D hD h2) := by
              have := hNc_sub_Nv hh2; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have hb := hbridge_N_len h1 h2 c₀ c₀ .nil hc₀S hv_ne_c₀.symm hne.symm h2v h1c.symm
              Walk.IsPath.nil (by simp [hS_disj_D c₀ hc₀S]) (by simp)
            omega)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        have hq4 : q = 4 := by omega
        have hSc2 : Sc.card = 2 := by omega
        have hSc_eq : Sc = {i0, istar} :=
          Finset.eq_of_subset_of_card_le hSc_sub (by rw [Finset.card_pair histar_ne_i0.symm]; omega)
        have hi0_Sc : i0 ∈ Sc := by rw [hSc_eq]; exact Finset.mem_insert_self _ _
        obtain ⟨hi0r_out, hc₀_ri0⟩ := (Finset.mem_filter.mp hi0_Sc).2
        have hv_ri0 : B.Adj v (r i0) := by
          have hm := hIhit_sub_Iv (by rw [hIhit_eq]; exact Finset.mem_singleton_self _)
          have hm' := (Finset.mem_filter.mp (hIv_def ▸ hm)).1
          exact (Finset.mem_filter.mp (hSv_def ▸ hm')).2.2
        obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < Nc.card)
        have h1c : B.Adj c₀ (dv D hD p1) := (Finset.mem_filter.mp hp1).2
        have h2v : B.Adj v (dv D hD p2) := by
          have := hNc_sub_Nv hp2; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
        let P_cv : B.Walk c₀ v := Walk.cons hc₀_ri0 (Walk.cons hv_ri0.symm .nil)
        have hPcv_p : P_cv.IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil fun h ↦ ?_) fun h ↦ ?_
          · rw [Walk.support_nil, List.mem_singleton] at h
            exact hQ₀_disj_Rout v hvQ₀ (h ▸ hi0r_out)
          · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at h
            rcases h with h1 | h2
            · exact hQ₀_disj_Rout c₀ hc₀Q₀ (h1 ▸ hi0r_out)
            · exact hv_ne_c₀ h2.symm
        have hPcv_out : ∀ z ∈ P_cv.support, z ∉ D.support := fun z hz ↦ by
          simp only [P_cv, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with h1 | h2 | h3
          · exact h1 ▸ hS_disj_D c₀ hc₀S
          · exact h2 ▸ hRout_disj_D (r i0) hi0r_out
          · exact h3 ▸ hS_disj_D v hvS
        have h1 := dv_forward_gap_ge hD hDmax hp12 h1c.symm h2v P_cv hPcv_p hPcv_out
        have h2 := dv_forward_gap_ge hD hDmax hp12.symm h2v.symm h1c P_cv.reverse hPcv_p.reverse
          (fun z hz ↦ hPcv_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        have hPlen : P_cv.length = 2 := rfl
        rw [Walk.length_reverse] at h2
        have := hgap_sum p2 p1 hp12.symm; omega
  · -- Branch B: `∃ v₂ ∈ Q₀ \ S` with `deg_{Q₀}(v₂) = 1` and `B.Adj v₂ (dv D hD p₂_ex)`.
    -- Step 1: check if ANY vertex of `Q₀ \ S` lies in `⋃_{j ∈ J} pref j`.
    by_cases hJ_hit_ext : ∃ w ∈ Q₀, w ∉ S ∧ ∃ j ∈ J, w ∈ ((P j).takeUntil (r j) (hr_supp j)).support
    · obtain ⟨w_raw, hwQ₀, hw_notS, j_raw, hj_raw, hw_raw_P⟩ := hJ_hit_ext
      obtain ⟨W0⟩ := hQ₀_conn ⟨c₀, hc₀Q₀⟩ ⟨w_raw, hwQ₀⟩
      let W : B.Walk c₀ w_raw := W0.toPath.1.map (Embedding.induce (G := B) (Q₀ : Set V)).toHom
      have hW_p : W.IsPath := W0.toPath.2.map (Embedding.induce (G := B) (Q₀ : Set V)).injective
      have hW_Q₀ : ∀ z ∈ W.support, z ∈ Q₀ := fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz; exact x.2
      have hW_nov : v ∉ W.support := by
        intro hvW
        -- `W` starts at `c₀`, ends at `w_raw ∉ S`, so if `v ∈ W.support` then `W.dropUntil v`
        -- must leave `S` from `v ≠ c₀`, contradicting `hS_closed`!
        let Wsuf := W.dropUntil v hvW
        have hWsuf_ne : ∃ z ∈ Wsuf.support, z ∉ S := ⟨w_raw, Walk.end_mem_support _, hw_notS⟩
        obtain ⟨z_out, hz_supp, hz_notS, hz_first⟩ :=
          exists_first_mem_walk Wsuf (fun z ↦ z ∉ S) hWsuf_ne
        let pref_out := Wsuf.takeUntil z_out hz_supp
        have hpo_pos : 1 ≤ pref_out.length := by
          by_contra h0l
          exact hz_notS (Walk.eq_of_length_eq_zero (p := pref_out) (by omega) ▸ hvS)
        obtain ⟨u_prev, hu_adj_rev, tail_rev, hp_rev⟩ :=
          walk_cons_of_pos pref_out.reverse (by rw [Walk.length_reverse]; exact hpo_pos)
        have hu_adj : B.Adj u_prev z_out := hu_adj_rev.symm
        have hu_in_po : u_prev ∈ pref_out.support := by
          have hm : u_prev ∈ pref_out.reverse.support := by
            rw [hp_rev, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
          rwa [Walk.support_reverse, List.mem_reverse] at hm
        have hu_ne_z : u_prev ≠ z_out := hu_adj.ne
        have hu_in_S : u_prev ∈ S := by
          by_contra hnotS; exact hu_ne_z (hz_first u_prev hu_in_po hnotS)
        have hu_ne_c₀ : u_prev ≠ c₀ := by
          intro hEq
          have hc₀_in_suf : c₀ ∈ Wsuf.support :=
            hEq ▸ Walk.support_takeUntil_subset_support Wsuf hz_supp hu_in_po
          have hnd := hW_p.support_nodup
          have hsplit := Walk.take_spec W hvW
          have hsupp_eq : W.support = (W.takeUntil v hvW).support ++ Wsuf.support.tail := by
            conv_lhs => rw [← hsplit]; rw [Walk.support_append]
          rw [hsupp_eq, List.nodup_append] at hnd
          have hc₀_tail : c₀ ∈ Wsuf.support.tail := by
            have hcons := (List.cons_head_tail (Walk.support_ne_nil Wsuf)).symm
            rw [Walk.head_support] at hcons
            rw [hcons, List.mem_cons] at hc₀_in_suf
            exact hc₀_in_suf.resolve_left hv_ne_c₀.symm
          exact hnd.2.2 c₀ (Walk.start_mem_support _) c₀ hc₀_tail rfl
        have hzQ₀ : z_out ∈ Q₀ := hW_Q₀ z_out
          (Walk.support_dropUntil_subset_support W hvW hz_supp)
        exact hz_notS (hS_closed u_prev hu_in_S hu_ne_c₀ z_out hzQ₀ hu_adj)
      obtain ⟨w, hw_supp, ⟨j, hjJ, hw_Pj⟩, hw_first⟩ := exists_first_mem_walk W
        (fun z ↦ ∃ j ∈ J, z ∈ ((P j).takeUntil (r j) (hr_supp j)).support)
        ⟨w_raw, Walk.end_mem_support _, j_raw, hj_raw, hw_raw_P⟩
      let W_cw := W.takeUntil w hw_supp
      have hWcw_p : W_cw.IsPath := hW_p.takeUntil _
      have hWcw_pos : 1 ≤ W_cw.length := by
        by_contra h0l
        exact hJ_noS j hjJ c₀ (Walk.eq_of_length_eq_zero (p := W_cw) (by omega) ▸ hw_Pj) hc₀S
      have hWcw_nov : v ∉ W_cw.support := fun hv ↦
        hW_nov (Walk.support_takeUntil_subset_support W hw_supp hv)
      let suf_j := ((P j).takeUntil (r j) (hr_supp j)).dropUntil w hw_Pj
      have hsuf_p : suf_j.IsPath := ((hP_path j).takeUntil _).dropUntil _
      have hsuf_pos : 1 ≤ suf_j.length := by
        by_contra h0l
        have hw_Q : w ∈ Q₀ :=
          hW_Q₀ w (Walk.support_takeUntil_subset_support W hw_supp (Walk.end_mem_support _))
        have hr_out : r j ∈ Rout := by
          have hjIv := (Finset.mem_sdiff.mp (hJ_def ▸ hjJ)).1
          have hjSv := (Finset.mem_filter.mp (hIv_def ▸ hjIv)).1
          exact (Finset.mem_filter.mp (hSv_def ▸ hjSv)).2.1
        exact hQ₀_disj_Rout w hw_Q (Walk.eq_of_length_eq_zero (p := suf_j) (by omega) ▸ hr_out)
      have hv_rj : B.Adj v (r j) := by
        have hjIv := (Finset.mem_sdiff.mp (hJ_def ▸ hjJ)).1
        have hjSv := (Finset.mem_filter.mp (hIv_def ▸ hjIv)).1
        exact (Finset.mem_filter.mp (hSv_def ▸ hjSv)).2.2
      let W1 : B.Walk c₀ (r j) := W_cw.append suf_j
      have hW1_p : W1.IsPath := walk_append_isPath hWcw_p hsuf_p fun z hz1 hz2 ↦
        hw_first z hz1 ⟨j, hjJ, Walk.support_dropUntil_subset_support _ hw_Pj hz2⟩
      let P_cv : B.Walk c₀ v := W1.append (Walk.cons hv_rj.symm .nil)
      have hPcv_p : P_cv.IsPath := walk_append_isPath hW1_p
        (Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_singleton]
          exact hv_rj.ne.symm))
        fun z hz1 hz2 ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz2
          rcases hz2 with hzr | hzv
          · exact hzr
          · rw [Walk.support_append, List.mem_append] at hz1
            rcases hz1 with h1 | h2
            · exact (hWcw_nov (hzv ▸ h1)).elim
            · exact (hJ_noS j hjJ v (hzv ▸ Walk.support_dropUntil_subset_support _ hw_Pj
                (List.mem_of_mem_tail h2)) hvS).elim
      have hPcv_len : 3 ≤ P_cv.length := by
        dsimp only [P_cv, W1]
        rw [Walk.length_append, Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
      have hPcv_out : ∀ z ∈ P_cv.support, z ∉ D.support := fun z hz ↦ by
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · rw [Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · exact hQ₀_disj_D z (hW_Q₀ z (Walk.support_takeUntil_subset_support W hw_supp h1a))
          · have hm := Walk.support_dropUntil_subset_support _ hw_Pj (List.mem_of_mem_tail h1b)
            intro hzD
            have heq := hP_meet_D j z (Walk.support_takeUntil_subset_support _ _ hm) hzD
            have ha_in_W : a j ∈ W_cw.support := by
              -- `a j` is the start of `pref j`, so if `a j ∈ suf_j.support` then `w = a j`
              -- (contradicts `w ∈ Q₀`)!
              have hnd := ((hP_path j).takeUntil (hr_supp j)).support_nodup
              have hsp := Walk.take_spec ((P j).takeUntil (r j) (hr_supp j)) hw_Pj
              have hsupp : ((P j).takeUntil (r j) (hr_supp j)).support =
                  (((P j).takeUntil (r j) (hr_supp j)).takeUntil w hw_Pj).support ++
                    suf_j.support.tail := by
                conv_lhs => rw [← hsp]; rw [Walk.support_append]
              rw [hsupp, List.nodup_append] at hnd
              have hzm : z ∈ suf_j.support.tail := by
                have hcons := (List.cons_head_tail (Walk.support_ne_nil suf_j)).symm
                rw [Walk.head_support] at hcons
                have hm2 := List.mem_of_mem_tail h1b
                rw [hcons, List.mem_cons] at hm2
                rcases hm2 with rfl | htail
                · exact (hQ₀_disj_D z (hW_Q₀ z (Walk.support_takeUntil_subset_support W hw_supp
                    (Walk.end_mem_support _))) hzD).elim
                · exact htail
              exact (hnd.2.2 (a j) (Walk.start_mem_support _) (a j) (heq ▸ hzm) rfl).elim
            exact hQ₀_disj_D (a j) (hW_Q₀ (a j) (Walk.support_takeUntil_subset_support W hw_supp
              ha_in_W))
              (heq ▸ hzD)
        · have hm := List.mem_of_mem_tail h2
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          rcases hm with hzr | hzv
          · have hjIv := (Finset.mem_sdiff.mp (hJ_def ▸ hjJ)).1
            have hjSv := (Finset.mem_filter.mp (hIv_def ▸ hjIv)).1
            exact hzr ▸ hRout_disj_D (r j) (Finset.mem_filter.mp (hSv_def ▸ hjSv)).2.1
          · exact hzv ▸ hS_disj_D v hvS
      -- Take the FIRST hit `z_k` of `W_cw` along `K_i0`: `K_pre ++ W_post ++ suf_j ++ (r j — v)`
      -- is a simple path `u_i0 → v` of length `≥ 3`, giving `d_eff = 3` on `{idxA i0}`!
      have hj_ne_i0 : j ≠ i0 := fun hEq ↦ hi0_notJ (hEq ▸ hjJ)
      let K_i0' : B.Walk u_i0 c₀ := hs0_eq_c₀ ▸ K_i0
      have hKi0'_p : K_i0'.IsPath := by subst hs0_eq_c₀; exact hKi0_p
      have hKi0'_in : ∀ z ∈ K_i0'.support, z ∈ K_i0.support := fun z hz ↦ by
        subst hs0_eq_c₀; exact hz
      obtain ⟨z_k, hzk_K, hzk_W, hzk_first⟩ := exists_first_mem_walk K_i0'
        (fun z ↦ z ∈ W_cw.support) ⟨c₀, Walk.end_mem_support _, Walk.start_mem_support _⟩
      let K_pre : B.Walk u_i0 z_k := K_i0'.takeUntil z_k hzk_K
      let W_post : B.Walk z_k w := W_cw.dropUntil z_k hzk_W
      have hKpre_p : K_pre.IsPath := hKi0'_p.takeUntil _
      have hWpost_p : W_post.IsPath := hWcw_p.dropUntil _
      have hWpost_pos : 1 ≤ W_post.length := by
        by_contra h0l
        have heq : z_k = w := Walk.eq_of_length_eq_zero (p := W_post) (by omega)
        exact List.disjoint_left.mp (hP_disj hj_ne_i0)
          (Walk.support_takeUntil_subset_support _ _ (heq ▸ hw_Pj))
          (Walk.support_takeUntil_subset_support _ _ (hKi0_P z_k (hKi0'_in z_k hzk_K)))
      let M1 : B.Walk u_i0 w := K_pre.append W_post
      have hM1_p : M1.IsPath := walk_append_isPath hKpre_p hWpost_p fun z hz1 hz2 ↦
        hzk_first z hz1 (Walk.support_dropUntil_subset_support W_cw hzk_W hz2)
      let M2 : B.Walk u_i0 (r j) := M1.append suf_j
      have hM2_p : M2.IsPath := walk_append_isPath hM1_p hsuf_p fun z hz1 hz2 ↦ by
        rw [Walk.support_append, List.mem_append] at hz1
        rcases hz1 with hzk | hzw
        · exact (List.disjoint_left.mp (hP_disj hj_ne_i0)
            (Walk.support_takeUntil_subset_support _ _
              (Walk.support_dropUntil_subset_support _ hw_Pj hz2))
            (Walk.support_takeUntil_subset_support _ _
              (hKi0_P z (hKi0'_in z (Walk.support_takeUntil_subset_support K_i0' hzk_K hzk))))).elim
        · exact hw_first z
            (Walk.support_dropUntil_subset_support W_cw hzk_W (List.mem_of_mem_tail hzw))
            ⟨j, hjJ, Walk.support_dropUntil_subset_support _ hw_Pj hz2⟩
      let L_full : B.Walk u_i0 v := M2.append (Walk.cons hv_rj.symm .nil)
      have hLfull_p : L_full.IsPath := walk_append_isPath hM2_p
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv_rj.ne.symm])) fun z hz1 hz2 ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz2
          rcases hz2 with hzr | hzv
          · exact hzr
          · rw [Walk.support_append, List.mem_append] at hz1
            rcases hz1 with h1 | h2
            · rw [Walk.support_append, List.mem_append] at h1
              rcases h1 with h1a | h1b
              · exact (hs0_ne_v (hKi0_mS v
                  (hKi0'_in v (hzv ▸ Walk.support_takeUntil_subset_support K_i0' hzk_K h1a))
                  hvS).symm).elim
              · exact (hWcw_nov (hzv ▸ Walk.support_dropUntil_subset_support W_cw hzk_W
                  (List.mem_of_mem_tail h1b))).elim
            · exact (hJ_noS j hjJ v (hzv ▸ Walk.support_dropUntil_subset_support _ hw_Pj
                (List.mem_of_mem_tail h2)) hvS).elim
      have hLfull_len : 3 ≤ L_full.length := by
        dsimp only [L_full, M2, M1]
        rw [Walk.length_append, Walk.length_append, Walk.length_append,
          Walk.length_cons, Walk.length_nil]
        omega
      have hLfull_out : ∀ z ∈ L_full.support, z ∉ D.support := fun z hz ↦ by
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · rw [Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · rw [Walk.support_append, List.mem_append] at h1a
            rcases h1a with h1a1 | h1a2
            · exact hKi0_out z (hKi0'_in z (Walk.support_takeUntil_subset_support K_i0' hzk_K h1a1))
            · exact hQ₀_disj_D z (hW_Q₀ z (Walk.support_takeUntil_subset_support W hw_supp
                (Walk.support_dropUntil_subset_support W_cw hzk_W (List.mem_of_mem_tail h1a2))))
          · exact hPcv_out z (by
              dsimp only [P_cv, W1]
              rw [Walk.support_append, List.mem_append]; left
              rw [Walk.support_append, List.mem_append]; right; exact h1b)
        · exact hPcv_out z (by
          dsimp only [P_cv]; rw [Walk.support_append, List.mem_append]; right; exact h2)
      have hdrop : Nv.card + J.card ≤ N'.card + (J.erase j).card + 2 := by
        rw [Finset.card_erase_of_mem hjJ]; have := Finset.card_pos.mpr ⟨j, hjJ⟩; omega
      have hgapN : ∀ p ∈ N', p ≠ idxA i0 ∧ 5 ≤ (p - idxA i0).val ∧ 5 ≤ (idxA i0 - p).val := by
        intro p hp
        have hpne : p ≠ idxA i0 := by rw [hN'_eq] at hp; exact (Finset.mem_erase.mp hp).1
        have hp_adj : B.Adj v (dv D hD p) := by
          rw [hN'_eq] at hp; have := Finset.mem_of_mem_erase hp
          rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
        have h1 := dv_forward_gap_ge hD hDmax hpne.symm hu_i0 hp_adj L_full hLfull_p hLfull_out
        have h2 :=
          dv_forward_gap_ge hD hDmax hpne hp_adj.symm hu_i0.symm L_full.reverse hLfull_p.reverse
          (fun z hz ↦ hLfull_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        rw [Walk.length_reverse] at h2
        exact ⟨hpne, by omega, by omega⟩
      refine hclose_d3_drop2 (idxA i0) N' (J.erase j)
        (by rw [hN'_eq]; exact Finset.erase_subset _ _) (Finset.erase_subset _ _) hdrop hgapN
        (fun j' hj' ↦ ?_) (by rw [← hN'_eq]; exact hgapN)
      have hj'ne := (Finset.mem_erase.mp hj').1
      have hj'J := Finset.mem_of_mem_erase hj'
      have hj'ne0 : j' ≠ i0 := fun hEq ↦ hi0_notJ (hEq ▸ hj'J)
      have hj'Iv := (Finset.mem_sdiff.mp (hJ_def ▸ hj'J)).1
      obtain ⟨hj'Sv, hj'_nov⟩ := Finset.mem_filter.mp (hIv_def ▸ hj'Iv)
      obtain ⟨hj'r_out, hv_rj'⟩ := (Finset.mem_filter.mp (hSv_def ▸ hj'Sv)).2
      obtain ⟨uj', Lj', hLj'_p, hLj'_len, huj'_adj, hLj'_s⟩ :=
        hex_pref_leg v hvQ₀ j' hj'r_out hv_rj' hj'_nov
      let L : B.Walk u_i0 uj' := L_full.append Lj'
      have hL_p : L.IsPath := walk_append_isPath hLfull_p hLj'_p fun z hz1 hz2 ↦ by
        rcases (hLj'_s z hz2).2 with rfl | hzP'
        · rfl
        · rw [Walk.support_append, List.mem_append] at hz1
          rcases hz1 with h1 | h2
          · rw [Walk.support_append, List.mem_append] at h1
            rcases h1 with h1a | h1b
            · rw [Walk.support_append, List.mem_append] at h1a
              rcases h1a with h1a1 | h1a2
              · exact (List.disjoint_left.mp (hP_disj hj'ne0)
                  (Walk.support_takeUntil_subset_support _ _ hzP')
                  (Walk.support_takeUntil_subset_support _ _
                    (hKi0_P z (hKi0'_in z (Walk.support_takeUntil_subset_support K_i0' hzk_K
                      h1a1))))).elim
              · have hzw : z = w := hw_first z
                  (Walk.support_dropUntil_subset_support W_cw hzk_W (List.mem_of_mem_tail h1a2))
                  ⟨j', hj'J, hzP'⟩
                exact (List.disjoint_left.mp (hP_disj hj'ne)
                  (Walk.support_takeUntil_subset_support _ _ (hzw ▸ hzP'))
                  (Walk.support_takeUntil_subset_support _ _ hw_Pj)).elim
            · exact (List.disjoint_left.mp (hP_disj hj'ne)
                (Walk.support_takeUntil_subset_support _ _ hzP')
                (Walk.support_takeUntil_subset_support _ _
                  (Walk.support_dropUntil_subset_support _ hw_Pj (List.mem_of_mem_tail h1b)))).elim
          · have hm := List.mem_of_mem_tail h2
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hm
            rcases hm with rfl | rfl
            · exact (List.disjoint_left.mp (hP_disj hj'ne)
                (Walk.support_takeUntil_subset_support _ _ hzP')
                (hr_supp j)).elim
            · exact (hj'_nov hzP').elim
      have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact hLfull_out z h1
        · exact (hLj'_s z (List.mem_of_mem_tail h2)).1
      have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne0 (hidxA_inj hEq.symm)) hu_i0
        ((hidxA_eq j').symm ▸ huj'_adj) L hL_p hL_out
      have h2 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hj'ne0 (hidxA_inj hEq))
        ((hidxA_eq j').symm ▸ huj'_adj.symm) hu_i0.symm L.reverse hL_p.reverse
        (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
      rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2
      exact ⟨fun hEq ↦ hj'ne0 (hidxA_inj hEq), by omega, by omega⟩
    · -- Step 2: `Q₀ \ S` is completely disjoint from `⋃_{j ∈ J} pref j`!
      push Not at hJ_hit_ext
      -- Helper: for any `y ∈ Q₀ \ S`, there is a simple path `Wy : y → c₀` in `(Q₀ \ S) ∪ {c₀}`
      -- of length `≥ 1` avoiding `D`, `v`, and `⋃_{j ∈ J} pref j`!
      have hex_path_c₀ : ∀ y ∈ Q₀, y ∉ S →
          ∃ Wy : B.Walk y c₀, Wy.IsPath ∧ 1 ≤ Wy.length ∧
            (∀ z ∈ Wy.support, z ∈ Q₀) ∧ (∀ z ∈ Wy.support, z ∈ S → z = c₀) ∧
            (∀ j ∈ J, ∀ z ∈ Wy.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) := by
        intro y hyQ hy_notS
        obtain ⟨W0⟩ := hQ₀_conn ⟨c₀, hc₀Q₀⟩ ⟨y, hyQ⟩
        let W : B.Walk c₀ y := W0.toPath.1.map (Embedding.induce (G := B) (Q₀ : Set V)).toHom
        have hW_p : W.IsPath := W0.toPath.2.map (Embedding.induce (G := B) (Q₀ : Set V)).injective
        have hW_Q₀ : ∀ z ∈ W.support, z ∈ Q₀ := fun z hz ↦ by
          obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz; exact x.2
        have hW_nov : v ∉ W.support := by
          intro hvW
          let Wsuf := W.dropUntil v hvW
          obtain ⟨z_out, hz_supp, hz_notS, hz_first⟩ :=
            exists_first_mem_walk Wsuf (fun z ↦ z ∉ S) ⟨y, Walk.end_mem_support _, hy_notS⟩
          let pref_out := Wsuf.takeUntil z_out hz_supp
          have hpo_pos : 1 ≤ pref_out.length := by
            by_contra h0l
            exact hz_notS (Walk.eq_of_length_eq_zero (p := pref_out) (by omega) ▸ hvS)
          obtain ⟨u_prev, hu_adj_rev, tail_rev, hp_rev⟩ :=
            walk_cons_of_pos pref_out.reverse (by rw [Walk.length_reverse]; exact hpo_pos)
          have hu_adj : B.Adj u_prev z_out := hu_adj_rev.symm
          have hu_in_po : u_prev ∈ pref_out.support := by
            have hm : u_prev ∈ pref_out.reverse.support := by
              rw [hp_rev, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
            rwa [Walk.support_reverse, List.mem_reverse] at hm
          have hu_in_S : u_prev ∈ S := by
            by_contra hnotS; exact hu_adj.ne (hz_first u_prev hu_in_po hnotS)
          have hu_ne_c₀ : u_prev ≠ c₀ := by
            intro hEq
            have hc₀_in_suf : c₀ ∈ Wsuf.support :=
              hEq ▸ Walk.support_takeUntil_subset_support Wsuf hz_supp hu_in_po
            have hnd := hW_p.support_nodup
            have hsplit := Walk.take_spec W hvW
            have hsupp_eq : W.support = (W.takeUntil v hvW).support ++ Wsuf.support.tail := by
              conv_lhs => rw [← hsplit]; rw [Walk.support_append]
            rw [hsupp_eq, List.nodup_append] at hnd
            have hc₀_tail : c₀ ∈ Wsuf.support.tail := by
              have hcons := (List.cons_head_tail (Walk.support_ne_nil Wsuf)).symm
              rw [Walk.head_support] at hcons
              rw [hcons, List.mem_cons] at hc₀_in_suf
              exact hc₀_in_suf.resolve_left hv_ne_c₀.symm
            exact hnd.2.2 c₀ (Walk.start_mem_support _) c₀ hc₀_tail rfl
          exact hz_notS (hS_closed u_prev hu_in_S hu_ne_c₀ z_out
            (hW_Q₀ z_out (Walk.support_dropUntil_subset_support W hvW hz_supp)) hu_adj)
        refine ⟨W.reverse, hW_p.reverse, ?_, fun z hz ↦ ?_, fun z hz hzS ↦ ?_, fun j hj z hz ↦ ?_⟩
        · rw [Walk.length_reverse]
          by_contra h0l; exact hy_notS (Walk.eq_of_length_eq_zero (p := W) (by omega) ▸ hc₀S)
        · rw [Walk.support_reverse, List.mem_reverse] at hz; exact hW_Q₀ z hz
        · rw [Walk.support_reverse, List.mem_reverse] at hz
          rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hzS
          exact hzS.resolve_right fun hEq ↦ hW_nov (hEq ▸ hz)
        · rw [Walk.support_reverse, List.mem_reverse] at hz
          by_cases hzS : z ∈ S
          · exact fun h ↦ hJ_noS j hj z h hzS
          · exact hJ_hit_ext z (hW_Q₀ z hz) hzS j hj
      obtain ⟨Wv₂, hWv₂_p, hWv₂_len, hWv₂_Q₀, hWv₂_mS, hWv₂_dJ⟩ := hex_path_c₀ v₂ hv₂Q₀ hv₂_notS
      -- If `2 ≤ Wv₂.length`, then `p₂_ex` has `d_eff = 3` → `hclose_d3_drop2` closes!
      by_cases hWv₂_ge2 : 2 ≤ Wv₂.length
      · have hdrop : Nv.card + J.card ≤ (Nv.erase p₂_ex).card +
            (J.filter fun j ↦ idxA j ≠ p₂_ex).card + 2 := by
          have h1 : Nv.card ≤ (Nv.erase p₂_ex).card + 1 := by
            by_cases hm : p₂_ex ∈ Nv
            · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨p₂_ex, hm⟩; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
          have h2 : J.card ≤ (J.filter fun j ↦ idxA j ≠ p₂_ex).card + 1 := by
            have hsp := Finset.card_filter_add_card_filter_not (s := J) (p := fun
              j ↦ idxA j ≠ p₂_ex)
            have hle : (J.filter fun j ↦ ¬idxA j ≠ p₂_ex).card ≤ 1 :=
              Finset.card_le_one.mpr fun a ha b hb ↦ by
              have h1' := (Finset.mem_filter.mp ha).2; have h2' := (Finset.mem_filter.mp hb).2
              push Not at h1' h2'; exact hidxA_inj (h1'.trans h2'.symm)
            omega
          omega
        refine hclose_d3_drop2 p₂_ex (Nv.erase p₂_ex) (J.filter fun j ↦ idxA j ≠ p₂_ex)
          (Finset.erase_subset _ _) (Finset.filter_subset _ _) hdrop ?_ ?_ ?_
        · intro p hp
          have hpne := (Finset.mem_erase.mp hp).1
          have hp_adj : B.Adj v (dv D hD p) := by
            have := Finset.mem_of_mem_erase hp; rw [hNv_def] at this
            exact (Finset.mem_filter.mp this).2
          have hb := hbridge_N_len p₂_ex p c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hpne hp_adj hv₂_adj_p₂.symm
            hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
          exact ⟨hpne, by omega, by omega⟩
        · intro j hj
          obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
          have hb := hbridge_J_len p₂_ex c₀ v₂ Wv₂ j hc₀S hv_ne_c₀.symm hjJ hjne hv₂_adj_p₂.symm
            hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS (hWv₂_dJ j hjJ)
          exact ⟨hjne, by omega, by omega⟩
        · intro p hp
          have hpne := (Finset.mem_erase.mp hp).1
          have hp_adj : B.Adj v (dv D hD p) := by
            have := Finset.mem_of_mem_erase hp; rw [hNv_def] at this
            exact (Finset.mem_filter.mp this).2
          have hb := hbridge_N_len p₂_ex p c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hpne hp_adj hv₂_adj_p₂.symm
            hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
          exact ⟨hpne, by omega, by omega⟩
      · -- `Wv₂.length = 1`, so `B.Adj v₂ c₀`!
        have hv₂_adj_c₀ : B.Adj v₂ c₀ := Wv₂.adj_of_length_eq_one (by omega)
        let Nv₂ : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj v₂ (dv D hD p)
        let Sv₂ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v₂ (r i)
        have hv₂_tot : q ≤ Nv₂.card + Sv₂.card := by
          have := hQ₀_deg_tot v₂ hv₂Q₀; dsimp only [Nv₂, Sv₂] at *; omega
        -- Every `p ∈ Nv₂` must lie in `Nv ∩ Z'` (else `hclose_d2_drop1` closes!).
        by_cases hNv₂_out : ∃ p ∈ Nv₂, p ∉ Nv ∨ p ∉ Z'
        · obtain ⟨p, hpNv₂, hp_out⟩ := hNv₂_out
          have hp_adj : B.Adj v₂ (dv D hD p) := (Finset.mem_filter.mp hpNv₂).2
          have hdrop : Nv.card + J.card ≤ (Nv.erase p).card +
              (J.filter fun j ↦ idxA j ≠ p).card + 1 := by
            rcases hp_out with hnotNv | hnotZ'
            · rw [Finset.erase_eq_of_notMem hnotNv]
              have hsp := Finset.card_filter_add_card_filter_not (s := J) (p := fun j ↦ idxA j ≠ p)
              have hle : (J.filter fun j ↦ ¬idxA j ≠ p).card ≤ 1 :=
                Finset.card_le_one.mpr fun a ha b hb ↦ by
                have h1' := (Finset.mem_filter.mp ha).2; have h2' := (Finset.mem_filter.mp hb).2
                push Not at h1' h2'; exact hidxA_inj (h1'.trans h2'.symm)
              omega
            · have hJeq : (J.filter fun j ↦ idxA j ≠ p) = J :=
                Finset.filter_true_of_mem fun j hj hEq ↦ hnotZ' (by
                  rw [hZ'_def]; exact Finset.mem_image.mpr ⟨j, hj, hEq⟩)
              rw [hJeq]
              by_cases hm : p ∈ Nv
              · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨p, hm⟩; omega
              · rw [Finset.erase_eq_of_notMem hm]; omega
          refine hclose_d2_drop1 p (Nv.erase p) (J.filter fun j ↦ idxA j ≠ p)
            (Finset.erase_subset _ _) (Finset.filter_subset _ _) hdrop ?_ ?_
          · intro p' hp'
            have hp'ne := (Finset.mem_erase.mp hp').1
            have hp'_adj : B.Adj v (dv D hD p') := by
              have := Finset.mem_of_mem_erase hp'; rw [hNv_def] at this
              exact (Finset.mem_filter.mp this).2
            have hb := hbridge_N_len p p' c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hp'ne hp'_adj hp_adj.symm
              hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
            exact ⟨hp'ne, by omega, by omega⟩
          · intro j hj
            obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
            have hb := hbridge_J_len p c₀ v₂ Wv₂ j hc₀S hv_ne_c₀.symm hjJ hjne hp_adj.symm
              hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS (hWv₂_dJ j hjJ)
            exact ⟨hjne, by omega, by omega⟩
        · -- `Nv₂ ⊆ Nv ∩ Z'` (in particular `idxA i0 ∉ Nv₂`)!
          push Not at hNv₂_out
          -- Check if `∃ j ∈ Sv₂` avoiding `v`, `c₀`, and `v₂` → `K0 = Lj.reverse ++ (v₂ — c₀)`
          -- has length `≥ 2`!
          by_cases hSv₂_clean : ∃ j ∈ Sv₂,
              v ∉ ((P j).takeUntil (r j) (hr_supp j)).support ∧
              c₀ ∉ ((P j).takeUntil (r j) (hr_supp j)).support ∧
              v₂ ∉ ((P j).takeUntil (r j) (hr_supp j)).support
          · obtain ⟨j, hjSv₂, hj_nov, hj_noc₀, hj_nov₂⟩ := hSv₂_clean
            obtain ⟨hjr_out, hv₂_rj⟩ := (Finset.mem_filter.mp hjSv₂).2
            obtain ⟨uj, Lj, hLj_p, hLj_len, huj_adj, hLj_s⟩ :=
              hex_pref_leg v₂ hv₂Q₀ j hjr_out hv₂_rj hj_nov₂
            let K0 : B.Walk uj c₀ := Lj.reverse.append (Walk.cons hv₂_adj_c₀ .nil)
            have hK0_p : K0.IsPath := walk_append_isPath hLj_p.reverse
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [show v₂ ≠ c₀ from fun h ↦
                hv₂_notS (h ▸ hc₀S)]))
              fun z hz1 hz2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hz2
                rcases hz2 with rfl | hzc
                · rfl
                · rw [Walk.support_reverse, List.mem_reverse] at hz1
                  rcases (hLj_s z hz1).2 with hzv | hzP
                  · exact (hv₂_notS (hzv ▸ hzc ▸ hc₀S)).elim
                  · exact (hj_noc₀ (hzc ▸ hzP)).elim
            have hK0_len : 2 ≤ K0.length := by
              dsimp only [K0]; rw [Walk.length_append, Walk.length_reverse, Walk.length_cons,
                Walk.length_nil]; omega
            have hK0_out : ∀ z ∈ K0.support, z ∉ D.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with h1 | h2
              · rw [Walk.support_reverse, List.mem_reverse] at h1; exact (hLj_s z h1).1
              · have hm := List.mem_of_mem_tail h2
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hm
                rcases hm with hzv | hzc
                · exact hzv ▸ hQ₀_disj_D v₂ hv₂Q₀
                · exact hzc ▸ hS_disj_D c₀ hc₀S
            have hK0_mS : ∀ z ∈ K0.support, z ∈ S → z = c₀ := fun z hz hzS ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with h1 | h2
              · rw [Walk.support_reverse, List.mem_reverse] at h1
                rcases (hLj_s z h1).2 with hzv | hzP
                · exact (hv₂_notS (hzv ▸ hzS)).elim
                · rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hzS
                  rcases hzS with hzc | hzv'
                  · exact (hj_noc₀ (hzc ▸ hzP)).elim
                  · exact (hj_nov (hzv' ▸ hzP)).elim
              · have hm := List.mem_of_mem_tail h2
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hm
                rcases hm with hzv | hzc
                · exact (hv₂_notS (hzv ▸ hzS)).elim
                · exact hzc
            have hK0_dJ : ∀ j' ∈ J.erase j, ∀ z ∈ K0.support,
                z ∉ ((P j').takeUntil (r j') (hr_supp j')).support := fun j' hj' z hz hzP' ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with h1 | h2
              · rw [Walk.support_reverse, List.mem_reverse] at h1
                rcases (hLj_s z h1).2 with hzv | hzP
                · exact hJ_hit_ext v₂ hv₂Q₀ hv₂_notS j' (Finset.mem_of_mem_erase hj') (hzv ▸ hzP')
                · exact List.disjoint_left.mp (hP_disj (Finset.mem_erase.mp hj').1)
                    (Walk.support_takeUntil_subset_support _ _ hzP')
                    (Walk.support_takeUntil_subset_support _ _ hzP)
              · have hm := List.mem_of_mem_tail h2
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hm
                rcases hm with hzv | hzc
                · exact hJ_hit_ext v₂ hv₂Q₀ hv₂_notS j' (Finset.mem_of_mem_erase hj') (hzv ▸ hzP')
                · exact hJ_noS j' (Finset.mem_of_mem_erase hj') c₀ (hzc ▸ hzP') hc₀S
            have hdrop : Nv.card + J.card ≤ (Nv.erase (idxA j)).card + (J.erase j).card + 2 := by
              have h1 : Nv.card ≤ (Nv.erase (idxA j)).card + 1 := by
                by_cases hm : idxA j ∈ Nv
                · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨idxA j, hm⟩; omega
                · rw [Finset.erase_eq_of_notMem hm]; omega
              have h2 : J.card ≤ (J.erase j).card + 1 := by
                by_cases hm : j ∈ J
                · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨j, hm⟩; omega
                · rw [Finset.erase_eq_of_notMem hm]; omega
              omega
            refine hclose_d3_drop2 (idxA j) (Nv.erase (idxA j)) (J.erase j)
              (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdrop ?_ ?_ ?_
            · intro p hp
              have hpne := (Finset.mem_erase.mp hp).1
              have hp_adj : B.Adj v (dv D hD p) := by
                have := Finset.mem_of_mem_erase hp; rw [hNv_def] at this
                exact (Finset.mem_filter.mp this).2
              have hb := hbridge_N_len (idxA j) p c₀ uj K0 hc₀S hv_ne_c₀.symm hpne hp_adj
                ((hidxA_eq j).symm ▸ huj_adj.symm) hK0_p hK0_out hK0_mS
              exact ⟨hpne, by omega, by omega⟩
            · intro j' hj'
              have hj'ne := (Finset.mem_erase.mp hj').1
              have hj'J := Finset.mem_of_mem_erase hj'
              have hb := hbridge_J_len (idxA j) c₀ uj K0 j' hc₀S hv_ne_c₀.symm hj'J
                (fun hEq ↦ hj'ne (hidxA_inj hEq)) ((hidxA_eq j).symm ▸ huj_adj.symm) hK0_p
                hK0_out hK0_mS (hK0_dJ j' hj')
              exact ⟨fun hEq ↦ hj'ne (hidxA_inj hEq), by omega, by omega⟩
            · intro p hp
              have hpne := (Finset.mem_erase.mp hp).1
              have hp_adj : B.Adj v (dv D hD p) := by
                have := Finset.mem_of_mem_erase hp; rw [hNv_def] at this
                exact (Finset.mem_filter.mp this).2
              have hb := hbridge_N_len (idxA j) p c₀ uj K0 hc₀S hv_ne_c₀.symm hpne hp_adj
                ((hidxA_eq j).symm ▸ huj_adj.symm) hK0_p hK0_out hK0_mS
              exact ⟨hpne, by omega, by omega⟩
          · -- `Sv₂.card ≤ 3`, so `Nv₂.card ≥ q - 3` and `insert (idxA i0) Nv₂` has pairwise
            -- `dist ≥ 4`!
            push Not at hSv₂_clean
            have hSv₂_le3 : Sv₂.card ≤ 3 := by
              let Sv₂_v2 := Sv₂.filter fun j ↦ v₂ ∈ ((P j).takeUntil (r j) (hr_supp j)).support
              have hv2_le1 : Sv₂_v2.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
                by_contra hne
                exact List.disjoint_left.mp (hP_disj hne)
                  (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj1).2)
                  (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj2).2)
              have hsub : Sv₂ ⊆ {i0, istar} ∪ Sv₂_v2 := fun j hj ↦ by
                rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                by_cases h1 : j = i0
                · exact Or.inl (Or.inl h1)
                · by_cases h2 : j = istar
                  · exact Or.inl (Or.inr h2)
                  · refine Or.inr (Finset.mem_filter.mpr ⟨hj, hSv₂_clean j hj ?_ ?_⟩)
                    · intro hvj; exact List.disjoint_left.mp (hP_disj h2)
                        (Walk.support_takeUntil_subset_support _ _ hvj)
                        (Walk.support_takeUntil_subset_support _ _ hv_in_st)
                    · intro hc₀j; exact List.disjoint_left.mp (hP_disj h1)
                        (Walk.support_takeUntil_subset_support _ _ hc₀j)
                        (Walk.support_takeUntil_subset_support _ _ hc₀_in_i0)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2 : ({i0, istar} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
              omega
            have hi0_not_Nv₂ : idxA i0 ∉ Nv₂ := fun hm ↦ hi0_notZ' (hNv₂_out _ hm).2
            let Hbig := insert (idxA i0) Nv₂
            have hHbig_card : Hbig.card = Nv₂.card + 1 := Finset.card_insert_of_notMem hi0_not_Nv₂
            have hdist4 : ∀ h1 ∈ Hbig, ∀ h2 ∈ Hbig, h1 ≠ h2 → 4 ≤ (h2 - h1).val := by
              intro h1 hh1 h2 hh2 hne
              rw [Finset.mem_insert] at hh1 hh2
              rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
              · exact (hne rfl).elim
              · have h2v2 : B.Adj v₂ (dv D hD h2) := (Finset.mem_filter.mp hh2').2
                have hb := hbridge_N_len h2 (idxA i0) c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hne
                  hi0_adj_v h2v2.symm hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
                omega
              · have h1v2 : B.Adj v₂ (dv D hD h1) := (Finset.mem_filter.mp hh1').2
                have hb := hbridge_N_len h1 (idxA i0) c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hne.symm
                  hi0_adj_v h1v2.symm hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
                omega
              · have h1v2 : B.Adj v₂ (dv D hD h1) := (Finset.mem_filter.mp hh1').2
                have h2v : B.Adj v (dv D hD h2) := by
                  have := (hNv₂_out h2 hh2').1; rw [hNv_def] at this
                  exact (Finset.mem_filter.mp this).2
                have hb := hbridge_N_len h1 h2 c₀ v₂ Wv₂ hc₀S hv_ne_c₀.symm hne.symm
                  h2v h1v2.symm hWv₂_p (fun z hz ↦ hQ₀_disj_D z (hWv₂_Q₀ z hz)) hWv₂_mS
                omega
            by_cases hq4 : q = 4
            · obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < Nv₂.card)
              have hne : p2 ≠ idxA i0 := fun hEq ↦ hi0_not_Nv₂ (hEq ▸ hp2)
              have h1 := hdist4 (idxA i0) (Finset.mem_insert_self _ _) p2
                (Finset.mem_insert_of_mem hp2) hne.symm
              have h2 := hdist4 p2 (Finset.mem_insert_of_mem hp2) (idxA i0)
                (Finset.mem_insert_self _ _) hne
              have := hgap_sum p2 (idxA i0) hne; omega
            · have hpack := card_hit_mul_le_of_spacing (d := 2) (by omega) (by omega) Hbig ∅ ∅
                (Finset.insert_nonempty _ _) hdist4
                (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              rw [hHbig_card] at hpack; omega

end PaperLib.SimpleGraph

