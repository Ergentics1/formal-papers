module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ2
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Tight-Threshold (`t = 2 * q - 2`) Case 2 Discharge Helpers

This module supplies the Case 2 (`Ihit.Nonempty`) tight-threshold (`D.length = 2 * q - 2`)
contradiction lemmas used by `exists_menger_matching_and_empty_Q_of_threshold`:

1. `false_of_case2b_empty_tight`: closes the `2 ≤ d`, `N' = Z' = ∅`, `2 ≤ Hset.card`,
   `Sv.card ≤ Iv.card` tight case at `D.length = 2 * q - 2`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-- **Tight-threshold (`t = 2 * q - 2`) discharge for Case 2b (`N' = Z' = ∅`, `Sv ≤ Iv`)**:
closes the `2 ≤ d`, `N' = Z' = ∅`, `2 ≤ Hset.card`, `Sv.card ≤ Iv.card` regime at
`D.length = 2 * q - 2`. -/
theorem false_of_case2b_empty_tight [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) [NeZero D.length]
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q d : ℕ} (hq : 4 ≤ q) (ht_eq : D.length = 2 * q - 2)
    (hd2 : 2 ≤ d) (h2d4 : 2 * d + 4 ≤ D.length)
    {Q₀ S : Finset V} {c₀ v : V} (hc₀S : c₀ ∈ S) (hvS : v ∈ S) (hv_ne_c₀ : v ≠ c₀)
    (hS_sub_Q₀ : S ⊆ Q₀) (hQ₀_conn : (B.induce (Q₀ : Set V)).Connected)
    (hS_closed : ∀ x ∈ S, x ≠ c₀ → ∀ y ∈ Q₀, B.Adj x y → y ∈ S)
    (hQ₀_disj_D : ∀ x ∈ Q₀, x ∉ D.support)
    (hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2)
    (hS_deg_eq : ∀ x : (S : Set V),
      (B.induce (S : Set V)).degree x = (B.neighborFinset x.1 ∩ S).card)
    (hS_all_or_ext : (∀ x ∈ Q₀, x ∈ S) ∨ (∃ y ∈ Q₀, y ∉ S ∧ ∃ p, B.Adj y (dv D hD p)))
    {k : ℕ} {a b r : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    {Rout : Finset V} (hRout_disj_D : ∀ z ∈ Rout, z ∉ D.support)
    (hRout_disj_S : ∀ z ∈ Rout, z ∉ S)
    (hP_path : ∀ i : Fin k, (P i).IsPath)
    (hr_supp : ∀ i : Fin k, r i ∈ (P i).support)
    (hP_meet_D : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support → z = a i)
    (hP_disj : ∀ {i j : Fin k}, i ≠ j → List.Disjoint (P i).support (P j).support)
    {idxA : Fin k → ZMod D.length}
    (hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i)
    (hidxA_inj : Function.Injective idxA)
    (hS_deg_tot : (∀ x ∈ Q₀, x ∈ S) → ∀ s ∈ S,
      q + 1 ≤ (B.neighborFinset s ∩ S).card +
        (Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)).card +
        (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)).card)
    (hS_deg_ge_all : (∀ x ∈ Q₀, x ∈ S) → ∀ s ∈ S, d ≤ (B.neighborFinset s ∩ S).card)
    {Nv Hset : Finset (ZMod D.length)} {Sv Ihit : Finset (Fin k)}
    (hNv_def : Nv = Finset.univ.filter fun p ↦ B.Adj v (dv D hD p))
    (hSv_def : Sv = Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v (r i))
    (hHset_def : Hset = Ihit.image idxA)
    (hH2 : 2 ≤ Hset.card)
    (hIhit_sub_Sv : Ihit ⊆ Sv)
    (hIhit_nov : ∀ i ∈ Ihit, v ∉ ((P i).takeUntil (r i) (hr_supp i)).support)
    (hNv_sub_H : Nv ⊆ Hset)
    (hSv_le_Ihit : Sv.card ≤ Ihit.card)
    (hv_deg_tot : q + 1 ≤ d + Nv.card + Sv.card)
    (hHH : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hS_path : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      ∃ Qp : B.Walk u w, Qp.IsPath ∧ d ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ S)
    (hex_hit_leg : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
      s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
      (∀ z ∈ K_i.support, z ∉ D.support) ∧
      (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
      (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support) ∧
      r i ∉ K_i.support)
    (hex_pref_leg : ∀ s ∈ S, ∀ j : Fin k, r j ∈ Rout → B.Adj s (r j) →
      s ∉ ((P j).takeUntil (r j) (hr_supp j)).support →
      ∃ (uj : V) (Lj : B.Walk s uj), Lj.IsPath ∧ 1 ≤ Lj.length ∧ B.Adj uj (a j) ∧
        ∀ z ∈ Lj.support, z ∉ D.support ∧
          (z = s ∨ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support)) : False := by
  classical
  have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx ↦ hQ₀_disj_D x (hS_sub_Q₀ hx)
  have hH_card : Hset.card = Ihit.card := by
    rw [hHset_def]; exact Finset.card_image_of_injective Ihit hidxA_inj
  have hNv_le : Nv.card ≤ Hset.card := Finset.card_le_card hNv_sub_H
  have hpack := card_hit_mul_le_of_spacing (by omega : 1 ≤ d) h2d4 Hset ∅ ∅
    (Finset.card_pos.mp (by omega)) hHH
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hlin : 2 * d + 4 * Hset.card ≤ Hset.card * (d + 2) + 4 := by
    have hmul : (Hset.card - 2) * (d - 2) + 2 * d + 2 * Hset.card = Hset.card * d + 4 := by
      zify [hH2, hd2]; ring
    have : Hset.card * (d + 2) = Hset.card * d + 2 * Hset.card := by ring
    have : 0 ≤ (Hset.card - 2) * (d - 2) := Nat.zero_le _
    omega
  -- Equality forces `Nv = Hset` and `Sv = Ihit`!
  have hNv_eq_H : Nv = Hset := Finset.eq_of_subset_of_card_le hNv_sub_H (by omega)
  have hSv_eq_Ihit : Ihit = Sv := Finset.eq_of_subset_of_card_le hIhit_sub_Sv hSv_le_Ihit
  -- First dispose of `d = 2` unconditionally: for any `i1 ≠ i2 ∈ Ihit`, routing via
  -- `pref i1 ++ (r i1 — v — r i2) ++ (pref i2).reverse` has length ≥ 6, so `6 * Hset.card ≤ t`!
  by_cases hd_eq2 : d = 2
  · have hHH6 : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → 6 ≤ (h2 - h1).val := by
      intro h1 hh1 h2 hh2 hne
      rw [hHset_def] at hh1 hh2
      rcases Finset.mem_image.mp hh1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp hh2 with ⟨i2, hi2, rfl⟩
      have hi12 : i1 ≠ i2 := fun h ↦ hne (congrArg idxA h)
      have hi1Sv : i1 ∈ Sv := hIhit_sub_Sv hi1
      have hi2Sv : i2 ∈ Sv := hIhit_sub_Sv hi2
      rw [hSv_def] at hi1Sv hi2Sv
      obtain ⟨hr1_out, hv_r1⟩ := (Finset.mem_filter.mp hi1Sv).2
      obtain ⟨hr2_out, hv_r2⟩ := (Finset.mem_filter.mp hi2Sv).2
      have hleg2 : ∀ i ∈ Ihit, r i ∈ Rout →
          ∃ (ui : V) (Ti : B.Walk ui (r i)), B.Adj (a i) ui ∧ Ti.IsPath ∧ 1 ≤ Ti.length ∧
            ∀ z ∈ Ti.support, z ∉ D.support ∧
              z ∈ ((P i).takeUntil (r i) (hr_supp i)).support := by
        intro i hi hri_out
        let prefi := (P i).takeUntil (r i) (hr_supp i)
        have hpref_p : prefi.IsPath := (hP_path i).takeUntil _
        obtain ⟨si, _, Ki, hsiS, _, _, _, _, _, hKiP, _⟩ := hex_hit_leg i hi
        have hsi_in : si ∈ prefi.support := hKiP si Ki.end_mem_support
        have hpref_len2 : 2 ≤ prefi.length := by
          have ha_in : a i ∈ prefi.support := prefi.start_mem_support
          have hr_in : r i ∈ prefi.support := prefi.end_mem_support
          have has : a i ≠ si := fun h ↦ hS_disj_D si hsiS (h ▸ (hidxA_eq i ▸ dv_mem_support hD _))
          have har : a i ≠ r i := fun h ↦
            hRout_disj_D (r i) hri_out (h ▸ (hidxA_eq i ▸ dv_mem_support hD _))
          have hsr : si ≠ r i := fun h ↦ hRout_disj_S (r i) hri_out (h ▸ hsiS)
          have hsub : ({a i, si, r i} : Finset V) ⊆ prefi.support.toFinset := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact List.mem_toFinset.mpr ha_in
            · exact List.mem_toFinset.mpr hsi_in
            · exact List.mem_toFinset.mpr hr_in
          have hcard3 : ({a i, si, r i} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [has, har]), Finset.card_pair hsr]
          have hle := Finset.card_le_card hsub
          have hsupp_len : prefi.support.toFinset.card ≤ prefi.support.length :=
            List.toFinset_card_le _
          rw [Walk.length_support] at hsupp_len; omega
        obtain ⟨ui, haui, Ti, hTi_def⟩ := walk_cons_of_pos prefi (by omega)
        have hTi_len : 1 ≤ Ti.length := by
          have := congrArg Walk.length hTi_def; rw [Walk.length_cons] at this; omega
        have hTi_p : Ti.IsPath := (hTi_def ▸ hpref_p).of_cons
        refine ⟨ui, Ti, haui, hTi_p, hTi_len, fun z hz ↦ ?_⟩
        have hz_in : z ∈ prefi.support := by
          rw [hTi_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        have hz_ne : z ≠ a i := fun hEq ↦ by
          have hnd := (hTi_def ▸ hpref_p).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
        exact ⟨fun hzD ↦
          hz_ne (hP_meet_D i z (Walk.support_takeUntil_subset_support _ _ hz_in) hzD), hz_in⟩
      obtain ⟨u1, T1, hau1, hT1_p, hT1_l, hT1_s⟩ := hleg2 i1 hi1 hr1_out
      obtain ⟨u2, T2, hau2, hT2_p, hT2_l, hT2_s⟩ := hleg2 i2 hi2 hr2_out
      have hr12 : r i1 ≠ r i2 := fun hEq ↦ List.disjoint_left.mp (hP_disj hi12)
        (hr_supp i1) (hEq ▸ hr_supp i2)
      let mid : B.Walk (r i1) (r i2) := Walk.cons hv_r1.symm (Walk.cons hv_r2 .nil)
      have hmid_p : mid.IsPath := Walk.IsPath.cons
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv_r2.ne]))
        (by simp [hv_r1.ne', hr12])
      let TM : B.Walk u1 (r i2) := T1.append mid
      have hTM_p : TM.IsPath := walk_append_isPath hT1_p hmid_p fun z hz1 hzm ↦ by
        simp only [mid, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hzm
        rcases hzm with hzEq | hzEq | hzEq
        · exact hzEq
        · exact (hIhit_nov i1 hi1 (hzEq ▸ (hT1_s z hz1).2)).elim
        · exact (List.disjoint_left.mp (hP_disj hi12)
            (Walk.support_takeUntil_subset_support _ _ (hzEq ▸ (hT1_s z hz1).2))
            (hr_supp i2)).elim
      let L : B.Walk u1 u2 := TM.append T2.reverse
      have hL_p : L.IsPath := walk_append_isPath hTM_p hT2_p.reverse fun z hzm hz2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz2
        rw [Walk.support_append, List.mem_append] at hzm
        rcases hzm with hz1 | hzm'
        · exact (List.disjoint_left.mp (hP_disj hi12)
            (Walk.support_takeUntil_subset_support _ _ (hT1_s z hz1).2)
            (Walk.support_takeUntil_subset_support _ _ (hT2_s z hz2).2)).elim
        · have hm := List.mem_of_mem_tail hzm'
          simp only [mid, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hm
          rcases hm with hzEq | hzEq | hzEq
          · exact (List.disjoint_left.mp (hP_disj hi12) (hr_supp i1)
              (Walk.support_takeUntil_subset_support _ _ (hzEq ▸ (hT2_s z hz2).2))).elim
          · exact (hIhit_nov i2 hi2 (hzEq ▸ (hT2_s z hz2).2)).elim
          · exact hzEq
      have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzm | hz2
        · rw [Walk.support_append, List.mem_append] at hzm
          rcases hzm with hz1 | hzm'
          · exact (hT1_s z hz1).1
          · have hm := List.mem_of_mem_tail hzm'
            simp only [mid, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hm
            rcases hm with hzEq | hzEq | hzEq
            · exact hzEq ▸ hRout_disj_D (r i1) hr1_out
            · exact hzEq ▸ hS_disj_D v hvS
            · exact hzEq ▸ hRout_disj_D (r i2) hr2_out
        · have hm := List.mem_of_mem_tail hz2
          rw [Walk.support_reverse, List.mem_reverse] at hm
          exact (hT2_s z hm).1
      have hgap := dv_forward_gap_ge hD hDmax hne ((hidxA_eq i1).symm ▸ hau1)
        ((hidxA_eq i2).symm ▸ hau2).symm L hL_p hL_out
      rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at hgap
      simp only [mid, Walk.length_cons, Walk.length_nil] at hgap; omega
    -- Now `6 * Hset.card ≤ D.length`, contradicting `q + 1 ≤ 2 + 2 * Hset.card` and `t = 2*q - 2`!
    by_cases h12 : 2 * 4 + 4 ≤ D.length
    · have hpack6 := card_hit_mul_le_of_spacing (d := 4) (by omega) h12 Hset ∅ ∅
        (Finset.card_pos.mp (by omega)) hHH6
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      omega
    · obtain ⟨h1, hh1, h2, hh2, h12ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Hset.card)
      have hg1 := hHH6 h1 hh1 h2 hh2 h12ne
      have hg2 := hHH6 h2 hh2 h1 hh1 h12ne.symm
      have hsum : (h2 - h1).val + (h1 - h2).val = D.length := by
        have hne0 : h2 - h1 ≠ 0 := sub_ne_zero.mpr h12ne.symm
        have hneg : h1 - h2 = -(h2 - h1) := by ring
        have hlt := ZMod.val_lt (h2 - h1)
        have hpos : 0 < (h2 - h1).val := Nat.pos_of_ne_zero fun h ↦ by
          have h0' := ZMod.natCast_zmod_val (h2 - h1)
          rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
        rw [hneg, ZMod.neg_val]; simp [hne0]; omega
      omega
  -- Now `3 ≤ d`! Equality `2 * d + 4 * Hset.card = Hset.card * (d + 2) + 4` forces `Hset.card = 2`!
  have hd3 : 3 ≤ d := by omega
  have hH_eq2 : Hset.card = 2 := by
    have hmul : (Hset.card - 2) * (d - 2) + 2 * d + 2 * Hset.card = Hset.card * d + 4 := by
      zify [hH2, hd2]; ring
    have : Hset.card * (d + 2) = Hset.card * d + 2 * Hset.card := by ring
    have hprod0 : (Hset.card - 2) * (d - 2) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hprod0 with h1 | h2
    · omega
    · omega
  have hd_val : d + 4 = q + 1 := by omega
  -- Split on `S = Q₀` vs `∃ y₀ ∈ Q₀ \ S` adjacent to `D`.
  rcases hS_all_or_ext with hS_all | ⟨y₀, hy₀Q₀, hy₀_notS, p_ext, hy₀_adj⟩
  · -- `S = Q₀` and `3 ≤ d`: check whether `∃ s ∈ S \ {v}` with `deg_S(s) = d`.
    by_cases hex_eqd : ∃ s ∈ S, s ≠ v ∧ (B.neighborFinset s ∩ S).card = d
    · obtain ⟨s, hsS, hs_ne_v, hs_deg_d⟩ := hex_eqd
      let Ns : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)
      let Ss : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)
      have hs_tot : q + 1 ≤ d + Ns.card + Ss.card := by
        have := hS_deg_tot hS_all s hsS; dsimp only [Ns, Ss] at *; omega
      -- Helper: any 3rd hit `h3 ∉ Hset` with `dist ≥ d + 2` to `Hset` contradicts `3*(d+2) ≤ t`!
      have hcontra3 : ∀ h3 : ZMod D.length, h3 ∉ Hset →
          (∀ h ∈ Hset, d + 2 ≤ (h - h3).val ∧ d + 2 ≤ (h3 - h).val) → False := by
        intro h3 hh3 hdist
        let H3 := insert h3 Hset
        have hH3_card : H3.card = 3 := by rw [Finset.card_insert_of_notMem hh3, hH_eq2]
        have hHH3 : ∀ h1 ∈ H3, ∀ h2 ∈ H3, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
          intro h1 hh1 h2 hh2 hne
          rw [Finset.mem_insert] at hh1 hh2
          rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
          · exact (hne rfl).elim
          · exact (hdist h2 hh2').1
          · exact (hdist h1 hh1').2
          · exact hHH h1 hh1' h2 hh2' hne
        have hp3 := card_hit_mul_le_of_spacing (by omega : 1 ≤ d) h2d4 H3 ∅ ∅
          (Finset.insert_nonempty _ _) hHH3
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hH3_card] at hp3; omega
      by_cases hNs_out : ∃ p ∈ Ns, p ∉ Hset
      · obtain ⟨p, hpNs, hp_notH⟩ := hNs_out
        have hsp : B.Adj s (dv D hD p) := (Finset.mem_filter.mp hpNs).2
        refine hcontra3 p hp_notH fun h hh ↦ ?_
        have hhv : B.Adj v (dv D hD h) := by
          rw [← hNv_eq_H, hNv_def] at hh; exact (Finset.mem_filter.mp hh).2
        have hpne : h ≠ p := fun hEq ↦ hp_notH (hEq ▸ hh)
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s hsS v hvS hs_ne_v
        have hQp_out : ∀ z ∈ Qp.support, z ∉ D.support := fun z hz ↦ hS_disj_D z (hQp_S z hz)
        have h1 := dv_forward_gap_ge hD hDmax hpne.symm hsp.symm hhv Qp hQp_p hQp_out
        have h2' := dv_forward_gap_ge hD hDmax hpne hhv.symm hsp Qp.reverse hQp_p.reverse
          (fun z hz ↦ hQp_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        rw [Walk.length_reverse] at h2'; omega
      · push Not at hNs_out
        have hNs_le2 : Ns.card ≤ 2 := by
          have := Finset.card_le_card (s := Ns) (t := Hset) hNs_out; omega
        by_cases hSs_out : ∃ j ∈ Ss, j ∉ Ihit ∧
            v ∉ ((P j).takeUntil (r j) (hr_supp j)).support
        · obtain ⟨j, hjSs, hj_notI, hj_nov⟩ := hSs_out
          have hj_notH : idxA j ∉ Hset := fun hm ↦ by
            rw [hHset_def] at hm; rcases Finset.mem_image.mp hm with ⟨i, hi, hiEq⟩
            exact hj_notI ((hidxA_inj hiEq) ▸ hi)
          by_cases hhitS : ∃ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∈ S
          · -- `pref j` hits `S \ {v}` at `s_j`: gives 3rd hit `idxA j`!
            let prefj := (P j).takeUntil (r j) (hr_supp j)
            obtain ⟨s_j, hsj_supp, hsj_S, hsj_first⟩ :=
              exists_first_mem_walk prefj (fun z ↦ z ∈ S) hhitS
            have hsj_ne_v : s_j ≠ v := fun h ↦ hj_nov (h ▸ hsj_supp)
            let K_raw := prefj.takeUntil s_j hsj_supp
            have hK_raw_p : K_raw.IsPath := ((hP_path j).takeUntil _).takeUntil _
            have hK_pos : 1 ≤ K_raw.length := by
              by_contra h0l
              have heq : a j = s_j := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
              exact hS_disj_D s_j hsj_S (heq ▸ (hidxA_eq j ▸ dv_mem_support hD (idxA j)))
            obtain ⟨uj, hauj, Kj, hKj_def⟩ := walk_cons_of_pos K_raw hK_pos
            have hKj_p : Kj.IsPath := (hKj_def ▸ hK_raw_p).of_cons
            have hKj_in : ∀ z ∈ Kj.support, z ∈ K_raw.support ∧ z ≠ a j := fun z hz ↦ by
              have hz1 : z ∈ K_raw.support := by
                rw [hKj_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
              refine ⟨hz1, fun hEq ↦ ?_⟩
              have hnd := (hKj_def ▸ hK_raw_p).support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (hEq ▸ hz)
            refine hcontra3 (idxA j) hj_notH fun h hh ↦ ?_
            have hhv : B.Adj v (dv D hD h) := by
              rw [← hNv_eq_H, hNv_def] at hh; exact (Finset.mem_filter.mp hh).2
            have hjne : h ≠ idxA j := fun hEq ↦ hj_notH (hEq ▸ hh)
            obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s_j hsj_S v hvS hsj_ne_v
            let L : B.Walk uj v := Kj.append Qp
            have hL_p : L.IsPath := walk_append_isPath hKj_p hQp_p fun z hzk hzq ↦
              hsj_first z (hKj_in z hzk).1 (hQp_S z hzq)
            have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz hzD ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with hzk | hzq
              · exact (hKj_in z hzk).2 (hP_meet_D j z
                  (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                    (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hzk).1)) hzD)
              · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq)) hzD
            have h1 := dv_forward_gap_ge hD hDmax hjne.symm ((hidxA_eq j).symm ▸ hauj) hhv L hL_p
              hL_out
            have h2' := dv_forward_gap_ge hD hDmax hjne hhv.symm ((hidxA_eq j).symm ▸ hauj).symm
              L.reverse hL_p.reverse
              (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2'
            omega
          · -- `pref j` avoids `S`: `a j → pref j → r j — s` gives 3rd hit `idxA j`!
            push Not at hhitS
            obtain ⟨hjr_out, hs_rj⟩ := (Finset.mem_filter.mp hjSs).2
            obtain ⟨uj, Lj, hLj_p, hLj_len, huj, hLj_s⟩ :=
              hex_pref_leg s hsS j hjr_out hs_rj (fun h ↦ hhitS s h hsS)
            refine hcontra3 (idxA j) hj_notH fun h hh ↦ ?_
            have hhv : B.Adj v (dv D hD h) := by
              rw [← hNv_eq_H, hNv_def] at hh; exact (Finset.mem_filter.mp hh).2
            have hjne : h ≠ idxA j := fun hEq ↦ hj_notH (hEq ▸ hh)
            obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s hsS v hvS hs_ne_v
            let L : B.Walk uj v := Lj.reverse.append Qp
            have hL_p : L.IsPath := walk_append_isPath hLj_p.reverse hQp_p fun z hzk hzq ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hzk
              rcases (hLj_s z hzk).2 with rfl | hzP
              · rfl
              · exact (hhitS z hzP (hQp_S z hzq)).elim
            have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
              rw [Walk.support_append, List.mem_append] at hz
              rcases hz with hzk | hzq
              · exact (hLj_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hzk)).1
              · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq))
            have h1 := dv_forward_gap_ge hD hDmax hjne.symm ((hidxA_eq j).symm ▸ huj.symm) hhv
              L hL_p hL_out
            have h2' := dv_forward_gap_ge hD hDmax hjne hhv.symm ((hidxA_eq j).symm ▸ huj)
              L.reverse hL_p.reverse
              (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            rw [Walk.length_append, Walk.length_reverse] at h1
            rw [Walk.length_reverse, Walk.length_append, Walk.length_reverse] at h2'; omega
        · -- Every `j ∈ Ss \ Ihit` has `v ∈ pref j`, so `(Ss \ Ihit).card ≤ 1`!
          -- Hence `(Ss ∩ Ihit).Nonempty` and `Ns.Nonempty` (`Ns ⊆ Hset`)!
          push Not at hSs_out
          have hSs_diff_le1 : (Ss \ Ihit).card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
            have hv1 := hSs_out j1 (Finset.mem_sdiff.mp hj1).1 (Finset.mem_sdiff.mp hj1).2
            have hv2 := hSs_out j2 (Finset.mem_sdiff.mp hj2).1 (Finset.mem_sdiff.mp hj2).2
            by_contra hne
            exact List.disjoint_left.mp (hP_disj hne)
              (Walk.support_takeUntil_subset_support _ _ hv1)
              (Walk.support_takeUntil_subset_support _ _ hv2)
          have hSs_split : (Ss \ Ihit).card + (Ss ∩ Ihit).card = Ss.card :=
            Finset.card_sdiff_add_card_inter Ss Ihit
          have hSs_inter_le : (Ss ∩ Ihit).card ≤ Ihit.card :=
            Finset.card_le_card Finset.inter_subset_right
          have hSs_inter_ne : (Ss ∩ Ihit).Nonempty := Finset.card_pos.mp (by omega)
          have hNs_ne : Ns.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨ir, hir_inter⟩ := hSs_inter_ne
          have hir_Ss : ir ∈ Ss := (Finset.mem_inter.mp hir_inter).1
          have hir_Ihit : ir ∈ Ihit := (Finset.mem_inter.mp hir_inter).2
          have hrr_out : r ir ∈ Rout := (Finset.mem_filter.mp hir_Ss).2.1
          have hs_rr : B.Adj s (r ir) := (Finset.mem_filter.mp hir_Ss).2.2
          have hv_rr : B.Adj v (r ir) := by
            have h1 := hIhit_sub_Sv hir_Ihit; rw [hSv_def] at h1
            exact (Finset.mem_filter.mp h1).2.2
          obtain ⟨ps, hps_Ns⟩ := hNs_ne
          have hps_H : ps ∈ Hset := hNs_out ps hps_Ns
          rw [hHset_def] at hps_H
          rcases Finset.mem_image.mp hps_H with ⟨ib, hib_Ihit, rfl⟩
          have hs_adj_ab : B.Adj s (dv D hD (idxA ib)) := (Finset.mem_filter.mp hps_Ns).2
          have herase_ne : (Ihit.erase ib).Nonempty := by
            have hc := Finset.card_erase_of_mem hib_Ihit; exact Finset.card_pos.mp (by omega)
          obtain ⟨ia, hia_er⟩ := herase_ne
          have hia_ne_ib : ia ≠ ib := (Finset.mem_erase.mp hia_er).1
          have hia_Ihit : ia ∈ Ihit := (Finset.mem_erase.mp hia_er).2
          obtain ⟨sa, ua, Ka, hsaS, hsav, hua, hKap, hKaout, hKamS, hKainP, hra_notKa⟩ :=
            hex_hit_leg ia hia_Ihit
          obtain ⟨sb, ub, Kb, hsbS, hsbv, hub, hKbp, hKbout, hKbmS, hKbinP, hrb_notKb⟩ :=
            hex_hit_leg ib hib_Ihit
          have hsa_ne_sb : sa ≠ sb := fun hEq ↦ List.disjoint_left.mp (hP_disj hia_ne_ib)
            (Walk.support_takeUntil_subset_support _ _ (hKainP sa Ka.end_mem_support))
            (Walk.support_takeUntil_subset_support _ _ (hKbinP sa (hEq ▸ Kb.end_mem_support)))
          have hv_adj_aa : B.Adj v (dv D hD (idxA ia)) := by
            have hmem : idxA ia ∈ Nv := by
              rw [hNv_eq_H, hHset_def]; exact Finset.mem_image_of_mem _ hia_Ihit
            rw [hNv_def] at hmem; exact (Finset.mem_filter.mp hmem).2
          have hv_adj_ab : B.Adj v (dv D hD (idxA ib)) := by
            have hmem : idxA ib ∈ Nv := by
              rw [hNv_eq_H, hHset_def]; exact Finset.mem_image_of_mem _ hib_Ihit
            rw [hNv_def] at hmem; exact (Finset.mem_filter.mp hmem).2
          have hrr_notKa : r ir ∉ Ka.support := by
            by_cases hEq : ir = ia
            · exact hEq ▸ hra_notKa
            · exact fun h ↦ List.disjoint_left.mp (hP_disj (Ne.symm hEq))
                (Walk.support_takeUntil_subset_support _ _ (hKainP (r ir) h)) (hr_supp ir)
          have hrr_notKb : r ir ∉ Kb.support := by
            by_cases hEq : ir = ib
            · exact hEq ▸ hrb_notKb
            · exact fun h ↦ List.disjoint_left.mp (hP_disj (Ne.symm hEq))
                (Walk.support_takeUntil_subset_support _ _ (hKbinP (r ir) h)) (hr_supp ir)
          have hS_deg_ge : ∀ x : (S : Set V), d ≤ (B.induce (S : Set V)).degree x := fun x ↦ by
            rw [hS_deg_eq x]; exact hS_deg_ge_all hS_all x.1 x.2
          have hne_ab : idxA ia ≠ idxA ib := fun h ↦ hia_ne_ib (hidxA_inj h)
          have hsum_ab : (idxA ib - idxA ia).val + (idxA ia - idxA ib).val = D.length := by
            have hne0 : idxA ib - idxA ia ≠ 0 := sub_ne_zero.mpr hne_ab.symm
            have hneg : idxA ia - idxA ib = -(idxA ib - idxA ia) := by ring
            have hlt := ZMod.val_lt (idxA ib - idxA ia)
            have hpos : 0 < (idxA ib - idxA ia).val := Nat.pos_of_ne_zero fun h ↦ by
              have h0' := ZMod.natCast_zmod_val (idxA ib - idxA ia)
              rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
            rw [hneg, ZMod.neg_val]; simp [hne0]; omega
          -- Generic `d + 1` or `d - 1` route from `ia` to `ib` using `s_other ≠ s` and a suffix
          -- `Rs : s → u_end` (`B.Adj u_end (dv (idxA ib))`) meeting `S` only at `s`.
          have hclose_route : ∀ (i1 i2 : Fin k) (s1 u1 u2 : V) (K1 : B.Walk u1 s1)
              (Rs : B.Walk s u2), i1 ≠ i2 → s1 ∈ S → s1 ≠ v → s1 ≠ s →
              B.Adj (dv D hD (idxA i1)) u1 → B.Adj v (dv D hD (idxA i2)) →
              B.Adj u2 (dv D hD (idxA i2)) → K1.IsPath → Rs.IsPath →
              (∀ z ∈ K1.support, z ∉ D.support) → (∀ z ∈ K1.support, z ∈ S → z = s1) →
              (∀ z ∈ Rs.support, z ∉ D.support) → (∀ z ∈ Rs.support, z ∈ S → z = s) →
              (∀ z ∈ K1.support, z ∉ Rs.support) → r ir ∉ K1.support → r ir ∉ Rs.support →
              False := by
            intro i1 i2 s1 u1 u2 K1 Rs hi12 hs1S hs1v hs1s hu1 hvi2 hu2 hK1p hRsp
              hK1out hK1mS hRsout hRsmS hdisjKR hrr1 hrr2
            have hne12 : idxA i1 ≠ idxA i2 := fun h ↦ hi12 (hidxA_inj h)
            have hsum12 : (idxA i2 - idxA i1).val + (idxA i1 - idxA i2).val = D.length := by
              have hne0 : idxA i2 - idxA i1 ≠ 0 := sub_ne_zero.mpr hne12.symm
              have hneg : idxA i1 - idxA i2 = -(idxA i2 - idxA i1) := by ring
              have hlt := ZMod.val_lt (idxA i2 - idxA i1)
              have hpos : 0 < (idxA i2 - idxA i1).val := Nat.pos_of_ne_zero fun h ↦ by
                have h0' := ZMod.natCast_zmod_val (idxA i2 - idxA i1)
                rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
              rw [hneg, ZMod.neg_val]; simp [hne0]; omega
            have hdich := exists_isPath_length_ge_sub_one_erase_or_add_one hS_2conn hd3 hS_deg_ge
              (s := ⟨s, hsS⟩) (u := ⟨s1, hs1S⟩) (v := ⟨v, hvS⟩)
              (fun h ↦ hs1s (congrArg Subtype.val h).symm)
              (fun h ↦ hs_ne_v (congrArg Subtype.val h))
              (fun h ↦ hs1v (congrArg Subtype.val h))
            rcases hdich with ⟨Wp, hWp_p, hWp_l⟩ | ⟨Wp, hWp_p, hWp_l, hWp_nos⟩
            · let W : B.Walk s1 v := Wp.map (Embedding.induce (S : Set V)).toHom
              have hW_p : W.IsPath := hWp_p.map Subtype.val_injective
              have hW_l : d + 1 ≤ W.length := by
                have heq : W.length = Wp.length := Walk.length_map _ Wp; omega
              have hW_S : ∀ z ∈ W.support, z ∈ S := fun z hz ↦ by
                obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz; exact y.2
              let L : B.Walk u1 v := K1.append W
              have hL_p : L.IsPath := walk_append_isPath hK1p hW_p fun z hzk hzw ↦
                hK1mS z hzk (hW_S z hzw)
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with hzk | hzw
                · exact hK1out z hzk
                · exact hS_disj_D z (hW_S z (List.mem_of_mem_tail hzw))
              have h1 := dv_forward_gap_ge hD hDmax hne12 hu1 hvi2 L hL_p hL_out
              have h2' := dv_forward_gap_ge hD hDmax hne12.symm hvi2.symm hu1.symm
                L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2'
              omega
            · let W : B.Walk s1 v := Wp.map (Embedding.induce (S : Set V)).toHom
              have hW_p : W.IsPath := hWp_p.map Subtype.val_injective
              have hW_l : d - 1 ≤ W.length := by
                have heq : W.length = Wp.length := Walk.length_map _ Wp; omega
              have hW_S : ∀ z ∈ W.support, z ∈ S := fun z hz ↦ by
                obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz; exact y.2
              have hW_nos : s ∉ W.support := fun hsW ↦ by
                obtain ⟨y, hyW, hys⟩ := mem_support_map_induce_menger hsW
                exact hWp_nos ((Subtype.ext hys : y = ⟨s, hsS⟩) ▸ hyW)
              let KW : B.Walk u1 v := K1.append W
              have hKW_p : KW.IsPath := walk_append_isPath hK1p hW_p fun z hzk hzw ↦
                hK1mS z hzk (hW_S z hzw)
              let tail2 : B.Walk v s := Walk.cons hv_rr (Walk.cons hs_rr.symm .nil)
              have htail2_p : tail2.IsPath := Walk.IsPath.cons
                (Walk.IsPath.cons Walk.IsPath.nil (by simp [hs_rr.ne']))
                (by simp [hv_rr.ne, hs_ne_v.symm])
              let KWT : B.Walk u1 s := KW.append tail2
              have hKWT_p : KWT.IsPath := walk_append_isPath hKW_p htail2_p fun z hzk hzt ↦ by
                simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hzt
                rcases hzt with hzEq | hzEq | hzEq
                · exact hzEq
                · rw [Walk.support_append, List.mem_append] at hzk
                  rcases hzk with hz1 | hz2
                  · exact (hrr1 (hzEq ▸ hz1)).elim
                  · exact (hRout_disj_S (r ir) hrr_out
                      (hzEq ▸ hW_S z (List.mem_of_mem_tail hz2))).elim
                · rw [Walk.support_append, List.mem_append] at hzk
                  rcases hzk with hz1 | hz2
                  · exact (hs1s (hzEq ▸ hK1mS z hz1 (hzEq ▸ hsS)).symm).elim
                  · exact (hW_nos (hzEq ▸ List.mem_of_mem_tail hz2)).elim
              let L : B.Walk u1 u2 := KWT.append Rs
              have hL_p : L.IsPath := walk_append_isPath hKWT_p hRsp fun z hzk hzr ↦ by
                rw [Walk.support_append, List.mem_append] at hzk
                rcases hzk with hzkw | hzt
                · rw [Walk.support_append, List.mem_append] at hzkw
                  rcases hzkw with hz1 | hz2
                  · exact (hdisjKR z hz1 hzr).elim
                  · exact hRsmS z hzr (hW_S z (List.mem_of_mem_tail hz2))
                · have hm := List.mem_of_mem_tail hzt
                  simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hm
                  rcases hm with hzEq | hzEq | hzEq
                  · exact (hs_ne_v ((hRsmS z hzr (hzEq ▸ hvS)).symm.trans hzEq)).elim
                  · exact (hrr2 (hzEq ▸ hzr)).elim
                  · exact hzEq
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with hzk | hzr
                · rw [Walk.support_append, List.mem_append] at hzk
                  rcases hzk with hzkw | hzt
                  · rw [Walk.support_append, List.mem_append] at hzkw
                    rcases hzkw with hz1 | hz2
                    · exact hK1out z hz1
                    · exact hS_disj_D z (hW_S z (List.mem_of_mem_tail hz2))
                  · have hm := List.mem_of_mem_tail hzt
                    simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with hzEq | hzEq | hzEq
                    · exact hzEq ▸ hS_disj_D v hvS
                    · exact hzEq ▸ hRout_disj_D (r ir) hrr_out
                    · exact hzEq ▸ hS_disj_D s hsS
                · exact hRsout z (List.mem_of_mem_tail hzr)
              have h1 := dv_forward_gap_ge hD hDmax hne12 hu1 hu2 L hL_p hL_out
              have h2' := dv_forward_gap_ge hD hDmax hne12.symm hu2.symm hu1.symm
                L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_append, Walk.length_append] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                Walk.length_append] at h2'
              simp only [tail2, Walk.length_cons, Walk.length_nil] at h1 h2'
              omega
          by_cases hsas : sa = s
          · have hsb_ne_s : sb ≠ s := fun h ↦ hsa_ne_sb (hsas.trans h.symm)
            let Ka_rev : B.Walk s ua := Ka.reverse.copy hsas rfl
            refine hclose_route ib ia sb ub ua Kb Ka_rev hia_ne_ib.symm hsbS hsbv hsb_ne_s
              hub hv_adj_aa hua.symm hKbp (by simpa [Ka_rev] using hKap.reverse) hKbout hKbmS
              (fun z hz ↦ by
                rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
                exact hKaout z hz)
              (fun z hz hzS ↦ by
                rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
                exact (hKamS z hz hzS).trans hsas)
              (fun z hz1 hz2 ↦ by
                rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz2
                exact List.disjoint_left.mp (hP_disj hia_ne_ib.symm)
                  (Walk.support_takeUntil_subset_support _ _ (hKbinP z hz1))
                  (Walk.support_takeUntil_subset_support _ _ (hKainP z hz2)))
              hrr_notKb
              (fun h ↦ by
                rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at h
                exact hrr_notKa h)
          · exact hclose_route ia ib sa ua s Ka .nil hia_ne_ib hsaS hsav hsas
              hua hv_adj_ab hs_adj_ab hKap Walk.IsPath.nil hKaout hKamS
              (fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hS_disj_D s hsS)
              (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
              (fun z hz1 hz2 ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz2
                exact hsas ((hKamS z hz1 (hz2 ▸ hsS)).symm.trans hz2))
              hrr_notKa
              (fun h ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at h
                exact hRout_disj_S (r ir) hrr_out (h ▸ hsS))
    · -- Every `s ∈ S \ {v}` has `d + 1 ≤ deg_S(s)`! Upgrade `hS_path` to `d + 1`!
      push Not at hex_eqd
      have hHH1 : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 3 ≤ (h2 - h1).val := by
        intro h1 hh1 h2 hh2 hne
        rw [hHset_def] at hh1 hh2
        rcases Finset.mem_image.mp hh1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hh2 with ⟨i2, hi2, rfl⟩
        have hi12 : i1 ≠ i2 := fun h ↦ hne (congrArg idxA h)
        obtain ⟨s1, u1, K1, hs1S, _, hu1, hK1p, hK1out, hK1mS, hK1inP, _⟩ := hex_hit_leg i1 hi1
        obtain ⟨s2, u2, K2, hs2S, _, hu2, hK2p, hK2out, hK2mS, hK2inP, _⟩ := hex_hit_leg i2 hi2
        have hs12 : s1 ≠ s2 := fun hEq ↦ List.disjoint_left.mp (hP_disj hi12)
          (Walk.support_takeUntil_subset_support _ _ (hK1inP s1 K1.end_mem_support))
          (Walk.support_takeUntil_subset_support _ _ (hK2inP s1 (hEq ▸ K2.end_mem_support)))
        obtain ⟨p, hp, hplen⟩ := exists_isPath_length_ge_of_isVertexConnected_two_except_one
          hS_2conn ⟨v, hvS⟩ (by omega : 2 ≤ d + 1)
          (fun x hx ↦ by
            rw [hS_deg_eq x]
            have hge := hS_deg_ge_all hS_all x.1 x.2
            have hne' := hex_eqd x.1 x.2 (fun h ↦ hx (Subtype.ext h))
            omega)
          (x := ⟨s1, hs1S⟩) (y := ⟨s2, hs2S⟩) (fun h ↦ hs12 (congrArg Subtype.val h))
        let Qp : B.Walk s1 s2 := p.map (Embedding.induce (S : Set V)).toHom
        have hQp_len : Qp.length = p.length := Walk.length_map _ p
        have hQp_S : ∀ z ∈ Qp.support, z ∈ S := fun z hz ↦ by
          obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz; exact y.2
        let KQ : B.Walk u1 s2 := K1.append Qp
        have hKQ_p : KQ.IsPath := walk_append_isPath hK1p (hp.map Subtype.val_injective)
          fun z hzk hzq ↦ hK1mS z hzk (hQp_S z hzq)
        let L : B.Walk u1 u2 := KQ.append K2.reverse
        have hL_p : L.IsPath := walk_append_isPath hKQ_p hK2p.reverse fun z hzk hzk2 ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hzk2
          rw [Walk.support_append, List.mem_append] at hzk
          rcases hzk with hz1 | hz2
          · exact (List.disjoint_left.mp (hP_disj hi12)
              (Walk.support_takeUntil_subset_support _ _ (hK1inP z hz1))
              (Walk.support_takeUntil_subset_support _ _ (hK2inP z hzk2))).elim
          · exact hK2mS z hzk2 (hQp_S z (List.mem_of_mem_tail hz2))
        have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzk | hzk2
          · rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact hK1out z hz1
            · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
          · have hm := List.mem_of_mem_tail hzk2
            rw [Walk.support_reverse, List.mem_reverse] at hm
            exact hK2out z hm
        have hgap := dv_forward_gap_ge hD hDmax hne hu1 hu2.symm L hL_p hL_out
        rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at hgap; omega
      obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Hset.card)
      have hg1 := hHH1 h1 hh1 h2 hh2 h12
      have hg2 := hHH1 h2 hh2 h1 hh1 h12.symm
      have hsum : (h2 - h1).val + (h1 - h2).val = D.length := by
        have hne0 : h2 - h1 ≠ 0 := sub_ne_zero.mpr h12.symm
        have hneg : h1 - h2 = -(h2 - h1) := by ring
        have hlt := ZMod.val_lt (h2 - h1)
        have hpos : 0 < (h2 - h1).val := Nat.pos_of_ne_zero fun h ↦ by
          have h0' := ZMod.natCast_zmod_val (h2 - h1)
          rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
        rw [hneg, ZMod.neg_val]; simp [hne0]; omega
      omega
  · -- `∃ y₀ ∈ Q₀ \ S` adjacent to `dv D hD p_ext`: since `Nv = Hset`, `I_avoid := ∅` gives
    -- `K0 : u0 → c₀` of length `≥ 1`, yielding `dist(h_ext, h) ≥ d + 3` for `h ∈ Hset \ {h_ext}`.
    obtain ⟨h_ext, u0, K0, hh_ext, hK0_p, hK0_len, hK0_out, hK0_mS, _⟩ :=
      exists_ext_hit_of_proper_D_nbr hD hc₀S hS_sub_Q₀ hQ₀_conn hS_closed hQ₀_disj_D
        hy₀Q₀ hy₀_notS hy₀_adj (I_avoid := (∅ : Finset (Fin k))) (t_end := a)
        (L := fun _ ↦ .nil) (by simp) (by simp) (by simp) (by simp) hidxA_eq
    have hex_dist : ∀ h ∈ Hset, h ≠ h_ext →
        d + 3 ≤ (h - h_ext).val ∧ d + 3 ≤ (h_ext - h).val := by
      intro h hh hne
      have hhv : B.Adj v (dv D hD h) := by
        rw [← hNv_eq_H, hNv_def] at hh; exact (Finset.mem_filter.mp hh).2
      obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path c₀ hc₀S v hvS hv_ne_c₀.symm
      let L : B.Walk u0 v := K0.append Qp
      have hL_p : L.IsPath := walk_append_isPath hK0_p hQp_p fun z hzk hzq ↦
        hK0_mS z hzk (hQp_S z hzq)
      have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzk | hzq
        · exact hK0_out z hzk
        · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq))
      have h1 := dv_forward_gap_ge hD hDmax hne.symm hh_ext hhv L hL_p hL_out
      have h2' := dv_forward_gap_ge hD hDmax hne hhv.symm hh_ext.symm L.reverse hL_p.reverse
        (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
      rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2'; omega
    let H' : Finset (ZMod D.length) := insert h_ext Hset
    have hH'_ge2 : 2 ≤ H'.card := by
      have : Hset.card ≤ H'.card := Finset.card_le_card (Finset.subset_insert _ _); omega
    have hcore := card_hit_extra_core hd2 h2d4 H' ∅ ∅ (h0 := h_ext) (Finset.mem_insert_self _ _)
      (fun h1 hh1 h2 hh2 hne ↦ by
        rw [Finset.mem_insert] at hh1 hh2
        rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
        · exact (hne rfl).elim
        · have := hex_dist h2 hh2' hne.symm; omega
        · have := hex_dist h1 hh1' hne; omega
        · exact hHH h1 hh1' h2 hh2' hne)
      (fun h2 hh2 hne ↦ by
        rw [Finset.mem_insert] at hh2
        rcases hh2 with rfl | hh2'
        · exact (hne rfl).elim
        · exact hex_dist h2 hh2' hne)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have h1 := hcore.1 hH'_ge2
    have hmul_le : 2 * (d + 2) ≤ H'.card * (d + 2) := Nat.mul_le_mul_right _ hH'_ge2
    omega

/-- **Preferred end-block selection**: given a finite connected simple graph `G` (`|V| ≥ 2`) and
a vertex predicate `hasD : V → Prop`, selects an end-block `(S, c₀)` such that either
1. no non-cut vertex of `S` satisfies `hasD`, or
2. `S` is all of `V`, or
3. some vertex outside `S` satisfies `hasD`, AND if `S` is a `K₂` (`¬ 2`-connected) then some
   leaf `v₂ ∉ S` (`deg_G(v₂) = 1`) satisfies `hasD`. -/
theorem exists_preferred_end_block [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V) (hasD : V → Prop) :
    ∃ (S : Finset V) (c₀ : V), c₀ ∈ S ∧ 2 ≤ S.card ∧
      (∀ x ∈ S, x ≠ c₀ → ∀ y : V, G.Adj x y → y ∈ S) ∧
      ((S.card = 2 ∧ ∃ u ∈ S, u ≠ c₀ ∧ G.Adj c₀ u) ∨ (G.induce (S : Set V)).IsVertexConnected 2) ∧
      ((∀ x ∈ S, x ≠ c₀ → ¬hasD x) ∨ (∀ x : V, x ∈ S) ∨ (∃ y : V, y ∉ S ∧ hasD y)) ∧
      ((∀ x ∈ S, x ≠ c₀ → ¬hasD x) ∨ (∀ x : V, x ∈ S) ∨
        (G.induce (S : Set V)).IsVertexConnected 2 ∨
        (∃ v₂ : V, v₂ ∉ S ∧ (G.neighborFinset v₂).card = 1 ∧ hasD v₂)) := by
  classical
  obtain ⟨S₁, c₁, hc₁, hS₁_card2, hS₁_closed, hS₁_type⟩ :=
    exists_end_block_of_connected hconn hcard2
  by_cases hS₁_all : ∀ x : V, x ∈ S₁
  · exact ⟨S₁, c₁, hc₁, hS₁_card2, hS₁_closed, hS₁_type, Or.inr (Or.inl hS₁_all),
      Or.inr (Or.inl hS₁_all)⟩
  · push Not at hS₁_all
    obtain ⟨w₀, hw₀⟩ := hS₁_all
    obtain ⟨S₂, c₂, hc₂, hS₂_card2, hS₂_disj, hS₂_closed, hS₂_type⟩ :=
      exists_second_end_block_of_proper hconn hc₁ hS₁_closed hw₀
    by_cases hS₁_noD : ∀ x ∈ S₁, x ≠ c₁ → ¬hasD x
    · exact ⟨S₁, c₁, hc₁, hS₁_card2, hS₁_closed, hS₁_type, Or.inl hS₁_noD, Or.inl hS₁_noD⟩
    · by_cases hExt₁ : ∃ y : V, y ∉ S₁ ∧ hasD y
      · rcases hS₁_type with hK₂₁ | h2c₁
        · rcases hS₂_type with ⟨hS₂2, u₂, hu₂S₂, hu₂ne, hc₂u₂⟩ | h2c₂
          · by_cases hu₂D : hasD u₂
            · have hu₂_notS₁ : u₂ ∉ S₁ := hS₂_disj u₂ hu₂S₂ hu₂ne
              have hu₂_deg1 : (G.neighborFinset u₂).card = 1 := by
                have hPair : S₂ = {c₂, u₂} :=
                  (Finset.eq_of_subset_of_card_le (s := {c₂, u₂}) (t := S₂) (fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hc₂
                    · exact hu₂S₂)
                    (by rw [Finset.card_pair hu₂ne.symm, hS₂2])).symm
                have hEq : G.neighborFinset u₂ = {c₂} := by
                  ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
                  refine ⟨fun hzu ↦ ?_, fun hEq ↦ hEq ▸ hc₂u₂.symm⟩
                  have hzS₂ := hS₂_closed u₂ hu₂S₂ hu₂ne z hzu
                  rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hzS₂
                  exact hzS₂.resolve_right fun hEq ↦ G.ne_of_adj hzu hEq.symm
                rw [hEq, Finset.card_singleton]
              exact ⟨S₁, c₁, hc₁, hS₁_card2, hS₁_closed, Or.inl hK₂₁, Or.inr (Or.inr hExt₁),
                Or.inr (Or.inr (Or.inr ⟨u₂, hu₂_notS₁, hu₂_deg1, hu₂D⟩))⟩
            · -- `u₂` is the unique non-cut vertex of `S₂`, and `¬hasD u₂`: switch to `(S₂, c₂)`!
              have hS₂_noD : ∀ x ∈ S₂, x ≠ c₂ → ¬hasD x := by
                have hPair : S₂ = {c₂, u₂} :=
                  (Finset.eq_of_subset_of_card_le (s := {c₂, u₂}) (t := S₂) (fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hc₂
                    · exact hu₂S₂)
                    (by rw [Finset.card_pair hu₂ne.symm, hS₂2])).symm
                intro x hx hxne
                rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hx
                exact (hx.resolve_left hxne) ▸ hu₂D
              exact ⟨S₂, c₂, hc₂, hS₂_card2, hS₂_closed, Or.inl ⟨hS₂2, u₂, hu₂S₂, hu₂ne, hc₂u₂⟩,
                Or.inl hS₂_noD, Or.inl hS₂_noD⟩
          · -- `S₂` is `2`-connected!
            by_cases hExt₂ : ∃ y : V, y ∉ S₂ ∧ hasD y
            · exact ⟨S₂, c₂, hc₂, hS₂_card2, hS₂_closed, Or.inr h2c₂,
                Or.inr (Or.inr hExt₂), Or.inr (Or.inr (Or.inl h2c₂))⟩
            · -- No vertex outside `S₂` satisfies `hasD`! Since `S₁ \ {c₁}` has a `hasD` vertex
              -- `x₁`,
              -- `x₁ ∈ S₂`, impossible unless `x₁ = c₂`, in which case `S₁ \ {c₁} = {c₂}`?
              -- Wait: `hS₂_disj` says `∀ x ∈ S₂, x ≠ c₂ → x ∉ S₁`, so `S₁ ∩ S₂ ⊆ {c₂}`!
              -- If `c₂ ∈ S₁ \ {c₁}`, then `c₂` is the ONLY vertex of `S₁ \ {c₁}` (`S₁ = {c₁, c₂}`),
              -- and `c₁ ∉ S₂`? Wait: if `S₁ = {c₁, c₂}`, then `c₁ ∈ S₁` is adjacent to `c₂` and
              -- `c₂` has all neighbors in `S₁` (`hS₁_closed`), contradicting `S₂ \ {c₂} ∩ S₁ = ∅`!
              exfalso
              push Not at hS₁_noD hExt₂
              obtain ⟨x₁, hx₁S₁, hx₁ne, hx₁D⟩ := hS₁_noD
              have hx₁S₂ : x₁ ∈ S₂ := by by_contra hnot; exact hExt₂ x₁ hnot hx₁D
              have hx₁_eq : x₁ = c₂ := by by_contra hne; exact hS₂_disj x₁ hx₁S₂ hne hx₁S₁
              have hS₂_sub : (S₂.erase c₂).Nonempty := Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem hc₂]; omega)
              obtain ⟨y₂, hy₂er⟩ := hS₂_sub
              have hy₂S₂ : y₂ ∈ S₂ := (Finset.mem_erase.mp hy₂er).2
              have hy₂ne : y₂ ≠ c₂ := (Finset.mem_erase.mp hy₂er).1
              have hpre := (isVertexConnected_iff.mp h2c₂).2 (s := ∅) (by simp)
              obtain ⟨p⟩ := hpre ⟨⟨c₂, hc₂⟩, by simp⟩ ⟨⟨y₂, hy₂S₂⟩, by simp⟩
              have hpos : 1 ≤ p.length := by
                by_contra h0l
                exact hy₂ne (congrArg (fun z : (({}ᶜ : Set (S₂ : Set V))) ↦ z.1.1)
                  (Walk.eq_of_length_eq_zero (p := p) (by omega))).symm
              obtain ⟨z₂, hadj, _, _⟩ := walk_cons_of_pos p hpos
              have hz₂S₁ : z₂.1.1 ∈ S₁ := hS₁_closed x₁ hx₁S₁ hx₁ne z₂.1.1 (hx₁_eq.symm ▸ hadj)
              have hz₂ne : z₂.1.1 ≠ c₂ := fun hEq ↦ G.ne_of_adj hadj hEq.symm
              exact hS₂_disj z₂.1.1 z₂.1.2 hz₂ne hz₂S₁
        · exact ⟨S₁, c₁, hc₁, hS₁_card2, hS₁_closed, Or.inr h2c₁,
            Or.inr (Or.inr hExt₁), Or.inr (Or.inr (Or.inl h2c₁))⟩
      · -- No vertex outside `S₁` satisfies `hasD`: switch to `(S₂, c₂)`!
        push Not at hExt₁
        have hS₂_noD : ∀ x ∈ S₂, x ≠ c₂ → ¬hasD x := fun x hx hxne ↦ hExt₁ x (hS₂_disj x hx hxne)
        exact ⟨S₂, c₂, hc₂, hS₂_card2, hS₂_closed, hS₂_type, Or.inl hS₂_noD, Or.inl hS₂_noD⟩

/-- Case 1b (`Ihit = ∅`, external path from `S \ {v}` hits `(pref j0).support` outside `D`):
since `K0` has length `≥ 1`, effective gap increases by `1` (`d_eff = d + 1`), closing the
threshold `D.length ≤ 2 * q - 2` unconditionally. -/
theorem false_of_case1b
    [DecidableEq V]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) [NeZero D.length]
    {q d : ℕ} (hq : 4 ≤ q) (htq : D.length ≤ 2 * q - 2) (hd_pos : 1 ≤ d)
    (h2d4 : 2 * d + 4 ≤ D.length)
    {S : Finset V} {v s_ext w_hit : V}
    (hs_ext_S : s_ext ∈ S) (hs_ext_ne_v : s_ext ≠ v)
    (hw_D : w_hit ∉ D.support)
    (K_raw : B.Walk s_ext w_hit) (hK_raw_path : K_raw.IsPath)
    (hK_raw_meetS : ∀ z ∈ K_raw.support, z ∈ S → z = s_ext)
    {k : ℕ} {a b r : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    (ha_D : ∀ i, a i ∈ D.support)
    (hP_path : ∀ i, (P i).IsPath) (hr_supp : ∀ i, r i ∈ (P i).support)
    (hP_meet_D : ∀ i z, z ∈ (P i).support → z ∈ D.support → z = a i)
    (hP_disj : ∀ {i j : Fin k}, i ≠ j → (P i).support.Disjoint (P j).support)
    {idxA : Fin k → ZMod D.length} (hidxA_eq : ∀ i, dv D hD (idxA i) = a i)
    (hidxA_inj : Function.Injective idxA)
    {Nv : Finset (ZMod D.length)} {J : Finset (Fin k)} {j0 : Fin k}
    (hNv_adj : ∀ p ∈ Nv, B.Adj v (dv D hD p))
    (hj0 : j0 ∈ J) (hw_Pj0 : w_hit ∈ ((P j0).takeUntil (r j0) (hr_supp j0)).support)
    (hJ_noS : ∀ j ∈ J, ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S)
    (hw_hit_first : ∀ z ∈ K_raw.support,
      (z ∈ D.support ∨ ∃ j ∈ J, z ∈ ((P j).takeUntil (r j) (hr_supp j)).support) → z = w_hit)
    (hdeg : q ≤ d + Nv.card + J.card)
    (h6v : ∀ (N1 : Finset (ZMod D.length)) (J1 : Finset (Fin k)), N1 ⊆ Nv → J1 ⊆ J →
      let Zx := J1.image idxA
      (∀ p ∈ N1, p + 1 ∉ N1) ∧ (∀ p ∈ N1, p + 1 ∉ Zx) ∧ (∀ p ∈ N1, p + 2 ∉ Zx) ∧
      (∀ q' ∈ Zx, q' + 1 ∉ N1) ∧ (∀ q' ∈ Zx, q' + 2 ∉ N1) ∧ (∀ q' ∈ Zx, q' + 3 ∉ Zx))
    (hbridge_N_len : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      d + 2 + K.length ≤ (p - h0).val ∧ d + 2 + K.length ≤ (h0 - p).val)
    (hbridge_J_len : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
      s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
      d + 3 + K.length ≤ (idxA j - h0).val ∧ d + 3 + K.length ≤ (h0 - idxA j).val) :
    False := by
  let pref0 := (P j0).takeUntil (r j0) (hr_supp j0)
  let K_comb : B.Walk (a j0) s_ext := (pref0.takeUntil w_hit hw_Pj0).append K_raw.reverse
  have hK_comb_path : K_comb.IsPath :=
    walk_append_isPath (((hP_path j0).takeUntil _).takeUntil _) hK_raw_path.reverse
      fun z hzp hzk ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hzk
        exact hw_hit_first z hzk
          (Or.inr ⟨j0, hj0, Walk.support_takeUntil_subset_support pref0 hw_Pj0 hzp⟩)
  have hj0_noS : ∀ z ∈ pref0.support, z ∉ S := hJ_noS j0 hj0
  have hK_comb_len2 : 2 ≤ K_comb.length := by
    have h1 : 1 ≤ (pref0.takeUntil w_hit hw_Pj0).length := by
      by_contra h0l
      have heq : a j0 = w_hit :=
        Walk.eq_of_length_eq_zero (p := pref0.takeUntil w_hit hw_Pj0) (by omega)
      exact hw_D (heq ▸ ha_D j0)
    have h2 : 1 ≤ K_raw.reverse.length := by
      by_contra h0l
      have heq : w_hit = s_ext := Walk.eq_of_length_eq_zero (p := K_raw.reverse) (by omega)
      exact hj0_noS w_hit hw_Pj0 (heq ▸ hs_ext_S)
    rw [Walk.length_append]; omega
  obtain ⟨u0, hau0, K0, hK0_def⟩ := walk_cons_of_pos K_comb (by omega)
  have hK0_len : 1 ≤ K0.length := by
    have := congrArg Walk.length hK0_def; rw [Walk.length_cons] at this; omega
  have hK0_path : K0.IsPath := (hK0_def ▸ hK_comb_path).of_cons
  have hK0_in_comb : ∀ z ∈ K0.support, z ∈ K_comb.support ∧ z ≠ a j0 := by
    intro z hz
    have hz1 : z ∈ K_comb.support := by
      rw [hK0_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
    refine ⟨hz1, fun hEq ↦ ?_⟩
    have hnd := (hK0_def ▸ hK_comb_path).support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (hEq ▸ hz)
  have hK0_out : ∀ z ∈ K0.support, z ∉ D.support := fun z hz hzD ↦ by
    have h1 := (hK0_in_comb z hz).1
    rw [Walk.support_append, List.mem_append] at h1
    rcases h1 with hzp | hzk
    · have hzP := Walk.support_takeUntil_subset_support (P j0) (hr_supp j0)
        (Walk.support_takeUntil_subset_support pref0 hw_Pj0 hzp)
      exact (hK0_in_comb z hz).2 (hP_meet_D j0 z hzP hzD)
    · have hz_raw : z ∈ K_raw.support := by
        have hmem := List.mem_of_mem_tail hzk
        rwa [Walk.support_reverse, List.mem_reverse] at hmem
      have hEq : z = w_hit := hw_hit_first z hz_raw (Or.inl hzD)
      have hK_eq : K_raw.reverse.support = w_hit :: K_raw.reverse.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil K_raw.reverse)).symm
        rwa [Walk.head_support] at h
      have hnd := hK_raw_path.reverse.support_nodup; rw [hK_eq, List.nodup_cons] at hnd
      exact hnd.1 (hEq ▸ hzk)
  have hK0_meetS : ∀ z ∈ K0.support, z ∈ S → z = s_ext := fun z hz hzS ↦ by
    have h1 := (hK0_in_comb z hz).1
    rw [Walk.support_append, List.mem_append] at h1
    rcases h1 with hzp | hzk
    · exact (hj0_noS z (Walk.support_takeUntil_subset_support pref0 hw_Pj0 hzp) hzS).elim
    · have hz_raw : z ∈ K_raw.support := by
        have hmem := List.mem_of_mem_tail hzk
        rwa [Walk.support_reverse, List.mem_reverse] at hmem
      exact hK_raw_meetS z hz_raw hzS
  have hK0_disjJ : ∀ j ∈ J.erase j0, ∀ z ∈ K0.support,
      z ∉ ((P j).takeUntil (r j) (hr_supp j)).support := fun j hj z hz hzP ↦ by
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
    have h1 := (hK0_in_comb z hz).1
    rw [Walk.support_append, List.mem_append] at h1
    rcases h1 with hzp | hzk
    · exact List.disjoint_left.mp (hP_disj hne)
        (Walk.support_takeUntil_subset_support (P j) (hr_supp j) hzP)
        (Walk.support_takeUntil_subset_support (P j0) (hr_supp j0)
          (Walk.support_takeUntil_subset_support pref0 hw_Pj0 hzp))
    · have hz_raw : z ∈ K_raw.support := by
        have hmem := List.mem_of_mem_tail hzk
        rwa [Walk.support_reverse, List.mem_reverse] at hmem
      have hEq := hw_hit_first z hz_raw (Or.inr ⟨j, hjJ, hzP⟩)
      have hK_eq : K_raw.reverse.support = w_hit :: K_raw.reverse.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil K_raw.reverse)).symm
        rwa [Walk.head_support] at h
      have hnd := hK_raw_path.reverse.support_nodup; rw [hK_eq, List.nodup_cons] at hnd
      exact hnd.1 (hEq ▸ hzk)
  let h0 := idxA j0
  have hh0u0 : B.Adj (dv D hD h0) u0 := (hidxA_eq j0).symm ▸ hau0
  let Hset : Finset (ZMod D.length) := {h0}
  let N' : Finset (ZMod D.length) := Nv.erase h0
  let Z' : Finset (ZMod D.length) := (J.erase j0).image idxA
  have hZ'_card : Z'.card = (J.erase j0).card := Finset.card_image_of_injective _ hidxA_inj
  obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ :=
    h6v N' (J.erase j0) (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hNv_le : Nv.card ≤ N'.card + 1 := by
    dsimp only [N']
    by_cases hm : h0 ∈ Nv
    · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0, hm⟩; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  have hJ_le : J.card ≤ (J.erase j0).card + 1 := by
    rw [Finset.card_erase_of_mem hj0]; have := Finset.card_pos.mpr ⟨j0, hj0⟩; omega
  have hgapN : ∀ p ∈ N', d + 3 ≤ (p - h0).val ∧ d + 3 ≤ (h0 - p).val := fun p hp ↦ by
    have hb := hbridge_N_len h0 p s_ext u0 K0 hs_ext_S hs_ext_ne_v
      (Finset.mem_erase.mp hp).1 (hNv_adj p (Finset.mem_of_mem_erase hp))
      hh0u0 hK0_path hK0_out hK0_meetS
    omega
  have hgapJ : ∀ q' ∈ Z', d + 4 ≤ (q' - h0).val ∧ d + 4 ≤ (h0 - q').val := fun q' hq' ↦ by
    rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
    have hb := hbridge_J_len h0 s_ext u0 K0 j hs_ext_S hs_ext_ne_v
      (Finset.mem_of_mem_erase hj) (fun hEq ↦ (Finset.mem_erase.mp hj).1 (hidxA_inj hEq))
      hh0u0 hK0_path hK0_out hK0_meetS (hK0_disjJ j hj)
    omega
  by_cases h2d6 : 2 * (d + 1) + 4 ≤ D.length
  · have hbound := card_add_card_add_hit_le_sub_two_mul (d := d + 1) (by omega) h2d6
      Hset N' Z' (Finset.singleton_nonempty h0)
      (fun h1 hh1 h2 hh2 hne ↦ by
        rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
      (fun h hh p hp ↦ by rw [Finset.mem_singleton] at hh; subst h; exact hgapN p hp)
      (fun h hh q' hq' ↦ by rw [Finset.mem_singleton] at hh; subst h; exact hgapJ q' hq')
      hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
    rw [Finset.card_singleton, hZ'_card] at hbound; omega
  · have hN'0 : N' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hb := hgapN p hp
      have hne0 : p - h0 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hp).1
      have hlt := ZMod.val_lt (p - h0)
      have hpos : 0 < (p - h0).val := Nat.pos_of_ne_zero fun h ↦ by
        have h0' := ZMod.natCast_zmod_val (p - h0)
        rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
      have hneg : h0 - p = -(p - h0) := by ring
      have hsum : (p - h0).val + (h0 - p).val = D.length := by
        rw [hneg, ZMod.neg_val]; simp [hne0]; omega
      omega
    have hZ'0 : Z' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q' hq' ↦ by
      have hb := hgapJ q' hq'
      rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
      have hne0 : idxA j - h0 ≠ 0 :=
        sub_ne_zero.mpr fun hEq ↦ (Finset.mem_erase.mp hj).1 (hidxA_inj hEq)
      have hlt := ZMod.val_lt (idxA j - h0)
      have hpos : 0 < (idxA j - h0).val := Nat.pos_of_ne_zero fun h ↦ by
        have h0' := ZMod.natCast_zmod_val (idxA j - h0)
        rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
      have hneg : h0 - idxA j = -(idxA j - h0) := by ring
      have hsum : (idxA j - h0).val + (h0 - idxA j).val = D.length := by
        rw [hneg, ZMod.neg_val]; simp [hne0]; omega
      omega
    rw [hN'0, Finset.card_empty] at hNv_le
    rw [hZ'0, Finset.card_empty] at hZ'_card; omega

/-- Case 2b (`2 ≤ d`, `N' = Z' = ∅`, `2 ≤ Hset.card`) when `Sv \ Iv` is nonempty:
picking `i* ∈ Sv \ Iv` (`v ∈ (pref i*).support`) produces either a new hit vertex (giving
`(Hset.card + 1) * (d + 2) ≤ t`) or a new `Z`-vertex (closing via
`card_add_card_le_sub_of_hit_ge_two`). -/
theorem false_of_case2b_empty_istar
    [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) [NeZero D.length]
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q d : ℕ} (hq : 4 ≤ q) (htq : D.length ≤ 2 * q - 2) (hd2 : 2 ≤ d)
    (h2d4 : 2 * d + 4 ≤ D.length) (h3_ne0 : (3 : ZMod D.length) ≠ 0)
    {S : Finset V} {v : V} (hvS : v ∈ S) (hS_disj_D : ∀ x ∈ S, x ∉ D.support)
    {k : ℕ} {a b r : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    (ha_D : ∀ i, a i ∈ D.support)
    (hP_path : ∀ i, (P i).IsPath) (hr_supp : ∀ i, r i ∈ (P i).support)
    (hP_meet_D : ∀ i z, z ∈ (P i).support → z ∈ D.support → z = a i)
    (hP_disj : ∀ {i j : Fin k}, i ≠ j → (P i).support.Disjoint (P j).support)
    {idxA : Fin k → ZMod D.length} (hidxA_eq : ∀ i, dv D hD (idxA i) = a i)
    (hidxA_inj : Function.Injective idxA)
    {Nv Hset : Finset (ZMod D.length)} {Sv Iv Ihit : Finset (Fin k)}
    (hNv_def : Nv = Finset.univ.filter fun p ↦ B.Adj v (dv D hD p))
    (hIv_def : Iv = Sv.filter fun i ↦ v ∉ ((P i).takeUntil (r i) (hr_supp i)).support)
    (hIhit_sub_Iv : Ihit ⊆ Iv) (hHset_def : Hset = Ihit.image idxA)
    (hNv_sub_H : Nv ⊆ Hset) (hH2 : 2 ≤ Hset.card)
    (hH_card : Hset.card = Ihit.card) (hIv_eq_Ihit : Iv.card = Ihit.card)
    (hSv_gt_Iv : Iv.card < Sv.card) (hSv_le_Iv : Sv.card ≤ Iv.card + 1)
    (hv_deg_tot : q + 1 ≤ d + Nv.card + Sv.card)
    (hHH : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hS_path : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      ∃ Qp : B.Walk u w, Qp.IsPath ∧ d ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ S)
    (hex_hit_leg : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
      s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
      (∀ z ∈ K_i.support, z ∉ D.support) ∧ (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
      (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support)) :
    False := by
  have hNv_le : Nv.card ≤ Hset.card := Finset.card_le_card hNv_sub_H
  have hH_ne : Hset.Nonempty := Finset.card_pos.mp (by omega)
  have hlin : 2 * d + 4 * Hset.card ≤ Hset.card * (d + 2) + 4 := by
    have hmul : (Hset.card - 2) * (d - 2) + 2 * d + 2 * Hset.card = Hset.card * d + 4 := by
      zify [hH2, hd2]; ring
    have : Hset.card * (d + 2) = Hset.card * d + 2 * Hset.card := by ring
    omega
  have hIv_sub_Sv : Iv ⊆ Sv := by rw [hIv_def]; exact Finset.filter_subset _ _
  obtain ⟨istar, histar⟩ : (Sv \ Iv).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card hIv_sub_Sv; omega)
  have histar_Sv : istar ∈ Sv := (Finset.mem_sdiff.mp histar).1
  have histar_notIv : istar ∉ Iv := (Finset.mem_sdiff.mp histar).2
  have hv_in_pref : v ∈ ((P istar).takeUntil (r istar) (hr_supp istar)).support := by
    by_contra hnot
    exact histar_notIv (by rw [hIv_def]; exact Finset.mem_filter.mpr ⟨histar_Sv, hnot⟩)
  let pref_s := ((P istar).takeUntil (r istar) (hr_supp istar)).takeUntil v hv_in_pref
  have hpref_s_path : pref_s.IsPath := ((hP_path istar).takeUntil _).takeUntil _
  have hpref_s_pos : 1 ≤ pref_s.length := by
    by_contra h0l
    have heq : a istar = v := Walk.eq_of_length_eq_zero (p := pref_s) (by omega)
    exact hS_disj_D v hvS (heq ▸ ha_D istar)
  have histar_notH : idxA istar ∉ Hset := by
    intro hm
    rw [hHset_def] at hm; rcases Finset.mem_image.mp hm with ⟨i, hi, hiEq⟩
    exact histar_notIv (hidxA_inj hiEq ▸ hIhit_sub_Iv hi)
  by_cases hlen1 : pref_s.length = 1
  · obtain ⟨u1, hau1, tail1, hdef1⟩ := walk_cons_of_pos pref_s hpref_s_pos
    have htail0 : tail1.length = 0 := by rw [hdef1, Walk.length_cons] at hlen1; omega
    have hu1v : u1 = v := Walk.eq_of_length_eq_zero htail0
    have hv_adj : B.Adj v (dv D hD (idxA istar)) := by
      rw [hidxA_eq istar]; exact (hu1v ▸ hau1).symm
    have hmemNv : idxA istar ∈ Nv := by
      rw [hNv_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_adj⟩
    exact histar_notH (hNv_sub_H hmemNv)
  · by_cases hhit_sv : ∃ z ∈ pref_s.support, z ∈ S ∧ z ≠ v
    · obtain ⟨s_st, hs_supp, ⟨hs_S, hs_ne_v⟩, hs_first⟩ :=
        exists_first_mem_walk pref_s (fun z ↦ z ∈ S ∧ z ≠ v) hhit_sv
      let K_raw := pref_s.takeUntil s_st hs_supp
      have hK_raw_path : K_raw.IsPath := hpref_s_path.takeUntil _
      have hK_pos : 1 ≤ K_raw.length := by
        by_contra h0l
        have heq : a istar = s_st := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
        exact hS_disj_D s_st hs_S (heq ▸ ha_D istar)
      obtain ⟨u_st, hau_st, K_st, hKst_def⟩ := walk_cons_of_pos K_raw hK_pos
      have hKst_path : K_st.IsPath := (hKst_def ▸ hK_raw_path).of_cons
      have hKst_in_raw : ∀ z ∈ K_st.support, z ∈ K_raw.support ∧ z ≠ a istar := by
        intro z hz
        have hz1 : z ∈ K_raw.support := by
          rw [hKst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        refine ⟨hz1, fun hEq ↦ ?_⟩
        have hnd := (hKst_def ▸ hK_raw_path).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hEq ▸ hz)
      have hKst_no_v : v ∉ K_st.support := fun hvm ↦ by
        have hv_raw := (hKst_in_raw v hvm).1
        have hnd_app : (K_raw.append (pref_s.dropUntil s_st hs_supp)).IsPath := by
          rwa [Walk.take_spec pref_s hs_supp]
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at hnd_app
        have hdrop_eq : (pref_s.dropUntil s_st hs_supp).support =
            s_st :: (pref_s.dropUntil s_st hs_supp).support.tail := by
          have h := (List.cons_head_tail
            (Walk.support_ne_nil (pref_s.dropUntil s_st hs_supp))).symm
          rwa [Walk.head_support] at h
        have hv_drop := (pref_s.dropUntil s_st hs_supp).end_mem_support
        rw [hdrop_eq, List.mem_cons] at hv_drop
        rcases hv_drop with hEq | hv_tail
        · exact hs_ne_v hEq.symm
        · exact hnd_app.2.2 v hv_raw v hv_tail rfl
      have hKst_meetS : ∀ z ∈ K_st.support, z ∈ S → z = s_st := fun z hz hzS ↦
        hs_first z (hKst_in_raw z hz).1 ⟨hzS, fun hEq ↦ hKst_no_v (hEq ▸ hz)⟩
      have hKst_inP : ∀ z ∈ K_st.support, z ∈ (P istar).support := fun z hz ↦
        Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
          (Walk.support_takeUntil_subset_support _ hv_in_pref
            (Walk.support_takeUntil_subset_support pref_s hs_supp (hKst_in_raw z hz).1))
      have hKst_out : ∀ z ∈ K_st.support, z ∉ D.support := fun z hz hzD ↦
        (hKst_in_raw z hz).2 (hP_meet_D istar z (hKst_inP z hz) hzD)
      let H2 : Finset (ZMod D.length) := insert (idxA istar) Hset
      have hH2_card : H2.card = Hset.card + 1 := Finset.card_insert_of_notMem histar_notH
      have hHH2 : ∀ h1 ∈ H2, ∀ h2 ∈ H2, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
        have hpair : ∀ (i : Fin k), i ∈ Ihit →
            d + 2 ≤ (idxA i - idxA istar).val ∧ d + 2 ≤ (idxA istar - idxA i).val := by
          intro i hi
          have hne : i ≠ istar := fun h ↦ histar_notIv (h ▸ hIhit_sub_Iv hi)
          obtain ⟨s_i, u_i, K_i, hs_iS, _, hu_i, hKp, hKout, hKmS, hKinP⟩ := hex_hit_leg i hi
          have hs_ne : s_st ≠ s_i := fun hEq ↦
            List.disjoint_left.mp (hP_disj hne.symm)
              (hKst_inP s_st K_st.end_mem_support)
              (Walk.support_takeUntil_subset_support _ _
                (hKinP s_st (hEq ▸ K_i.end_mem_support)))
          obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s_st hs_S s_i hs_iS hs_ne
          let KQ : B.Walk u_st s_i := K_st.append Qp
          have hKQ_path : KQ.IsPath :=
            walk_append_isPath hKst_path hQp_p fun z hzk hzq ↦ hKst_meetS z hzk (hQp_S z hzq)
          let L : B.Walk u_st u_i := KQ.append K_i.reverse
          have hL_path : L.IsPath := walk_append_isPath hKQ_path hKp.reverse fun z hzk hzKi ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hzKi
            rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact (List.disjoint_left.mp (hP_disj hne.symm) (hKst_inP z hz1)
                (Walk.support_takeUntil_subset_support _ _ (hKinP z hzKi))).elim
            · exact hKmS z hzKi (hQp_S z (List.mem_of_mem_tail hz2))
          have hL_out : ∀ z ∈ L.support, z ∉ D.support := by
            intro z hz
            rw [Walk.support_append, List.mem_append] at hz
            rcases hz with hzk | hzk2
            · rw [Walk.support_append, List.mem_append] at hzk
              rcases hzk with hz1 | hz2
              · exact hKst_out z hz1
              · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
            · have hm := List.mem_of_mem_tail hzk2
              rw [Walk.support_reverse, List.mem_reverse] at hm
              exact hKout z hm
          have h1 := dv_forward_gap_ge hD hDmax (fun h ↦ hne (hidxA_inj h.symm))
            ((hidxA_eq istar).symm ▸ hau_st) hu_i.symm L hL_path hL_out
          have h2' := dv_forward_gap_ge hD hDmax (fun h ↦ hne (hidxA_inj h))
            hu_i ((hidxA_eq istar).symm ▸ hau_st).symm L.reverse hL_path.reverse
            (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
          rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h1
          rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
            Walk.length_reverse] at h2'
          omega
        intro h1 hh1 h2 hh2 hne
        rw [Finset.mem_insert] at hh1 hh2
        rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
        · exact (hne rfl).elim
        · rw [hHset_def] at hh2'; rcases Finset.mem_image.mp hh2' with ⟨i, hi, rfl⟩
          exact (hpair i hi).1
        · rw [hHset_def] at hh1'; rcases Finset.mem_image.mp hh1' with ⟨i, hi, rfl⟩
          exact (hpair i hi).2
        · exact hHH h1 hh1' h2 hh2' hne
      have hpack2 := card_hit_mul_le_of_spacing (by omega) h2d4 H2 ∅ ∅
        (Finset.insert_nonempty _ _) hHH2
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      rw [hH2_card] at hpack2
      have hmul2 : (Hset.card + 1) * (d + 2) = Hset.card * (d + 2) + d + 2 := by ring
      omega
    · obtain ⟨u_st, hau_st, tail_st, hst_def⟩ := walk_cons_of_pos pref_s hpref_s_pos
      have htail_path : tail_st.IsPath := (hst_def ▸ hpref_s_path).of_cons
      have htail_len : 1 ≤ tail_st.length := by
        rw [hst_def, Walk.length_cons] at hlen1; omega
      have htail_in : ∀ z ∈ tail_st.support, z ∈ pref_s.support ∧ z ≠ a istar := by
        intro z hz
        have hz1 : z ∈ pref_s.support := by
          rw [hst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        refine ⟨hz1, fun hEq ↦ ?_⟩
        have hnd := (hst_def ▸ hpref_s_path).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hEq ▸ hz)
      have htail_noS : ∀ z ∈ tail_st.support, z ∈ S → z = v := fun z hz hzS ↦ by
        by_contra hne
        exact hhit_sv ⟨z, (htail_in z hz).1, hzS, hne⟩
      have htail_out : ∀ z ∈ tail_st.support, z ∉ D.support := fun z hz hzD ↦
        (htail_in z hz).2 (hP_meet_D istar z
          (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
            (Walk.support_takeUntil_subset_support _ hv_in_pref (htail_in z hz).1)) hzD)
      have hHZ_st : ∀ h ∈ Hset,
          d + 3 ≤ (idxA istar - h).val ∧ d + 3 ≤ (h - idxA istar).val := by
        intro h hh
        rw [hHset_def] at hh; rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
        have hne : i ≠ istar := fun hEq ↦ histar_notIv (hEq ▸ hIhit_sub_Iv hi)
        obtain ⟨s_i, u_i, K_i, hs_iS, hs_iv, hu_i, hKp, hKout, hKmS, hKinP⟩ := hex_hit_leg i hi
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s_i hs_iS v hvS hs_iv
        let KQ : B.Walk u_i v := K_i.append Qp
        have hKQ_path : KQ.IsPath :=
          walk_append_isPath hKp hQp_p fun z hzk hzq ↦ hKmS z hzk (hQp_S z hzq)
        let L : B.Walk u_i u_st := KQ.append tail_st.reverse
        have hL_path : L.IsPath := walk_append_isPath hKQ_path htail_path.reverse fun z hzk hzt ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hzt
          rw [Walk.support_append, List.mem_append] at hzk
          rcases hzk with hz1 | hz2
          · exact (List.disjoint_left.mp (hP_disj hne)
              (Walk.support_takeUntil_subset_support _ _ (hKinP z hz1))
              (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                (Walk.support_takeUntil_subset_support _ hv_in_pref (htail_in z hzt).1))).elim
          · exact htail_noS z hzt (hQp_S z (List.mem_of_mem_tail hz2))
        have hL_out : ∀ z ∈ L.support, z ∉ D.support := by
          intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzk | hzt
          · rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact hKout z hz1
            · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
          · have hm := List.mem_of_mem_tail hzt
            rw [Walk.support_reverse, List.mem_reverse] at hm
            exact htail_out z hm
        have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne (hidxA_inj hEq))
          hu_i ((hidxA_eq istar).symm ▸ hau_st).symm L hL_path hL_out
        have h2' := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne (hidxA_inj hEq.symm))
          ((hidxA_eq istar).symm ▸ hau_st) hu_i.symm L.reverse hL_path.reverse
          (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h1
        rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
          Walk.length_reverse] at h2'
        omega
      have hstrong2 := card_add_card_le_sub_of_hit_ge_two hd2 h2d4 Hset ∅ {idxA istar}
        hH_ne (Or.inr (Finset.singleton_nonempty _)) hHH (by simp)
        (fun h hh q' hq' ↦ by rw [Finset.mem_singleton] at hq'; subst hq'; exact hHZ_st h hh)
        (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun q' hq' hq3 ↦ by
          rw [Finset.mem_singleton] at hq' hq3
          have : (3 : ZMod D.length) = 0 := by
            have := hq3.trans hq'.symm
            exact add_left_cancel (this.trans (add_zero _).symm)
          exact h3_ne0 this)
      rw [Finset.card_empty, Finset.card_singleton] at hstrong2
      omega

end PaperLib.SimpleGraph


