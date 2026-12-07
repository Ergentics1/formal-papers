module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ2
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Tight-Threshold (`t = 2 * q - 2`) Case 2b (`N' ∪ Z' ≠ ∅`) Discharge

This module supplies the Case 2 (`Ihit.Nonempty`) tight-threshold (`D.length = 2 * q - 2`)
contradiction lemmas used by `exists_menger_matching_and_empty_Q_of_threshold`:

1. `false_of_case2b_nz_tight`: closes the `2 ≤ d`, `Ihit.Nonempty`, `N'.Nonempty ∨ Z'.Nonempty`
   tight case at `D.length = 2 * q - 2`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-- **Tight-threshold (`t = 2 * q - 2`) discharge for Case 2b (`N' ∪ Z' ≠ ∅`)**: closes the
`2 ≤ d`, `Ihit.Nonempty`, `N'.Nonempty ∨ Z'.Nonempty` regime at `D.length = 2 * q - 2`. -/
theorem false_of_case2b_nz_tight [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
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
    {Rout : Finset V}
    (hS_disj_Rout : ∀ x ∈ S, x ∉ Rout)
    (hRout_disj_D : ∀ x ∈ Rout, x ∉ D.support)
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
    {Nv Hset N' Z' : Finset (ZMod D.length)} {Sv Iv Ihit J : Finset (Fin k)}
    (hNv_def : Nv = Finset.univ.filter fun p ↦ B.Adj v (dv D hD p))
    (hSv_def : Sv = Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v (r i))
    (hIv_def : Iv = Sv.filter fun i ↦ v ∉ ((P i).takeUntil (r i) (hr_supp i)).support)
    (hHset_def : Hset = Ihit.image idxA)
    (hN'_def : N' = Nv \ Hset)
    (hZ'_def : Z' = J.image idxA)
    (hIhit_ne : Ihit.Nonempty)
    (hIhit_sub_Iv : Ihit ⊆ Iv)
    (hJ_def : J = Iv \ Ihit)
    (hJ_noS : ∀ j ∈ J, ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S)
    (hNZ_ne : N'.Nonempty ∨ Z'.Nonempty)
    (hv_deg_tot : q + 1 ≤ d + Nv.card + Sv.card)
    (hSv_le_Iv : Sv.card ≤ Iv.card + 1)
    (hHH : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val)
    (hHN : ∀ h ∈ Hset, ∀ p ∈ N', d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val)
    (hHZ : ∀ h ∈ Hset, ∀ q' ∈ Z', d + 3 ≤ (q' - h).val ∧ d + 3 ≤ (h - q').val)
    (hNN : ∀ p ∈ N', p + 1 ∉ N')
    (hNZ1 : ∀ p ∈ N', p + 1 ∉ Z') (hNZ2 : ∀ p ∈ N', p + 2 ∉ Z')
    (hZN1 : ∀ q' ∈ Z', q' + 1 ∉ N') (hZN2 : ∀ q' ∈ Z', q' + 2 ∉ N')
    (hZZ3 : ∀ q' ∈ Z', q' + 3 ∉ Z')
    (hS_path : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      ∃ Qp : B.Walk u w, Qp.IsPath ∧ d ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ S)
    (hbridge_N_len : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      d + 2 + K.length ≤ (p - h0).val ∧ d + 2 + K.length ≤ (h0 - p).val)
    (hbridge_J_len : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
      s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
      d + 3 + K.length ≤ (idxA j - h0).val ∧ d + 3 + K.length ≤ (h0 - idxA j).val)
    (hex_hit_leg : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
      s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
      (∀ z ∈ K_i.support, z ∉ D.support) ∧
      (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
      (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support))
    (hex_pref_leg : ∀ s ∈ S, ∀ j : Fin k, r j ∈ Rout → B.Adj s (r j) →
      s ∉ ((P j).takeUntil (r j) (hr_supp j)).support →
      ∃ (uj : V) (Lj : B.Walk s uj), Lj.IsPath ∧ 1 ≤ Lj.length ∧ B.Adj uj (a j) ∧
        ∀ z ∈ Lj.support, z ∉ D.support ∧
          (z = s ∨ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support)) : False := by
  classical
  have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx ↦ hQ₀_disj_D x (hS_sub_Q₀ hx)
  have hH_card : Hset.card = Ihit.card := by
    rw [hHset_def]; exact Finset.card_image_of_injective Ihit hidxA_inj
  have hZ'_card : Z'.card = J.card := by
    rw [hZ'_def]; exact Finset.card_image_of_injective J hidxA_inj
  have hIv_split : Ihit.card + J.card = Iv.card := by
    rw [hJ_def]; have := Finset.card_sdiff_add_card_eq_card hIhit_sub_Iv; omega
  have hH_ne : Hset.Nonempty := by rw [hHset_def]; exact hIhit_ne.image idxA
  have hNv_split : N'.card + (Nv ∩ Hset).card = Nv.card := by
    rw [hN'_def]; exact Finset.card_sdiff_add_card_inter Nv Hset
  have hNv_inter_le : (Nv ∩ Hset).card ≤ Hset.card := Finset.card_le_card Finset.inter_subset_right
  have hstrong := card_add_card_le_sub_of_hit_ge_two hd2 h2d4 Hset N' Z' hH_ne hNZ_ne
    hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
  have hNZ_pos : 1 ≤ N'.card + Z'.card := by
    rcases hNZ_ne with hN | hZ
    · have := hN.card_pos; omega
    · have := hZ.card_pos; omega
  -- Equality forces `Hset ⊆ Nv`, `Sv.card = Iv.card + 1`, and `d + N' + Z' + 2 * Hset = q`!
  have hH_sub_Nv : Hset ⊆ Nv := by
    have heq : Nv ∩ Hset = Hset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    intro h hh; rw [← heq] at hh; exact (Finset.mem_inter.mp hh).1
  have hIv_sub_Sv : Iv ⊆ Sv := by rw [hIv_def]; exact Finset.filter_subset _ _
  have hdiff_ne : (Sv \ Iv).Nonempty := by
    have := Finset.card_sdiff_add_card_eq_card hIv_sub_Sv
    exact Finset.card_pos.mp (by omega)
  obtain ⟨istar, histar⟩ := hdiff_ne
  have histar_Sv : istar ∈ Sv := (Finset.mem_sdiff.mp histar).1
  have histar_notIv : istar ∉ Iv := (Finset.mem_sdiff.mp histar).2
  have hv_in_pref_st : v ∈ ((P istar).takeUntil (r istar) (hr_supp istar)).support := by
    by_contra hnot
    exact histar_notIv (by rw [hIv_def]; exact Finset.mem_filter.mpr ⟨histar_Sv, hnot⟩)
  have histar_notH : idxA istar ∉ Hset := fun hm ↦ by
    rw [hHset_def] at hm; rcases Finset.mem_image.mp hm with ⟨i, hi, hiEq⟩
    exact histar_notIv (hIhit_sub_Iv ((hidxA_inj hiEq) ▸ hi))
  have histar_notZ' : idxA istar ∉ Z' := fun hm ↦ by
    rw [hZ'_def] at hm; rcases Finset.mem_image.mp hm with ⟨j, hj, hjEq⟩
    rw [hJ_def] at hj; exact histar_notIv ((Finset.mem_sdiff.mp hj).1 |> ((hidxA_inj hjEq) ▸ ·))
  -- Helper 1: any new hit `h_new ∉ Hset` with `h_new ∉ N' ∩ Z'` and standard `d + 2` / `d + 3`
  -- distances to `Hset`, `N'.erase h_new`, `Z'.erase h_new` immediately gives `False`!
  have hclose_new_nodouble : ∀ h_new : ZMod D.length, h_new ∉ Hset →
      (h_new ∉ N' ∨ h_new ∉ Z') →
      (2 ≤ N'.card + Z'.card ∨
        (h_new ≠ idxA istar ∧ ∃ s_p ∈ S, s_p ≠ v ∧ B.Adj s_p (dv D hD h_new))) →
      (∀ h ∈ Hset, d + 2 ≤ (h - h_new).val ∧ d + 2 ≤ (h_new - h).val) →
      (∀ p ∈ N'.erase h_new, d + 2 ≤ (p - h_new).val ∧ d + 2 ≤ (h_new - p).val) →
      (∀ q' ∈ Z'.erase h_new, d + 3 ≤ (q' - h_new).val ∧ d + 3 ≤ (h_new - q').val) → False := by
    intro h_new hh_notH hnd h_ok hHdist hNdist hZdist
    let H' := insert h_new Hset
    let N'' := N'.erase h_new
    let Z'' := Z'.erase h_new
    have hH'_card : H'.card = Hset.card + 1 := Finset.card_insert_of_notMem hh_notH
    have hsum_drop : N'.card + Z'.card ≤ N''.card + Z''.card + 1 := by
      rcases hnd with hnotN | hnotZ
      · have h1 : N'' = N' := Finset.erase_eq_of_notMem hnotN
        have h2 : Z'.card ≤ Z''.card + 1 := by
          dsimp only [Z'']
          by_cases hm : h_new ∈ Z'
          · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h_new, hm⟩; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [h1]; omega
      · have h1 : Z'' = Z' := Finset.erase_eq_of_notMem hnotZ
        have h2 : N'.card ≤ N''.card + 1 := by
          dsimp only [N'']
          by_cases hm : h_new ∈ N'
          · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h_new, hm⟩; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [h1]; omega
    have hHH' : ∀ h1 ∈ H', ∀ h2 ∈ H', h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
      intro h1 hh1 h2 hh2 hne
      rw [Finset.mem_insert] at hh1 hh2
      rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
      · exact (hne rfl).elim
      · exact (hHdist h2 hh2').1
      · exact (hHdist h1 hh1').2
      · exact hHH h1 hh1' h2 hh2' hne
    have hHN' : ∀ h ∈ H', ∀ p ∈ N'', d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val := by
      intro h hh p hp
      rw [Finset.mem_insert] at hh
      rcases hh with rfl | hh'
      · exact hNdist p hp
      · exact hHN h hh' p (Finset.mem_of_mem_erase hp)
    have hHZ' : ∀ h ∈ H', ∀ q' ∈ Z'', d + 3 ≤ (q' - h).val ∧ d + 3 ≤ (h - q').val := by
      intro h hh q' hq'
      rw [Finset.mem_insert] at hh
      rcases hh with rfl | hh'
      · exact hZdist q' hq'
      · exact hHZ h hh' q' (Finset.mem_of_mem_erase hq')
    by_cases hNZ'' : N''.Nonempty ∨ Z''.Nonempty
    · have hst := card_add_card_le_sub_of_hit_ge_two hd2 h2d4 H' N'' Z''
        (Finset.insert_nonempty _ _) hNZ'' hHH' hHN' hHZ'
        (fun p hp h1 ↦ hNN p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
        (fun p hp h1 ↦ hNZ1 p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
        (fun p hp h1 ↦ hNZ2 p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
        (fun q' hq' h1 ↦ hZN1 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
        (fun q' hq' h1 ↦ hZN2 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
        (fun q' hq' h1 ↦ hZZ3 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
      rw [hH'_card] at hst; omega
    · have hN''_emp : N'' = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inl h)
      have hZ''_emp : Z'' = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inr h)
      have hN''0 : N''.card = 0 := by rw [hN''_emp, Finset.card_empty]
      have hZ''0 : Z''.card = 0 := by rw [hZ''_emp, Finset.card_empty]
      obtain ⟨h_ne_st, s_p, hspS, hspv, hsp_adj⟩ :
          h_new ≠ idxA istar ∧ ∃ s_p ∈ S, s_p ≠ v ∧ B.Adj s_p (dv D hD h_new) := by
        rcases h_ok with h2 | hok
        · omega
        · exact hok
      have hst_notH' : idxA istar ∉ H' := by
        rw [Finset.mem_insert]; push Not; exact ⟨h_ne_st.symm, histar_notH⟩
      let pref_s := ((P istar).takeUntil (r istar) (hr_supp istar)).takeUntil v hv_in_pref_st
      have hpref_s_p : pref_s.IsPath := ((hP_path istar).takeUntil _).takeUntil _
      have hpref_s_pos : 1 ≤ pref_s.length := by
        by_contra h0l
        have heq : a istar = v := Walk.eq_of_length_eq_zero (p := pref_s) (by omega)
        exact hS_disj_D v hvS (heq ▸ (hidxA_eq istar ▸ dv_mem_support hD _))
      by_cases hlen1 : pref_s.length = 1
      · have hav : B.Adj (a istar) v := pref_s.adj_of_length_eq_one hlen1
        have hmemNv : idxA istar ∈ Nv := by
          rw [hNv_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hidxA_eq]; exact hav.symm⟩
        have hmemN' : idxA istar ∈ N' := by
          rw [hN'_def]; exact Finset.mem_sdiff.mpr ⟨hmemNv, histar_notH⟩
        have hmemN'' : idxA istar ∈ N'' := Finset.mem_erase.mpr ⟨h_ne_st.symm, hmemN'⟩
        rw [hN''_emp] at hmemN''; exact Finset.notMem_empty _ hmemN''
      · by_cases hhit_sv : ∃ z ∈ pref_s.support, z ∈ S ∧ z ≠ v
        · obtain ⟨s_st, hs_supp, ⟨hs_S, hs_ne_v⟩, hs_first⟩ :=
            exists_first_mem_walk pref_s (fun z ↦ z ∈ S ∧ z ≠ v) hhit_sv
          let K_raw := pref_s.takeUntil s_st hs_supp
          have hK_raw_p : K_raw.IsPath := hpref_s_p.takeUntil _
          have hK_pos : 1 ≤ K_raw.length := by
            by_contra h0l
            have heq : a istar = s_st := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
            exact hS_disj_D s_st hs_S (heq ▸ (hidxA_eq istar ▸ dv_mem_support hD _))
          obtain ⟨u_st, hau_st, K_st, hKst_def⟩ := walk_cons_of_pos K_raw hK_pos
          have hKst_p : K_st.IsPath := (hKst_def ▸ hK_raw_p).of_cons
          have hKst_in : ∀ z ∈ K_st.support, z ∈ K_raw.support ∧ z ≠ a istar := fun z hz ↦ by
            have hz1 : z ∈ K_raw.support := by
              rw [hKst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
            refine ⟨hz1, fun hEq ↦ ?_⟩
            have hnd := (hKst_def ▸ hK_raw_p).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
          have hKst_mS : ∀ z ∈ K_st.support, z ∈ S → z = s_st := fun z hz hzS ↦ by
            by_cases hzv : z = v
            · exfalso
              have hv_in : v ∈ K_raw.support := hzv ▸ (hKst_in z hz).1
              have hv_end : v = s_st := by
                have hnd := hpref_s_p.support_nodup
                have h1 := Walk.support_takeUntil_subset_support pref_s hs_supp hv_in
                have hsplit := Walk.take_spec pref_s hs_supp
                have hlast := Walk.end_mem_support (pref_s.dropUntil s_st hs_supp)
                have hsupp_eq : pref_s.support =
                    K_raw.support ++ (pref_s.dropUntil s_st hs_supp).support.tail := by
                  conv_lhs => rw [← hsplit, Walk.support_append]
                rw [hsupp_eq, List.nodup_append] at hnd
                by_contra hne_vs
                have hv_tail : v ∈ (pref_s.dropUntil s_st hs_supp).support.tail := by
                  have hne_nil := Walk.support_ne_nil (pref_s.dropUntil s_st hs_supp)
                  have hcons := (List.cons_head_tail hne_nil).symm
                  rw [Walk.head_support] at hcons
                  rw [hcons, List.mem_cons] at hlast
                  exact hlast.resolve_left hne_vs
                exact hnd.2.2 v hv_in v hv_tail rfl
              exact hs_ne_v hv_end.symm
            · exact hs_first z (hKst_in z hz).1 ⟨hzS, hzv⟩
          have hKst_out : ∀ z ∈ K_st.support, z ∉ D.support := fun z hz hzD ↦
            (hKst_in z hz).2 (hP_meet_D istar z
              (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                (Walk.support_takeUntil_subset_support _ hv_in_pref_st
                  (Walk.support_takeUntil_subset_support pref_s hs_supp (hKst_in z hz).1))) hzD)
          have hst_dist : ∀ h ∈ H', d + 2 ≤ (h - idxA istar).val ∧
              d + 2 ≤ (idxA istar - h).val := fun h hh ↦ by
            rw [Finset.mem_insert] at hh
            rcases hh with rfl | hh'
            · by_cases hmemN' : h ∈ N'
              · have hhv : B.Adj v (dv D hD h) := by
                  rw [hN'_def] at hmemN'; have := (Finset.mem_sdiff.mp hmemN').1
                  rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
                have hb := hbridge_N_len (idxA istar) h s_st u_st K_st hs_S hs_ne_v h_ne_st hhv
                  ((hidxA_eq istar).symm ▸ hau_st) hKst_p hKst_out hKst_mS
                omega
              · have hmemZ' : h ∈ Z' := by
                  by_contra hnotZ'
                  have h1 : N' = ∅ := by
                    rw [← hN''_emp]; exact (Finset.erase_eq_of_notMem hmemN').symm
                  have h2 : Z' = ∅ := by
                    rw [← hZ''_emp]; exact (Finset.erase_eq_of_notMem hnotZ').symm
                  rw [h1, h2, Finset.card_empty] at hNZ_pos; omega
                rw [hZ'_def] at hmemZ'; rcases Finset.mem_image.mp hmemZ' with ⟨j, hjJ, rfl⟩
                have hne_ji : j ≠ istar := fun hEq ↦ histar_notZ' (by
                  rw [hZ'_def]; exact Finset.mem_image.mpr ⟨j, hjJ, congrArg idxA hEq⟩)
                have hb := hbridge_J_len (idxA istar) s_st u_st K_st j hs_S hs_ne_v hjJ h_ne_st
                  ((hidxA_eq istar).symm ▸ hau_st) hKst_p hKst_out hKst_mS
                  (fun z hz hzPj ↦ List.disjoint_left.mp (hP_disj hne_ji)
                    (Walk.support_takeUntil_subset_support _ _ hzPj)
                    (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                      (Walk.support_takeUntil_subset_support _ hv_in_pref_st
                        (Walk.support_takeUntil_subset_support pref_s hs_supp (hKst_in z hz).1))))
                omega
            · have hhv : B.Adj v (dv D hD h) := by
                have := hH_sub_Nv hh'; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
              have hne' : h ≠ idxA istar := fun hEq ↦ histar_notH (hEq ▸ hh')
              have hb := hbridge_N_len (idxA istar) h s_st u_st K_st hs_S hs_ne_v hne' hhv
                ((hidxA_eq istar).symm ▸ hau_st) hKst_p hKst_out hKst_mS
              omega
          let H'' := insert (idxA istar) H'
          have hH''_card : H''.card = Hset.card + 2 := by
            rw [Finset.card_insert_of_notMem hst_notH', hH'_card]
          have hHH'' : ∀ h1 ∈ H'', ∀ h2 ∈ H'', h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
            intro h1 hh1 h2 hh2 hne
            rw [Finset.mem_insert] at hh1 hh2
            rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
            · exact (hne rfl).elim
            · exact (hst_dist h2 hh2').1
            · exact (hst_dist h1 hh1').2
            · exact hHH' h1 hh1' h2 hh2' hne
          have hp'' := card_hit_mul_le_of_spacing (by omega : 1 ≤ d) h2d4 H'' ∅ ∅
            (Finset.insert_nonempty _ _) hHH''
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          rw [hH''_card] at hp''
          have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
          have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card + d + 2 =
              (Hset.card + 2) * (d + 2) := by
            zify [hH1, hd2]; ring
          have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
          omega
        · obtain ⟨u_st, hau_st, tail_st, hst_def⟩ := walk_cons_of_pos pref_s hpref_s_pos
          have htail_p : tail_st.IsPath := (hst_def ▸ hpref_s_p).of_cons
          have htail_len : 1 ≤ tail_st.length := by
            rw [hst_def, Walk.length_cons] at hlen1; omega
          have htail_in : ∀ z ∈ tail_st.support, z ∈ pref_s.support ∧ z ≠ a istar := fun z hz ↦ by
            have hz1 : z ∈ pref_s.support := by
              rw [hst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
            refine ⟨hz1, fun hEq ↦ ?_⟩
            have hnd := (hst_def ▸ hpref_s_p).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
          have htail_noS : ∀ z ∈ tail_st.support, z ∈ S → z = v := fun z hz hzS ↦ by
            by_contra hne; exact hhit_sv ⟨z, (htail_in z hz).1, hzS, hne⟩
          have htail_out : ∀ z ∈ tail_st.support, z ∉ D.support := fun z hz hzD ↦
            (htail_in z hz).2 (hP_meet_D istar z
              (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                (Walk.support_takeUntil_subset_support _ hv_in_pref_st (htail_in z hz).1)) hzD)
          have hZ_st_H' : ∀ h ∈ H', d + 3 ≤ (idxA istar - h).val ∧
              d + 3 ≤ (h - idxA istar).val := fun h hh ↦ by
            rw [Finset.mem_insert] at hh
            rcases hh with rfl | hh'
            · obtain ⟨Qp, hQp_p, hQp_len, hQp_S⟩ := hS_path s_p hspS v hvS hspv
              let L : B.Walk s_p u_st := Qp.append tail_st.reverse
              have hL_p : L.IsPath := walk_append_isPath hQp_p htail_p.reverse fun z hz1 hz2 ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz2
                exact htail_noS z hz2 (hQp_S z hz1)
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with hz1 | hz2
                · exact hS_disj_D z (hQp_S z hz1)
                · have hm := List.mem_of_mem_tail hz2
                  rw [Walk.support_reverse, List.mem_reverse] at hm
                  exact htail_out z hm
              have h1 := dv_forward_gap_ge hD hDmax h_ne_st hsp_adj.symm
                ((hidxA_eq istar).symm ▸ hau_st).symm L hL_p hL_out
              have h2' := dv_forward_gap_ge hD hDmax h_ne_st.symm
                ((hidxA_eq istar).symm ▸ hau_st) hsp_adj L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_reverse] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_reverse] at h2'
              omega
            · rw [hHset_def] at hh'; rcases Finset.mem_image.mp hh' with ⟨i, hiIhit, rfl⟩
              have hne_i : i ≠ istar := fun hEq ↦ histar_notIv (hEq ▸ hIhit_sub_Iv hiIhit)
              obtain ⟨s_i, u_i, K_i, hsiS, hsiv, hu_i, hKip, hKiout, hKimS, hKiP⟩ :=
                hex_hit_leg i hiIhit
              obtain ⟨Qp, hQp_p, hQp_len, hQp_S⟩ := hS_path s_i hsiS v hvS hsiv
              let W1 : B.Walk u_i v := K_i.append Qp
              have hW1_p : W1.IsPath := walk_append_isPath hKip hQp_p
                fun z hz1 hz2 ↦ hKimS z hz1 (hQp_S z hz2)
              let L : B.Walk u_i u_st := W1.append tail_st.reverse
              have hL_p : L.IsPath := walk_append_isPath hW1_p htail_p.reverse fun z hz1 hz2 ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz2
                rw [Walk.support_append, List.mem_append] at hz1
                rcases hz1 with hzk | hzq
                · exact (List.disjoint_left.mp (hP_disj hne_i)
                    (Walk.support_takeUntil_subset_support _ _ (hKiP z hzk))
                    (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                      (Walk.support_takeUntil_subset_support _ hv_in_pref_st
                        (htail_in z hz2).1))).elim
                · exact htail_noS z hz2 (hQp_S z (List.mem_of_mem_tail hzq))
              have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                rw [Walk.support_append, List.mem_append] at hz
                rcases hz with hzw | hzt
                · rw [Walk.support_append, List.mem_append] at hzw
                  rcases hzw with hz1 | hz2
                  · exact hKiout z hz1
                  · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
                · have hm := List.mem_of_mem_tail hzt
                  rw [Walk.support_reverse, List.mem_reverse] at hm
                  exact htail_out z hm
              have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne_i (hidxA_inj hEq)) hu_i
                ((hidxA_eq istar).symm ▸ hau_st).symm L hL_p hL_out
              have h2' := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne_i (hidxA_inj hEq.symm))
                ((hidxA_eq istar).symm ▸ hau_st) hu_i.symm L.reverse hL_p.reverse
                (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
              rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h1
              rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                Walk.length_reverse] at h2'
              omega
          have h3_ne0 : (3 : ZMod D.length) ≠ 0 := fun h3 ↦ by
            have hval : (3 : ZMod D.length).val = 3 :=
              ZMod.val_natCast_of_lt (a := 3) (n := D.length) (by omega)
            rw [h3, ZMod.val_zero] at hval; omega
          have hst2 := card_add_card_le_sub_of_hit_ge_two hd2 h2d4 H' ∅ {idxA istar}
            (Finset.insert_nonempty _ _) (Or.inr (Finset.singleton_nonempty _)) hHH'
            (by simp)
            (fun h hh q' hq' ↦ by rw [Finset.mem_singleton] at hq'; subst hq'; exact hZ_st_H' h hh)
            (by simp) (by simp) (by simp) (by simp) (by simp)
            (fun q' hq' hq3 ↦ by
              rw [Finset.mem_singleton] at hq' hq3
              exact h3_ne0 (add_left_cancel ((hq3.trans hq'.symm).trans (add_zero _).symm)))
          rw [Finset.card_empty, Finset.card_singleton, hH'_card] at hst2; omega
  -- Helper 2: any hit `h_ex` (possibly in `Hset`!) with a bridge leg `K0 : u0 → s0` of length `≥ 1`
  -- avoiding `D`, `S \ {s0}`, and `J` (except possibly `idxA j = h_ex`) gives `False`!
  have hclose_extra : ∀ (h_ex : ZMod D.length) (s0 u0 : V) (K0 : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → B.Adj (dv D hD h_ex) u0 → K0.IsPath → 1 ≤ K0.length →
      (∀ z ∈ K0.support, z ∉ D.support) → (∀ z ∈ K0.support, z ∈ S → z = s0) →
      (∀ j ∈ J, idxA j ≠ h_ex →
        ∀ z ∈ K0.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) → False := by
    intro h_ex s0 u0 K0 hs0S hs0v hh_ex hK0p hK0len hK0out hK0mS hK0dJ
    have hH_ex : ∀ h ∈ Hset, h ≠ h_ex → d + 3 ≤ (h - h_ex).val ∧ d + 3 ≤ (h_ex - h).val := by
      intro h hh hne
      have hhv : B.Adj v (dv D hD h) := by
        have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
      have hb := hbridge_N_len h_ex h s0 u0 K0 hs0S hs0v hne hhv hh_ex hK0p hK0out hK0mS
      omega
    have hN_ex : ∀ p ∈ N'.erase h_ex, d + 3 ≤ (p - h_ex).val ∧ d + 3 ≤ (h_ex - p).val := by
      intro p hp
      have hpv : B.Adj v (dv D hD p) := by
        have hp' := Finset.mem_of_mem_erase hp
        rw [hN'_def] at hp'; have := (Finset.mem_sdiff.mp hp').1
        rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
      have hb := hbridge_N_len h_ex p s0 u0 K0 hs0S hs0v (Finset.mem_erase.mp hp).1 hpv
        hh_ex hK0p hK0out hK0mS
      omega
    have hZ_ex : ∀ q' ∈ Z'.erase h_ex, d + 4 ≤ (q' - h_ex).val ∧ d + 4 ≤ (h_ex - q').val := by
      intro q' hq'
      have hqne := (Finset.mem_erase.mp hq').1
      have hqZ := Finset.mem_of_mem_erase hq'
      rw [hZ'_def] at hqZ; rcases Finset.mem_image.mp hqZ with ⟨j, hj, rfl⟩
      have hb := hbridge_J_len h_ex s0 u0 K0 j hs0S hs0v hj hqne hh_ex hK0p hK0out hK0mS
        (hK0dJ j hj hqne)
      omega
    let H' := insert h_ex Hset
    let N'' := N'.erase h_ex
    let Z'' := Z'.erase h_ex
    have hHH' : ∀ h1 ∈ H', ∀ h2 ∈ H', h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
      intro h1 hh1 h2 hh2 hne
      rw [Finset.mem_insert] at hh1 hh2
      rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
      · exact (hne rfl).elim
      · have := hH_ex h2 hh2' hne.symm; omega
      · have := hH_ex h1 hh1' hne; omega
      · exact hHH h1 hh1' h2 hh2' hne
    have hHH'_ex : ∀ h2 ∈ H', h2 ≠ h_ex → d + 3 ≤ (h2 - h_ex).val ∧ d + 3 ≤ (h_ex - h2).val := by
      intro h2 hh2 hne
      rw [Finset.mem_insert] at hh2
      rcases hh2 with rfl | hh2'
      · exact (hne rfl).elim
      · exact hH_ex h2 hh2' hne
    have hHN' : ∀ h ∈ H', ∀ p ∈ N'', d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val := by
      intro h hh p hp
      rw [Finset.mem_insert] at hh
      rcases hh with rfl | hh'
      · have := hN_ex p hp; omega
      · exact hHN h hh' p (Finset.mem_of_mem_erase hp)
    have hHZ' : ∀ h ∈ H', ∀ q' ∈ Z'', d + 3 ≤ (q' - h).val ∧ d + 3 ≤ (h - q').val := by
      intro h hh q' hq'
      rw [Finset.mem_insert] at hh
      rcases hh with rfl | hh'
      · have := hZ_ex q' hq'; omega
      · exact hHZ h hh' q' (Finset.mem_of_mem_erase hq')
    have hcore := card_hit_extra_core hd2 h2d4 H' N'' Z'' (h0 := h_ex) (Finset.mem_insert_self _ _)
      hHH' hHH'_ex hHN' hN_ex hHZ' hZ_ex
      (fun p hp h1 ↦ hNN p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
      (fun p hp h1 ↦ hNZ1 p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
      (fun p hp h1 ↦ hNZ2 p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase h1))
      (fun q' hq' h1 ↦ hZN1 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
      (fun q' hq' h1 ↦ hZN2 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
      (fun q' hq' h1 ↦ hZZ3 q' (Finset.mem_of_mem_erase hq') (Finset.mem_of_mem_erase h1))
    by_cases hmemH : h_ex ∈ Hset
    · have hH'_eq : H' = Hset := Finset.insert_eq_of_mem hmemH
      have hN''_eq : N'' = N' := Finset.erase_eq_of_notMem (by
        rw [hN'_def]; simp [hmemH])
      have hZ''_eq : Z'' = Z' := Finset.erase_eq_of_notMem fun hm ↦ by
        rw [hZ'_def] at hm; rcases Finset.mem_image.mp hm with ⟨j, hj, hjEq⟩
        rw [hHset_def] at hmemH; rcases Finset.mem_image.mp hmemH with ⟨i, hi, hiEq⟩
        rw [hJ_def] at hj
        exact (Finset.mem_sdiff.mp hj).2 ((hidxA_inj (hjEq.trans hiEq.symm)) ▸ hi)
      rw [hH'_eq, hN''_eq, hZ''_eq] at hcore
      have := hcore.2 hNZ_ne; omega
    · have hH'_card : H'.card = Hset.card + 1 := Finset.card_insert_of_notMem hmemH
      have hN_le : N'.card ≤ N''.card + 1 := by
        dsimp only [N'']
        by_cases hm : h_ex ∈ N'
        · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h_ex, hm⟩; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have hZ_le : Z'.card ≤ Z''.card + 1 := by
        dsimp only [Z'']
        by_cases hm : h_ex ∈ Z'
        · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h_ex, hm⟩; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      by_cases hNZ'' : N''.Nonempty ∨ Z''.Nonempty
      · have := hcore.2 hNZ''; rw [hH'_card] at this; omega
      · have hN''0 : N'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inl h)
        have hZ''0 : Z'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ'' (Or.inr h)
        have hN''c : N''.card = 0 := by rw [hN''0, Finset.card_empty]
        have hZ''c : Z''.card = 0 := by rw [hZ''0, Finset.card_empty]
        have hH'_ge2 : 2 ≤ H'.card := by have := hH_ne.card_pos; omega
        have h1 := hcore.1 hH'_ge2
        rw [hH'_card] at h1
        -- Now use `istar ∈ Sv \ Iv`: `pref_s := (pref istar).takeUntil v`!
        let pref_s := ((P istar).takeUntil (r istar) (hr_supp istar)).takeUntil v hv_in_pref_st
        have hpref_s_p : pref_s.IsPath := ((hP_path istar).takeUntil _).takeUntil _
        have hpref_s_pos : 1 ≤ pref_s.length := by
          by_contra h0l
          have heq : a istar = v := Walk.eq_of_length_eq_zero (p := pref_s) (by omega)
          exact hS_disj_D v hvS (heq ▸ (hidxA_eq istar ▸ dv_mem_support hD _))
        by_cases hst_eq : idxA istar = h_ex
        · -- `idxA istar = h_ex`: then `h_ex ∉ Z'` (since `idxA istar ∉ Z'`!), so `Z' = ∅`!
          have hZ'0 : Z' = ∅ := by
            have : Z'' = Z' := Finset.erase_eq_of_notMem (hst_eq ▸ histar_notZ')
            rw [← this, hZ''0]
          have hZ'c : Z'.card = 0 := by rw [hZ'0, Finset.card_empty]
          have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
          have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card =
              (Hset.card + 1) * (d + 2) := by
            zify [hH1, hd2]; ring
          have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
          omega
        · have hst_notH' : idxA istar ∉ H' := by
            rw [Finset.mem_insert]; push Not; exact ⟨hst_eq, histar_notH⟩
          by_cases hlen1 : pref_s.length = 1
          · -- `B.Adj (a istar) v`, so `idxA istar ∈ N'`, hence `idxA istar ∈ N'' = ∅`!
            have hv_adj : B.Adj v (dv D hD (idxA istar)) := by
              rw [hidxA_eq istar]
              exact (pref_s.adj_of_length_eq_one hlen1).symm
            have hmemN' : idxA istar ∈ N' := by
              rw [hN'_def]; exact Finset.mem_sdiff.mpr
                ⟨by rw [hNv_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_adj⟩,
                  histar_notH⟩
            have hmemN'' : idxA istar ∈ N'' := Finset.mem_erase.mpr ⟨hst_eq, hmemN'⟩
            rw [hN''0] at hmemN''; exact Finset.notMem_empty _ hmemN''
          · -- `2 ≤ pref_s.length`: either `pref_s` hits `S \ {v}` (new element of `H'`!)
            -- or avoids `S \ {v}` (new `Z`-vertex for `H'`!).
            by_cases hhit_sv : ∃ z ∈ pref_s.support, z ∈ S ∧ z ≠ v
            · obtain ⟨s_st, hs_supp, ⟨hs_S, hs_ne_v⟩, hs_first⟩ :=
                exists_first_mem_walk pref_s (fun z ↦ z ∈ S ∧ z ≠ v) hhit_sv
              let K_raw := pref_s.takeUntil s_st hs_supp
              have hK_raw_p : K_raw.IsPath := hpref_s_p.takeUntil _
              have hK_pos : 1 ≤ K_raw.length := by
                by_contra h0l
                have heq : a istar = s_st := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
                exact hS_disj_D s_st hs_S (heq ▸ (hidxA_eq istar ▸ dv_mem_support hD _))
              obtain ⟨u_st, hau_st, K_st, hKst_def⟩ := walk_cons_of_pos K_raw hK_pos
              have hKst_p : K_st.IsPath := (hKst_def ▸ hK_raw_p).of_cons
              have hKst_in : ∀ z ∈ K_st.support, z ∈ K_raw.support ∧ z ≠ a istar := fun z hz ↦ by
                have hz1 : z ∈ K_raw.support := by
                  rw [hKst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
                refine ⟨hz1, fun hEq ↦ ?_⟩
                have hnd := (hKst_def ▸ hK_raw_p).support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
              have hKst_nov : v ∉ K_st.support := fun hvm ↦ by
                have hv_raw := (hKst_in v hvm).1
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
              have hKst_mS : ∀ z ∈ K_st.support, z ∈ S → z = s_st := fun z hz hzS ↦
                hs_first z (hKst_in z hz).1 ⟨hzS, fun hEq ↦ hKst_nov (hEq ▸ hz)⟩
              have hKst_out : ∀ z ∈ K_st.support, z ∉ D.support := fun z hz hzD ↦
                (hKst_in z hz).2 (hP_meet_D istar z
                  (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                    (Walk.support_takeUntil_subset_support _ hv_in_pref_st
                      (Walk.support_takeUntil_subset_support pref_s hs_supp (hKst_in z hz).1))) hzD)
              -- Since `Hset ⊆ Nv`, `idxA istar` has `dist ≥ d + 2` to ALL of `Hset`!
              -- And `h_ex` has `dist ≥ d + 3` to `Hset` AND what about `dist(h_ex, idxA istar)`?
              -- Therefore `idxA istar` ALSO has `dist ≥ d + 2` to `h_ex` via `K_st ++ Qp : u_st
              -- → v`!
              have hH'_sub_Nv : H' ⊆ Nv := by
                intro h hh; rw [Finset.mem_insert] at hh
                rcases hh with rfl | hh'
                · by_cases hmemN' : h ∈ N'
                  · rw [hN'_def] at hmemN'; exact (Finset.mem_sdiff.mp hmemN').1
                  · exfalso
                    have hN'0 : N'.card = 0 := by
                      have : N'' = N' := Finset.erase_eq_of_notMem hmemN'
                      rw [← this, hN''c]
                    have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
                    have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card =
                        (Hset.card + 1) * (d + 2) := by
                      zify [hH1, hd2]; ring
                    have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
                    omega
                · exact hH_sub_Nv hh'
              let H'' := insert (idxA istar) H'
              have hH''_card : H''.card = Hset.card + 2 := by
                rw [Finset.card_insert_of_notMem hst_notH', hH'_card]
              have hHH'' : ∀ h1 ∈ H'', ∀ h2 ∈ H'', h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
                have hst_dist : ∀ h ∈ H', d + 2 ≤ (h - idxA istar).val ∧
                    d + 2 ≤ (idxA istar - h).val := fun h hh ↦ by
                  have hhv : B.Adj v (dv D hD h) := by
                    have := hH'_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
                  have hne' : h ≠ idxA istar := fun hEq ↦ hst_notH' (hEq ▸ hh)
                  have hb := hbridge_N_len (idxA istar) h s_st u_st K_st hs_S hs_ne_v hne' hhv
                    ((hidxA_eq istar).symm ▸ hau_st) hKst_p hKst_out hKst_mS
                  omega
                intro h1 hh1 h2 hh2 hne
                rw [Finset.mem_insert] at hh1 hh2
                rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
                · exact (hne rfl).elim
                · exact (hst_dist h2 hh2').1
                · exact (hst_dist h1 hh1').2
                · exact hHH' h1 hh1' h2 hh2' hne
              have hp'' := card_hit_mul_le_of_spacing (by omega : 1 ≤ d) h2d4 H'' ∅ ∅
                (Finset.insert_nonempty _ _) hHH''
                (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              rw [hH''_card] at hp''
              have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
              have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card + d + 2 =
                  (Hset.card + 2) * (d + 2) := by
                zify [hH1, hd2]; ring
              have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
              omega
            · -- `pref_s` avoids `S \ {v}` with `2 ≤ pref_s.length`: `Z`-vertex for `Hset`!
              -- If `K0` hits `pref_s`, we don't care — `pref_s` is disjoint from `Hset`!
              -- is `2 * d + 4 * Hset`, NOT `2 * q` when `N' = 1, Z' = 1` (`d + 2 * Hset = q - 2`).
              -- doesn't even touch `K0`! Wait: that gives `dist(h_ex, idxA istar) ≥ 3`, not `d +
              -- 3`.
              -- `a istar → pref_s → v → Qp → s0 → K0.reverse → dv h_ex` has length ≥ d + 3!
              -- to get a new bridge `K_st' : a istar → s0` of length ≥ 1 (disjoint from `S \
              -- {s0}`),
              -- putting `idxA istar` into `H'' = insert (idxA istar) H'`!
              obtain ⟨u_st, hau_st, tail_st, hst_def⟩ := walk_cons_of_pos pref_s hpref_s_pos
              have htail_p : tail_st.IsPath := (hst_def ▸ hpref_s_p).of_cons
              have htail_len : 1 ≤ tail_st.length := by
                rw [hst_def, Walk.length_cons] at hlen1; omega
              have htail_in : ∀ z ∈ tail_st.support, z ∈ pref_s.support ∧ z ≠ a istar := fun
                z hz ↦ by
                have hz1 : z ∈ pref_s.support := by
                  rw [hst_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
                refine ⟨hz1, fun hEq ↦ ?_⟩
                have hnd := (hst_def ▸ hpref_s_p).support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
              have htail_noS : ∀ z ∈ tail_st.support, z ∈ S → z = v := fun z hz hzS ↦ by
                by_contra hne; exact hhit_sv ⟨z, (htail_in z hz).1, hzS, hne⟩
              have htail_out : ∀ z ∈ tail_st.support, z ∉ D.support := fun z hz hzD ↦
                (htail_in z hz).2 (hP_meet_D istar z
                  (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                    (Walk.support_takeUntil_subset_support _ hv_in_pref_st (htail_in z hz).1)) hzD)
              by_cases hK0_hit : ∃ z ∈ K0.support, z ∈ tail_st.support
              · -- `K0` hits `tail_st`: build `K_st' : a istar → s0` avoiding `S \ {s0}`!
                have hH'_sub_Nv : H' ⊆ Nv := by
                  intro h hh; rw [Finset.mem_insert] at hh
                  rcases hh with rfl | hh'
                  · by_cases hmemN' : h ∈ N'
                    · rw [hN'_def] at hmemN'; exact (Finset.mem_sdiff.mp hmemN').1
                    · exfalso
                      have hN'0 : N'.card = 0 := by
                        have : N'' = N' := Finset.erase_eq_of_notMem hmemN'
                        rw [← this, hN''c]
                      have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
                      have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card =
                          (Hset.card + 1) * (d + 2) := by
                        zify [hH1, hd2]; ring
                      have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
                      omega
                  · exact hH_sub_Nv hh'
                have hex_rev : ∃ z ∈ K0.reverse.support, z ∈ tail_st.support := by
                  obtain ⟨z, hz1, hz2⟩ := hK0_hit
                  exact ⟨z, by rwa [Walk.support_reverse, List.mem_reverse], hz2⟩
                obtain ⟨w, hw_rev, hw_tail, hw_first⟩ :=
                  exists_first_mem_walk K0.reverse (fun z ↦ z ∈ tail_st.support) hex_rev
                let K_st' : B.Walk u_st s0 :=
                  (tail_st.takeUntil w hw_tail).append (K0.reverse.takeUntil w hw_rev).reverse
                have hKst'_p : K_st'.IsPath := walk_append_isPath (htail_p.takeUntil _)
                  (hK0p.reverse.takeUntil _).reverse fun z hzt hzk ↦ by
                    rw [Walk.support_reverse, List.mem_reverse] at hzk
                    exact hw_first z hzk (Walk.support_takeUntil_subset_support _ _ hzt)
                have hKst'_out : ∀ z ∈ K_st'.support, z ∉ D.support := fun z hz ↦ by
                  rw [Walk.support_append, List.mem_append] at hz
                  rcases hz with hzt | hzk
                  · exact htail_out z (Walk.support_takeUntil_subset_support _ _ hzt)
                  · have hm := List.mem_of_mem_tail hzk
                    rw [Walk.support_reverse, List.mem_reverse] at hm
                    have hm' := Walk.support_takeUntil_subset_support _ _ hm
                    rw [Walk.support_reverse, List.mem_reverse] at hm'
                    exact hK0out z hm'
                have hKst'_mS : ∀ z ∈ K_st'.support, z ∈ S → z = s0 := fun z hz hzS ↦ by
                  rw [Walk.support_append, List.mem_append] at hz
                  rcases hz with hzt | hzk
                  · exfalso
                    have hzv : z = v :=
                      htail_noS z (Walk.support_takeUntil_subset_support _ _ hzt) hzS
                    have hnd_app : ((tail_st.takeUntil w hw_tail).append
                        (tail_st.dropUntil w hw_tail)).IsPath := by
                      rwa [Walk.take_spec tail_st hw_tail]
                    rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at hnd_app
                    have hdrop_eq : (tail_st.dropUntil w hw_tail).support =
                        w :: (tail_st.dropUntil w hw_tail).support.tail := by
                      have h := (List.cons_head_tail
                        (Walk.support_ne_nil (tail_st.dropUntil w hw_tail))).symm
                      rwa [Walk.head_support] at h
                    have hv_in := (tail_st.dropUntil w hw_tail).end_mem_support
                    rw [hdrop_eq, List.mem_cons] at hv_in
                    rcases hv_in with hEq | hv_tail
                    · have hwK0 : w ∈ K0.support := by
                        rwa [Walk.support_reverse, List.mem_reverse] at hw_rev
                      exact hs0v ((hK0mS w hwK0 (hEq.symm ▸ hvS)).symm.trans hEq.symm)
                    · exact hnd_app.2.2 z hzt v hv_tail hzv
                  · have hm := List.mem_of_mem_tail hzk
                    rw [Walk.support_reverse, List.mem_reverse] at hm
                    have hm' := Walk.support_takeUntil_subset_support _ _ hm
                    rw [Walk.support_reverse, List.mem_reverse] at hm'
                    exact hK0mS z hm' hzS
                let H'' := insert (idxA istar) H'
                have hH''_card : H''.card = Hset.card + 2 := by
                  rw [Finset.card_insert_of_notMem hst_notH', hH'_card]
                have hHH'' : ∀ h1 ∈ H'', ∀ h2 ∈ H'', h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
                  have hst_dist : ∀ h ∈ H', d + 2 ≤ (h - idxA istar).val ∧
                      d + 2 ≤ (idxA istar - h).val := fun h hh ↦ by
                    have hhv : B.Adj v (dv D hD h) := by
                      have := hH'_sub_Nv hh; rw [hNv_def] at this
                      exact (Finset.mem_filter.mp this).2
                    have hne' : h ≠ idxA istar := fun hEq ↦ hst_notH' (hEq ▸ hh)
                    have hb := hbridge_N_len (idxA istar) h s0 u_st K_st' hs0S hs0v hne' hhv
                      ((hidxA_eq istar).symm ▸ hau_st) hKst'_p hKst'_out hKst'_mS
                    omega
                  intro h1 hh1 h2 hh2 hne
                  rw [Finset.mem_insert] at hh1 hh2
                  rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
                  · exact (hne rfl).elim
                  · exact (hst_dist h2 hh2').1
                  · exact (hst_dist h1 hh1').2
                  · exact hHH' h1 hh1' h2 hh2' hne
                have hp'' := card_hit_mul_le_of_spacing (by omega : 1 ≤ d) h2d4 H'' ∅ ∅
                  (Finset.insert_nonempty _ _) hHH''
                  (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                rw [hH''_card] at hp''
                have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
                have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card + d + 2 =
                    (Hset.card + 2) * (d + 2) := by
                  zify [hH1, hd2]; ring
                have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
                omega
              · -- `K0` is disjoint from `tail_st`! Add `{idxA istar}` as a `Z`-vertex for `H'`!
                push Not at hK0_hit
                have hZ_st_ex : d + 4 ≤ (idxA istar - h_ex).val ∧
                    d + 4 ≤ (h_ex - idxA istar).val := by
                  obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s0 hs0S v hvS hs0v
                  let KQ : B.Walk u0 v := K0.append Qp
                  have hKQ_p : KQ.IsPath := walk_append_isPath hK0p hQp_p fun z hzk hzq ↦
                    hK0mS z hzk (hQp_S z hzq)
                  let L : B.Walk u0 u_st := KQ.append tail_st.reverse
                  have hL_p : L.IsPath :=
                    walk_append_isPath hKQ_p htail_p.reverse fun z hzk hzt ↦ by
                    rw [Walk.support_reverse, List.mem_reverse] at hzt
                    rw [Walk.support_append, List.mem_append] at hzk
                    rcases hzk with hz1 | hz2
                    · exact (hK0_hit z hz1 hzt).elim
                    · exact htail_noS z hzt (hQp_S z (List.mem_of_mem_tail hz2))
                  have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                    rw [Walk.support_append, List.mem_append] at hz
                    rcases hz with hzk | hzt
                    · rw [Walk.support_append, List.mem_append] at hzk
                      rcases hzk with hz1 | hz2
                      · exact hK0out z hz1
                      · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
                    · have hm := List.mem_of_mem_tail hzt
                      rw [Walk.support_reverse, List.mem_reverse] at hm
                      exact htail_out z hm
                  have h1 := dv_forward_gap_ge hD hDmax (Ne.symm hst_eq) hh_ex
                    ((hidxA_eq istar).symm ▸ hau_st).symm L hL_p hL_out
                  have h2' := dv_forward_gap_ge hD hDmax hst_eq
                    ((hidxA_eq istar).symm ▸ hau_st) hh_ex.symm L.reverse hL_p.reverse
                    (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
                  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h1
                  rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                    Walk.length_reverse] at h2'
                  omega
                have hZ_st_H : ∀ h ∈ Hset, d + 3 ≤ (idxA istar - h).val ∧
                    d + 3 ≤ (h - idxA istar).val := by
                  intro h hh
                  rw [hHset_def] at hh; rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
                  have hne_i : i ≠ istar := fun hEq ↦ histar_notIv (hIhit_sub_Iv (hEq ▸ hi))
                  obtain ⟨s_i, u_i, K_i, hs_iS, hs_iv, hu_i, hKip, hKiout, hKimS, hKiinP⟩ :=
                    hex_hit_leg i hi
                  obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s_i hs_iS v hvS hs_iv
                  let KQ : B.Walk u_i v := K_i.append Qp
                  have hKQ_p : KQ.IsPath := walk_append_isPath hKip hQp_p fun z hzk hzq ↦
                    hKimS z hzk (hQp_S z hzq)
                  let L : B.Walk u_i u_st := KQ.append tail_st.reverse
                  have hL_p : L.IsPath :=
                    walk_append_isPath hKQ_p htail_p.reverse fun z hzk hzt ↦ by
                    rw [Walk.support_reverse, List.mem_reverse] at hzt
                    rw [Walk.support_append, List.mem_append] at hzk
                    rcases hzk with hz1 | hz2
                    · exact (List.disjoint_left.mp (hP_disj hne_i)
                        (Walk.support_takeUntil_subset_support _ _ (hKiinP z hz1))
                        (Walk.support_takeUntil_subset_support (P istar) (hr_supp istar)
                          (Walk.support_takeUntil_subset_support _ hv_in_pref_st
                            (htail_in z hzt).1))).elim
                    · exact htail_noS z hzt (hQp_S z (List.mem_of_mem_tail hz2))
                  have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
                    rw [Walk.support_append, List.mem_append] at hz
                    rcases hz with hzk | hzt
                    · rw [Walk.support_append, List.mem_append] at hzk
                      rcases hzk with hz1 | hz2
                      · exact hKiout z hz1
                      · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
                    · have hm := List.mem_of_mem_tail hzt
                      rw [Walk.support_reverse, List.mem_reverse] at hm
                      exact htail_out z hm
                  have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne_i (hidxA_inj hEq)) hu_i
                    ((hidxA_eq istar).symm ▸ hau_st).symm L hL_p hL_out
                  have h2' := dv_forward_gap_ge hD hDmax (fun hEq ↦ hne_i (hidxA_inj hEq.symm))
                    ((hidxA_eq istar).symm ▸ hau_st) hu_i.symm L.reverse hL_p.reverse
                    (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
                  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h1
                  rw [Walk.length_reverse, Walk.length_append, Walk.length_append,
                    Walk.length_reverse] at h2'
                  omega
                have h3_ne0 : (3 : ZMod D.length) ≠ 0 := fun h3 ↦ by
                  have hval : (3 : ZMod D.length).val = 3 :=
                    ZMod.val_natCast_of_lt (a := 3) (n := D.length) (by omega)
                  rw [h3, ZMod.val_zero] at hval; omega
                have hcore2 := card_hit_extra_core hd2 h2d4 H' ∅ {idxA istar} (h0 := h_ex)
                  (Finset.mem_insert_self _ _) hHH' hHH'_ex (by simp) (by simp)
                  (fun h hh q' hq' ↦ by
                    rw [Finset.mem_singleton] at hq'; subst hq'
                    rw [Finset.mem_insert] at hh
                    rcases hh with rfl | hh'
                    · omega
                    · exact hZ_st_H h hh')
                  (fun q' hq' ↦ by rw [Finset.mem_singleton] at hq'; subst hq'; exact hZ_st_ex)
                  (by simp) (by simp) (by simp) (by simp) (by simp)
                  (fun q' hq' hq3 ↦ by
                    rw [Finset.mem_singleton] at hq' hq3
                    exact h3_ne0 (add_left_cancel ((hq3.trans hq'.symm).trans (add_zero _).symm)))
                have h2 := hcore2.2 (Or.inr (Finset.singleton_nonempty _))
                rw [Finset.card_empty, Finset.card_singleton, hH'_card] at h2
                omega
  -- Split on `S = Q₀` vs `∃ y₀ ∈ Q₀ \ S` adjacent to `D`.
  rcases hS_all_or_ext with hS_all | ⟨y₀, hy₀Q₀, hy₀_notS, p_ext, hy₀_adj⟩
  · -- `S = Q₀`: check whether `∃ s ∈ S \ {v}` with `deg_S(s) = d`.
    by_cases hex_eqd : ∃ s ∈ S, s ≠ v ∧ (B.neighborFinset s ∩ S).card = d
    · let I_bad : Finset (Fin k) := insert istar Ihit
      have hIbad_card : I_bad.card = Hset.card + 1 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ histar_notIv (hIhit_sub_Iv h)), hH_card]
      -- Any `s ∈ S \ {v}` with `deg_S(s) = d` either gives `False` (if `2 ≤ N' + Z'`) or forces
      -- `N'.card + Z'.card = 1`, `insert (idxA istar) Hset ⊆ Ns`, `insert istar Ihit ⊆ Ss`.
      have hdeg_d_char : ∀ s ∈ S, s ≠ v → (B.neighborFinset s ∩ S).card = d →
          N'.card + Z'.card = 1 ∧
          (∀ p ∈ insert (idxA istar) Hset, B.Adj s (dv D hD p)) ∧
          (∀ i ∈ I_bad, r i ∈ Rout ∧ B.Adj s (r i)) := by
        intro s hsS hs_ne_v hs_deg_d
        let Ns : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)
        let Ss : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)
        have hs_tot : q + 1 ≤ d + Ns.card + Ss.card := by
          have := hS_deg_tot hS_all s hsS; dsimp only [Ns, Ss] at *; omega
        have hclose_j : ∀ j ∈ Ss \ I_bad, False := fun j hj_out ↦ by
          have hjSs : j ∈ Ss := (Finset.mem_sdiff.mp hj_out).1
          have hj_notIbad : j ∉ I_bad := (Finset.mem_sdiff.mp hj_out).2
          have hj_ne_st : j ≠ istar := fun h ↦ hj_notIbad (h ▸ Finset.mem_insert_self _ _)
          have hj_notIhit : j ∉ Ihit := fun h ↦ hj_notIbad (Finset.mem_insert_of_mem h)
          have hj_notH : idxA j ∉ Hset := fun hm ↦ by
            rw [hHset_def] at hm; rcases Finset.mem_image.mp hm with ⟨i, hi, hiEq⟩
            exact hj_notIhit ((hidxA_inj hiEq) ▸ hi)
          have hj_nov : v ∉ ((P j).takeUntil (r j) (hr_supp j)).support := fun hvj ↦
            List.disjoint_left.mp (hP_disj hj_ne_st)
              (Walk.support_takeUntil_subset_support _ _ hvj)
              (Walk.support_takeUntil_subset_support _ _ hv_in_pref_st)
          by_cases hhitS : ∃ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∈ S
          · let prefj := (P j).takeUntil (r j) (hr_supp j)
            obtain ⟨s_j, hsj_supp, hsj_S, hsj_first⟩ :=
              exists_first_mem_walk prefj (fun z ↦ z ∈ S) hhitS
            have hsj_ne_v : s_j ≠ v := fun h ↦ hj_nov (h ▸ hsj_supp)
            let K_raw := prefj.takeUntil s_j hsj_supp
            have hK_raw_p : K_raw.IsPath := ((hP_path j).takeUntil _).takeUntil _
            have hK_pos : 1 ≤ K_raw.length := by
              by_contra h0l
              have heq : a j = s_j := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
              exact hS_disj_D s_j hsj_S (heq ▸ (hidxA_eq j ▸ dv_mem_support hD _))
            obtain ⟨uj, hauj, Kj, hKj_def⟩ := walk_cons_of_pos K_raw hK_pos
            have hKj_p : Kj.IsPath := (hKj_def ▸ hK_raw_p).of_cons
            have hKj_in : ∀ z ∈ Kj.support, z ∈ K_raw.support ∧ z ≠ a j := fun z hz ↦ by
              have hz1 : z ∈ K_raw.support := by
                rw [hKj_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
              refine ⟨hz1, fun hEq ↦ ?_⟩
              have hnd := (hKj_def ▸ hK_raw_p).support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
            have hKj_out : ∀ z ∈ Kj.support, z ∉ D.support := fun z hz hzD ↦
              (hKj_in z hz).2 (hP_meet_D j z
                (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                  (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hz).1)) hzD)
            have hKj_mS : ∀ z ∈ Kj.support, z ∈ S → z = s_j :=
              fun z hz hzS ↦ hsj_first z (hKj_in z hz).1 hzS
            by_cases hKj_len1 : 1 ≤ Kj.length
            · exact hclose_extra (idxA j) s_j uj Kj hsj_S hsj_ne_v
                ((hidxA_eq j).symm ▸ hauj) hKj_p hKj_len1 hKj_out hKj_mS
                (fun j' hj' hjne z hz hzP' ↦ List.disjoint_left.mp
                  (hP_disj (fun h ↦ hjne (congrArg idxA h)))
                  (Walk.support_takeUntil_subset_support _ _ hzP')
                  (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                    (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hz).1)))
            · have huj_eq : uj = s_j := Walk.eq_of_length_eq_zero (p := Kj) (by omega)
              have hsj_adj : B.Adj s_j (dv D hD (idxA j)) := by
                rw [hidxA_eq j, ← huj_eq]; exact hauj.symm
              have hj_notZ' : idxA j ∉ Z' := fun hm ↦ by
                rw [hZ'_def] at hm; rcases Finset.mem_image.mp hm with ⟨j', hj'J, hjEq⟩
                obtain ⟨z0, hz0P, hz0S⟩ := hhitS
                exact hJ_noS j' hj'J z0 ((hidxA_inj hjEq) ▸ hz0P) hz0S
              refine hclose_new_nodouble (idxA j) hj_notH (Or.inr hj_notZ')
                (Or.inr ⟨fun h ↦ hj_ne_st (hidxA_inj h), s_j, hsj_S, hsj_ne_v, hsj_adj⟩)
                ?_ ?_ ?_
              · intro h hh
                have hhv : B.Adj v (dv D hD h) := by
                  have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
                have hne : h ≠ idxA j := fun hEq ↦ hj_notH (hEq ▸ hh)
                have hb := hbridge_N_len (idxA j) h s_j uj Kj hsj_S hsj_ne_v hne hhv
                  ((hidxA_eq j).symm ▸ hauj) hKj_p hKj_out hKj_mS
                omega
              · intro p' hp'
                have hpv : B.Adj v (dv D hD p') := by
                  have h1 := Finset.mem_of_mem_erase hp'
                  rw [hN'_def] at h1; have := (Finset.mem_sdiff.mp h1).1
                  rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
                have hb := hbridge_N_len (idxA j) p' s_j uj Kj hsj_S hsj_ne_v
                  (Finset.mem_erase.mp hp').1 hpv ((hidxA_eq j).symm ▸ hauj) hKj_p hKj_out hKj_mS
                omega
              · intro q' hq'
                have hqne := (Finset.mem_erase.mp hq').1
                have hqZ := Finset.mem_of_mem_erase hq'
                rw [hZ'_def] at hqZ; rcases Finset.mem_image.mp hqZ with ⟨j', hj'J, rfl⟩
                have hb := hbridge_J_len (idxA j) s_j uj Kj j' hsj_S hsj_ne_v hj'J hqne
                  ((hidxA_eq j).symm ▸ hauj) hKj_p hKj_out hKj_mS
                  (fun z hz hzP' ↦ List.disjoint_left.mp
                    (hP_disj (fun h ↦ hqne (congrArg idxA h)))
                    (Walk.support_takeUntil_subset_support _ _ hzP')
                    (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                      (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hz).1)))
                omega
          · push Not at hhitS
            obtain ⟨hjr_out, hs_rj⟩ := (Finset.mem_filter.mp hjSs).2
            obtain ⟨uj, Lj, hLj_p, hLj_len, huj, hLj_s⟩ :=
              hex_pref_leg s hsS j hjr_out hs_rj (fun h ↦ hhitS s h hsS)
            refine hclose_extra (idxA j) s uj Lj.reverse hsS hs_ne_v
              ((hidxA_eq j).symm ▸ huj.symm) hLj_p.reverse
              (by rw [Walk.length_reverse]; exact hLj_len)
              (fun z hz ↦ (hLj_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
              (fun z hz hzS ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz
                rcases (hLj_s z hz).2 with rfl | hzP
                · rfl
                · exact (hhitS z hzP hzS).elim)
              (fun j' hj' hjne z hz hzP' ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz
                rcases (hLj_s z hz).2 with hzEq | hzP
                · exact hJ_noS j' hj' z hzP' (hzEq ▸ hsS)
                · exact List.disjoint_left.mp (hP_disj (fun h ↦ hjne (congrArg idxA h)))
                    (Walk.support_takeUntil_subset_support _ _ hzP')
                    (Walk.support_takeUntil_subset_support _ _ hzP))
        by_cases hNs_good : ∃ p ∈ Ns, p ∉ Hset ∧ (p ∉ N' ∨ p ∉ Z') ∧
            (2 ≤ N'.card + Z'.card ∨ p ≠ idxA istar)
        · exfalso
          obtain ⟨p, hpNs, hp_notH, hp_nd, hp_ok⟩ := hNs_good
          have hsp : B.Adj s (dv D hD p) := (Finset.mem_filter.mp hpNs).2
          refine hclose_new_nodouble p hp_notH hp_nd
            (hp_ok.imp id fun hne ↦ ⟨hne, s, hsS, hs_ne_v, hsp⟩) ?_ ?_ ?_
          · intro h hh
            have hhv : B.Adj v (dv D hD h) := by
              have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have hne : h ≠ p := fun hEq ↦ hp_notH (hEq ▸ hh)
            have hb := hbridge_N_len p h s s .nil hsS hs_ne_v hne hhv hsp.symm Walk.IsPath.nil
              (fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hS_disj_D s hsS)
              (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
            omega
          · intro p' hp'
            have hpv : B.Adj v (dv D hD p') := by
              have h1 := Finset.mem_of_mem_erase hp'
              rw [hN'_def] at h1; have := (Finset.mem_sdiff.mp h1).1
              rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have hb := hbridge_N_len p p' s s .nil hsS hs_ne_v (Finset.mem_erase.mp hp').1 hpv
              hsp.symm Walk.IsPath.nil
              (fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hS_disj_D s hsS)
              (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
            omega
          · intro q' hq'
            have hqne := (Finset.mem_erase.mp hq').1
            have hqZ := Finset.mem_of_mem_erase hq'
            rw [hZ'_def] at hqZ; rcases Finset.mem_image.mp hqZ with ⟨j, hj, rfl⟩
            have hb := hbridge_J_len p s s .nil j hsS hs_ne_v hj hqne hsp.symm Walk.IsPath.nil
              (fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hS_disj_D s hsS)
              (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
              (fun z hz hzP ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz
                exact hJ_noS j hj s (hz ▸ hzP) hsS)
            omega
        · push Not at hNs_good
          have hNs_split : (Ns \ Hset).card + (Ns ∩ Hset).card = Ns.card :=
            Finset.card_sdiff_add_card_inter Ns Hset
          have hNs_inter_le : (Ns ∩ Hset).card ≤ Hset.card :=
            Finset.card_le_card Finset.inter_subset_right
          have hSs_split : (Ss \ I_bad).card + (Ss ∩ I_bad).card = Ss.card :=
            Finset.card_sdiff_add_card_inter Ss I_bad
          have hSs_inter_le : (Ss ∩ I_bad).card ≤ I_bad.card :=
            Finset.card_le_card Finset.inter_subset_right
          by_cases hNZ2 : 2 ≤ N'.card + Z'.card
          · exfalso
            have hNs_sdiff_sub : Ns \ Hset ⊆ N' ∩ Z' := fun p hp ↦ by
              obtain ⟨hpNs, hp_notH⟩ := Finset.mem_sdiff.mp hp
              by_contra hnot; rw [Finset.mem_inter] at hnot; push Not at hnot
              by_cases hpN : p ∈ N'
              · have := (hNs_good p hpNs hp_notH (Or.inr (hnot hpN))).1; omega
              · have := (hNs_good p hpNs hp_notH (Or.inl hpN)).1; omega
            have h1 : (Ns \ Hset).card ≤ N'.card :=
              (Finset.card_le_card hNs_sdiff_sub).trans (Finset.card_le_card
                Finset.inter_subset_left)
            have h2 : (Ns \ Hset).card ≤ Z'.card :=
              (Finset.card_le_card hNs_sdiff_sub).trans
                (Finset.card_le_card Finset.inter_subset_right)
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Ss \ I_bad).card)
            exact hclose_j j hj
          · have hNZ1 : N'.card + Z'.card = 1 := by omega
            have hNs_sdiff_sub : Ns \ Hset ⊆ {idxA istar} := fun p hp ↦ by
              obtain ⟨hpNs, hp_notH⟩ := Finset.mem_sdiff.mp hp
              rw [Finset.mem_singleton]
              by_cases hpN : p ∈ N'
              · have hpZ : p ∉ Z' := fun hZ ↦ by
                  have := Finset.card_pos.mpr ⟨p, hpN⟩
                  have := Finset.card_pos.mpr ⟨p, hZ⟩; omega
                exact (hNs_good p hpNs hp_notH (Or.inr hpZ)).2
              · exact (hNs_good p hpNs hp_notH (Or.inl hpN)).2
            have hNs_sdiff_le : (Ns \ Hset).card ≤ 1 :=
              (Finset.card_le_card hNs_sdiff_sub).trans (by simp)
            by_cases hSs_out : (Ss \ I_bad).Nonempty
            · obtain ⟨j, hj⟩ := hSs_out; exact (hclose_j j hj).elim
            · have hSs_out0 : (Ss \ I_bad).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSs_out)
              have hNs_sdiff1 : (Ns \ Hset).card = 1 := by omega
              have hNs_sdiff_eq : Ns \ Hset = {idxA istar} :=
                Finset.eq_of_subset_of_card_le hNs_sdiff_sub (by simp [hNs_sdiff1])
              have hNs_inter_eq : Ns ∩ Hset = Hset :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              have hSs_inter_eq : Ss ∩ I_bad = I_bad :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              refine ⟨hNZ1, fun p hp ↦ ?_, fun i hi ↦ ?_⟩
              · rw [Finset.mem_insert] at hp
                rcases hp with rfl | hpH
                · have hm : idxA istar ∈ Ns \ Hset := by
                    rw [hNs_sdiff_eq]; exact Finset.mem_singleton_self _
                  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
                · have hm : p ∈ Ns ∩ Hset := by rw [hNs_inter_eq]; exact hpH
                  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
              · have hm : i ∈ Ss ∩ I_bad := by rw [hSs_inter_eq]; exact hi
                exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
      obtain ⟨s, hsS, hs_ne_v, hs_deg_d⟩ := hex_eqd
      obtain ⟨hNZ1, hs_adj_H', hs_adj_Ibad⟩ := hdeg_d_char s hsS hs_ne_v hs_deg_d
      obtain ⟨i0, hi0_Ihit⟩ := hIhit_ne
      have hi0_sv : r i0 ∈ Rout ∧ B.Adj v (r i0) := by
        have hm := hIhit_sub_Iv hi0_Ihit
        rw [hIv_def] at hm; have hm' := (Finset.mem_filter.mp hm).1
        rw [hSv_def] at hm'; exact (Finset.mem_filter.mp hm').2
      have hi0_ss : r i0 ∈ Rout ∧ B.Adj s (r i0) :=
        hs_adj_Ibad i0 (Finset.mem_insert_of_mem hi0_Ihit)
      -- Helper: if `∃ Qp : B.Walk v s` avoiding `D` with `d + 1 ≤ Qp.length`, then `False`!
      -- More generally, if `∀ h ∈ Hset, d + 3 ≤ (h - idxA istar).val ∧ d + 3 ≤ (idxA istar -
      -- h).val`
      -- and `B.Adj v (dv (idxA istar))` (or `hHH'`), then `card_hit_extra_core` closes!
      have hclose_extra_H' : (∀ h ∈ Hset,
          d + 3 ≤ (h - idxA istar).val ∧ d + 3 ≤ (idxA istar - h).val) → False := fun hst_ex ↦ by
        let H' := insert (idxA istar) Hset
        have hH'_card : H'.card = Hset.card + 1 := Finset.card_insert_of_notMem histar_notH
        have hH'_ge2 : 2 ≤ H'.card := by have := hH_ne.card_pos; omega
        have hcore := card_hit_extra_core hd2 h2d4 H' ∅ ∅ (h0 := idxA istar)
          (Finset.mem_insert_self _ _)
          (fun h1 hh1 h2 hh2 hne ↦ by
            rw [Finset.mem_insert] at hh1 hh2
            rcases hh1 with rfl | hh1' <;> rcases hh2 with rfl | hh2'
            · exact (hne rfl).elim
            · have := hst_ex h2 hh2'; omega
            · have := hst_ex h1 hh1'; omega
            · exact hHH h1 hh1' h2 hh2' hne)
          (fun h2 hh2 hne ↦ by
            rw [Finset.mem_insert] at hh2
            rcases hh2 with rfl | hh2'
            · exact (hne rfl).elim
            · exact hst_ex h2 hh2')
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)
        have h1 := hcore.1 hH'_ge2
        rw [hH'_card] at h1
        have hH1 : 1 ≤ Hset.card := hH_ne.card_pos
        have hmul : (Hset.card - 1) * (d - 2) + 2 * d + 4 * Hset.card =
            (Hset.card + 1) * (d + 2) := by
          zify [hH1, hd2]; ring
        have : 0 ≤ (Hset.card - 1) * (d - 2) := Nat.zero_le _
        omega
      by_cases hex_c : ∃ c ∈ S, c ≠ v ∧ c ≠ s ∧ (B.neighborFinset c ∩ S).card = d
      · obtain ⟨c, hcS, hc_ne_v, hc_ne_s, hc_deg_d⟩ := hex_c
        obtain ⟨_, hc_adj_H', _⟩ := hdeg_d_char c hcS hc_ne_v hc_deg_d
        have hst_c : B.Adj c (dv D hD (idxA istar)) := hc_adj_H' _ (Finset.mem_insert_self _ _)
        by_cases hd3 : 3 ≤ d
        · rcases exists_isPath_length_ge_sub_one_erase_or_add_one hS_2conn hd3
            (fun x ↦ by rw [hS_deg_eq x]; exact hS_deg_ge_all hS_all x.1 x.2)
            (s := ⟨v, hvS⟩) (u := ⟨s, hsS⟩) (v := ⟨c, hcS⟩)
            (fun h ↦ hs_ne_v (congrArg Subtype.val h).symm)
            (fun h ↦ hc_ne_v (congrArg Subtype.val h).symm)
            (fun h ↦ hc_ne_s (congrArg Subtype.val h).symm) with
            ⟨p, hp, hplen⟩ | ⟨p, hp, hplen, hp_nov⟩
          · -- `p : S.Walk s c` of length `≥ d + 1`!
            let pB : B.Walk s c := p.map (Embedding.induce (G := B) (S : Set V)).toHom
            have hpB_p : pB.IsPath := hp.map (Embedding.induce (G := B) (S : Set V)).injective
            have hpB_out : ∀ z ∈ pB.support, z ∉ D.support := fun z hz ↦ by
              obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz; exact hS_disj_D x.1 x.2
            refine hclose_extra_H' fun h hh ↦ ?_
            have hne : h ≠ idxA istar := fun hEq ↦ histar_notH (hEq ▸ hh)
            have hsh : B.Adj s (dv D hD h) := hs_adj_H' h (Finset.mem_insert_of_mem hh)
            have h1 := dv_forward_gap_ge hD hDmax hne hsh.symm hst_c pB hpB_p hpB_out
            have h2 := dv_forward_gap_ge hD hDmax hne.symm hst_c.symm hsh pB.reverse hpB_p.reverse
              (fun z hz ↦ hpB_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            have hpBlen : pB.length = p.length := Walk.length_map _ p
            rw [Walk.length_reverse] at h2
            omega
          · -- `p : S.Walk s c` of length `≥ d - 1` avoiding `v`! Route `v — r i0 — s → p → c`!
            let pB : B.Walk s c := p.map (Embedding.induce (G := B) (S : Set V)).toHom
            have hpB_p : pB.IsPath := hp.map (Embedding.induce (G := B) (S : Set V)).injective
            have hpB_S : ∀ z ∈ pB.support, z ∈ S := fun z hz ↦ by
              obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz; exact x.2
            have hpB_nov : v ∉ pB.support := fun hv ↦ by
              obtain ⟨x, hx, hxv⟩ := mem_support_map_induce_menger hv
              exact hp_nov ((Subtype.ext hxv : x = ⟨v, hvS⟩) ▸ hx)
            let L : B.Walk v c := Walk.cons hi0_sv.2 (Walk.cons hi0_ss.2.symm pB)
            have hL_p : L.IsPath := by
              refine Walk.IsPath.cons (Walk.IsPath.cons hpB_p fun hr ↦
                hS_disj_Rout (r i0) (hpB_S _ hr) hi0_sv.1) fun hv ↦ ?_
              rw [Walk.support_cons, List.mem_cons] at hv
              rcases hv with hvr | hvP
              · exact hS_disj_Rout v hvS (hvr ▸ hi0_sv.1)
              · exact hpB_nov hvP
            have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
              rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with hzv | hz1
              · exact hzv ▸ hS_disj_D v hvS
              · rw [Walk.support_cons, List.mem_cons] at hz1
                rcases hz1 with hzr | hz2
                · exact hzr ▸ hRout_disj_D (r i0) hi0_sv.1
                · exact hS_disj_D z (hpB_S z hz2)
            refine hclose_extra_H' fun h hh ↦ ?_
            have hne : h ≠ idxA istar := fun hEq ↦ histar_notH (hEq ▸ hh)
            have hvh : B.Adj v (dv D hD h) := by
              have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have h1 := dv_forward_gap_ge hD hDmax hne hvh.symm hst_c L hL_p hL_out
            have h2 := dv_forward_gap_ge hD hDmax hne.symm hst_c.symm hvh L.reverse hL_p.reverse
              (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            have hpBlen : pB.length = p.length := Walk.length_map _ p
            have hLlen : L.length = p.length + 2 := by
              dsimp only [L]; rw [Walk.length_cons, Walk.length_cons, hpBlen]
            rw [Walk.length_reverse] at h2
            omega
        · -- `d = 2`: `S - v` is connected, so `∃ p : (S - v).Walk s c` of length `≥ 1`!
          have hd_eq2 : d = 2 := by omega
          have hpre_mv :
              ((B.induce (S : Set V)).induce ({⟨v, hvS⟩}ᶜ : Set (S : Set V))).Preconnected :=
            (isVertexConnected_iff.mp hS_2conn).2 (s := {⟨v, hvS⟩}) (by simp)
          have hs_mem : (⟨s, hsS⟩ : (S : Set V)) ∈ ({⟨v, hvS⟩}ᶜ : Set (S : Set V)) :=
            fun h ↦ hs_ne_v (congrArg Subtype.val h)
          have hc_mem : (⟨c, hcS⟩ : (S : Set V)) ∈ ({⟨v, hvS⟩}ᶜ : Set (S : Set V)) :=
            fun h ↦ hc_ne_v (congrArg Subtype.val h)
          obtain ⟨p0⟩ := hpre_mv ⟨⟨s, hsS⟩, hs_mem⟩ ⟨⟨c, hcS⟩, hc_mem⟩
          let p := p0.toPath.1
          have hp_p : p.IsPath := p0.toPath.2
          let pS : (B.induce (S : Set V)).Walk ⟨s, hsS⟩ ⟨c, hcS⟩ :=
            p.map (Embedding.induce ({⟨v, hvS⟩}ᶜ : Set (S : Set V))).toHom
          let pB : B.Walk s c := pS.map (Embedding.induce (G := B) (S : Set V)).toHom
          have hpB_p : pB.IsPath :=
            (hp_p.map (Embedding.induce (G :=
              B.induce (S : Set V)) _).injective).map (Embedding.induce (G := B) _).injective
          have hpB_len : 1 ≤ pB.length := by
            by_contra h0l
            exact hc_ne_s (Walk.eq_of_length_eq_zero (p := pB) (by omega)).symm
          have hpB_S : ∀ z ∈ pB.support, z ∈ S := fun z hz ↦ by
            obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz; exact x.2
          have hpB_nov : v ∉ pB.support := fun hv ↦ by
            obtain ⟨x, hx, hxv⟩ := mem_support_map_induce_menger hv
            obtain ⟨y, _, hyx⟩ := mem_support_map_induce_menger hx
            exact y.2 (Subtype.ext (by change y.1.1 = v; rw [hyx, hxv]))
          let L : B.Walk v c := Walk.cons hi0_sv.2 (Walk.cons hi0_ss.2.symm pB)
          have hL_p : L.IsPath := by
            refine Walk.IsPath.cons (Walk.IsPath.cons hpB_p fun hr ↦
              hS_disj_Rout (r i0) (hpB_S _ hr) hi0_sv.1) fun hv ↦ ?_
            rw [Walk.support_cons, List.mem_cons] at hv
            rcases hv with hvr | hvP
            · exact hS_disj_Rout v hvS (hvr ▸ hi0_sv.1)
            · exact hpB_nov hvP
          have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with hzv | hz1
            · exact hzv ▸ hS_disj_D v hvS
            · rw [Walk.support_cons, List.mem_cons] at hz1
              rcases hz1 with hzr | hz2
              · exact hzr ▸ hRout_disj_D (r i0) hi0_sv.1
              · exact hS_disj_D z (hpB_S z hz2)
          refine hclose_extra_H' fun h hh ↦ ?_
          have hne : h ≠ idxA istar := fun hEq ↦ histar_notH (hEq ▸ hh)
          have hvh : B.Adj v (dv D hD h) := by
            have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
          have h1 := dv_forward_gap_ge hD hDmax hne hvh.symm hst_c L hL_p hL_out
          have h2 := dv_forward_gap_ge hD hDmax hne.symm hst_c.symm hvh L.reverse hL_p.reverse
            (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
          have hLlen : L.length = pB.length + 2 := by
            dsimp only [L]; rw [Walk.length_cons, Walk.length_cons]
          rw [Walk.length_reverse] at h2
          omega
      · -- `∀ c ∈ S \ {v, s}, d + 1 ≤ deg_S(c)`! Form `S_plus := insert (r i0) S` (`2`-connected)!
        push Not at hex_c
        let S_plus : Finset V := insert (r i0) S
        have hr_notS : r i0 ∉ S := fun h ↦ hS_disj_Rout (r i0) h hi0_sv.1
        have hSplus_2conn : (B.induce (S_plus : Set V)).IsVertexConnected 2 :=
          isVertexConnected_two_insert_of_two_neighbors hS_2conn hr_notS
            hvS hsS hs_ne_v.symm hi0_sv.2 hi0_ss.2.symm
        have hSplus_deg : ∀ x : (S_plus : Set V), x ≠ ⟨r i0, Finset.mem_insert_self _ _⟩ →
            d + 1 ≤ (B.induce (S_plus : Set V)).degree x := by
          intro x hx_ne
          have hxS : x.1 ∈ S := by
            have hxM := x.2
            rw [Finset.mem_coe, Finset.mem_insert] at hxM
            exact hxM.resolve_left fun h ↦ hx_ne (Subtype.ext h)
          have hdeg_eq : (B.induce (S_plus : Set V)).degree x =
              (B.neighborFinset x.1 ∩ S_plus).card := by
            classical
            rw [SimpleGraph.degree, ← Finset.card_map
              ⟨Subtype.val, Subtype.val_injective⟩]
            congr 1; ext z
            simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
              Finset.mem_inter, SimpleGraph.induce_adj, Subtype.exists, Finset.mem_coe]
            constructor
            · rintro ⟨w, hw, hxw, rfl⟩; exact ⟨hxw, hw⟩
            · rintro ⟨hxz, hz⟩; exact ⟨z, hz, hxz, rfl⟩
          rw [hdeg_eq]
          by_cases hxv : x.1 = v
          · have hsub : insert (r i0) (B.neighborFinset v ∩ S) ⊆ B.neighborFinset x.1 ∩ S_plus := by
              intro z hz; rw [Finset.mem_insert] at hz
              rcases hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                  (hxv ▸ hi0_sv.2), Finset.mem_insert_self _ _⟩
              · obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz'
                exact Finset.mem_inter.mpr ⟨hxv ▸ hz1, Finset.mem_insert_of_mem hz2⟩
            have hnot : r i0 ∉ B.neighborFinset v ∩ S := fun h ↦ hr_notS (Finset.mem_inter.mp h).2
            have hge := hS_deg_ge_all hS_all v hvS
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot] at hc; omega
          · by_cases hxs : x.1 = s
            · have hsub : insert (r i0) (B.neighborFinset s ∩ S) ⊆ B.neighborFinset x.1 ∩ S_plus
              := by
                intro z hz; rw [Finset.mem_insert] at hz
                rcases hz with rfl | hz'
                · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                    (hxs ▸ hi0_ss.2), Finset.mem_insert_self _ _⟩
                · obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz'
                  exact Finset.mem_inter.mpr ⟨hxs ▸ hz1, Finset.mem_insert_of_mem hz2⟩
              have hnot : r i0 ∉ B.neighborFinset s ∩ S := fun h ↦ hr_notS (Finset.mem_inter.mp h).2
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnot, hs_deg_d] at hc; omega
            · have hsub : B.neighborFinset x.1 ∩ S ⊆ B.neighborFinset x.1 ∩ S_plus :=
                Finset.inter_subset_inter_left (Finset.subset_insert _ _)
              have hge := hS_deg_ge_all hS_all x.1 hxS
              have hne := hex_c x.1 hxS hxv hxs
              have hc := Finset.card_le_card hsub; omega
        obtain ⟨p, hp, hplen⟩ := exists_isPath_length_ge_of_isVertexConnected_two_except_one
          hSplus_2conn ⟨r i0, Finset.mem_insert_self _ _⟩ (by omega : 2 ≤ d + 1) hSplus_deg
          (x := ⟨v, Finset.mem_insert_of_mem hvS⟩) (y := ⟨s, Finset.mem_insert_of_mem hsS⟩)
          (fun h ↦ hs_ne_v (congrArg Subtype.val h).symm)
        let pB : B.Walk v s := p.map (Embedding.induce (G := B) (S_plus : Set V)).toHom
        have hpB_p : pB.IsPath := hp.map (Embedding.induce (G := B) (S_plus : Set V)).injective
        have hpB_out : ∀ z ∈ pB.support, z ∉ D.support := fun z hz ↦ by
          obtain ⟨x, _, rfl⟩ := mem_support_map_induce_menger hz
          have hxM := x.2
          rw [Finset.mem_coe, Finset.mem_insert] at hxM
          rcases hxM with hxEq | hxS
          · exact hxEq ▸ hRout_disj_D (r i0) hi0_sv.1
          · exact hS_disj_D x.1 hxS
        have hst_s : B.Adj s (dv D hD (idxA istar)) := hs_adj_H' _ (Finset.mem_insert_self _ _)
        refine hclose_extra_H' fun h hh ↦ ?_
        have hne : h ≠ idxA istar := fun hEq ↦ histar_notH (hEq ▸ hh)
        have hvh : B.Adj v (dv D hD h) := by
          have := hH_sub_Nv hh; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
        have h1 := dv_forward_gap_ge hD hDmax hne hvh.symm hst_s pB hpB_p hpB_out
        have h2 := dv_forward_gap_ge hD hDmax hne.symm hst_s.symm hvh pB.reverse hpB_p.reverse
          (fun z hz ↦ hpB_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        have hpB_len : pB.length = p.length := Walk.length_map _ p
        rw [Walk.length_reverse] at h2
        omega
    · -- Every `s ∈ S \ {v}` has `d + 1 ≤ deg_S(s)`! Upgrade `hS_path` to `d + 1`!
      push Not at hex_eqd
      have hS_path1 : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
          ∃ Qp : B.Walk u w, Qp.IsPath ∧ d + 1 ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ S := by
        intro u hu w hw huw
        obtain ⟨p, hp, hplen⟩ := exists_isPath_length_ge_of_isVertexConnected_two_except_one
          hS_2conn ⟨v, hvS⟩ (by omega : 2 ≤ d + 1)
          (fun x hx ↦ by
            rw [hS_deg_eq x]
            have hge := hS_deg_ge_all hS_all x.1 x.2
            have hne := hex_eqd x.1 x.2 (fun h ↦ hx (Subtype.ext h))
            omega)
          (x := ⟨u, hu⟩) (y := ⟨w, hw⟩) (fun h ↦ huw (congrArg Subtype.val h))
        let pB : B.Walk u w := p.map (Embedding.induce (S : Set V)).toHom
        have hpB_len : pB.length = p.length := Walk.length_map _ p
        refine ⟨pB, hp.map Subtype.val_injective, by rw [hpB_len]; exact hplen, fun z hz ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz; exact y.2
      have hHH1 : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 3 ≤ (h2 - h1).val := by
        intro h1 hh1 h2 hh2 hne
        rw [hHset_def] at hh1 hh2
        rcases Finset.mem_image.mp hh1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hh2 with ⟨i2, hi2, rfl⟩
        have hi12 : i1 ≠ i2 := fun h ↦ hne (congrArg idxA h)
        obtain ⟨s1, u1, K1, hs1S, _, hu1, hK1p, hK1out, hK1mS, hK1inP⟩ := hex_hit_leg i1 hi1
        obtain ⟨s2, u2, K2, hs2S, _, hu2, hK2p, hK2out, hK2mS, hK2inP⟩ := hex_hit_leg i2 hi2
        have hs12 : s1 ≠ s2 := fun hEq ↦ List.disjoint_left.mp (hP_disj hi12)
          (Walk.support_takeUntil_subset_support _ _ (hK1inP s1 K1.end_mem_support))
          (Walk.support_takeUntil_subset_support _ _ (hK2inP s1 (hEq ▸ K2.end_mem_support)))
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path1 s1 hs1S s2 hs2S hs12
        let KQ : B.Walk u1 s2 := K1.append Qp
        have hKQ_p : KQ.IsPath := walk_append_isPath hK1p hQp_p fun z hzk hzq ↦
          hK1mS z hzk (hQp_S z hzq)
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
      have hHN1 : ∀ h ∈ Hset, ∀ p ∈ N', d + 3 ≤ (p - h).val ∧ d + 3 ≤ (h - p).val := by
        intro h hh p hp
        rw [hHset_def] at hh; rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
        obtain ⟨s_i, u_i, K_i, hs_iS, hs_iv, hu_i, hKip, hKiout, hKimS, _⟩ := hex_hit_leg i hi
        have hpne : p ≠ idxA i := fun hEq ↦ by
          rw [hN'_def] at hp; exact (Finset.mem_sdiff.mp hp).2
            (by rw [hHset_def]; exact hEq ▸ Finset.mem_image_of_mem _ hi)
        have hpv : B.Adj v (dv D hD p) := by
          rw [hN'_def] at hp; have := (Finset.mem_sdiff.mp hp).1
          rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path1 s_i hs_iS v hvS hs_iv
        let L : B.Walk u_i v := K_i.append Qp
        have hL_p : L.IsPath := walk_append_isPath hKip hQp_p fun z hzk hzq ↦
          hKimS z hzk (hQp_S z hzq)
        have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzk | hzq
          · exact hKiout z hzk
          · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq))
        have h1 := dv_forward_gap_ge hD hDmax hpne.symm hu_i hpv L hL_p hL_out
        have h2' := dv_forward_gap_ge hD hDmax hpne hpv.symm hu_i.symm L.reverse hL_p.reverse
          (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2'; omega
      have hHZ1 : ∀ h ∈ Hset, ∀ q' ∈ Z', d + 4 ≤ (q' - h).val ∧ d + 4 ≤ (h - q').val := by
        intro h hh q' hq'
        rw [hHset_def] at hh; rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
        rw [hZ'_def] at hq'; rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
        have hij : j ≠ i := fun hEq ↦ by
          rw [hJ_def] at hj; exact (Finset.mem_sdiff.mp hj).2 (hEq ▸ hi)
        obtain ⟨s_i, u_i, K_i, hs_iS, hs_iv, hu_i, hKip, hKiout, hKimS, hKiinP⟩ := hex_hit_leg i hi
        have hjSv : j ∈ Sv := hIv_sub_Sv (by rw [hJ_def] at hj; exact (Finset.mem_sdiff.mp hj).1)
        rw [hSv_def] at hjSv; obtain ⟨hjr_out, hv_rj⟩ := (Finset.mem_filter.mp hjSv).2
        obtain ⟨uj, Lj, hLj_p, hLj_l, huj, hLj_s⟩ :=
          hex_pref_leg v hvS j hjr_out hv_rj (fun h ↦ hJ_noS j hj v h hvS)
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path1 s_i hs_iS v hvS hs_iv
        let KQ : B.Walk u_i v := K_i.append Qp
        have hKQ_p : KQ.IsPath := walk_append_isPath hKip hQp_p fun z hzk hzq ↦
          hKimS z hzk (hQp_S z hzq)
        let L : B.Walk u_i uj := KQ.append Lj
        have hL_p : L.IsPath := walk_append_isPath hKQ_p hLj_p fun z hzk hzl ↦ by
          rcases (hLj_s z hzl).2 with rfl | hzP
          · rfl
          · rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact (List.disjoint_left.mp (hP_disj hij)
                (Walk.support_takeUntil_subset_support _ _ hzP)
                (Walk.support_takeUntil_subset_support _ _ (hKiinP z hz1))).elim
            · exact (hJ_noS j hj z hzP (hQp_S z (List.mem_of_mem_tail hz2))).elim
        have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzk | hzl
          · rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact hKiout z hz1
            · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
          · exact (hLj_s z (List.mem_of_mem_tail hzl)).1
        have huj' : B.Adj uj (dv D hD (idxA j)) := by rw [hidxA_eq j]; exact huj
        have h1 := dv_forward_gap_ge hD hDmax (fun hEq ↦ hij (hidxA_inj hEq.symm)) hu_i huj'
          L hL_p hL_out
        have h2' := dv_forward_gap_ge hD hDmax (fun hEq ↦ hij (hidxA_inj hEq)) huj'.symm hu_i.symm
          L.reverse hL_p.reverse
          (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        rw [Walk.length_append, Walk.length_append] at h1
        rw [Walk.length_reverse, Walk.length_append, Walk.length_append] at h2'; omega
      by_cases h2d6 : 2 * (d + 1) + 4 ≤ D.length
      · have hst := card_add_card_le_sub_of_hit_ge_two (d := d + 1) (by omega) h2d6 Hset N' Z'
          hH_ne hNZ_ne hHH1 hHN1 hHZ1 hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
        omega
      · obtain ⟨h0, hh0⟩ := hH_ne
        rcases hNZ_ne with ⟨p, hp⟩ | ⟨q', hq'⟩
        · have hb := hHN1 h0 hh0 p hp
          have hne : p ≠ h0 := fun hEq ↦ by
            rw [hN'_def] at hp; exact (Finset.mem_sdiff.mp hp).2 (hEq ▸ hh0)
          have hsum : (p - h0).val + (h0 - p).val = D.length := by
            have hne0 : p - h0 ≠ 0 := sub_ne_zero.mpr hne
            have hneg : h0 - p = -(p - h0) := by ring
            have hlt := ZMod.val_lt (p - h0)
            have hpos : 0 < (p - h0).val := Nat.pos_of_ne_zero fun h ↦ by
              have h0' := ZMod.natCast_zmod_val (p - h0)
              rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
            rw [hneg, ZMod.neg_val]; simp [hne0]; omega
          omega
        · have hb := hHZ1 h0 hh0 q' hq'
          have hne : q' ≠ h0 := fun hEq ↦ by
            rw [hZ'_def] at hq'; rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
            rw [hHset_def] at hh0; rcases Finset.mem_image.mp hh0 with ⟨i, hi, hiEq⟩
            rw [hJ_def] at hj
            exact (Finset.mem_sdiff.mp hj).2 ((hidxA_inj (hEq.trans hiEq.symm)) ▸ hi)
          have hsum : (q' - h0).val + (h0 - q').val = D.length := by
            have hne0 : q' - h0 ≠ 0 := sub_ne_zero.mpr hne
            have hneg : h0 - q' = -(q' - h0) := by ring
            have hlt := ZMod.val_lt (q' - h0)
            have hpos : 0 < (q' - h0).val := Nat.pos_of_ne_zero fun h ↦ by
              have h0' := ZMod.natCast_zmod_val (q' - h0)
              rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
            rw [hneg, ZMod.neg_val]; simp [hne0]; omega
          omega
  · -- `∃ y₀ ∈ Q₀ \ S` adjacent to `dv D hD p_ext`: `exists_ext_hit_of_proper_D_nbr` +
    -- `hclose_extra`!
    obtain ⟨h_ext, u0, K0, hh_ext, hK0_p, hK0_len, hK0_out, hK0_mS, hK0_dJ⟩ :=
      exists_ext_hit_of_proper_D_nbr hD hc₀S hS_sub_Q₀ hQ₀_conn hS_closed hQ₀_disj_D
        hy₀Q₀ hy₀_notS hy₀_adj (I_avoid := J) (t_end := r)
        (L := fun i ↦ (P i).takeUntil (r i) (hr_supp i))
        (fun i _ ↦ (hP_path i).takeUntil _)
        (fun i _ z hz hzD ↦ hP_meet_D i z (Walk.support_takeUntil_subset_support _ _ hz) hzD)
        (fun i hi z hz hzS ↦ (hJ_noS i hi z hz hzS).elim)
        (fun hi hj hne ↦ List.disjoint_left.mpr fun z hz1 hz2 ↦
          List.disjoint_left.mp (hP_disj hne)
            (Walk.support_takeUntil_subset_support _ _ hz1)
            (Walk.support_takeUntil_subset_support _ _ hz2))
        hidxA_eq
    exact hclose_extra h_ext c₀ u0 K0 hc₀S hv_ne_c₀.symm hh_ext hK0_p hK0_len hK0_out hK0_mS
      fun j hj hjne z hz hzP ↦ by
        rcases hK0_dJ j hj hjne z hz with hnot | ⟨hzEq, _⟩
        · exact hnot hzP
        · exact hJ_noS j hj z hzP (hzEq ▸ hc₀S)

end PaperLib.SimpleGraph
