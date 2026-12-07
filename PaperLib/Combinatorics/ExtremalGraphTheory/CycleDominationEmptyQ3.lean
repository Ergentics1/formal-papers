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
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Tight-Threshold (`t = 2 * q - 2`) Empty-Exterior Discharge Helpers

This module supplies the tight-threshold (`D.length = 2 * q - 2`) contradiction lemmas used by
`CycleDominationEmptyQ.exists_menger_matching_and_empty_Q_of_threshold` when `Q.Nonempty`:

1. `exists_ext_hit_of_proper_D_nbr`: from a vertex in `Q₀ \ S` adjacent to `D`, constructs a
   simple bridge leg `K0 : u0 → c₀` of length `≥ 1` avoiding `D`, `S \ {c₀}`, and any chosen
   family of `S`-disjoint prefixes.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-- Given a connected exterior component `Q₀`, a proper end-block `(S, c₀)` (`S ⊆ Q₀`), a vertex
`y₀ ∈ Q₀ \ S` adjacent to `dv D hD p_ext` on `D`, and a finite family of pairwise-disjoint simple
paths `L i : a i → t i` (`i ∈ I_avoid`) meeting `D` only at `a i` and meeting `S` at most at
`t i` (i.e. every `z ∈ (L i).support` with `z ∈ S` satisfies `z = t i`), there exists a cycle
index `h_ext : ZMod D.length` and a simple path `K0 : B.Walk u0 c₀` of length `≥ 1` with
`B.Adj (dv D hD h_ext) u0`, disjoint from `D`, meeting `S` only at `c₀`, and disjoint from every
`(L j).support` (`j ∈ I_avoid`, `idxA j ≠ h_ext`). -/
theorem exists_ext_hit_of_proper_D_nbr
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    {Q₀ S : Finset V} {c₀ : V} (hc₀S : c₀ ∈ S) (hS_sub_Q₀ : S ⊆ Q₀)
    (hQ₀_conn : (B.induce (Q₀ : Set V)).Connected)
    (hS_closed : ∀ x ∈ S, x ≠ c₀ → ∀ y ∈ Q₀, B.Adj x y → y ∈ S)
    (hQ₀_disj_D : ∀ x ∈ Q₀, x ∉ D.support)
    {y₀ : V} (hy₀Q₀ : y₀ ∈ Q₀) (hy₀_notS : y₀ ∉ S)
    {p_ext : ZMod D.length} (hy₀_adj : B.Adj y₀ (dv D hD p_ext))
    {k : ℕ} {a : Fin k → V} {I_avoid : Finset (Fin k)}
    {t_end : Fin k → V} {L : ∀ i : Fin k, B.Walk (a i) (t_end i)}
    (hL_path : ∀ i ∈ I_avoid, (L i).IsPath)
    (hL_meet_D : ∀ i ∈ I_avoid, ∀ z ∈ (L i).support, z ∈ D.support → z = a i)
    (hL_meet_S : ∀ i ∈ I_avoid, ∀ z ∈ (L i).support, z ∈ S → z = t_end i)
    (hL_disj : ∀ {i j : Fin k}, i ∈ I_avoid → j ∈ I_avoid → i ≠ j →
      List.Disjoint (L i).support (L j).support)
    {idxA : Fin k → ZMod D.length}
    (hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i) :
    ∃ (h_ext : ZMod D.length) (u0 : V) (K0 : B.Walk u0 c₀),
      B.Adj (dv D hD h_ext) u0 ∧ K0.IsPath ∧ 1 ≤ K0.length ∧
      (∀ z ∈ K0.support, z ∉ D.support) ∧
      (∀ z ∈ K0.support, z ∈ S → z = c₀) ∧
      (∀ j ∈ I_avoid, idxA j ≠ h_ext →
        ∀ z ∈ K0.support, z ∉ (L j).support ∨ (z = c₀ ∧ z = t_end j)) := by
  classical
  -- Step 1: Build a simple path `q_in : c₀ → y₀` inside `(Q₀ \ S) ∪ {c₀}` of length `≥ 1`.
  obtain ⟨p_raw⟩ := hQ₀_conn ⟨c₀, hS_sub_Q₀ hc₀S⟩ ⟨y₀, hy₀Q₀⟩
  let p_q0 : B.Walk c₀ y₀ := p_raw.toPath.1.map (Embedding.induce (Q₀ : Set V)).toHom
  have hp_q0_path : p_q0.IsPath := p_raw.toPath.2.map Subtype.val_injective
  have hp_q0_inQ₀ : ∀ z ∈ p_q0.support, z ∈ Q₀ := fun z hz ↦ by
    obtain ⟨w, _, rfl⟩ := mem_support_map_induce_menger hz; exact w.2
  have hex_S_rev : ∃ z ∈ p_q0.reverse.support, z ∈ S :=
    ⟨c₀, by rw [Walk.support_reverse, List.mem_reverse]; exact p_q0.start_mem_support, hc₀S⟩
  obtain ⟨s_last, hs_rev, hs_S, hs_first⟩ :=
    exists_first_mem_walk p_q0.reverse (fun z ↦ z ∈ S) hex_S_rev
  let q_in : B.Walk s_last y₀ := (p_q0.reverse.takeUntil s_last hs_rev).reverse
  have hq_in_path : q_in.IsPath := (hp_q0_path.reverse.takeUntil _).reverse
  have hq_in_Q₀ : ∀ z ∈ q_in.support, z ∈ Q₀ := fun z hz ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have hz1 := Walk.support_takeUntil_subset_support _ _ hz
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    exact hp_q0_inQ₀ z hz1
  have hq_in_meetS : ∀ z ∈ q_in.support, z ∈ S → z = s_last := fun z hz hzS ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hs_first z hz hzS
  have hq_in_pos : 1 ≤ q_in.length := by
    by_contra h0
    have heq : s_last = y₀ := Walk.eq_of_length_eq_zero (p := q_in) (by omega)
    exact hy₀_notS (heq ▸ hs_S)
  obtain ⟨y1, hs_y1, q_tail, hq_def⟩ := walk_cons_of_pos q_in hq_in_pos
  have hq_tail_path : q_tail.IsPath := (hq_def ▸ hq_in_path).of_cons
  have hq_tail_notS : ∀ z ∈ q_tail.support, z ∉ S := fun z hz hzS ↦ by
    have hz_in : z ∈ q_in.support := by
      rw [hq_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
    have heq := hq_in_meetS z hz_in hzS
    have hnd := (hq_def ▸ hq_in_path).support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (heq ▸ hz)
  have hq_tail_Q₀ : ∀ z ∈ q_tail.support, z ∈ Q₀ := fun z hz ↦
    hq_in_Q₀ z (by rw [hq_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
  have hs_eq_c₀ : s_last = c₀ := by
    by_contra hne
    exact hq_tail_notS y1 q_tail.start_mem_support
      (hS_closed s_last hs_S hne y1 (hq_tail_Q₀ y1 q_tail.start_mem_support) hs_y1)
  subst hs_eq_c₀
  -- Step 2: `K_tail := q_tail.concat hy₀_adj : y1 → dv p_ext` is completely disjoint from `S`!
  have hdv_not_tail : dv D hD p_ext ∉ q_tail.support := fun h ↦
    hQ₀_disj_D _ (hq_tail_Q₀ _ h) (dv_mem_support hD p_ext)
  let K_tail : B.Walk y1 (dv D hD p_ext) := q_tail.concat hy₀_adj
  have hK_tail_path : K_tail.IsPath := by
    dsimp only [K_tail]
    rw [Walk.concat_eq_append]
    exact walk_append_isPath hq_tail_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [hy₀_adj.ne]))
      fun z hzq hze ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        rcases hze with rfl | rfl
        · rfl
        · exact (hdv_not_tail hzq).elim
  have hK_tail_supp : ∀ z ∈ K_tail.support, z ∈ q_tail.support ∨ z = dv D hD p_ext := fun z hz ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz; exact hz
  have hK_tail_notS : ∀ z ∈ K_tail.support, z ∉ S := fun z hz hzS ↦ by
    rcases hK_tail_supp z hz with hzq | rfl
    · exact hq_tail_notS z hzq hzS
    · exact hQ₀_disj_D _ (hS_sub_Q₀ hzS) (dv_mem_support hD p_ext)
  -- Step 3: Stop `K_tail` at the first vertex `w_hit` in `D.support ∪ ⋃_{j ∈ I_avoid} (L j)`.
  let hitP : V → Prop := fun z ↦
    z ∈ D.support ∨ ∃ j ∈ I_avoid, z ∈ (L j).support
  have hex_hit : ∃ z ∈ K_tail.support, hitP z :=
    ⟨dv D hD p_ext, K_tail.end_mem_support, Or.inl (dv_mem_support hD p_ext)⟩
  obtain ⟨w_hit, hw_supp, hw_P, hw_first⟩ := exists_first_mem_walk K_tail hitP hex_hit
  let K_sub : B.Walk y1 w_hit := K_tail.takeUntil w_hit hw_supp
  have hK_sub_path : K_sub.IsPath := hK_tail_path.takeUntil _
  have hK_sub_notS : ∀ z ∈ K_sub.support, z ∉ S := fun z hz ↦
    hK_tail_notS z (Walk.support_takeUntil_subset_support _ _ hz)
  have hK_full_path : (Walk.cons hs_y1 K_sub).IsPath :=
    Walk.IsPath.cons hK_sub_path fun h ↦ hK_sub_notS s_last h hs_S
  by_cases hw_D : w_hit ∈ D.support
  · have hw_eq : w_hit = dv D hD p_ext := by
      rcases hK_tail_supp w_hit hw_supp with hzq | hEq
      · exact (hQ₀_disj_D w_hit (hq_tail_Q₀ w_hit hzq) hw_D).elim
      · exact hEq
    have hK_sub_pos : 1 ≤ K_sub.length := by
      by_contra h0
      have heq : y1 = w_hit := Walk.eq_of_length_eq_zero (p := K_sub) (by omega)
      exact hQ₀_disj_D y1 (hq_tail_Q₀ y1 q_tail.start_mem_support) (heq ▸ hw_D)
    let K_full : B.Walk s_last w_hit := Walk.cons hs_y1 K_sub
    have hK_rev_len2 : 2 ≤ K_full.reverse.length := by
      rw [Walk.length_reverse]; simp only [K_full, Walk.length_cons]; omega
    obtain ⟨u0, hwu0, K0, hK0_def⟩ := walk_cons_of_pos K_full.reverse (by omega)
    have hK0_len : 1 ≤ K0.length := by
      have := congrArg Walk.length hK0_def; rw [Walk.length_cons] at this; omega
    have hK0_path : K0.IsPath := (hK0_def ▸ hK_full_path.reverse).of_cons
    have hK0_in : ∀ z ∈ K0.support, z ∈ K_full.support ∧ z ≠ w_hit := fun z hz ↦ by
      have hz1 : z ∈ K_full.reverse.support := by
        rw [hK0_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
      refine ⟨by rwa [Walk.support_reverse, List.mem_reverse] at hz1, fun hEq ↦ ?_⟩
      have hnd := (hK0_def ▸ hK_full_path.reverse).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (hEq ▸ hz)
    refine ⟨p_ext, u0, K0, hw_eq ▸ hwu0, hK0_path, hK0_len, ?_, ?_, ?_⟩
    · intro z hz hzD
      have h1 := (hK0_in z hz).1
      simp only [K_full, Walk.support_cons, List.mem_cons] at h1
      rcases h1 with hzEq | hzs
      · exact hQ₀_disj_D z (hS_sub_Q₀ (hzEq ▸ hs_S)) hzD
      · exact (hK0_in z hz).2 (hw_first z hzs (Or.inl hzD))
    · intro z hz hzS
      have h1 := (hK0_in z hz).1
      simp only [K_full, Walk.support_cons, List.mem_cons] at h1
      rcases h1 with hzEq | hzs
      · exact hzEq
      · exact (hK_sub_notS z hzs hzS).elim
    · intro j hj _ z hz
      have h1 := (hK0_in z hz).1
      simp only [K_full, Walk.support_cons, List.mem_cons] at h1
      rcases h1 with hzEq | hzs
      · by_cases hzL : z ∈ (L j).support
        · exact Or.inr ⟨hzEq, hL_meet_S j hj z hzL (hzEq ▸ hs_S)⟩
        · exact Or.inl hzL
      · exact Or.inl fun hzL ↦ (hK0_in z hz).2 (hw_first z hzs (Or.inr ⟨j, hj, hzL⟩))
  · obtain ⟨j0, hj0, hw_Lj0⟩ := hw_P.resolve_left hw_D
    let K_full : B.Walk s_last w_hit := Walk.cons hs_y1 K_sub
    let K_comb : B.Walk (a j0) s_last := ((L j0).takeUntil w_hit hw_Lj0).append K_full.reverse
    have hK_comb_path : K_comb.IsPath :=
      walk_append_isPath ((hL_path j0 hj0).takeUntil _) hK_full_path.reverse fun z hzp hzk ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hzk
        simp only [K_full, Walk.support_cons, List.mem_cons] at hzk
        rcases hzk with hzEq | hzs
        · exfalso
          have hseq : z = t_end j0 :=
            hL_meet_S j0 hj0 z (Walk.support_takeUntil_subset_support _ _ hzp) (hzEq ▸ hs_S)
          have hnd_app : (((L j0).takeUntil w_hit hw_Lj0).append
              ((L j0).dropUntil w_hit hw_Lj0)).IsPath := by
            rw [Walk.take_spec (L j0) hw_Lj0]; exact hL_path j0 hj0
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at hnd_app
          have hdrop_eq : ((L j0).dropUntil w_hit hw_Lj0).support =
              w_hit :: ((L j0).dropUntil w_hit hw_Lj0).support.tail := by
            have h := (List.cons_head_tail
              (Walk.support_ne_nil ((L j0).dropUntil w_hit hw_Lj0))).symm
            rwa [Walk.head_support] at h
          have ht_in := ((L j0).dropUntil w_hit hw_Lj0).end_mem_support
          rw [hdrop_eq, List.mem_cons] at ht_in
          rcases ht_in with hEq | ht_tail
          · exact hK_tail_notS w_hit hw_supp (hEq.symm ▸ hseq ▸ hzEq ▸ hs_S)
          · exact hnd_app.2.2 z hzp (t_end j0) ht_tail hseq
        · exact hw_first z hzs (Or.inr ⟨j0, hj0, Walk.support_takeUntil_subset_support _ _ hzp⟩)
    have hL_pos : 1 ≤ ((L j0).takeUntil w_hit hw_Lj0).length := by
      by_contra h0
      have heq : a j0 = w_hit :=
        Walk.eq_of_length_eq_zero (p := (L j0).takeUntil w_hit hw_Lj0) (by omega)
      exact hw_D (heq ▸ (hidxA_eq j0 ▸ dv_mem_support hD (idxA j0)))
    have hK_comb_len2 : 2 ≤ K_comb.length := by
      rw [Walk.length_append, Walk.length_reverse]
      simp only [K_full, Walk.length_cons]; omega
    obtain ⟨u0, hau0, K0, hK0_def⟩ := walk_cons_of_pos K_comb (by omega)
    have hK0_len : 1 ≤ K0.length := by
      have := congrArg Walk.length hK0_def; rw [Walk.length_cons] at this; omega
    have hK0_path : K0.IsPath := (hK0_def ▸ hK_comb_path).of_cons
    have hK0_in : ∀ z ∈ K0.support, z ∈ K_comb.support ∧ z ≠ a j0 := fun z hz ↦ by
      have hz1 : z ∈ K_comb.support := by
        rw [hK0_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
      refine ⟨hz1, fun hEq ↦ ?_⟩
      have hnd := (hK0_def ▸ hK_comb_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (hEq ▸ hz)
    refine ⟨idxA j0, u0, K0, (hidxA_eq j0).symm ▸ hau0, hK0_path, hK0_len, ?_, ?_, ?_⟩
    · intro z hz hzD
      have h1 := (hK0_in z hz).1
      rw [Walk.support_append, List.mem_append] at h1
      rcases h1 with hz1 | hz2
      · exact (hK0_in z hz).2
          (hL_meet_D j0 hj0 z (Walk.support_takeUntil_subset_support _ _ hz1) hzD)
      · have hz2' : z ∈ K_full.support := by
          have := List.mem_of_mem_tail hz2; rwa [Walk.support_reverse, List.mem_reverse] at this
        simp only [K_full, Walk.support_cons, List.mem_cons] at hz2'
        rcases hz2' with hzEq | hzs
        · exact hQ₀_disj_D z (hS_sub_Q₀ (hzEq ▸ hs_S)) hzD
        · exact hw_D ((hw_first z hzs (Or.inl hzD)) ▸ hzD)
    · intro z hz hzS
      have h1 := (hK0_in z hz).1
      rw [Walk.support_append, List.mem_append] at h1
      rcases h1 with hz1 | hz2
      · exfalso
        have hzeq : z = t_end j0 :=
          hL_meet_S j0 hj0 z (Walk.support_takeUntil_subset_support _ _ hz1) hzS
        have hnd_app : (((L j0).takeUntil w_hit hw_Lj0).append
            ((L j0).dropUntil w_hit hw_Lj0)).IsPath := by
          rw [Walk.take_spec (L j0) hw_Lj0]; exact hL_path j0 hj0
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at hnd_app
        have hdrop_eq : ((L j0).dropUntil w_hit hw_Lj0).support =
            w_hit :: ((L j0).dropUntil w_hit hw_Lj0).support.tail := by
          have h := (List.cons_head_tail (Walk.support_ne_nil ((L j0).dropUntil w_hit hw_Lj0))).symm
          rwa [Walk.head_support] at h
        have ht_in := ((L j0).dropUntil w_hit hw_Lj0).end_mem_support
        rw [hdrop_eq, List.mem_cons] at ht_in
        rcases ht_in with hEq | ht_tail
        · exact hK_tail_notS w_hit hw_supp (hEq.symm ▸ hzeq ▸ hzS)
        · exact hnd_app.2.2 z hz1 (t_end j0) ht_tail hzeq
      · have hz2' : z ∈ K_full.support := by
          have := List.mem_of_mem_tail hz2; rwa [Walk.support_reverse, List.mem_reverse] at this
        simp only [K_full, Walk.support_cons, List.mem_cons] at hz2'
        rcases hz2' with hzEq | hzs
        · exact hzEq
        · exact (hK_sub_notS z hzs hzS).elim
    · intro j hj hjne z hz
      have hjj0 : j ≠ j0 := fun hEq ↦ hjne (congrArg idxA hEq)
      have h1 := (hK0_in z hz).1
      rw [Walk.support_append, List.mem_append] at h1
      rcases h1 with hz1 | hz2
      · left
        intro hzL
        exact List.disjoint_left.mp (hL_disj hj hj0 hjj0) hzL
          (Walk.support_takeUntil_subset_support _ _ hz1)
      · have hz2' : z ∈ K_full.support := by
          have := List.mem_of_mem_tail hz2; rwa [Walk.support_reverse, List.mem_reverse] at this
        simp only [K_full, Walk.support_cons, List.mem_cons] at hz2'
        rcases hz2' with hzEq | hzs
        · by_cases hzL : z ∈ (L j).support
          · exact Or.inr ⟨hzEq, hL_meet_S j hj z hzL (hzEq ▸ hs_S)⟩
          · exact Or.inl hzL
        · left
          intro hzL
          have hzeq := hw_first z hzs (Or.inr ⟨j, hj, hzL⟩)
          exact List.disjoint_left.mp (hL_disj hj hj0 hjj0) (hzeq ▸ hzL) hw_Lj0

/-- **Tight-threshold (`t = 2 * q - 2`) discharge for Case 1a (`Ihit = ∅`)**: closes the `Ihit = ∅`
regime at `D.length = 2 * q - 2` when either `S = Q₀` or `Q₀ \ S` has a neighbor on `D`. -/
theorem false_of_case1a_tight [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) [NeZero D.length]
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q d : ℕ} (hq : 4 ≤ q) (ht_eq : D.length = 2 * q - 2)
    (hd_pos : 1 ≤ d) (h2d4 : 2 * d + 4 ≤ D.length)
    {Q₀ S : Finset V} {c₀ v : V} (hc₀S : c₀ ∈ S) (hvS : v ∈ S) (hv_ne_c₀ : v ≠ c₀)
    (hd_eq : d = (B.neighborFinset v ∩ S).card)
    (hS_sub_Q₀ : S ⊆ Q₀) (hQ₀_conn : (B.induce (Q₀ : Set V)).Connected)
    (hS_closed : ∀ x ∈ S, x ≠ c₀ → ∀ y ∈ Q₀, B.Adj x y → y ∈ S)
    (hQ₀_disj_D : ∀ x ∈ Q₀, x ∉ D.support)
    (hS_type : S.card = 2 ∨ (B.induce (S : Set V)).IsVertexConnected 2)
    (hS_deg_eq : ∀ x : (S : Set V),
      (B.induce (S : Set V)).degree x = (B.neighborFinset x.1 ∩ S).card)
    (hS_all_or_ext : (∀ x ∈ Q₀, x ∈ S) ∨ (∃ y ∈ Q₀, y ∉ S ∧ ∃ p, B.Adj y (dv D hD p)))
    {k : ℕ} {a b r : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    {Rout : Finset V} (hRout_disj_D : ∀ z ∈ Rout, z ∉ D.support)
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
    {Nv : Finset (ZMod D.length)} {Sv J : Finset (Fin k)}
    (hNv_def : Nv = Finset.univ.filter fun p ↦ B.Adj v (dv D hD p))
    (hSv_def : Sv = Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v (r i))
    (hJ_sub_Sv : J ⊆ Sv)
    (hJ_noS : ∀ j ∈ J, ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S)
    (hJ_eq_Iv : ∀ j ∈ Sv, v ∉ ((P j).takeUntil (r j) (hr_supp j)).support → j ∈ J)
    (hv_deg_tot : q + 1 ≤ d + Nv.card + Sv.card)
    (hSv_le_J : Sv.card ≤ J.card + 1)
    (h6_spacing : ∀ (N' : Finset (ZMod D.length)) (J' : Finset (Fin k)),
      N' ⊆ Nv → J' ⊆ J →
      (∀ p ∈ N', p + 1 ∉ N') ∧
      (∀ p ∈ N', p + 1 ∉ J'.image idxA) ∧
      (∀ p ∈ N', p + 2 ∉ J'.image idxA) ∧
      (∀ q' ∈ J'.image idxA, q' + 1 ∉ N') ∧
      (∀ q' ∈ J'.image idxA, q' + 2 ∉ N') ∧
      (∀ q' ∈ J'.image idxA, q' + 3 ∉ J'.image idxA))
    (hbridge_N_len : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      d + 2 + K.length ≤ (p - h0).val ∧ d + 2 + K.length ≤ (h0 - p).val)
    (hbridge_J_len : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
      s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
      K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
      (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
      d + 3 + K.length ≤ (idxA j - h0).val ∧ d + 3 + K.length ≤ (h0 - idxA j).val)
    (hex_pref_leg : ∀ s ∈ S, ∀ j : Fin k, r j ∈ Rout → B.Adj s (r j) →
      s ∉ ((P j).takeUntil (r j) (hr_supp j)).support →
      ∃ (uj : V) (Lj : B.Walk s uj), Lj.IsPath ∧ 1 ≤ Lj.length ∧ B.Adj uj (a j) ∧
        ∀ z ∈ Lj.support, z ∉ D.support ∧
          (z = s ∨ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support))
    (h0_ex : ZMod D.length) (s_ex u_ex : V) (K_ex : B.Walk u_ex s_ex)
    (hs_ex_S : s_ex ∈ S) (hs_ex_v : s_ex ≠ v) (hh0_ex : B.Adj (dv D hD h0_ex) u_ex)
    (hK_ex_p : K_ex.IsPath) (hK_ex_out : ∀ z ∈ K_ex.support, z ∉ D.support)
    (hK_ex_mS : ∀ z ∈ K_ex.support, z ∈ S → z = s_ex)
    (hK_ex_dJ : ∀ j ∈ J, ∀ z ∈ K_ex.support,
      z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) : False := by
  classical
  have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx ↦ hQ₀_disj_D x (hS_sub_Q₀ hx)
  -- Helper: any single hit `h0` with a bridge leg `K0 : u0 → s0` of length `≥ 1` closes Case 1a!
  have hclose_len1 : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K0 : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → B.Adj (dv D hD h0) u0 → K0.IsPath → 1 ≤ K0.length →
      (∀ z ∈ K0.support, z ∉ D.support) → (∀ z ∈ K0.support, z ∈ S → z = s0) →
      (∀ j ∈ J, idxA j ≠ h0 →
        ∀ z ∈ K0.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) → False := by
    intro h0 s0 u0 K0 hs0S hs0v hh0u hKp hKlen hKout hKmS hKdJ
    let N' : Finset (ZMod D.length) := Nv.erase h0
    let J' : Finset (Fin k) := J.filter fun j ↦ idxA j ≠ h0
    let Z' : Finset (ZMod D.length) := J'.image idxA
    have hZ'_card : Z'.card = J'.card := Finset.card_image_of_injective J' hidxA_inj
    have hNv_le : Nv.card ≤ N'.card + 1 := by
      dsimp only [N']
      by_cases hm : h0 ∈ Nv
      · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0, hm⟩; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    have hJ_le : J.card ≤ J'.card + 1 := by
      have hdiff : (J \ J').card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
        have h1 : idxA j1 = h0 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hj1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj1).1, hne⟩)
        have h2 : idxA j2 = h0 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hj2).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj2).1, hne⟩)
        exact hidxA_inj (h1.trans h2.symm)
      have : (J \ J').card + J'.card = J.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J)
      omega
    by_cases h2d6 : 2 * (d + 1) + 4 ≤ D.length
    · obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ :=
        h6_spacing N' J' (Finset.erase_subset _ _) (Finset.filter_subset _ _)
      have hbound := card_add_card_add_hit_le_sub_two_mul (d := d + 1) (by omega) h2d6 {h0} N' Z'
        (Finset.singleton_nonempty h0)
        (fun h1 hh1 h2 hh2 hne ↦ by
          rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
        (fun h hh p hp ↦ by
          rw [Finset.mem_singleton] at hh; subst h
          have hpv : B.Adj v (dv D hD p) := by
            have hp' := Finset.mem_of_mem_erase hp
            rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
          have hb := hbridge_N_len h0 p s0 u0 K0 hs0S hs0v (Finset.mem_erase.mp hp).1 hpv
            hh0u hKp hKout hKmS
          omega)
        (fun h hh q' hq' ↦ by
          rw [Finset.mem_singleton] at hh; subst h
          rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
          obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
          have hb := hbridge_J_len h0 s0 u0 K0 j hs0S hs0v hjJ hjne hh0u hKp hKout hKmS
            (hKdJ j hjJ hjne)
          omega)
        hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
      rw [Finset.card_singleton, hZ'_card] at hbound; omega
    · -- `D.length < 2 * d + 6`, so `d = q - 3` and `N' = ∅ ∧ Z' = ∅`!
      have hN'0 : N' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hpv : B.Adj v (dv D hD p) := by
          have hp' := Finset.mem_of_mem_erase hp
          rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
        have hb := hbridge_N_len h0 p s0 u0 K0 hs0S hs0v (Finset.mem_erase.mp hp).1 hpv
          hh0u hKp hKout hKmS
        have hsum : (p - h0).val + (h0 - p).val = D.length := by
          have hne0 : p - h0 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hp).1
          have hneg : h0 - p = -(p - h0) := by ring
          have hlt := ZMod.val_lt (p - h0)
          have hpos : 0 < (p - h0).val := Nat.pos_of_ne_zero fun h ↦ by
            have h0' := ZMod.natCast_zmod_val (p - h0)
            rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
          rw [hneg, ZMod.neg_val]; simp [hne0]; omega
        omega
      have hJ'0 : J' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
        have hb := hbridge_J_len h0 s0 u0 K0 j hs0S hs0v hjJ hjne hh0u hKp hKout hKmS
          (hKdJ j hjJ hjne)
        have hsum : (idxA j - h0).val + (h0 - idxA j).val = D.length := by
          have hne0 : idxA j - h0 ≠ 0 := sub_ne_zero.mpr hjne
          have hneg : h0 - idxA j = -(idxA j - h0) := by ring
          have hlt := ZMod.val_lt (idxA j - h0)
          have hpos : 0 < (idxA j - h0).val := Nat.pos_of_ne_zero fun h ↦ by
            have h0' := ZMod.natCast_zmod_val (idxA j - h0)
            rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
          rw [hneg, ZMod.neg_val]; simp [hne0]; omega
        omega
      rw [hN'0, Finset.card_empty] at hNv_le
      rw [hJ'0, Finset.card_empty] at hJ_le
      omega
  -- Helper: any single hit `h0` with `h0 ∉ Nv` OR `h0 ∉ J.image idxA` closes Case 1a!
  have hclose_nodrop : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K0 : B.Walk u0 s0),
      s0 ∈ S → s0 ≠ v → B.Adj (dv D hD h0) u0 → K0.IsPath →
      (∀ z ∈ K0.support, z ∉ D.support) → (∀ z ∈ K0.support, z ∈ S → z = s0) →
      (∀ j ∈ J, idxA j ≠ h0 →
        ∀ z ∈ K0.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
      (h0 ∉ Nv ∨ h0 ∉ J.image idxA) → False := by
    intro h0 s0 u0 K0 hs0S hs0v hh0u hKp hKout hKmS hKdJ hndrop
    let N' : Finset (ZMod D.length) := Nv.erase h0
    let J' : Finset (Fin k) := J.filter fun j ↦ idxA j ≠ h0
    let Z' : Finset (ZMod D.length) := J'.image idxA
    have hZ'_card : Z'.card = J'.card := Finset.card_image_of_injective J' hidxA_inj
    have hNv_le : Nv.card ≤ N'.card + 1 := by
      dsimp only [N']
      by_cases hm : h0 ∈ Nv
      · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0, hm⟩; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    have hJ_le : J.card ≤ J'.card + 1 := by
      have hdiff : (J \ J').card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
        have h1 : idxA j1 = h0 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hj1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj1).1, hne⟩)
        have h2 : idxA j2 = h0 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hj2).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj2).1, hne⟩)
        exact hidxA_inj (h1.trans h2.symm)
      have : (J \ J').card + J'.card = J.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J)
      omega
    obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ :=
      h6_spacing N' J' (Finset.erase_subset _ _) (Finset.filter_subset _ _)
    have hbound := card_add_card_add_hit_le_sub_two_mul hd_pos h2d4 {h0} N' Z'
      (Finset.singleton_nonempty h0)
      (fun h1 hh1 h2 hh2 hne ↦ by
        rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
      (fun h hh p hp ↦ by
        rw [Finset.mem_singleton] at hh; subst h
        have hpv : B.Adj v (dv D hD p) := by
          have hp' := Finset.mem_of_mem_erase hp
          rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
        have hb := hbridge_N_len h0 p s0 u0 K0 hs0S hs0v (Finset.mem_erase.mp hp).1 hpv
          hh0u hKp hKout hKmS
        omega)
      (fun h hh q' hq' ↦ by
        rw [Finset.mem_singleton] at hh; subst h
        rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
        obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
        have hb := hbridge_J_len h0 s0 u0 K0 j hs0S hs0v hjJ hjne hh0u hKp hKout hKmS
          (hKdJ j hjJ hjne)
        omega)
      hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
    rw [Finset.card_singleton, hZ'_card] at hbound
    rcases hndrop with hnotN | hnotZ
    · have hEqN : N' = Nv := Finset.erase_eq_of_notMem hnotN
      rw [hEqN] at hbound; omega
    · have hEqJ : J' = J := Finset.filter_true_of_mem fun j hj hEq ↦
        hnotZ (Finset.mem_image.mpr ⟨j, hj, hEq⟩)
      rw [hEqJ] at hbound; omega
  -- Split on `S = Q₀` vs `∃ y ∈ Q₀ \ S` adjacent to `D`.
  rcases hS_all_or_ext with hS_all | ⟨y₀, hy₀Q₀, hy₀_notS, p_ext, hy₀_adj⟩
  · -- `S = Q₀`: handle `d = 1` vs `2 ≤ d`.
    by_cases hd1 : d = 1
    · -- `S = {c₀, v}` (`d = 1`), so `deg_S(c₀) = 1` and `Nc.card + Sc.card ≥ q ≥ 4`.
      have hS2 : S.card = 2 := by
        rcases hS_type with h2 | h2conn
        · exact h2
        · exfalso
          have : Nontrivial (S : Set V) :=
            ⟨⟨⟨v, hvS⟩, ⟨c₀, hc₀S⟩, fun h ↦ hv_ne_c₀ (congrArg Subtype.val h)⟩⟩
          have hdeg2 : 2 ≤ (B.induce (S : Set V)).degree ⟨v, hvS⟩ := by
            exact_mod_cast h2conn.isEdgeConnected.le_degree (u := ⟨v, hvS⟩)
          rw [hS_deg_eq ⟨v, hvS⟩] at hdeg2; dsimp only at hdeg2; omega
      have hPair : S = {c₀, v} := by
        refine (Finset.eq_of_subset_of_card_le (s := {c₀, v}) (t := S) ?_ ?_).symm
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hc₀S
          · exact hvS
        · rw [Finset.card_pair hv_ne_c₀.symm, hS2]
      have hdeg_c₀ : (B.neighborFinset c₀ ∩ S).card ≤ 1 := by
        have hlt := (B.induce (S : Set V)).degree_lt_card_verts ⟨c₀, hc₀S⟩
        rw [hS_deg_eq ⟨c₀, hc₀S⟩] at hlt
        have hcs : Fintype.card (S : Set V) = S.card := by simp
        rw [hcs, hS2] at hlt; dsimp only at hlt; omega
      let Nc : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj c₀ (dv D hD p)
      let Sc : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj c₀ (r i)
      have hc₀_tot : q ≤ Nc.card + Sc.card := by
        have h := hS_deg_tot hS_all c₀ hc₀S; dsimp only [Nc, Sc] at *; omega
      let Sc_clean : Finset (Fin k) := Sc.filter fun j ↦
        v ∉ ((P j).takeUntil (r j) (hr_supp j)).support ∧
        c₀ ∉ ((P j).takeUntil (r j) (hr_supp j)).support
      by_cases hSc_ne : Sc_clean.Nonempty
      · -- Pick `j ∈ Sc_clean`: `pref j` avoids `{v, c₀} = S`, giving `K0 : u0 → c₀` of length ≥ 1!
        obtain ⟨j, hj⟩ := hSc_ne
        obtain ⟨hjSc, hj_nov, hj_noc⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjr_out, hc₀_rj⟩ := (Finset.mem_filter.mp hjSc).2
        obtain ⟨uj, Lj, hLj_p, hLj_len, huj, hLj_s⟩ :=
          hex_pref_leg c₀ hc₀S j hjr_out hc₀_rj hj_noc
        refine hclose_len1 (idxA j) c₀ uj Lj.reverse hc₀S hv_ne_c₀.symm
          ((hidxA_eq j).symm ▸ huj.symm) hLj_p.reverse (by rw [Walk.length_reverse]; exact hLj_len)
          (fun z hz ↦ (hLj_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
          (fun z hz hzS ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hz
            rcases (hLj_s z hz).2 with rfl | hzP
            · rfl
            · rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl
              · exact (hj_noc hzP).elim
              · exact (hj_nov hzP).elim)
          (fun j' hj' hjne z hz hzP' ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hz
            rcases (hLj_s z hz).2 with hzEq | hzP
            · exact hJ_noS j' hj' z hzP' (hzEq ▸ hc₀S)
            · exact List.disjoint_left.mp (hP_disj (fun h ↦ hjne (congrArg idxA h)))
                (Walk.support_takeUntil_subset_support _ _ hzP')
                (Walk.support_takeUntil_subset_support _ _ hzP))
      · -- `Sc_clean = ∅`, so `Sc.card ≤ 2` and `Nc.card ≥ q - 2 ≥ 2`.
        have hSc_le2 : Sc.card ≤ 2 := by
          let Sc_v := Sc.filter fun j ↦ v ∈ ((P j).takeUntil (r j) (hr_supp j)).support
          let Sc_c := Sc.filter fun j ↦ c₀ ∈ ((P j).takeUntil (r j) (hr_supp j)).support
          have hv1 : Sc_v.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
            by_contra hne
            exact List.disjoint_left.mp (hP_disj hne)
              (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj1).2)
              (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj2).2)
          have hc1 : Sc_c.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
            by_contra hne
            exact List.disjoint_left.mp (hP_disj hne)
              (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj1).2)
              (Walk.support_takeUntil_subset_support _ _ (Finset.mem_filter.mp hj2).2)
          have hsub : Sc ⊆ Sc_v ∪ Sc_c := fun j hj ↦ by
            by_contra hnot
            rw [Finset.mem_union, not_or] at hnot
            have hnv : v ∉ ((P j).takeUntil (r j) (hr_supp j)).support := fun h ↦
              hnot.1 (Finset.mem_filter.mpr ⟨hj, h⟩)
            have hnc : c₀ ∉ ((P j).takeUntil (r j) (hr_supp j)).support := fun h ↦
              hnot.2 (Finset.mem_filter.mpr ⟨hj, h⟩)
            exact hSc_ne ⟨j, Finset.mem_filter.mpr ⟨hj, hnv, hnc⟩⟩
          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
        by_cases hNc_out : ∃ p ∈ Nc, p ∉ Nv
        · obtain ⟨p, hpNc, hp_notNv⟩ := hNc_out
          have hcp : B.Adj c₀ (dv D hD p) := (Finset.mem_filter.mp hpNc).2
          exact hclose_nodrop p c₀ c₀ .nil hc₀S hv_ne_c₀.symm hcp.symm Walk.IsPath.nil
            (fun z hz ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hS_disj_D c₀ hc₀S)
            (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
            (fun j hj _ z hz hzP ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact hJ_noS j hj c₀ (hz ▸ hzP) hc₀S)
            (Or.inl hp_notNv)
        · -- `Nc ⊆ Nv`, `Nc.card ≥ q - 2 ≥ 2`, pairwise `dist ≥ 3` → `q = 4, t = 6, Nc.card = 2`.
          push Not at hNc_out
          have hNc_ne : Nc.Nonempty := Finset.card_pos.mp (by omega)
          have hNc_HH : ∀ h1 ∈ Nc, ∀ h2 ∈ Nc, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
            intro h1 hh1 h2 hh2 hne
            have h1c : B.Adj c₀ (dv D hD h1) := (Finset.mem_filter.mp hh1).2
            have h2v : B.Adj v (dv D hD h2) := by
              have := hNc_out h2 hh2; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have hb := hbridge_N_len h1 h2 c₀ c₀ .nil hc₀S hv_ne_c₀.symm hne.symm h2v h1c.symm
              Walk.IsPath.nil
              (fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz
                exact hz ▸ hS_disj_D c₀ hc₀S)
              (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
            omega
          have hpack := card_hit_mul_le_of_spacing hd_pos h2d4 Nc ∅ ∅ hNc_ne hNc_HH
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          have hq4 : q = 4 ∧ Nc.card = 2 ∧ Sc.card = 2 := by rw [hd1] at hpack; omega
          -- Since `Sc.card = 2` and `Sc_clean = ∅`, some `j1 ∈ Sc` has `v ∈ (pref j1).support`.
          have hex_jv : ∃ j1 ∈ Sc, v ∈ ((P j1).takeUntil (r j1) (hr_supp j1)).support := by
            by_contra hall; push Not at hall
            have hle1 : Sc.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
              have hc1 : c₀ ∈ ((P j1).takeUntil (r j1) (hr_supp j1)).support := by
                by_contra hnot
                exact hSc_ne ⟨j1, Finset.mem_filter.mpr ⟨hj1, hall j1 hj1, hnot⟩⟩
              have hc2 : c₀ ∈ ((P j2).takeUntil (r j2) (hr_supp j2)).support := by
                by_contra hnot
                exact hSc_ne ⟨j2, Finset.mem_filter.mpr ⟨hj2, hall j2 hj2, hnot⟩⟩
              by_contra hne
              exact List.disjoint_left.mp (hP_disj hne)
                (Walk.support_takeUntil_subset_support _ _ hc1)
                (Walk.support_takeUntil_subset_support _ _ hc2)
            omega
          obtain ⟨j1, hj1Sc, hj1_v⟩ := hex_jv
          by_cases hj1Sv : j1 ∈ Sv
          · -- `j1 ∈ Sc ∩ Sv`: `c₀ — r j1 — v` gives `dist ≥ 4` between the two points of `Nc`!
            obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < Nc.card)
            have h1c : B.Adj c₀ (dv D hD p1) := (Finset.mem_filter.mp hp1).2
            have h2v : B.Adj v (dv D hD p2) := by
              have := hNc_out p2 hp2; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
            have hcr : B.Adj c₀ (r j1) := (Finset.mem_filter.mp hj1Sc).2.2
            have hvr : B.Adj v (r j1) := by
              rw [hSv_def] at hj1Sv; exact (Finset.mem_filter.mp hj1Sv).2.2
            have hr_notD : r j1 ∉ D.support := hRout_disj_D (r j1) (Finset.mem_filter.mp hj1Sc).2.1
            let L : B.Walk c₀ v := Walk.cons hcr (Walk.cons hvr.symm .nil)
            have hL_p : L.IsPath := Walk.IsPath.cons
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvr.ne']))
              (by simp [hcr.ne, hv_ne_c₀.symm])
            have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
              simp only [L, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with hzEq | hzEq | hzEq
              · exact hzEq ▸ hS_disj_D c₀ hc₀S
              · exact hzEq ▸ hr_notD
              · exact hzEq ▸ hS_disj_D v hvS
            have hg1 := dv_forward_gap_ge hD hDmax hp12 h1c.symm h2v L hL_p hL_out
            have hg2 := dv_forward_gap_ge hD hDmax hp12.symm h2v.symm h1c L.reverse hL_p.reverse
              (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
            have hsum : (p2 - p1).val + (p1 - p2).val = D.length := by
              have hne0 : p2 - p1 ≠ 0 := sub_ne_zero.mpr hp12.symm
              have hneg : p1 - p2 = -(p2 - p1) := by ring
              have hlt := ZMod.val_lt (p2 - p1)
              have hpos : 0 < (p2 - p1).val := Nat.pos_of_ne_zero fun h ↦ by
                have h0' := ZMod.natCast_zmod_val (p2 - p1)
                rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
              rw [hneg, ZMod.neg_val]; simp [hne0]; omega
            simp only [L, Walk.length_cons, Walk.length_nil, Walk.length_reverse] at hg1 hg2
            omega
          · -- `j1 ∉ Sv`: since `P` are disjoint, NO `j ∈ Sv` has `v ∈ pref j`, so `Sv = J`!
            have hSv_sub_J : Sv ⊆ J := fun j hj ↦ hJ_eq_Iv j hj fun hvj ↦ by
              have hjne : j ≠ j1 := fun hEq ↦ hj1Sv (hEq ▸ hj)
              exact List.disjoint_left.mp (hP_disj hjne)
                (Walk.support_takeUntil_subset_support _ _ hvj)
                (Walk.support_takeUntil_subset_support _ _ hj1_v)
            have hSv_eq_J : Sv.card = J.card :=
              le_antisymm (Finset.card_le_card hSv_sub_J) (Finset.card_le_card hJ_sub_Sv)
            -- Now `h0_ex` gives `2 * (N' + J') + 4 ≤ 6` while `Nv + J ≥ 4`, `N' + J' ≥ 2`!
            let N' : Finset (ZMod D.length) := Nv.erase h0_ex
            let J' : Finset (Fin k) := J.filter fun j ↦ idxA j ≠ h0_ex
            let Z' : Finset (ZMod D.length) := J'.image idxA
            have hZ'_card : Z'.card = J'.card := Finset.card_image_of_injective J' hidxA_inj
            have hNv_le : Nv.card ≤ N'.card + 1 := by
              dsimp only [N']
              by_cases hm : h0_ex ∈ Nv
              · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0_ex, hm⟩; omega
              · rw [Finset.erase_eq_of_notMem hm]; omega
            have hJ_le : J.card ≤ J'.card + 1 := by
              have hdiff : (J \ J').card ≤ 1 := Finset.card_le_one.mpr fun a1 ha1 a2 ha2 ↦ by
                have h1 : idxA a1 = h0_ex := by
                  by_contra hne
                  exact (Finset.mem_sdiff.mp ha1).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha1).1, hne⟩)
                have h2 : idxA a2 = h0_ex := by
                  by_contra hne
                  exact (Finset.mem_sdiff.mp ha2).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha2).1, hne⟩)
                exact hidxA_inj (h1.trans h2.symm)
              have : (J \ J').card + J'.card = J.card :=
                Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J)
              omega
            obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ :=
              h6_spacing N' J' (Finset.erase_subset _ _) (Finset.filter_subset _ _)
            have hbound := card_add_card_add_hit_le_sub_two_mul hd_pos h2d4 {h0_ex} N' Z'
              (Finset.singleton_nonempty h0_ex)
              (fun h1 hh1 h2 hh2 hne ↦ by
                rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
              (fun h hh p hp ↦ by
                rw [Finset.mem_singleton] at hh; subst h
                have hpv : B.Adj v (dv D hD p) := by
                  have hp' := Finset.mem_of_mem_erase hp
                  rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
                have hb := hbridge_N_len h0_ex p s_ex u_ex K_ex hs_ex_S hs_ex_v
                  (Finset.mem_erase.mp hp).1 hpv hh0_ex hK_ex_p hK_ex_out hK_ex_mS
                omega)
              (fun h hh q' hq' ↦ by
                rw [Finset.mem_singleton] at hh; subst h
                rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
                obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
                have hb := hbridge_J_len h0_ex s_ex u_ex K_ex j hs_ex_S hs_ex_v hjJ hjne
                  hh0_ex hK_ex_p hK_ex_out hK_ex_mS (hK_ex_dJ j hjJ)
                omega)
              hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
            rw [Finset.card_singleton, hZ'_card] at hbound; omega
    · -- `2 ≤ d` and `S = Q₀`, so `B[S]` is `2`-connected with `∀ s ∈ S, d ≤ deg_S(s)`.
      have hd2 : 2 ≤ d := by omega
      have hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2 := by
        rcases hS_type with h2 | h2conn
        · exfalso
          have hlt := (B.induce (S : Set V)).degree_lt_card_verts ⟨v, hvS⟩
          rw [hS_deg_eq ⟨v, hvS⟩] at hlt
          have hcs : Fintype.card (S : Set V) = S.card := by simp
          rw [hcs, h2] at hlt; dsimp only at hlt; omega
        · exact h2conn
      by_cases hex_eqd : ∃ s ∈ S, s ≠ v ∧ (B.neighborFinset s ∩ S).card = d
      · obtain ⟨s, hsS, hs_ne_v, hs_deg_d⟩ := hex_eqd
        let Ns : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)
        let Ss : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)
        have hs_tot : q + 1 ≤ d + Ns.card + Ss.card := by
          have := hS_deg_tot hS_all s hsS; dsimp only [Ns, Ss] at *; omega
        by_cases hNs_out : ∃ p ∈ Ns, p ∉ Nv
        · obtain ⟨p, hpNs, hp_notNv⟩ := hNs_out
          have hsp : B.Adj s (dv D hD p) := (Finset.mem_filter.mp hpNs).2
          exact hclose_nodrop p s s .nil hsS hs_ne_v hsp.symm Walk.IsPath.nil
            (fun z hz ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hS_disj_D s hsS)
            (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
            (fun j hj _ z hz hzP ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact hJ_noS j hj s (hz ▸ hzP) hsS)
            (Or.inl hp_notNv)
        · push Not at hNs_out
          by_cases hSs_clean : ∃ j ∈ Ss,
              ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S
          · obtain ⟨j, hjSs, hj_noS⟩ := hSs_clean
            obtain ⟨hjr_out, hs_rj⟩ := (Finset.mem_filter.mp hjSs).2
            obtain ⟨uj, Lj, hLj_p, hLj_len, huj, hLj_s⟩ :=
              hex_pref_leg s hsS j hjr_out hs_rj (fun h ↦ hj_noS s h hsS)
            refine hclose_len1 (idxA j) s uj Lj.reverse hsS hs_ne_v
              ((hidxA_eq j).symm ▸ huj.symm) hLj_p.reverse
              (by rw [Walk.length_reverse]; exact hLj_len)
              (fun z hz ↦ (hLj_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
              (fun z hz hzS ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz
                rcases (hLj_s z hz).2 with rfl | hzP
                · rfl
                · exact (hj_noS z hzP hzS).elim)
              (fun j' hj' hjne z hz hzP' ↦ by
                rw [Walk.support_reverse, List.mem_reverse] at hz
                rcases (hLj_s z hz).2 with hzEq | hzP
                · exact hJ_noS j' hj' z hzP' (hzEq ▸ hsS)
                · exact List.disjoint_left.mp (hP_disj (fun h ↦ hjne (congrArg idxA h)))
                    (Walk.support_takeUntil_subset_support _ _ hzP')
                    (Walk.support_takeUntil_subset_support _ _ hzP))
          · push Not at hSs_clean
            by_cases hSs_hit : ∃ j ∈ Ss,
                v ∉ ((P j).takeUntil (r j) (hr_supp j)).support
            · obtain ⟨j, hjSs, hj_nov⟩ := hSs_hit
              obtain ⟨z0, hz0P, hz0S⟩ := hSs_clean j hjSs
              let prefj := (P j).takeUntil (r j) (hr_supp j)
              obtain ⟨s_j, hsj_supp, hsj_S, hsj_first⟩ :=
                exists_first_mem_walk prefj (fun z ↦ z ∈ S) ⟨z0, hz0P, hz0S⟩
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
              have hj_notJ : j ∉ J := fun hjJ ↦ hJ_noS j hjJ z0 hz0P hz0S
              refine hclose_nodrop (idxA j) s_j uj Kj hsj_S hsj_ne_v
                ((hidxA_eq j).symm ▸ hauj) hKj_p
                (fun z hz hzD ↦ (hKj_in z hz).2 (hP_meet_D j z
                  (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                    (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hz).1)) hzD))
                (fun z hz hzS ↦ hsj_first z (hKj_in z hz).1 hzS)
                (fun j' hj' hjne z hz hzP' ↦ List.disjoint_left.mp
                  (hP_disj (fun h ↦ hjne (congrArg idxA h)))
                  (Walk.support_takeUntil_subset_support _ _ hzP')
                  (Walk.support_takeUntil_subset_support (P j) (hr_supp j)
                    (Walk.support_takeUntil_subset_support prefj hsj_supp (hKj_in z hz).1)))
                (Or.inr fun hm ↦ by
                  rcases Finset.mem_image.mp hm with ⟨j', hj'J, hjEq⟩
                  exact hj_notJ ((hidxA_inj hjEq) ▸ hj'J))
            · -- Every `j ∈ Ss` has `v ∈ pref j`, so `Ss.card ≤ 1` and `Ns.card ≥ q - d ≥ 3`!
              push Not at hSs_hit
              have hSs_le1 : Ss.card ≤ 1 := Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by
                by_contra hne
                exact List.disjoint_left.mp (hP_disj hne)
                  (Walk.support_takeUntil_subset_support _ _ (hSs_hit j1 hj1))
                  (Walk.support_takeUntil_subset_support _ _ (hSs_hit j2 hj2))
              have hNs_ge : q - d ≤ Ns.card := by omega
              have hNs_ne : Ns.Nonempty := Finset.card_pos.mp (by omega)
              have hNs_HH : ∀ h1 ∈ Ns, ∀ h2 ∈ Ns, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
                intro h1 hh1 h2 hh2 hne
                have h1s : B.Adj s (dv D hD h1) := (Finset.mem_filter.mp hh1).2
                have h2v : B.Adj v (dv D hD h2) := by
                  have := hNs_out h2 hh2; rw [hNv_def] at this; exact (Finset.mem_filter.mp this).2
                have hb := hbridge_N_len h1 h2 s s .nil hsS hs_ne_v hne.symm h2v h1s.symm
                  Walk.IsPath.nil
                  (fun z hz ↦ by
                    simp only [Walk.support_nil, List.mem_singleton] at hz
                    exact hz ▸ hS_disj_D s hsS)
                  (fun z hz _ ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz)
                omega
              have hpack := card_hit_mul_le_of_spacing hd_pos h2d4 Ns ∅ ∅ hNs_ne hNs_HH
                (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              have hmul_ge : (q - d) * (d + 2) ≤ Ns.card * (d + 2) := Nat.mul_le_mul_right _ hNs_ge
              have hqd3 : 3 ≤ q - d := by omega
              have hquad : 2 * q - 1 ≤ (q - d) * (d + 2) := by
                have h1 : (q - d - 3) * (d - 2) + 4 * (q - d) + 3 * d =
                    (q - d) * (d + 2) + 6 := by zify [hqd3, hd2, show d ≤ q by omega]; ring
                have : 0 ≤ (q - d - 3) * (d - 2) := Nat.zero_le _
                omega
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
        -- Use `h0_ex` with the upgraded `d + 1` paths in `S`!
        let N' : Finset (ZMod D.length) := Nv.erase h0_ex
        let J' : Finset (Fin k) := J.filter fun j ↦ idxA j ≠ h0_ex
        let Z' : Finset (ZMod D.length) := J'.image idxA
        have hZ'_card : Z'.card = J'.card := Finset.card_image_of_injective J' hidxA_inj
        have hNv_le : Nv.card ≤ N'.card + 1 := by
          dsimp only [N']
          by_cases hm : h0_ex ∈ Nv
          · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0_ex, hm⟩; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        have hJ_le : J.card ≤ J'.card + 1 := by
          have hdiff : (J \ J').card ≤ 1 := Finset.card_le_one.mpr fun a1 ha1 a2 ha2 ↦ by
            have h1 : idxA a1 = h0_ex := by
              by_contra hne
              exact (Finset.mem_sdiff.mp ha1).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha1).1, hne⟩)
            have h2 : idxA a2 = h0_ex := by
              by_contra hne
              exact (Finset.mem_sdiff.mp ha2).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha2).1, hne⟩)
            exact hidxA_inj (h1.trans h2.symm)
          have : (J \ J').card + J'.card = J.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J)
          omega
        have hgapN1 : ∀ p ∈ N', d + 3 ≤ (p - h0_ex).val ∧ d + 3 ≤ (h0_ex - p).val := by
          intro p hp
          have hpne : p ≠ h0_ex := (Finset.mem_erase.mp hp).1
          have hpv : B.Adj v (dv D hD p) := by
            have hp' := Finset.mem_of_mem_erase hp
            rw [hNv_def] at hp'; exact (Finset.mem_filter.mp hp').2
          obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path1 s_ex hs_ex_S v hvS hs_ex_v
          let L : B.Walk u_ex v := K_ex.append Qp
          have hL_p : L.IsPath := walk_append_isPath hK_ex_p hQp_p fun z hzk hzq ↦
            hK_ex_mS z hzk (hQp_S z hzq)
          have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
            rw [Walk.support_append, List.mem_append] at hz
            rcases hz with hzk | hzq
            · exact hK_ex_out z hzk
            · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq))
          have h1 := dv_forward_gap_ge hD hDmax hpne.symm hh0_ex hpv L hL_p hL_out
          have h2' := dv_forward_gap_ge hD hDmax hpne hpv.symm hh0_ex.symm L.reverse hL_p.reverse
            (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
          rw [Walk.length_append] at h1; rw [Walk.length_reverse, Walk.length_append] at h2'; omega
        have hgapJ1 : ∀ q' ∈ Z', d + 4 ≤ (q' - h0_ex).val ∧ d + 4 ≤ (h0_ex - q').val := by
          intro q' hq'
          rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
          obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
          have hjSv : j ∈ Sv := hJ_sub_Sv hjJ
          rw [hSv_def] at hjSv
          obtain ⟨hjr_out, hv_rj⟩ := (Finset.mem_filter.mp hjSv).2
          obtain ⟨uj, Lj, hLj_p, hLj_l, huj, hLj_s⟩ :=
            hex_pref_leg v hvS j hjr_out hv_rj (fun h ↦ hJ_noS j hjJ v h hvS)
          obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path1 s_ex hs_ex_S v hvS hs_ex_v
          let KQ : B.Walk u_ex v := K_ex.append Qp
          have hKQ_p : KQ.IsPath := walk_append_isPath hK_ex_p hQp_p fun z hzk hzq ↦
            hK_ex_mS z hzk (hQp_S z hzq)
          let L : B.Walk u_ex uj := KQ.append Lj
          have hL_p : L.IsPath := walk_append_isPath hKQ_p hLj_p fun z hzk hzl ↦ by
            rcases (hLj_s z hzl).2 with rfl | hzP
            · rfl
            · rw [Walk.support_append, List.mem_append] at hzk
              rcases hzk with hz1 | hz2
              · exact (hK_ex_dJ j hjJ z hz1 hzP).elim
              · exact (hJ_noS j hjJ z hzP (hQp_S z (List.mem_of_mem_tail hz2))).elim
          have hL_out : ∀ z ∈ L.support, z ∉ D.support := fun z hz ↦ by
            rw [Walk.support_append, List.mem_append] at hz
            rcases hz with hzk | hzl
            · rw [Walk.support_append, List.mem_append] at hzk
              rcases hzk with hz1 | hz2
              · exact hK_ex_out z hz1
              · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
            · exact (hLj_s z (List.mem_of_mem_tail hzl)).1
          have huj' : B.Adj uj (dv D hD (idxA j)) := by rw [hidxA_eq j]; exact huj
          have h1 := dv_forward_gap_ge hD hDmax hjne.symm hh0_ex huj' L hL_p hL_out
          have h2' := dv_forward_gap_ge hD hDmax hjne huj'.symm hh0_ex.symm L.reverse hL_p.reverse
            (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
          rw [Walk.length_append, Walk.length_append] at h1
          rw [Walk.length_reverse, Walk.length_append, Walk.length_append] at h2'; omega
        by_cases h2d6 : 2 * (d + 1) + 4 ≤ D.length
        · obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ :=
            h6_spacing N' J' (Finset.erase_subset _ _) (Finset.filter_subset _ _)
          have hbound := card_add_card_add_hit_le_sub_two_mul (d := d + 1) (by omega) h2d6
            {h0_ex} N' Z' (Finset.singleton_nonempty h0_ex)
            (fun h1 hh1 h2 hh2 hne ↦ by
              rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
            (fun h hh p hp ↦ by rw [Finset.mem_singleton] at hh; subst h; exact hgapN1 p hp)
            (fun h hh q' hq' ↦ by rw [Finset.mem_singleton] at hh; subst h; exact hgapJ1 q' hq')
            hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
          rw [Finset.card_singleton, hZ'_card] at hbound; omega
        · have hN'0 : N' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
            have hb := hgapN1 p hp
            have hsum : (p - h0_ex).val + (h0_ex - p).val = D.length := by
              have hne0 : p - h0_ex ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hp).1
              have hneg : h0_ex - p = -(p - h0_ex) := by ring
              have hlt := ZMod.val_lt (p - h0_ex)
              have hpos : 0 < (p - h0_ex).val := Nat.pos_of_ne_zero fun h ↦ by
                have h0' := ZMod.natCast_zmod_val (p - h0_ex)
                rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
              rw [hneg, ZMod.neg_val]; simp [hne0]; omega
            omega
          have hZ'0 : Z' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q' hq' ↦ by
            have hb := hgapJ1 q' hq'
            rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
            have hjne := (Finset.mem_filter.mp hj).2
            have hsum : (idxA j - h0_ex).val + (h0_ex - idxA j).val = D.length := by
              have hne0 : idxA j - h0_ex ≠ 0 := sub_ne_zero.mpr hjne
              have hneg : h0_ex - idxA j = -(idxA j - h0_ex) := by ring
              have hlt := ZMod.val_lt (idxA j - h0_ex)
              have hpos : 0 < (idxA j - h0_ex).val := Nat.pos_of_ne_zero fun h ↦ by
                have h0' := ZMod.natCast_zmod_val (idxA j - h0_ex)
                rw [h, Nat.cast_zero] at h0'; exact hne0 h0'.symm
              rw [hneg, ZMod.neg_val]; simp [hne0]; omega
            omega
          rw [hN'0, Finset.card_empty] at hNv_le
          rw [hZ'0, Finset.card_empty] at hZ'_card; omega
  · -- `∃ y₀ ∈ Q₀ \ S` adjacent to `dv D hD p_ext`: `exists_ext_hit_of_proper_D_nbr` gives `≥ 1`!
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
    exact hclose_len1 h_ext c₀ u0 K0 hc₀S hv_ne_c₀.symm hh_ext hK0_p hK0_len hK0_out hK0_mS
      fun j hj hjne z hz hzP ↦ by
        rcases hK0_dJ j hj hjne z hz with hnot | ⟨hzEq, _⟩
        · exact hnot hzP
        · exact hJ_noS j hj z hzP (hzEq ▸ hc₀S)

end PaperLib.SimpleGraph
