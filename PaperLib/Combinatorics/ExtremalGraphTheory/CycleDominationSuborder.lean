module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationHeavy
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap

/-!
# Threshold Cycle-Suborder and Branch-Gluing Lower Bound

This module handles the sparse-heavy regime (`Y ∩ Y⁺ = ∅`) of Nikoghosyan (2009) Theorem 2:

1. `exists_cycle_suborder_of_no_adj_heavy`: given a cycle `D` of length `t ≥ q + 2` in a finite
   simple graph `B` and pairwise disjoint Menger paths `P i : a i → b i` (`a i ∈ W_D`,
   `b i ∈ U_out`) meeting `D` only at `a i`, if no two cyclically consecutive vertices of `D` lie
   outside `M = U_D ∪ {a i}`, then `B` admits a `(q + 1)`-cycle-suborder on vertices of degree
   `≤ q`.
2. `mul_le_length_of_branch_cycle_suborder`: gluing external branch paths `T v : v → τ v` from a
   maximal `2`-connected block `VB ⊆ G - c` onto a `(q + 1)`-cycle-suborder yields
   `lam * (q + 2) ≤ c.length` via `CycleGap.cycle_order_ge_of_cycle_suborder`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*}

private lemma mem_support_map_induce_sub {G : SimpleGraph V} {s : Set V}
    {u v : s} {p : (G.induce s).Walk u v} {z : V}
    (hz : z ∈ (p.map (Embedding.induce s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.1 = z := by
  have h : (p.map (Embedding.induce s).toHom).support =
      p.support.map (Embedding.induce s).toHom := Walk.support_map _ p
  rw [h, List.mem_map] at hz
  exact hz

private lemma walk_append_isPath_sub {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun z hzp w hwq hzw ↦ ?_⟩
  subst hzw
  have hzb : z = b := hmeet z hzp (List.mem_of_mem_tail hwq)
  have hq_eq : q.support = b :: q.support.tail := by
    have h := (List.cons_head_tail (Walk.support_ne_nil q)).symm
    rwa [Walk.head_support] at h
  have hnd := hq.support_nodup; rw [hq_eq, List.nodup_cons] at hnd
  exact hnd.1 (hzb ▸ hwq)

/-- Cyclic gap property for a sorted subset `M ⊆ ZMod t`: no strictly intermediate vertex between
cyclically consecutive elements of `M` lies in `M`. -/
private lemma zmod_sorted_gap_not_mem_sub {t : ℕ} [NeZero t] (M : Finset (ZMod t))
    (hm : 2 ≤ M.card)
    (i : Fin ((M.image fun p : ZMod t ↦ (⟨p.val, ZMod.val_lt p⟩ : Fin t)).sort (· ≤ ·)).length) :
    let Mfin : Finset (Fin t) := M.image fun p ↦ ⟨p.val, ZMod.val_lt p⟩
    let ms : List (Fin t) := Mfin.sort (· ≤ ·)
    let m := ms.length
    let idxM : Fin m → ZMod t := fun r ↦ ((ms[r.val]).val : ZMod t)
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by
      have hlen : m = M.card := by
        rw [show m = ms.length from rfl, Finset.length_sort]
        exact Finset.card_image_of_injective M fun _ _ h ↦
          ZMod.val_injective t (congrArg Fin.val h)
      omega)⟩
    ∀ s : ℕ, 0 < s → s < (idxM j - idxM i).val → idxM i + (s : ZMod t) ∉ M := by
  intro Mfin ms m idxM j s hs_pos hs_lt hmemM
  have hMfin_card : Mfin.card = M.card :=
    Finset.card_image_of_injective M fun _ _ h ↦ ZMod.val_injective t (congrArg Fin.val h)
  have hms_len : m = M.card := by rw [show m = ms.length from rfl, Finset.length_sort, hMfin_card]
  have hms_sorted : ms.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Mfin (· ≤ ·)).and (Finset.sort_nodup Mfin (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hms_mem : ∀ x : Fin t, x ∈ ms ↔ x ∈ Mfin := fun _ ↦ Finset.mem_sort _
  have hidxM_val : ∀ r : Fin m, (idxM r).val = (ms[r.val]).val := fun r ↦
    ZMod.val_natCast_of_lt (ms[r.val]).isLt
  have hidxM_strict : StrictMono (fun r : Fin m ↦ (ms[r.val]).val) := fun a b hab ↦
    List.pairwise_iff_getElem.mp hms_sorted a.val b.val a.isLt b.isLt hab
  set d1 := (idxM j - idxM i).val
  have hd1_lt : d1 < t := ZMod.val_lt _
  let xfin : Fin t := ⟨(idxM i + (s : ZMod t)).val, ZMod.val_lt _⟩
  have hxfin_mem : xfin ∈ ms := (hms_mem _).mpr (Finset.mem_image.mpr ⟨_, hmemM, rfl⟩)
  obtain ⟨rIdx, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hxfin_mem
  let rF : Fin m := ⟨rIdx, hr_lt⟩
  have hr_val : (ms[rF.val]).val = (idxM i + (s : ZMod t)).val := congrArg Fin.val hr_eq
  have hi_lt := (ms[i.val]).isLt
  have hj_lt := (ms[j.val]).isLt
  have hr_ltD := (ms[rF.val]).isLt
  have hval_add : (idxM i + (s : ZMod t)).val = ((ms[i.val]).val + s) % t := by
    rw [ZMod.val_add, hidxM_val i, ZMod.val_natCast, Nat.add_mod_mod]
  by_cases hlast : i.val + 1 = m
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp [j]; rw [hlast, Nat.mod_self])
    have h0_lt_i : (ms[0]'(by omega)).val < (ms[i.val]).val :=
      hidxM_strict (a := ⟨0, by omega⟩) (b := i) (by change 0 < i.val; omega)
    have hj_val : (ms[j.val]).val = (ms[0]'(by omega)).val := by rw [hj0]
    have hd1_eq : d1 = (ms[0]'(by omega)).val + t - (ms[i.val]).val := by
      have h1 : (idxM i + (d1 : ZMod t)).val = (idxM j).val := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      rw [ZMod.val_add, hidxM_val i, hidxM_val j, ZMod.val_natCast_of_lt hd1_lt, hj_val] at h1
      by_cases hsum : (ms[i.val]).val + d1 < t
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h' : (ms[i.val]).val + d1 = ((ms[i.val]).val + d1 - t) + t := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hr_ge0 : (ms[0]'(by omega)).val ≤ (ms[rF.val]).val :=
      hidxM_strict.monotone (a := ⟨0, by omega⟩) (b := rF) (by change 0 ≤ rF.val; omega)
    have hr_lei : (ms[rF.val]).val ≤ (ms[i.val]).val :=
      hidxM_strict.monotone (a := rF) (b := i) (by change rF.val ≤ i.val; omega)
    rw [hval_add] at hr_val
    by_cases hwrap : (ms[i.val]).val + s < t
    · rw [Nat.mod_eq_of_lt hwrap] at hr_val; omega
    · have h' : (ms[i.val]).val + s = ((ms[i.val]).val + s - t) + t := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr_val; omega
  · have hi_lt_m : i.val < m := i.isLt
    have hj_eq : j = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp [j]; exact Nat.mod_eq_of_lt (by omega))
    have hi_lt_j : (ms[i.val]).val < (ms[j.val]).val :=
      hidxM_strict (a := i) (b := j) (by rw [hj_eq]; change i.val < i.val + 1; omega)
    have hd1_eq : d1 = (ms[j.val]).val - (ms[i.val]).val := by
      have h1 : (idxM i + (d1 : ZMod t)).val = (idxM j).val := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      rw [ZMod.val_add, hidxM_val i, hidxM_val j, ZMod.val_natCast_of_lt hd1_lt] at h1
      by_cases hsum : (ms[i.val]).val + d1 < t
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h' : (ms[i.val]).val + d1 = ((ms[i.val]).val + d1 - t) + t := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [hval_add, Nat.mod_eq_of_lt (by omega)] at hr_val
    by_cases hle : rF.val ≤ i.val
    · have := hidxM_strict.monotone (a := rF) (b := i) hle; omega
    · have hge : j.val ≤ rF.val := by rw [hj_eq]; change i.val + 1 ≤ rF.val; omega
      have := hidxM_strict.monotone (a := j) (b := rF) hge; omega

/-- **Sparse-heavy `(q + 1)`-cycle-suborder**: given a simple cycle `D` of length `t ≥ q + 2`
(`q ≥ 2`) in a finite simple graph `B` and `k` pairwise disjoint simple paths `P i : a i → b i`
from `W_D = {v ∈ D | deg_B(v) > q}` to `U_out = {v ∉ D | deg_B(v) ≤ q}` meeting `D` only at `a i`,
if no two cyclically consecutive vertices of `D` lie outside `M = U_D ∪ {a i}`, then `B` admits a
`(q + 1)`-cycle-suborder on `m` vertices of degree `≤ q` (`2 ≤ m`, `q + 2 ≤ 2 * m`). -/
theorem exists_cycle_suborder_of_no_adj_heavy {B : SimpleGraph V}
    [Fintype V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    {q : ℕ} (hq : 2 ≤ q) (hqt : q + 2 ≤ D.length)
    {k : ℕ} (a b : Fin k → V) (P : ∀ i : Fin k, B.Walk (a i) (b i))
    (hb_deg : ∀ i : Fin k, B.degree (b i) ≤ q)
    (hP_path : ∀ i : Fin k, (P i).IsPath)
    (hP_meet_D : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support → z = a i)
    (hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support)
    (hno_adj : ∀ p : ZMod D.length,
      (B.degree (dv D hD p) ≤ q ∨ ∃ i : Fin k, a i = dv D hD p) ∨
      (B.degree (dv D hD (p + 1)) ≤ q ∨ ∃ i : Fin k, a i = dv D hD (p + 1))) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (φ : Fin m ↪ V) (p : Fin m → Fin m → ℕ),
      q + 2 ≤ 2 * m ∧
      (∀ i : Fin m, B.degree (φ i) ≤ q) ∧
      (∀ i : Fin m, q ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i j : Fin m, i ≠ j → (q + 1) - 3 ≤ 2 * p i j) ∧
      (∀ i j : Fin m, ∃ Q : B.Walk (φ i) (φ j), Q.IsPath ∧ p i j ≤ Q.length) := by
  classical
  have : NeZero D.length := ⟨by omega⟩
  let M : Finset (ZMod D.length) := Finset.univ.filter fun p ↦
    B.degree (dv D hD p) ≤ q ∨ ∃ i : Fin k, a i = dv D hD p
  let Y : Finset (ZMod D.length) := Finset.univ \ M
  have hY_no_adj : ∀ p ∈ Y, p + 1 ∉ Y := fun p hp hp1 ↦ by
    have h1 : p ∉ M := (Finset.mem_sdiff.mp hp).2
    have h2 : p + 1 ∉ M := (Finset.mem_sdiff.mp hp1).2
    rcases hno_adj p with hm | hm1
    · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
  have hY_le_M : Y.card ≤ M.card := by
    have hsub : Y.image (· + 1) ⊆ M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      by_contra hnotM
      exact hY_no_adj p hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩)
    have hcard_img : (Y.image (· + 1)).card = Y.card :=
      Finset.card_image_of_injective Y (add_left_injective 1)
    exact hcard_img ▸ Finset.card_le_card hsub
  have hYM_sum : Y.card + M.card = D.length := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    simpa [Y, ZMod.card] using h1
  have h2M : D.length ≤ 2 * M.card := by omega
  have hM_ge2 : 2 ≤ M.card := by omega
  let Mfin : Finset (Fin D.length) := M.image fun p ↦ ⟨p.val, ZMod.val_lt p⟩
  have hMfin_card : Mfin.card = M.card :=
    Finset.card_image_of_injective M fun _ _ h ↦ ZMod.val_injective D.length (congrArg Fin.val h)
  let ms : List (Fin D.length) := Mfin.sort (· ≤ ·)
  let m := ms.length
  have hm_eq : m = M.card := by rw [show m = ms.length from rfl, Finset.length_sort, hMfin_card]
  have hm2 : 2 ≤ m := by omega
  have h2m : q + 2 ≤ 2 * m := by omega
  let idxM : Fin m → ZMod D.length := fun r ↦ ((ms[r.val]).val : ZMod D.length)
  have hms_sorted : ms.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Mfin (· ≤ ·)).and (Finset.sort_nodup Mfin (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hms_mem : ∀ x : Fin D.length, x ∈ ms ↔ x ∈ Mfin := fun _ ↦ Finset.mem_sort _
  have hidxM_mem : ∀ r : Fin m, idxM r ∈ M := fun r ↦ by
    have hm := (hms_mem (ms[r.val])).mp (List.getElem_mem r.isLt)
    rcases Finset.mem_image.mp hm with ⟨p, hpM, hpeq⟩
    have hval : (ms[r.val]).val = p.val := congrArg Fin.val hpeq.symm
    have : idxM r = p := by
      dsimp only [idxM]; rw [hval, ZMod.natCast_zmod_val]
    exact this ▸ hpM
  have hidxM_inj : Function.Injective idxM := by
    intro r1 r2 hEq
    have hv1 : (idxM r1).val = (ms[r1.val]).val := ZMod.val_natCast_of_lt (ms[r1.val]).isLt
    have hv2 : (idxM r2).val = (ms[r2.val]).val := ZMod.val_natCast_of_lt (ms[r2.val]).isLt
    have hveq : (ms[r1.val]).val = (ms[r2.val]).val :=
      hv1.symm.trans ((congrArg ZMod.val hEq).trans hv2)
    have hstrict : StrictMono (fun r : Fin m ↦ (ms[r.val]).val) := fun a b hab ↦
      List.pairwise_iff_getElem.mp hms_sorted a.val b.val a.isLt b.isLt hab
    exact hstrict.injective hveq
  -- Map each `r : Fin m` to `φ_fn r` (either `dv (idxM r)` if degree ≤ q, or `b j` if `a j = dv`).
  let φ_fn : Fin m → V := fun r ↦
    if h : B.degree (dv D hD (idxM r)) ≤ q then dv D hD (idxM r)
    else b ((Finset.mem_filter.mp (hidxM_mem r)).2.resolve_left h).choose
  have hφ_deg : ∀ r : Fin m, B.degree (φ_fn r) ≤ q := fun r ↦ by
    rw [← card_neighborFinset_eq_degree]
    by_cases h : B.degree (dv D hD (idxM r)) ≤ q
    · have hEq : φ_fn r = dv D hD (idxM r) := dite_eq_left h
      rw [hEq, card_neighborFinset_eq_degree]; exact h
    · have hEq : φ_fn r = b ((Finset.mem_filter.mp (hidxM_mem r)).2.resolve_left h).choose :=
        dite_eq_right h
      rw [hEq, card_neighborFinset_eq_degree]; exact hb_deg _
  -- Define explicit legs `leg r` directly for clean disjointness!
  let leg : ∀ r : Fin m, B.Walk (dv D hD (idxM r)) (φ_fn r) := fun r ↦
    if h : B.degree (dv D hD (idxM r)) ≤ q then
      Walk.nil.copy rfl (by dsimp only [φ_fn]; rw [dite_eq_left h])
    else
      (P ((Finset.mem_filter.mp (hidxM_mem r)).2.resolve_left h).choose).copy
        ((Finset.mem_filter.mp (hidxM_mem r)).2.resolve_left h).choose_spec
        (by dsimp only [φ_fn]; rw [dite_eq_right h])
  have hleg_path : ∀ r : Fin m, (leg r).IsPath := fun r ↦ by
    dsimp only [leg]
    split_ifs with h
    · rw [Walk.isPath_def, Walk.support_copy]; exact Walk.IsPath.nil.support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]; exact (hP_path _).support_nodup
  have hleg_meet_D : ∀ (r : Fin m) (z : V), z ∈ (leg r).support → z ∈ D.support →
      z = dv D hD (idxM r) := fun r z hz hzD ↦ by
    dsimp only [leg] at hz
    split_ifs at hz with h
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz; exact hz
    · rw [Walk.support_copy] at hz
      exact (hP_meet_D _ z hz hzD).trans
        ((Finset.mem_filter.mp (hidxM_mem r)).2.resolve_left h).choose_spec
  have hleg_disj : Pairwise fun r1 r2 : Fin m ↦ (leg r1).support.Disjoint (leg r2).support := by
    intro r1 r2 hne
    rw [List.disjoint_left]
    intro z hz1 hz2
    dsimp only [leg] at hz1 hz2
    split_ifs at hz1 with h1 <;> split_ifs at hz2 with h2
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1 hz2
      exact hne (hidxM_inj (dv_injective hD (hz1.symm.trans hz2)))
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1
      rw [Walk.support_copy] at hz2
      have hza := hP_meet_D _ z hz2 (hz1 ▸ dv_mem_support hD _)
      have hEq : dv D hD (idxM r1) = dv D hD (idxM r2) :=
        hz1.symm.trans (hza.trans
          ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose_spec)
      exact hne (hidxM_inj (dv_injective hD hEq))
    · rw [Walk.support_copy] at hz1
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz2
      have hza := hP_meet_D _ z hz1 (hz2 ▸ dv_mem_support hD _)
      have hEq : dv D hD (idxM r1) = dv D hD (idxM r2) :=
        ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose_spec.symm.trans
          (hza.symm.trans hz2)
      exact hne (hidxM_inj (dv_injective hD hEq))
    · rw [Walk.support_copy] at hz1 hz2
      let j1 := ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose
      let j2 := ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose
      have hjne : j1 ≠ j2 := fun hEq ↦ by
        have h1s := ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose_spec
        have h2s := ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose_spec
        exact hne (hidxM_inj (dv_injective hD (h1s.symm.trans ((congrArg a hEq).trans h2s))))
      exact List.disjoint_left.mp (hP_disj hjne) hz1 hz2
  have hφ_inj : Function.Injective φ_fn := fun r1 r2 hEq ↦ by
    by_contra hne
    have hmem2 : φ_fn r1 ∈ (leg r2).support := by rw [hEq]; exact (leg r2).end_mem_support
    exact List.disjoint_left.mp (hleg_disj hne) (leg r1).end_mem_support hmem2
  let φ : Fin m ↪ V := ⟨φ_fn, hφ_inj⟩
  -- For any `r1 ≠ r2`, glue `(leg r1).reverse ++ arc ++ (leg r2)` along the longer arc of `D`!
  let p : Fin m → Fin m → ℕ := fun r1 r2 ↦
    if r1 = r2 then 0
    else max (idxM r2 - idxM r1).val (idxM r1 - idxM r2).val
  -- Consecutive gap `≤ 2`, so complementary arc has length `≥ D.length - 2 ≥ q`!
  have hgap_le2 : ∀ r : Fin m,
      (idxM ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - idxM r).val ≤ 2 := by
    intro r
    by_contra hgt
    have hnot1 := zmod_sorted_gap_not_mem_sub M hM_ge2 r 1 (by omega)
      (by change 1 < (idxM ⟨(r.val + 1) % m, _⟩ - idxM r).val; omega)
    have hnot2 := zmod_sorted_gap_not_mem_sub M hM_ge2 r 2 (by omega)
      (by change 2 < (idxM ⟨(r.val + 1) % m, _⟩ - idxM r).val; omega)
    change idxM r + ((1 : ℕ) : ZMod D.length) ∉ M at hnot1
    change idxM r + ((2 : ℕ) : ZMod D.length) ∉ M at hnot2
    rw [Nat.cast_one] at hnot1
    have h2eq : idxM r + ((2 : ℕ) : ZMod D.length) = (idxM r + 1) + 1 := by push_cast; ring
    rw [h2eq] at hnot2
    exact hY_no_adj (idxM r + 1) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot1⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot2⟩)
  have hsub_sum : ∀ (x y : ZMod D.length), x ≠ y → (y - x).val + (x - y).val = D.length := by
    intro x y hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hpos : 0 < (y - x).val := Nat.pos_of_ne_zero fun h0 ↦ hne (by
      rw [← ZMod.natCast_zmod_val (y - x), h0]; simp)
    have hlt := ZMod.val_lt (y - x)
    have hneg : x - y = -(y - x) := by ring
    rw [hneg, ZMod.neg_val, ite_eq_right hne]
    omega
  refine ⟨m, hm2, φ, p, h2m, hφ_deg, ?_, ?_, ?_⟩
  · intro r
    let j : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hrj : r ≠ j := fun hEq ↦ by
      have hv : r.val = (r.val + 1) % m := congrArg Fin.val hEq
      by_cases hl : r.val + 1 < m
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : r.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    dsimp only [p]
    rw [ite_eq_right hrj]
    have hsum := hsub_sum (idxM r) (idxM j) (fun h ↦ hrj (hidxM_inj h))
    have hle2 := hgap_le2 r
    dsimp only [j] at hsum
    omega
  · intro r1 r2 hne
    dsimp only [p]
    rw [ite_eq_right hne]
    have hsum := hsub_sum (idxM r1) (idxM r2) (fun h ↦ hne (hidxM_inj h))
    omega
  · intro r1 r2
    by_cases hEq : r1 = r2
    · subst hEq
      exact ⟨.nil, Walk.IsPath.nil, by simp [p]⟩
    · dsimp only [p]
      rw [ite_eq_right hEq]
      have hbuild : ∀ (a1 a2 : Fin m), a1 ≠ a2 →
          ∃ Q : B.Walk (φ a1) (φ a2), Q.IsPath ∧ (idxM a2 - idxM a1).val ≤ Q.length := by
        intro a1 a2 ha12
        obtain ⟨arc, harc_p, harc_l, harc_s⟩ :=
          dv_arc_path hD (idxM a1) (idxM a2 - idxM a1).val (ZMod.val_lt _)
        have hend : idxM a1 + ((idxM a2 - idxM a1).val : ZMod D.length) = idxM a2 := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        let arc' : B.Walk (dv D hD (idxM a1)) (dv D hD (idxM a2)) :=
          arc.copy rfl (congrArg (dv D hD) hend)
        have harc'_p : arc'.IsPath := by
          rw [Walk.isPath_def]; change (arc.copy _ _).support.Nodup
          rw [Walk.support_copy]; exact harc_p.support_nodup
        have harc'_l : arc'.length = (idxM a2 - idxM a1).val := by
          change (arc.copy _ _).length = _; rw [Walk.length_copy, harc_l]
        have harc'_inD : ∀ z ∈ arc'.support, z ∈ D.support := fun z hz ↦ by
          change z ∈ (arc.copy _ _).support at hz
          rw [Walk.support_copy] at hz
          obtain ⟨s, _, rfl⟩ := harc_s z hz
          exact dv_mem_support hD _
        let Q1 : B.Walk (φ a1) (dv D hD (idxM a2)) := (leg a1).reverse.append arc'
        have hQ1_p : Q1.IsPath := walk_append_isPath_sub (hleg_path a1).reverse harc'_p
          fun z hz1 hz2 ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hz1
            exact hleg_meet_D a1 z hz1 (harc'_inD z hz2)
        let Q : B.Walk (φ a1) (φ a2) := Q1.append (leg a2)
        have hQ_p : Q.IsPath := walk_append_isPath_sub hQ1_p (hleg_path a2) fun z hz1 hz2 ↦ by
          rw [Walk.support_append, List.mem_append] at hz1
          rcases hz1 with hzl | hza
          · rw [Walk.support_reverse, List.mem_reverse] at hzl
            exact (List.disjoint_left.mp (hleg_disj ha12) hzl hz2).elim
          · exact hleg_meet_D a2 z hz2 (harc'_inD z (List.mem_of_mem_tail hza))
        refine ⟨Q, hQ_p, ?_⟩
        dsimp only [Q, Q1]
        rw [Walk.length_append, Walk.length_append, harc'_l]
        omega
      by_cases hle : (idxM r1 - idxM r2).val ≤ (idxM r2 - idxM r1).val
      · obtain ⟨Q, hQp, hQl⟩ := hbuild r1 r2 hEq
        exact ⟨Q, hQp, by omega⟩
      · obtain ⟨Q, hQp, hQl⟩ := hbuild r2 r1 (Ne.symm hEq)
        exact ⟨Q.reverse, hQp.reverse, by rw [Walk.length_reverse]; omega⟩

/-- **Large-`M` `(q + 1)`-cycle-suborder**: given a longest cycle `D` of length `t ≥ q + 2`
(`4 ≤ q`) in a finite simple graph `B` and a threshold-`q` Menger matching `(P, R)` with empty
reachable exterior (`Q = ∅`), if `q + 2 ≤ 2 * |M|` where `M = U_D ∪ {a i}`, then `B` admits a
`(q + 1)`-cycle-suborder on `m = |M|` vertices of degree `≤ q`. -/
theorem exists_cycle_suborder_of_two_mul_M_ge {B : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q : ℕ} (hq : 4 ≤ q) (hqt : q + 2 ≤ D.length)
    {k : ℕ} (a b : Fin k → V) (P : ∀ i : Fin k, B.Walk (a i) (b i))
    {R : Finset V} {r : Fin k → V}
    (hb_deg : ∀ i : Fin k, B.degree (b i) ≤ q)
    (hP_path : ∀ i : Fin k, (P i).IsPath)
    (hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support)
    (hR_not_UD : ∀ x ∈ R, x ∉ (Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)
    (ha_WD : ∀ i : Fin k, a i ∈ D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset))
    (hr_supp : ∀ i : Fin k, r i ∈ (P i).support)
    (hr_inj : Function.Injective r)
    (hR_eq_img : R = Finset.univ.image r)
    (hP_meet_D : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support.toFinset → z = a i)
    (hWD_nbr_sub : ∀ w ∈ (D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)) \ R,
      ∀ y : V, B.Adj w y → y ∈ D.support.toFinset ∨
        y ∈ R \ (D.support.toFinset \
          ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)))
    (har_adj : ∀ i : Fin k, r i ∈ R \ (D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)) →
      B.Adj (a i) (r i))
    (h2M : q + 2 ≤ 2 * (((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩
      D.support.toFinset).card + k)) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (φ : Fin m ↪ V) (p : Fin m → Fin m → ℕ),
      q + 2 ≤ 2 * m ∧
      (∀ i : Fin m, B.degree (φ i) ≤ q) ∧
      (∀ i : Fin m, q ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i j : Fin m, i ≠ j → (q + 1) - 3 ≤ 2 * p i j) ∧
      (∀ i j : Fin m, ∃ Q : B.Walk (φ i) (φ j), Q.IsPath ∧ p i j ≤ Q.length) := by
  classical
  have : NeZero D.length := ⟨by omega⟩
  let UD : Finset V := (Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset
  let M : Finset (ZMod D.length) := Finset.univ.filter fun p ↦
    B.degree (dv D hD p) ≤ q ∨ ∃ i : Fin k, a i = dv D hD p
  have ha_inj : Function.Injective a := fun i j hEq ↦ by
    by_contra hne
    have hmem : a i ∈ (P j).support := by rw [hEq]; exact (P j).start_mem_support
    exact List.disjoint_left.mp (hP_disj hne) (P i).start_mem_support hmem
  have hM_img : M.image (dv D hD) = UD ∪ Finset.univ.image a := by
    ext v
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and, M, UD,
      Finset.mem_filter, Finset.mem_inter, List.mem_toFinset]
    constructor
    · rintro ⟨p, hdeg | ⟨i, hi⟩, rfl⟩
      · exact Or.inl ⟨hdeg, dv_mem_support hD p⟩
      · exact Or.inr ⟨i, hi⟩
    · rintro (⟨hdeg, hvD⟩ | ⟨i, rfl⟩)
      · obtain ⟨p, rfl⟩ := exists_dv_eq hD hvD
        exact ⟨p, Or.inl hdeg, rfl⟩
      · have haD : a i ∈ D.support := List.mem_toFinset.mp (Finset.mem_sdiff.mp (ha_WD i)).1
        obtain ⟨p, hp⟩ := exists_dv_eq hD haD
        exact ⟨p, Or.inr ⟨i, hp.symm⟩, hp⟩
  have hUD_disj_a : Disjoint UD (Finset.univ.image a) := by
    rw [Finset.disjoint_left]
    intro v hvUD hvA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvA
    exact (Finset.mem_sdiff.mp (ha_WD i)).2 hvUD
  have hM_card : M.card = UD.card + k := by
    have h1 := Finset.card_image_of_injective M (dv_injective hD)
    rw [hM_img, Finset.card_union_of_disjoint hUD_disj_a,
      Finset.card_image_of_injective _ ha_inj, Finset.card_fin] at h1
    exact h1.symm
  have h2M' : q + 2 ≤ 2 * (UD.card + k) := h2M
  have hM_ge2 : 2 ≤ M.card := by omega
  let Mfin : Finset (Fin D.length) := M.image fun p ↦ ⟨p.val, ZMod.val_lt p⟩
  have hMfin_card : Mfin.card = M.card :=
    Finset.card_image_of_injective M fun _ _ h ↦ ZMod.val_injective D.length (congrArg Fin.val h)
  let ms : List (Fin D.length) := Mfin.sort (· ≤ ·)
  let m := ms.length
  have hm_eq : m = M.card := by rw [show m = ms.length from rfl, Finset.length_sort, hMfin_card]
  have hm2 : 2 ≤ m := by omega
  have h2m : q + 2 ≤ 2 * m := by omega
  let idxM : Fin m → ZMod D.length := fun r ↦ ((ms[r.val]).val : ZMod D.length)
  have hms_sorted : ms.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Mfin (· ≤ ·)).and (Finset.sort_nodup Mfin (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hms_mem : ∀ x : Fin D.length, x ∈ ms ↔ x ∈ Mfin := fun _ ↦ Finset.mem_sort _
  have hidxM_mem : ∀ i : Fin m, idxM i ∈ M := fun i ↦ by
    have hm := (hms_mem (ms[i.val])).mp (List.getElem_mem i.isLt)
    rcases Finset.mem_image.mp hm with ⟨p, hpM, hpeq⟩
    have hval : (ms[i.val]).val = p.val := congrArg Fin.val hpeq.symm
    have : idxM i = p := by dsimp only [idxM]; rw [hval, ZMod.natCast_zmod_val]
    exact this ▸ hpM
  have hidxM_inj : Function.Injective idxM := by
    intro r1 r2 hEq
    have hv1 : (idxM r1).val = (ms[r1.val]).val := ZMod.val_natCast_of_lt (ms[r1.val]).isLt
    have hv2 : (idxM r2).val = (ms[r2.val]).val := ZMod.val_natCast_of_lt (ms[r2.val]).isLt
    have hveq : (ms[r1.val]).val = (ms[r2.val]).val :=
      hv1.symm.trans ((congrArg ZMod.val hEq).trans hv2)
    have hstrict : StrictMono (fun r : Fin m ↦ (ms[r.val]).val) := fun a b hab ↦
      List.pairwise_iff_getElem.mp hms_sorted a.val b.val a.isLt b.isLt hab
    exact hstrict.injective hveq
  have hP_meet_D' : ∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ D.support → z = a i :=
    fun i z hz hzD ↦ hP_meet_D i z hz (List.mem_toFinset.mpr hzD)
  let φ_fn : Fin m → V := fun i ↦
    if h : B.degree (dv D hD (idxM i)) ≤ q then dv D hD (idxM i)
    else b ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose
  have hφ_deg : ∀ i : Fin m, B.degree (φ_fn i) ≤ q := fun i ↦ by
    by_cases h : B.degree (dv D hD (idxM i)) ≤ q
    · have hEq : φ_fn i = dv D hD (idxM i) := dite_eq_left h
      rw [hEq]; exact h
    · have hEq : φ_fn i = b ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose :=
        dite_eq_right h
      rw [hEq]; exact hb_deg _
  let leg : ∀ i : Fin m, B.Walk (dv D hD (idxM i)) (φ_fn i) := fun i ↦
    if h : B.degree (dv D hD (idxM i)) ≤ q then
      Walk.nil.copy rfl (by dsimp only [φ_fn]; rw [dite_eq_left h])
    else
      (P ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose).copy
        ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose_spec
        (by dsimp only [φ_fn]; rw [dite_eq_right h])
  have hleg_path : ∀ i : Fin m, (leg i).IsPath := fun i ↦ by
    dsimp only [leg]
    split_ifs with h
    · rw [Walk.isPath_def, Walk.support_copy]; exact Walk.IsPath.nil.support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]; exact (hP_path _).support_nodup
  have hleg_meet_D : ∀ (i : Fin m) (z : V), z ∈ (leg i).support → z ∈ D.support →
      z = dv D hD (idxM i) := fun i z hz hzD ↦ by
    dsimp only [leg] at hz
    split_ifs at hz with h
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz; exact hz
    · rw [Walk.support_copy] at hz
      exact (hP_meet_D' _ z hz hzD).trans
        ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose_spec
  have hleg_disj : Pairwise fun r1 r2 : Fin m ↦ (leg r1).support.Disjoint (leg r2).support := by
    intro r1 r2 hne
    rw [List.disjoint_left]
    intro z hz1 hz2
    dsimp only [leg] at hz1 hz2
    split_ifs at hz1 with h1 <;> split_ifs at hz2 with h2
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1 hz2
      exact hne (hidxM_inj (dv_injective hD (hz1.symm.trans hz2)))
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1
      rw [Walk.support_copy] at hz2
      have hza := hP_meet_D' _ z hz2 (hz1 ▸ dv_mem_support hD _)
      have hEq : dv D hD (idxM r1) = dv D hD (idxM r2) :=
        hz1.symm.trans (hza.trans
          ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose_spec)
      exact hne (hidxM_inj (dv_injective hD hEq))
    · rw [Walk.support_copy] at hz1
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz2
      have hza := hP_meet_D' _ z hz1 (hz2 ▸ dv_mem_support hD _)
      have hEq : dv D hD (idxM r1) = dv D hD (idxM r2) :=
        ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose_spec.symm.trans
          (hza.symm.trans hz2)
      exact hne (hidxM_inj (dv_injective hD hEq))
    · rw [Walk.support_copy] at hz1 hz2
      let j1 := ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose
      let j2 := ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose
      have hjne : j1 ≠ j2 := fun hEq ↦ by
        have h1s := ((Finset.mem_filter.mp (hidxM_mem r1)).2.resolve_left h1).choose_spec
        have h2s := ((Finset.mem_filter.mp (hidxM_mem r2)).2.resolve_left h2).choose_spec
        exact hne (hidxM_inj (dv_injective hD (h1s.symm.trans ((congrArg a hEq).trans h2s))))
      exact List.disjoint_left.mp (hP_disj hjne) hz1 hz2
  have hleg_not_r : ∀ (i : Fin m) (l : Fin k), a l ≠ dv D hD (idxM i) → r l ∉ (leg i).support := by
    intro i l hne hmem
    dsimp only [leg] at hmem
    split_ifs at hmem with h
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hmem
      have hrlD : r l ∈ D.support := hmem ▸ dv_mem_support hD _
      exact hne ((hP_meet_D' l (r l) (hr_supp l) hrlD).symm.trans hmem)
    · rw [Walk.support_copy] at hmem
      let j := ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose
      have hjs : a j = dv D hD (idxM i) :=
        ((Finset.mem_filter.mp (hidxM_mem i)).2.resolve_left h).choose_spec
      have hlj : l ≠ j := fun hEq ↦ hne (by rw [hEq, hjs])
      exact List.disjoint_left.mp (hP_disj hlj) (hr_supp l) hmem
  have hφ_inj : Function.Injective φ_fn := fun r1 r2 hEq ↦ by
    by_contra hne
    have hmem2 : φ_fn r1 ∈ (leg r2).support := by rw [hEq]; exact (leg r2).end_mem_support
    exact List.disjoint_left.mp (hleg_disj hne) (leg r1).end_mem_support hmem2
  let φ : Fin m ↪ V := ⟨φ_fn, hφ_inj⟩
  have hsub_sum : ∀ (x y : ZMod D.length), x ≠ y → (y - x).val + (x - y).val = D.length := by
    intro x y hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hpos : 0 < (y - x).val := Nat.pos_of_ne_zero fun h0 ↦ hne (by
      rw [← ZMod.natCast_zmod_val (y - x), h0]; simp)
    have hlt := ZMod.val_lt (y - x)
    have hneg : x - y = -(y - x) := by ring
    rw [hneg, ZMod.neg_val, ite_eq_right hne]; omega
  let p : Fin m → Fin m → ℕ := fun r1 r2 ↦
    if r1 = r2 then 0
    else if r2.val = (r1.val + 1) % m ∨ r1.val = (r2.val + 1) % m then q
    else max (idxM r2 - idxM r1).val (idxM r1 - idxM r2).val
  have hbuild_consec : ∀ i : Fin m,
      let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      ∃ Q : B.Walk (φ i) (φ j), Q.IsPath ∧ q ≤ Q.length := by
    intro i j
    have hij : i ≠ j := fun hEq ↦ by
      have hv : i.val = (i.val + 1) % m := congrArg Fin.val hEq
      by_cases hl : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hidx_ne : idxM i ≠ idxM j := fun h ↦ hij (hidxM_inj h)
    have harc_empty : ∀ c : ℕ, 0 < c → c < (idxM j - idxM i).val →
        dv D hD (idxM i + (c : ZMod D.length)) ∉
          ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset) ∧
        ∀ l : Fin k, a l ≠ dv D hD (idxM i + (c : ZMod D.length)) := by
      intro c hc_pos hc_lt
      have hnotM := zmod_sorted_gap_not_mem_sub M hM_ge2 i c hc_pos hc_lt
      change idxM i + (c : ZMod D.length) ∉ M at hnotM
      refine ⟨fun hUD ↦ hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl
        (Finset.mem_filter.mp (Finset.mem_inter.mp hUD).1).2⟩), fun l hl ↦
        hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨l, hl⟩⟩)⟩
    obtain ⟨Q0, hQ0_p, hQ0_l, hQ0_s⟩ := exists_isPath_length_ge_of_empty_M_arc hD hDmax hq hqt
      hR_not_UD ha_WD hP_disj hr_supp hr_inj hR_eq_img hP_meet_D hWD_nbr_sub har_adj hidx_ne
      harc_empty
    let Q1 : B.Walk (φ i) (dv D hD (idxM j)) := (leg i).reverse.append Q0
    have hQ1_p : Q1.IsPath := walk_append_isPath_sub (hleg_path i).reverse hQ0_p fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz1
      rcases hQ0_s z hz2 with hzD | ⟨l, rfl, hli, _⟩
      · exact hleg_meet_D i z hz1 hzD
      · exact (hleg_not_r i l hli hz1).elim
    let Q : B.Walk (φ i) (φ j) := Q1.append (leg j)
    have hQ_p : Q.IsPath := walk_append_isPath_sub hQ1_p (hleg_path j) fun z hz1 hz2 ↦ by
      rw [Walk.support_append, List.mem_append] at hz1
      rcases hz1 with hzl | hzq
      · rw [Walk.support_reverse, List.mem_reverse] at hzl
        exact (List.disjoint_left.mp (hleg_disj hij) hzl hz2).elim
      · rcases hQ0_s z (List.mem_of_mem_tail hzq) with hzD | ⟨l, rfl, _, hlj⟩
        · exact hleg_meet_D j z hz2 hzD
        · exact (hleg_not_r j l hlj hz2).elim
    refine ⟨Q, hQ_p, ?_⟩
    dsimp only [Q, Q1]
    rw [Walk.length_append, Walk.length_append]; omega
  refine ⟨m, hm2, φ, p, h2m, hφ_deg, ?_, ?_, ?_⟩
  · intro i
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := fun hEq ↦ by
      have hv : i.val = (i.val + 1) % m := congrArg Fin.val hEq
      by_cases hl : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    dsimp only [p]
    rw [ite_eq_right hij, ite_eq_left (Or.inl rfl)]
  · intro r1 r2 hne
    dsimp only [p]
    rw [ite_eq_right hne]
    split_ifs
    · omega
    · have hsum := hsub_sum (idxM r1) (idxM r2) (fun h ↦ hne (hidxM_inj h)); omega
  · intro r1 r2
    by_cases hEq : r1 = r2
    · subst hEq
      exact ⟨.nil, Walk.IsPath.nil, by simp [p]⟩
    · dsimp only [p]
      rw [ite_eq_right hEq]
      by_cases hcon : r2.val = (r1.val + 1) % m ∨ r1.val = (r2.val + 1) % m
      · rw [ite_eq_left hcon]
        rcases hcon with h12 | h21
        · obtain ⟨Q, hQp, hQl⟩ := hbuild_consec r1
          have hr2 : (⟨(r1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r2 :=
            Fin.ext h12.symm
          exact ⟨Q.copy rfl (by rw [hr2]),
            by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup,
            by rw [Walk.length_copy]; exact hQl⟩
        · obtain ⟨Q, hQp, hQl⟩ := hbuild_consec r2
          have hr1 : (⟨(r2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r1 :=
            Fin.ext h21.symm
          exact ⟨(Q.copy rfl (by rw [hr1])).reverse,
            by rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_copy]
               exact hQp.support_nodup,
            by rw [Walk.length_reverse, Walk.length_copy]; exact hQl⟩
      · rw [ite_eq_right hcon]
        have hbuild : ∀ (a1 a2 : Fin m), a1 ≠ a2 →
            ∃ Q : B.Walk (φ a1) (φ a2), Q.IsPath ∧ (idxM a2 - idxM a1).val ≤ Q.length := by
          intro a1 a2 ha12
          obtain ⟨arc, harc_p, harc_l, harc_s⟩ :=
            dv_arc_path hD (idxM a1) (idxM a2 - idxM a1).val (ZMod.val_lt _)
          have hend : idxM a1 + ((idxM a2 - idxM a1).val : ZMod D.length) = idxM a2 := by
            rw [ZMod.natCast_zmod_val, add_sub_cancel]
          let arc' : B.Walk (dv D hD (idxM a1)) (dv D hD (idxM a2)) :=
            arc.copy rfl (congrArg (dv D hD) hend)
          have harc'_p : arc'.IsPath := by
            rw [Walk.isPath_def, Walk.support_copy]; exact harc_p.support_nodup
          have harc'_l : arc'.length = (idxM a2 - idxM a1).val := by
            rw [Walk.length_copy, harc_l]
          have harc'_inD : ∀ z ∈ arc'.support, z ∈ D.support := fun z hz ↦ by
            change z ∈ (arc.copy _ _).support at hz
            rw [Walk.support_copy] at hz
            obtain ⟨s, _, rfl⟩ := harc_s z hz
            exact dv_mem_support hD _
          let Q1 : B.Walk (φ a1) (dv D hD (idxM a2)) := (leg a1).reverse.append arc'
          have hQ1_p : Q1.IsPath := walk_append_isPath_sub (hleg_path a1).reverse harc'_p
            fun z hz1 hz2 ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hz1
              exact hleg_meet_D a1 z hz1 (harc'_inD z hz2)
          let Q : B.Walk (φ a1) (φ a2) := Q1.append (leg a2)
          have hQ_p : Q.IsPath := walk_append_isPath_sub hQ1_p (hleg_path a2) fun z hz1 hz2 ↦ by
            rw [Walk.support_append, List.mem_append] at hz1
            rcases hz1 with hzl | hza
            · rw [Walk.support_reverse, List.mem_reverse] at hzl
              exact (List.disjoint_left.mp (hleg_disj ha12) hzl hz2).elim
            · exact hleg_meet_D a2 z hz2 (harc'_inD z (List.mem_of_mem_tail hza))
          refine ⟨Q, hQ_p, ?_⟩
          dsimp only [Q, Q1]
          rw [Walk.length_append, Walk.length_append, harc'_l]; omega
        by_cases hle : (idxM r1 - idxM r2).val ≤ (idxM r2 - idxM r1).val
        · obtain ⟨Q, hQp, hQl⟩ := hbuild r1 r2 hEq
          exact ⟨Q, hQp, by omega⟩
        · obtain ⟨Q, hQp, hQl⟩ := hbuild r2 r1 (Ne.symm hEq)
          exact ⟨Q.reverse, hQp.reverse, by rw [Walk.length_reverse]; omega⟩

/-- **Branch-gluing lower bound**: gluing external branch paths `T v : v → τ v` from a maximal
`2`-connected block `VB ⊆ G - c` onto a `(q + 1)`-cycle-suborder on vertices of degree `≤ q` in
`B := (G - c)[VB]` yields `lam * (q + 2) ≤ c.length`. -/
theorem mul_le_length_of_branch_cycle_suborder {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    (hcmax : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length)
    {δ lam q : ℕ} (hlam : 2 ≤ lam) (hδ : q + lam ≤ δ) (hdeg : ∀ v : V, δ ≤ G.degree v)
    (VB : Finset ↥((c.support.toFinset : Set V)ᶜ))
    (τ : ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ)) → ↥((c.support.toFinset : Set V)ᶜ))
    (T : ∀ v : ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ)),
      (G.induce (c.support.toFinset : Set V)ᶜ).Walk v.1 (τ v))
    (hτ_inj : Function.Injective τ)
    (hT_prop : ∀ v, (T v).IsPath ∧ ∀ z ∈ (T v).support, z ∈ VB → z = v.1)
    (hT_disj : ∀ u v, u ≠ v → (T u).support.Disjoint (T v).support)
    (hT_deg : ∀ v, ((G.induce (c.support.toFinset : Set V)ᶜ).induce (VB : Set _)).degree v ≤ q →
      (G.induce (c.support.toFinset : Set V)ᶜ).degree (τ v) ≤ q)
    {m : ℕ} (hm : 2 ≤ m) (h2m : q + 2 ≤ 2 * m)
    (φ : Fin m ↪ ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ)))
    (hφ_deg : ∀ i : Fin m,
      ((G.induce (c.support.toFinset : Set V)ᶜ).induce (VB : Set _)).degree (φ i) ≤ q)
    (p : Fin m → Fin m → ℕ)
    (hadj : ∀ i : Fin m, q ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hall : ∀ i j : Fin m, i ≠ j → (q + 1) - 3 ≤ 2 * p i j)
    (hpath : ∀ i j : Fin m,
      ∃ Q : ((G.induce (c.support.toFinset : Set V)ᶜ).induce (VB : Set _)).Walk (φ i) (φ j),
        Q.IsPath ∧ p i j ≤ Q.length) :
    lam * (q + 2) ≤ c.length := by
  classical
  let H := G.induce (c.support.toFinset : Set V)ᶜ
  let ψ : Fin m ↪ V :=
    ⟨fun i ↦ (τ (φ i)).1, fun i j hEq ↦ φ.injective (hτ_inj (Subtype.ext hEq))⟩
  have hdegC : ∀ i : Fin m,
      lam ≤ (Finset.univ.filter fun k : Fin c.length ↦ G.Adj (ψ i) (cycleVert c k)).card := by
    intro i
    let uH : ↥((c.support.toFinset : Set V)ᶜ) := τ (φ i)
    have hdegH : H.degree uH ≤ q := hT_deg (φ i) (hφ_deg i)
    have hdegG : δ ≤ G.degree uH.1 := hdeg uH.1
    have hsub : G.neighborFinset uH.1 ⊆
        (Finset.univ.filter fun k : Fin c.length ↦ G.Adj uH.1 (cycleVert c k)).image
          (cycleVert c) ∪ (H.neighborFinset uH).image Subtype.val := by
      intro w hw
      have hadj_w : G.Adj uH.1 w := (G.mem_neighborFinset uH.1 w).mp hw
      by_cases hwC : w ∈ c.support
      · obtain ⟨k, rfl⟩ := exists_cycleVert_eq hc hwC
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_w⟩, rfl⟩)
      · have hw_out : w ∉ c.support.toFinset := by simpa using hwC
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨w, hw_out⟩,
            (H.mem_neighborFinset uH ⟨w, hw_out⟩).mpr hadj_w, rfl⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree,
      Finset.card_image_of_injective _ (cycleVert_injective hc),
      Finset.card_image_of_injective _ Subtype.val_injective,
      card_neighborFinset_eq_degree] at hcard
    change lam ≤ (Finset.univ.filter fun k : Fin c.length ↦ G.Adj uH.1 (cycleVert c k)).card
    omega
  have hpathG : ∀ i j : Fin m, ∃ P : G.Walk (ψ i) (ψ j),
      P.IsPath ∧ p i j ≤ P.length ∧ ∀ z ∈ P.support, z ∉ c.support := by
    intro i j
    by_cases hEq : i = j
    · subst hEq
      obtain ⟨Q, hQp, hQl⟩ := hpath i i
      have hlen0 : Q.length = 0 := by
        cases Q with
        | nil => rfl
        | cons _ rest =>
          have hnd := hQp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 rest.end_mem_support).elim
      refine ⟨.nil, Walk.IsPath.nil, by omega, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact fun hC ↦ (τ (φ i)).2 (List.mem_toFinset.mpr hC)
    · obtain ⟨Q, hQp, hQl⟩ := hpath i j
      let fVB := (Embedding.induce (G := H) (VB : Set ↥((c.support.toFinset : Set V)ᶜ))).toHom
      let QH : H.Walk (φ i).1 (φ j).1 := Q.map fVB
      have hQH_p : QH.IsPath := hQp.map Subtype.val_injective
      have hQH_l : QH.length = Q.length := Walk.length_map _ Q
      have hQH_inVB : ∀ z ∈ QH.support, z ∈ VB := fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := mem_support_map_induce_sub hz; exact w.2
      let P1 : H.Walk (τ (φ i)) (φ j).1 := (T (φ i)).reverse.append QH
      have hP1_p : P1.IsPath := walk_append_isPath_sub (hT_prop (φ i)).1.reverse hQH_p
        fun z hz1 hz2 ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hz1
          exact (hT_prop (φ i)).2 z hz1 (hQH_inVB z hz2)
      let PH : H.Walk (τ (φ i)) (τ (φ j)) := P1.append (T (φ j))
      have hPH_p : PH.IsPath := walk_append_isPath_sub hP1_p (hT_prop (φ j)).1 fun z hz1 hz2 ↦ by
        rw [Walk.support_append, List.mem_append] at hz1
        rcases hz1 with hzt | hzq
        · rw [Walk.support_reverse, List.mem_reverse] at hzt
          exact (List.disjoint_left.mp (hT_disj (φ i) (φ j) (fun h ↦ hEq (φ.injective h)))
            hzt hz2).elim
        · exact (hT_prop (φ j)).2 z hz2 (hQH_inVB z (List.mem_of_mem_tail hzq))
      let PG : G.Walk (ψ i) (ψ j) := PH.map (Embedding.induce (c.support.toFinset : Set V)ᶜ).toHom
      have hPG_l : PG.length = PH.length := Walk.length_map _ PH
      refine ⟨PG, hPH_p.map Subtype.val_injective, ?_, fun z hz hzC ↦ ?_⟩
      · rw [hPG_l]; dsimp only [PH, P1]
        rw [Walk.length_append, Walk.length_append, hQH_l]; omega
      · obtain ⟨w, _, rfl⟩ := mem_support_map_induce_sub hz
        exact w.2 (List.mem_toFinset.mpr hzC)
  have hmain := cycle_order_ge_of_cycle_suborder hc hcmax (t := q + 1) hm h2m hlam ψ hdegC p
    hpathG (fun i ↦ by simpa using hadj i) hall
  have hcomm : lam * (q + 2) = (q + 1 + 1) * lam := by ring
  omega

end PaperLib.SimpleGraph
