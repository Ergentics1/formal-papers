/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.IntervalCases
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a

/-!
# Small-`M` Path Block Extraction for Nikoghosyan's Cycle Domination Theorem

When the threshold-`q` Menger matching `(a, b, P, R, r)` with empty reachable exterior (`Q = ∅`)
on a longest cycle `D` (`q + 2 ≤ D.length`, `4 ≤ q`) in a `2`-connected graph `B` has small
attachment set `2 * (|U_D| + k) < q + 2`, this module produces a vertex subset `AD ⊇ V(D)`
(`H₂ = B[D ∪ R_out,2]`) such that every pair of distinct vertices in `AD` is joined by a simple
path inside `AD` of length at least `q`.

## Main declarations

* `PaperLib.SimpleGraph.card_low_deg_le_one_of_M_le_one`: if `|U_D| + k ≤ 1` in `2`-connected `B`,
  then at most one vertex in `B` has degree `≤ q`.
* `PaperLib.SimpleGraph.exists_isPath_length_ge_of_small_order_endpoints_in_Y`: Bondy–Chvátal
  Hamiltonian-path closure + clique-core construction for `n ∈ {q + 2, q + 3}` with `x, y ∈ Y`.
* `PaperLib.SimpleGraph.exists_isPath_length_ge_of_small_M`: combines Li–Ning (2021) Theorem 1.1
  (`exists_isPath_length_ge_of_card_degree_ge`) with the small-order endpoint lemma on
  `H₂ = B[D ∪ R_out,2]` to produce a `q`-path-connected block `AD ⊇ V(D)`.
-/

public section

open _root_.SimpleGraph Finset

namespace PaperLib.SimpleGraph

universe u

variable {V : Type u}

/-! ### 1. Case `|M| ≤ 1`: At Most One Low-Degree Vertex in `B` -/

/-- If `B` is `2`-connected, `D` is a cycle of length `≥ q + 2` (`4 ≤ q`), and the threshold-`q`
Menger separator `R` of size `k` separates `W_D \ R` from `U_out` in `B - U_D` with `|U_D| + k ≤ 1`,
then every vertex of degree `≤ q` lies in `U_D ∪ R`,
  so at most one vertex of `B` has degree `≤ q`. -/
theorem card_low_deg_le_one_of_M_le_one [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj]
    (h2 : B.IsVertexConnected 2)
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    {q : ℕ} (hq : 4 ≤ q) (hqt : q + 2 ≤ D.length)
    {k : ℕ} {R : Finset V}
    (hR_card : R.card = k)
    (hWD_nbr_sub : ∀ w ∈ (D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)) \ R,
      ∀ y : V, B.Adj w y → y ∈ D.support.toFinset ∨
        y ∈ R \ (D.support.toFinset \
          ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)))
    (hM1 : ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset).card + k ≤ 1) :
    (Finset.univ.filter fun v : V ↦ B.degree v ≤ q).card ≤ 1 := by
  classical
  let Dset : Finset V := D.support.toFinset
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ q
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  change UD.card + k ≤ 1 at hM1
  have hDcard : Dset.card = D.length := by
    have hnd : D.support.tail.Nodup := hD.support_nodup
    have hsp : D.support = v₀ :: D.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil D)).symm
      rwa [Walk.head_support] at h
    have hv0_mem : v₀ ∈ D.support.tail := by
      have hlast : D.support.getLast (Walk.support_ne_nil D) = v₀ := Walk.getLast_support D
      have htail_ne : D.support.tail ≠ [] := by
        intro hemp
        have hlen := Walk.length_support D
        rw [hsp, hemp] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
      have hlast_eq : D.support.tail.getLast htail_ne = v₀ :=
        (List.getLast_tail htail_ne).trans hlast
      have hmem := List.getLast_mem htail_ne
      rwa [hlast_eq] at hmem
    have hto : D.support.toFinset = D.support.tail.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [hsp, List.mem_cons]; exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hv0_mem) id, Or.inr⟩
    rw [show Dset = D.support.toFinset from rfl, hto, List.toFinset_card_of_nodup hnd]
    have hlen := Walk.length_support D
    rw [hsp, List.length_cons] at hlen; omega
  have hWDR_ne : (WD \ R).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 := Finset.le_card_sdiff R WD
    have h2' := Finset.le_card_sdiff UD Dset
    change Dset.card - UD.card ≤ WD.card at h2'
    omega
  -- Prove `U ⊆ UD ∪ R`: otherwise `K := UD ∪ R` (size `≤ 1`) separates `WD \ R` from `U \ K`!
  let K : Finset V := UD ∪ R
  have hU_sub : U ⊆ K := by
    intro u hu
    by_contra huK
    obtain ⟨w, hw⟩ := hWDR_ne
    have hK_le1 : K.card ≤ 1 := by
      have := Finset.card_union_le UD R; change K.card ≤ UD.card + R.card at this; omega
    have hK_lt2 : (K : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (show K.card < 2 by omega)
    have hconn := (isVertexConnected_iff.mp h2).2 hK_lt2
    have hwK : w ∈ ((K : Set V)ᶜ : Set V) := fun h ↦ by
      rcases Finset.mem_union.mp h with hUD | hR
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 hUD
      · exact (Finset.mem_sdiff.mp hw).2 hR
    have huK' : u ∈ ((K : Set V)ᶜ : Set V) := fun h ↦ huK h
    obtain ⟨p⟩ := hconn ⟨w, hwK⟩ ⟨u, huK'⟩
    have hstay : ∀ (a b : ((K : Set V)ᶜ : Set V)) (q : (B.induce ((K : Set V)ᶜ : Set V)).Walk a b),
        a.1 ∈ WD \ R → b.1 ∈ WD \ R := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons v1 v2 v3 hadj rest ih =>
        intro hv1
        have hv2_in : v2.1 ∈ WD \ R := by
          have hv2notK : v2.1 ∉ K := v2.2
          have hv2UD : v2.1 ∉ UD := fun h ↦ hv2notK (Finset.mem_union_left _ h)
          have hv2R : v2.1 ∉ R := fun h ↦ hv2notK (Finset.mem_union_right _ h)
          rcases hWD_nbr_sub v1.1 hv1 v2.1 hadj with hv2D | hv2R'
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv2D, hv2UD⟩, hv2R⟩
          · exact (hv2R (Finset.mem_sdiff.mp hv2R').1).elim
        exact ih hv2_in
    have hu_WDR := hstay ⟨w, hwK⟩ ⟨u, huK'⟩ p hw
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu_WDR).1).2
      (Finset.mem_inter.mpr ⟨hu, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu_WDR).1).1⟩)
  have h1 := Finset.card_le_card hU_sub
  have h2' := Finset.card_union_le UD R
  change K.card ≤ UD.card + R.card at h2'
  change U.card ≤ 1; omega

/-! ### 2. Bondy–Chvátal Hamiltonian `(x, y)`-Path Closure & Clique-Core Construction -/

/-- Helper: builds a simple walk from a nodup list of consecutive adjacent vertices. -/
theorem exists_isPath_of_list {H : SimpleGraph V}
    (l : List V) (hl_ne : l ≠ []) (hnd : l.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < l.length),
      H.Adj (l[i]'(by omega)) (l[i + 1]'hi)) :
    ∃ P : H.Walk (l.head hl_ne) (l.getLast hl_ne),
      P.IsPath ∧ P.support = l ∧ P.length + 1 = l.length := by
  induction l with
  | nil => exact (hl_ne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
    | cons b t' =>
      have ht_ne : (b :: t') ≠ [] := List.cons_ne_nil _ _
      have hnd_cons := List.nodup_cons.mp hnd
      have hab : H.Adj a b := hadj 0 (by simp)
      have hadj_t : ∀ (i : ℕ) (hi : i + 1 < (b :: t').length),
          H.Adj ((b :: t')[i]'(by omega)) ((b :: t')[i + 1]'hi) :=
        fun i hi ↦ hadj (i + 1) (by simp at hi ⊢; omega)
      obtain ⟨P, hPp, hPsp, hPl⟩ := ih ht_ne hnd_cons.2 hadj_t
      have hhead : (b :: t').head ht_ne = b := rfl
      have hhead_a : a = (a :: b :: t').head hl_ne := rfl
      have hlast : (a :: b :: t').getLast hl_ne = (b :: t').getLast ht_ne := by
        simp [List.getLast_cons ht_ne]
      let P' : H.Walk b ((b :: t').getLast ht_ne) := P.copy hhead rfl
      have hP'p : P'.IsPath := (Walk.isPath_copy P hhead rfl).mpr hPp
      have hP'sp : P'.support = b :: t' := by rw [Walk.support_copy, hPsp]
      have hP'l : P'.length + 1 = (b :: t').length := by rw [Walk.length_copy]; exact hPl
      refine ⟨(Walk.cons hab P').copy hhead_a hlast.symm, ?_, ?_, ?_⟩
      · exact (Walk.isPath_copy _ hhead_a hlast.symm).mpr
          (Walk.IsPath.cons hP'p (by rw [hP'sp]; exact hnd_cons.1))
      · rw [Walk.support_copy, Walk.support_cons, hP'sp]
      · simp only [Walk.length_copy, Walk.length_cons, List.length_cons] at hP'l ⊢; omega

/-- **Bondy–Chvátal Hamiltonian `(x, y)`-path closure**: if `H` has `n` vertices, `u ≠ v`,
`¬ H.Adj u v`, `n + 1 ≤ H.degree u + H.degree v`, and `H ⊔ {uv}` has a Hamiltonian `(x, y)`-path
(length `n - 1`), then `H` also has a Hamiltonian `(x, y)`-path. -/
private lemma exists_hamiltonian_path_of_add_edge [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {x y u v : V} (_huv : u ≠ v) (_hnuv : ¬ H.Adj u v)
    (hdeg_sum : Fintype.card V + 1 ≤ H.degree u + H.degree v)
    (P : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk x y)
    (hPp : P.IsPath) (hPl : P.length + 1 = Fintype.card V) :
    ∃ Q : H.Walk x y, Q.IsPath ∧ Q.length + 1 = Fintype.card V := by
  classical
  let l : List V := P.support
  have hl_len : l.length = Fintype.card V := by rw [Walk.length_support]; exact hPl
  have hl_nd : l.Nodup := hPp.support_nodup
  have hl_ne : l ≠ [] := Walk.support_ne_nil P
  have hl_head : l.head hl_ne = x := Walk.head_support P
  have hl_last : l.getLast hl_ne = y := Walk.getLast_support P
  have hl_all : ∀ w : V, w ∈ l := fun w ↦ by
    have hcard : l.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hl_nd, hl_len]
    have heq : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ w)
  have hl_adj_sup : ∀ (i : ℕ) (hi : i + 1 < l.length),
      (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro i hi
    have hi' : i < P.length := by have := Walk.length_support P; omega
    have h1 : l[i]'(by omega) = P.getVert i := Walk.getVert_eq_support_getElem P (by omega) |>.symm
    have h2 : l[i + 1]'hi = P.getVert (i + 1) :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    rw [h1, h2]; exact P.adj_getVert_succ hi'
  -- If every consecutive edge of `l` is already in `H`, we are done immediately.
  by_cases hallH : ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj (l[i]'(by omega)) (l[i + 1]'hi)
  · obtain ⟨Q, hQp, _, hQl⟩ := exists_isPath_of_list l hl_ne hl_nd hallH
    exact ⟨Q.copy hl_head hl_last, (Walk.isPath_copy Q hl_head hl_last).mpr hQp,
      by simp only [Walk.length_copy]; omega⟩
  push Not at hallH
  obtain ⟨idx, hidx, hnotH⟩ := hallH
  have hsup_idx := hl_adj_sup idx hidx
  have huv_idx : (l[idx]'(by omega) = u ∧ l[idx + 1]'hidx = v) ∨
      (l[idx]'(by omega) = v ∧ l[idx + 1]'hidx = u) := by
    rcases hsup_idx with hH | ⟨hm, _⟩
    · exact (hnotH hH).elim
    · exact Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm)
  -- Every OTHER consecutive edge `k ≠ idx` is in `H` (since `l` is nodup)!
  have hotherH : ∀ (k : ℕ) (hk : k + 1 < l.length), k ≠ idx →
      H.Adj (l[k]'(by omega)) (l[k + 1]'hk) := by
    intro k hk hne
    rcases hl_adj_sup k hk with hH | ⟨hm, _⟩
    · exact hH
    · exfalso
      have hki := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm)
      have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a]'ha = l[b]'hb → a = b :=
        fun a b ha hb h ↦ congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hl_nd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
      rcases huv_idx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hki with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (hinj k idx _ _ (h3.trans h1.symm))
      · have := hinj (k + 1) idx _ _ (h4.trans h1.symm)
        have := hinj k (idx + 1) _ _ (h3.trans h2.symm); omega
      · have := hinj (k + 1) idx _ _ (h4.trans h1.symm)
        have := hinj k (idx + 1) _ _ (h3.trans h2.symm); omega
      · exact hne (hinj k idx _ _ (h3.trans h1.symm))
  -- Core Ore-flip helper parameterized by `(u', v')` so `l[idx] = u'` and `l[idx + 1] = v'`.
  have hflip : ∀ (u' v' : V), l[idx]'(by omega) = u' → l[idx + 1]'hidx = v' →
      Fintype.card V + 1 ≤ H.degree u' + H.degree v' →
      ∃ Q : H.Walk x y, Q.IsPath ∧ Q.length + 1 = Fintype.card V := by
    intro u' v' hu' hv' hsum'
    let n := Fintype.card V
    have hn2 : 2 ≤ n := by omega
    let A : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ H.Adj u' (l[j.1]'(by omega))
    let B : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ H.Adj v' (l[j.1 + 1]'(by omega))
    have hidx_fin : idx < n - 1 := by omega
    have hidxA : (⟨idx, hidx_fin⟩ : Fin (n - 1)) ∉ A := fun h ↦ by
      have hadj := (Finset.mem_filter.mp h).2; dsimp only at hadj
      rw [hu'] at hadj; exact H.ne_of_adj hadj rfl
    have hidxB : (⟨idx, hidx_fin⟩ : Fin (n - 1)) ∉ B := fun h ↦ by
      have hadj := (Finset.mem_filter.mp h).2; dsimp only at hadj
      rw [hv'] at hadj; exact H.ne_of_adj hadj rfl
    have hA_card : H.degree u' - 1 ≤ A.card := by
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : ((H.neighborFinset u').erase y).card ≤ A.card := by
        refine Finset.card_le_card_of_injOn
          (fun w ↦ if h : l.idxOf w < n - 1 then ⟨l.idxOf w, h⟩ else ⟨idx, hidx_fin⟩)
          (fun w hw ↦ ?_) (fun w1 hw1 w2 hw2 hEq ↦ ?_)
        · obtain ⟨hwy, huw⟩ := Finset.mem_erase.mp hw
          rw [H.mem_neighborFinset] at huw
          have hmem := hl_all w
          have hlt : l.idxOf w < l.length := List.idxOf_lt_length_of_mem hmem
          have hne_last : l.idxOf w ≠ n - 1 := fun hEq' ↦ by
            have h1 : l[l.idxOf w]'hlt = w := List.getElem_idxOf hlt
            have h2 : l[n - 1]'(by omega) = y := by
              have h3 := (List.getLast_eq_getElem hl_ne).symm.trans hl_last
              convert h3 using 2; omega
            exact hwy (h1.symm.trans ((by congr 1 :
              l[l.idxOf w]'hlt = l[n - 1]'(by omega)).trans h2))
          have hlt1 : l.idxOf w < n - 1 := by omega
          simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hlt1)]
          dsimp only; rw [List.getElem_idxOf hlt]; exact huw
        · obtain ⟨hw1y, _⟩ := Finset.mem_erase.mp hw1
          obtain ⟨hw2y, _⟩ := Finset.mem_erase.mp hw2
          have hlt1 : l.idxOf w1 < l.length := List.idxOf_lt_length_of_mem (hl_all w1)
          have hlt2 : l.idxOf w2 < l.length := List.idxOf_lt_length_of_mem (hl_all w2)
          have h1' : l.idxOf w1 < n - 1 := by
            have hne : l.idxOf w1 ≠ n - 1 := fun hEq' ↦ by
              have h1 := List.getElem_idxOf hlt1
              have h2 : l[n - 1]'(by omega) = y := by
                have h3 := (List.getLast_eq_getElem hl_ne).symm.trans hl_last
                convert h3 using 2; omega
              exact hw1y (h1.symm.trans ((by congr 1 :
                l[l.idxOf w1]'hlt1 = l[n - 1]'(by omega)).trans h2))
            omega
          have h2' : l.idxOf w2 < n - 1 := by
            have hne : l.idxOf w2 ≠ n - 1 := fun hEq' ↦ by
              have h1 := List.getElem_idxOf hlt2
              have h2 : l[n - 1]'(by omega) = y := by
                have h3 := (List.getLast_eq_getElem hl_ne).symm.trans hl_last
                convert h3 using 2; omega
              exact hw2y (h1.symm.trans ((by congr 1 :
                l[l.idxOf w2]'hlt2 = l[n - 1]'(by omega)).trans h2))
            omega
          dsimp only at hEq
          rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at hEq
          have hidx_eq : l.idxOf w1 = l.idxOf w2 := congrArg Fin.val hEq
          rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
      have := Finset.pred_card_le_card_erase (s := H.neighborFinset u') (a := y)
      omega
    have hB_card : H.degree v' - 1 ≤ B.card := by
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : ((H.neighborFinset v').erase x).card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun w ↦ if h : 0 < l.idxOf w ∧ l.idxOf w - 1 < n - 1 then
            ⟨l.idxOf w - 1, h.2⟩ else ⟨idx, hidx_fin⟩)
          (fun w hw ↦ ?_) (fun w1 hw1 w2 hw2 hEq ↦ ?_)
        · obtain ⟨hwx, hvw⟩ := Finset.mem_erase.mp hw
          rw [H.mem_neighborFinset] at hvw
          have hlt : l.idxOf w < l.length := List.idxOf_lt_length_of_mem (hl_all w)
          have hpos : 0 < l.idxOf w := by
            by_contra h0
            have h0' : l.idxOf w = 0 := by omega
            have h1 := List.getElem_idxOf hlt
            have h2 : l[0]'(by omega) = x := (List.head_eq_getElem hl_ne).symm.trans hl_head
            exact hwx (h1.symm.trans ((by congr 1 : l[l.idxOf w]'hlt = l[0]'(by omega)).trans h2))
          have hcond : 0 < l.idxOf w ∧ l.idxOf w - 1 < n - 1 := ⟨hpos, by omega⟩
          simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          dsimp only
          have hEq' : l.idxOf w - 1 + 1 = l.idxOf w := by omega
          have hget : l[l.idxOf w - 1 + 1]'(by omega) = w := by
            have := List.getElem_idxOf hlt; convert this using 2
          rw [hget]; exact hvw
        · obtain ⟨hw1x, _⟩ := Finset.mem_erase.mp hw1
          obtain ⟨hw2x, _⟩ := Finset.mem_erase.mp hw2
          have hlt1 : l.idxOf w1 < l.length := List.idxOf_lt_length_of_mem (hl_all w1)
          have hlt2 : l.idxOf w2 < l.length := List.idxOf_lt_length_of_mem (hl_all w2)
          have hpos1 : 0 < l.idxOf w1 := by
            by_contra h0; have h0' : l.idxOf w1 = 0 := by omega
            have h1 := List.getElem_idxOf hlt1
            have h2 : l[0]'(by omega) = x := (List.head_eq_getElem hl_ne).symm.trans hl_head
            exact hw1x (h1.symm.trans ((by congr 1 :
              l[l.idxOf w1]'hlt1 = l[0]'(by omega)).trans h2))
          have hpos2 : 0 < l.idxOf w2 := by
            by_contra h0; have h0' : l.idxOf w2 = 0 := by omega
            have h1 := List.getElem_idxOf hlt2
            have h2 : l[0]'(by omega) = x := (List.head_eq_getElem hl_ne).symm.trans hl_head
            exact hw2x (h1.symm.trans ((by congr 1 :
              l[l.idxOf w2]'hlt2 = l[0]'(by omega)).trans h2))
          have hc1 : 0 < l.idxOf w1 ∧ l.idxOf w1 - 1 < n - 1 := ⟨hpos1, by omega⟩
          have hc2 : 0 < l.idxOf w2 ∧ l.idxOf w2 - 1 < n - 1 := ⟨hpos2, by omega⟩
          dsimp only at hEq
          rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at hEq
          have hidx_eq : l.idxOf w1 = l.idxOf w2 := by
            have := congrArg Fin.val hEq; dsimp only at this; omega
          rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
      have := Finset.pred_card_le_card_erase (s := H.neighborFinset v') (a := x)
      omega
    have hinter_ne : (A ∩ B).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hu_sub : A ∪ B ⊆ Finset.univ.erase ⟨idx, hidx_fin⟩ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ by
          rcases Finset.mem_union.mp hj with hA | hB
          · exact hidxA (h ▸ hA)
          · exact hidxB (h ▸ hB), Finset.mem_univ _⟩
      have h1 := Finset.card_le_card hu_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_union_add_card_inter A B
      omega
    obtain ⟨⟨j, hj_lt⟩, hj_inter⟩ := hinter_ne
    have hjA : H.Adj u' (l[j]'(by omega)) :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hj_inter).1).2
    have hjB : H.Adj v' (l[j + 1]'(by omega)) :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hj_inter).2).2
    have hji : j ≠ idx := fun h ↦ hidxA (by
      have hEq : (⟨idx, hidx_fin⟩ : Fin (n - 1)) = ⟨j, hj_lt⟩ := Fin.ext h.symm
      exact hEq ▸ (Finset.mem_inter.mp hj_inter).1)
    -- Reorder `l` by reversing either `l[j+1 .. idx]` (if `j < idx`) or `l[idx+1 .. j]` (if `idx <
    -- j`)!
    rcases Nat.lt_or_gt_of_ne hji with hlt_ji | hgt_ji
    · let l' : List V :=
        l.take (j + 1) ++ ((l.drop (j + 1)).take (idx - j)).reverse ++ l.drop (idx + 1)
      have hl'_perm : l'.Perm l := by
        have hsplit : l = l.take (j + 1) ++ (l.drop (j + 1)).take (idx - j) ++ l.drop (idx + 1) :=
          by
          have h1 : l.take (j + 1) ++ (l.drop (j + 1)).take (idx - j) = l.take (idx + 1) := by
            rw [← List.take_add]; congr 1; omega
          rw [h1, List.take_append_drop]
        conv_rhs => rw [hsplit]
        exact ((List.Perm.refl _).append (List.reverse_perm _)).append (List.Perm.refl _)
      have hl'_len : l'.length = n := by rw [hl'_perm.length_eq]; exact hl_len
      have hl'_nd : l'.Nodup := hl'_perm.nodup_iff.mpr hl_nd
      have hl'_ne : l' ≠ [] := by intro h; rw [h] at hl'_len; simp at hl'_len; omega
      have hget' : ∀ (m : ℕ) (hm : m < l'.length),
          l'[m]'hm = if hm1 : m ≤ j then l[m]'(by omega)
            else if hm2 : m ≤ idx then l[idx + j + 1 - m]'(by omega)
            else l[m]'(by omega) := by
        intro m hm
        have hlen1 : (l.take (j + 1)).length = j + 1 := by simp [hl_len]; omega
        by_cases hm1 : m ≤ j
        · simp only [hm1, ↓reduceDIte]
          have h1 : m < (l.take (j + 1) ++ ((l.drop (j + 1)).take (idx - j)).reverse).length := by
            simp; omega
          dsimp only [l']
          rw [List.getElem_append_left h1,
            List.getElem_append_left (by omega : m < (l.take (j + 1)).length),
            List.getElem_take]
        · simp only [hm1, ↓reduceDIte]
          by_cases hm2 : m ≤ idx
          · simp only [hm2, ↓reduceDIte]
            have h1 : m < (l.take (j + 1) ++ ((l.drop (j + 1)).take (idx - j)).reverse).length := by
              simp; omega
            dsimp only [l']
            rw [List.getElem_append_left h1,
              List.getElem_append_right (by omega : (l.take (j + 1)).length ≤ m),
              List.getElem_reverse, List.getElem_take, List.getElem_drop]
            congr 1; simp [hlen1]; omega
          · simp only [hm2, ↓reduceDIte]
            have h1 : (l.take (j + 1) ++ ((l.drop (j + 1)).take (idx - j)).reverse).length ≤ m := by
              simp; omega
            dsimp only [l']
            rw [List.getElem_append_right h1, List.getElem_drop]
            congr 1; simp; omega
      have hadj' : ∀ (m : ℕ) (hm : m + 1 < l'.length),
          H.Adj (l'[m]'(by omega)) (l'[m + 1]'hm) := by
        intro m hm
        rw [hget' m (by omega), hget' (m + 1) hm]
        by_cases hmj : m < j
        · simp only [show m ≤ j by omega, show m + 1 ≤ j by omega, ↓reduceDIte]
          exact hotherH m (by omega) (by omega)
        · by_cases hmj_eq : m = j
          · simp only [show m ≤ j by omega, show ¬ m + 1 ≤ j by omega,
              show m + 1 ≤ idx by omega, ↓reduceDIte]
            have h1 : idx + j + 1 - (m + 1) = idx := by omega
            have h2 : l[m]'(by omega) = l[j]'(by omega) := by congr 1
            have h3 : l[idx + j + 1 - (m + 1)]'(by omega) = u' := by rw [← hu']; congr 1
            rw [h2, h3]; exact hjA.symm
          · by_cases hmidx : m < idx
            · simp only [show ¬ m ≤ j by omega, show m ≤ idx by omega,
                show ¬ m + 1 ≤ j by omega, show m + 1 ≤ idx by omega, ↓reduceDIte]
              have hstep := hotherH (idx + j - m) (by omega) (by omega)
              have h1 : idx + j - m + 1 = idx + j + 1 - m := by omega
              have h2 : idx + j + 1 - (m + 1) = idx + j - m := by omega
              have ha : l[idx + j + 1 - m]'(by omega) = l[idx + j - m + 1]'(by omega) := by
                congr 1; omega
              have hb : l[idx + j + 1 - (m + 1)]'(by omega) = l[idx + j - m]'(by omega) := by
                congr 1
              rw [ha, hb]; exact hstep.symm
            · by_cases hmidx_eq : m = idx
              · simp only [show ¬ m ≤ j by omega, show m ≤ idx by omega,
                  show ¬ m + 1 ≤ j by omega, show ¬ m + 1 ≤ idx by omega, ↓reduceDIte]
                have h1 : idx + j + 1 - m = j + 1 := by omega
                have h2 : l[idx + j + 1 - m]'(by omega) = l[j + 1]'(by omega) := by congr 1
                have h3 : l[m + 1]'(by omega) = v' := by rw [← hv']; congr 1; omega
                rw [h2, h3]; exact hjB.symm
              · simp only [show ¬ m ≤ j by omega, show ¬ m ≤ idx by omega,
                  show ¬ m + 1 ≤ j by omega, show ¬ m + 1 ≤ idx by omega, ↓reduceDIte]
                exact hotherH m (by omega) (by omega)
      obtain ⟨Q, hQp, _, hQl⟩ := exists_isPath_of_list l' hl'_ne hl'_nd hadj'
      have hhead' : l'.head hl'_ne = x := by
        rw [List.head_eq_getElem, hget' 0 (by omega)]
        simp only [Nat.zero_le, ↓reduceDIte]
        rw [← List.head_eq_getElem hl_ne]
        exact hl_head
      have hlast' : l'.getLast hl'_ne = y := by
        rw [List.getLast_eq_getElem, hget' (l'.length - 1) (by omega)]
        simp only [show ¬ l'.length - 1 ≤ j by omega, show ¬ l'.length - 1 ≤ idx by omega,
          ↓reduceDIte]
        have h3 := (List.getLast_eq_getElem hl_ne).symm.trans hl_last
        convert h3 using 2; omega
      exact ⟨Q.copy hhead' hlast', (Walk.isPath_copy Q hhead' hlast').mpr hQp,
        by simp only [Walk.length_copy]; omega⟩
    · -- `idx < j`: reverse `l[idx + 1 .. j]`!
      let l' : List V :=
        l.take (idx + 1) ++ ((l.drop (idx + 1)).take (j - idx)).reverse ++ l.drop (j + 1)
      have hl'_perm : l'.Perm l := by
        have hsplit : l = l.take (idx + 1) ++ (l.drop (idx + 1)).take (j - idx) ++
          l.drop (j + 1) := by
          have h1 : l.take (idx + 1) ++ (l.drop (idx + 1)).take (j - idx) = l.take (j + 1) := by
            rw [← List.take_add]; congr 1; omega
          rw [h1, List.take_append_drop]
        conv_rhs => rw [hsplit]
        exact ((List.Perm.refl _).append (List.reverse_perm _)).append (List.Perm.refl _)
      have hl'_len : l'.length = n := by rw [hl'_perm.length_eq]; exact hl_len
      have hl'_nd : l'.Nodup := hl'_perm.nodup_iff.mpr hl_nd
      have hl'_ne : l' ≠ [] := by intro h; rw [h] at hl'_len; simp at hl'_len; omega
      have hget' : ∀ (m : ℕ) (hm : m < l'.length),
          l'[m]'hm = if hm1 : m ≤ idx then l[m]'(by omega)
            else if hm2 : m ≤ j then l[j + idx + 1 - m]'(by omega)
            else l[m]'(by omega) := by
        intro m hm
        have hlen1 : (l.take (idx + 1)).length = idx + 1 := by simp [hl_len]; omega
        by_cases hm1 : m ≤ idx
        · simp only [hm1, ↓reduceDIte]
          have h1 : m < (l.take (idx + 1) ++ ((l.drop (idx + 1)).take (j - idx)).reverse).length :=
            by
            simp; omega
          dsimp only [l']
          rw [List.getElem_append_left h1,
            List.getElem_append_left (by omega : m < (l.take (idx + 1)).length),
            List.getElem_take]
        · simp only [hm1, ↓reduceDIte]
          by_cases hm2 : m ≤ j
          · simp only [hm2, ↓reduceDIte]
            have h1 : m < (l.take (idx + 1) ++
              ((l.drop (idx + 1)).take (j - idx)).reverse).length := by
              simp; omega
            dsimp only [l']
            rw [List.getElem_append_left h1,
              List.getElem_append_right (by omega : (l.take (idx + 1)).length ≤ m),
              List.getElem_reverse, List.getElem_take, List.getElem_drop]
            congr 1; simp [hlen1]; omega
          · simp only [hm2, ↓reduceDIte]
            have h1 : (l.take (idx + 1) ++
              ((l.drop (idx + 1)).take (j - idx)).reverse).length ≤ m := by
              simp; omega
            dsimp only [l']
            rw [List.getElem_append_right h1, List.getElem_drop]
            congr 1; simp; omega
      have hadj' : ∀ (m : ℕ) (hm : m + 1 < l'.length),
          H.Adj (l'[m]'(by omega)) (l'[m + 1]'hm) := by
        intro m hm
        rw [hget' m (by omega), hget' (m + 1) hm]
        by_cases hmi : m < idx
        · simp only [show m ≤ idx by omega, show m + 1 ≤ idx by omega, ↓reduceDIte]
          exact hotherH m (by omega) (by omega)
        · by_cases hmi_eq : m = idx
          · simp only [show m ≤ idx by omega, show ¬ m + 1 ≤ idx by omega,
              show m + 1 ≤ j by omega, ↓reduceDIte]
            have h1 : j + idx + 1 - (m + 1) = j := by omega
            have h2 : l[m]'(by omega) = u' := by rw [← hu']; congr 1
            have h3 : l[j + idx + 1 - (m + 1)]'(by omega) = l[j]'(by omega) := by congr 1
            rw [h2, h3]; exact hjA
          · by_cases hmj : m < j
            · simp only [show ¬ m ≤ idx by omega, show m ≤ j by omega,
                show ¬ m + 1 ≤ idx by omega, show m + 1 ≤ j by omega, ↓reduceDIte]
              have hstep := hotherH (j + idx - m) (by omega) (by omega)
              have ha : l[j + idx + 1 - m]'(by omega) = l[j + idx - m + 1]'(by omega) := by
                congr 1; omega
              have hb : l[j + idx + 1 - (m + 1)]'(by omega) = l[j + idx - m]'(by omega) := by
                congr 1; omega
              rw [ha, hb]; exact hstep.symm
            · by_cases hmj_eq : m = j
              · simp only [show ¬ m ≤ idx by omega, show m ≤ j by omega,
                  show ¬ m + 1 ≤ idx by omega, show ¬ m + 1 ≤ j by omega, ↓reduceDIte]
                have h1 : j + idx + 1 - m = idx + 1 := by omega
                have h2 : l[j + idx + 1 - m]'(by omega) = v' := by rw [← hv']; congr 1
                have h3 : l[m + 1]'(by omega) = l[j + 1]'(by omega) := by congr 1; omega
                rw [h2, h3]; exact hjB
              · simp only [show ¬ m ≤ idx by omega, show ¬ m ≤ j by omega,
                  show ¬ m + 1 ≤ idx by omega, show ¬ m + 1 ≤ j by omega, ↓reduceDIte]
                exact hotherH m (by omega) (by omega)
      obtain ⟨Q, hQp, _, hQl⟩ := exists_isPath_of_list l' hl'_ne hl'_nd hadj'
      have hhead' : l'.head hl'_ne = x := by
        rw [List.head_eq_getElem, hget' 0 (by omega)]
        simp only [Nat.zero_le, ↓reduceDIte]
        rw [← List.head_eq_getElem hl_ne]
        exact hl_head
      have hlast' : l'.getLast hl'_ne = y := by
        rw [List.getLast_eq_getElem, hget' (l'.length - 1) (by omega)]
        simp only [show ¬ l'.length - 1 ≤ idx by omega, show ¬ l'.length - 1 ≤ j by omega,
          ↓reduceDIte]
        have h3 := (List.getLast_eq_getElem hl_ne).symm.trans hl_last
        convert h3 using 2; omega
      exact ⟨Q.copy hhead' hlast', (Walk.isPath_copy Q hhead' hlast').mpr hQp,
        by simp only [Walk.length_copy]; omega⟩
  rcases huv_idx with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact hflip u v hu hv hdeg_sum
  · exact hflip v u hv hu (by omega)

/-- Iterated Bondy–Chvátal closure on a set `Y` where `n + 1 ≤ deg u + deg v` for all `u ≠ v ∈ Y`:
if adding all edges inside `Y` produces a Hamiltonian `(x, y)`-path, then `H` already has one. -/
theorem exists_hamiltonian_path_of_clique_closure [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y : Finset V} {x y : V}
    (hdeg_Y : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → Fintype.card V + 1 ≤ H.degree u + H.degree v)
    (hP : ∃ P : (H ⊔ SimpleGraph.fromEdgeSet
        {e | ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)}).Walk x y,
      P.IsPath ∧ P.length + 1 = Fintype.card V) :
    ∃ Q : H.Walk x y, Q.IsPath ∧ Q.length + 1 = Fintype.card V := by
  classical
  -- Induction on the number of missing pairs `{u, v} ⊆ Y`.
  suffices ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      (Finset.univ.filter fun e : Sym2 V ↦
        (∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)) ∧ e ∉ H.edgeSet).card ≤ m →
      (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → Fintype.card V + 1 ≤ H.degree u + H.degree v) →
      (∃ P : (H ⊔ SimpleGraph.fromEdgeSet
          {e | ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)}).Walk x y,
        P.IsPath ∧ P.length + 1 = Fintype.card V) →
      ∃ Q : H.Walk x y, Q.IsPath ∧ Q.length + 1 = Fintype.card V from
    this _ H le_rfl hdeg_Y hP
  intro m
  induction m with
  | zero =>
    intro H _ h0 _ ⟨P, hPp, hPl⟩
    have hle : H ⊔ SimpleGraph.fromEdgeSet {e | ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)} ≤ H := by
      intro a b hab
      rcases hab with hH | ⟨⟨u, huY, v, hvY, huv, hEq⟩, _⟩
      · exact hH
      · by_contra hnot
        have hmem : s(a, b) ∈ Finset.univ.filter (fun e : Sym2 V ↦
            (∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)) ∧ e ∉ H.edgeSet) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, huY, v, hvY, huv, hEq⟩, hnot⟩
        have := Finset.card_pos.mpr ⟨s(a, b), hmem⟩; omega
    let f : (H ⊔ SimpleGraph.fromEdgeSet {e | ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)}) →g H :=
      ⟨id, fun {_ _} h ↦ hle h⟩
    exact ⟨P.map f, hPp.map Function.injective_id, by rw [Walk.length_map]; exact hPl⟩
  | succ m ih =>
    intro H _ hcard hdeg hP
    let miss : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦
      (∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ e = s(u, v)) ∧ e ∉ H.edgeSet
    by_cases hemp : miss = ∅
    · exact ih H (by change miss.card ≤ m; rw [hemp]; simp) hdeg hP
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨⟨u, huY, v, hvY, huv, rfl⟩, hnuv⟩ := (Finset.mem_filter.mp he).2
      let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hmiss' : (Finset.univ.filter fun e : Sym2 V ↦
          (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ e = s(a, b)) ∧ e ∉ H'.edgeSet).card ≤ m := by
        have hsub : (Finset.univ.filter fun e : Sym2 V ↦
            (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ e = s(a, b)) ∧ e ∉ H'.edgeSet) ⊆ miss.erase s(u, v) := by
          intro e' he'
          obtain ⟨hpair, hnotH'⟩ := (Finset.mem_filter.mp he').2
          refine Finset.mem_erase.mpr ⟨fun hEq ↦ hnotH' ?_, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpair, fun hH ↦ hnotH'
              (SimpleGraph.edgeSet_sup _ _ ▸ Set.mem_union_left _ hH)⟩⟩
          subst hEq
          exact SimpleGraph.edgeSet_sup _ _ ▸ Set.mem_union_right _
            (by simp [SimpleGraph.edgeSet_fromEdgeSet, huv])
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he] at h1
        have hmiss_le : miss.card ≤ m + 1 := hcard; omega
      have hdeg' : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → Fintype.card V + 1 ≤ H'.degree a + H'.degree b := by
        intro a ha b hb hab
        have ha' : H.degree a ≤ H'.degree a := by
          rw [← H.card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw ↦ (H'.mem_neighborFinset a w).mpr
            (Or.inl ((H.mem_neighborFinset a w).mp hw))
        have hb' : H.degree b ≤ H'.degree b := by
          rw [← H.card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw ↦ (H'.mem_neighborFinset b w).mpr
            (Or.inl ((H.mem_neighborFinset b w).mp hw))
        have := hdeg a ha b hb hab; omega
      have hP' : ∃ P : (H' ⊔ SimpleGraph.fromEdgeSet
          {e | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ e = s(a, b)}).Walk x y,
          P.IsPath ∧ P.length + 1 = Fintype.card V := by
        obtain ⟨P, hPp, hPl⟩ := hP
        let f : (H ⊔ SimpleGraph.fromEdgeSet {e | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ e = s(a, b)}) →g
            (H' ⊔ SimpleGraph.fromEdgeSet {e | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ e = s(a, b)}) :=
          ⟨id, fun {_ _} h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr⟩
        exact ⟨P.map f, hPp.map Function.injective_id, by rw [Walk.length_map]; exact hPl⟩
      obtain ⟨Q', hQ'p, hQ'l⟩ := ih H' hmiss' hdeg' hP'
      exact exists_hamiltonian_path_of_add_edge huv hnuv (hdeg u huY v hvY huv) Q' hQ'p hQ'l

end PaperLib.SimpleGraph
