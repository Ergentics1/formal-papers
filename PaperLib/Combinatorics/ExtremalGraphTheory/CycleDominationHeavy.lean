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

/-!
# Empty-`M`-Arc Path Bound for Heavy Vertices

This module proves `exists_isPath_length_ge_of_empty_M_arc`: given a longest cycle `D` of length
`t ≥ q + 2` (`4 ≤ q`) in a finite simple graph `B`, a threshold-`q` Menger matching `(P, R)` with
empty reachable exterior (`Q = ∅`), and two distinct vertices `x, y ∈ M = U_D ∪ {a i}` whose open
forward arc `I = (x, y)` on `D` avoids `M`, there is a simple `(x, y)`-path in `B` of length at
least `q` whose vertices outside `D` lie strictly in `{r j | a j ∈ B_int}` (hence disjoint from
the Menger paths attached at `x` and `y`).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

private lemma walk_append_isPath_heavy {a b c : V} {p : B.Walk a b} {q : B.Walk b c}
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

/-- Two distinct external `2`-paths `dv p - r₁ - dv q` and `dv (p + 1) - r₂ - dv (q + 1)`
with `r₁ ≠ r₂` outside `D` produce a `(D.length + 2)`-cycle, contradicting maximality of `D`. -/
private lemma not_external_two_path_succ {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {p q : ZMod D.length} (hpq : p ≠ q) {r₁ r₂ : V} (hr₁ : r₁ ∉ D.support) (hr₂ : r₂ ∉ D.support)
    (hrne : r₁ ≠ r₂)
    (hpr₁ : B.Adj (dv D hD p) r₁) (hr₁q : B.Adj r₁ (dv D hD q))
    (hp1r₂ : B.Adj (dv D hD (p + 1)) r₂) (hr₂q1 : B.Adj r₂ (dv D hD (q + 1))) : False := by
  have h3 := hD.three_le_length
  have : NeZero D.length := ⟨by omega⟩
  have : Fact (1 < D.length) := ⟨by omega⟩
  have hd_ge2 : 2 ≤ (q - p).val :=
    dv_forward_gap_ge hD hmax hpq hpr₁ hr₁q .nil Walk.IsPath.nil (by simp [hr₁])
  have hd'_ge2 : 2 ≤ (p - q).val :=
    dv_forward_gap_ge hD hmax hpq.symm hr₁q.symm hpr₁.symm .nil Walk.IsPath.nil (by simp [hr₁])
  set d := (q - p).val
  have hd_lt : d < D.length := ZMod.val_lt (q - p)
  have hsum_d : d + (p - q).val = D.length := by
    have h0 : ((q - p) + (p - q) : ZMod D.length) = 0 := by ring
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_add, ZMod.val_zero] at hv
    have hlt2 := ZMod.val_lt (p - q)
    have hpos : 0 < d + (p - q).val := by omega
    have hlt : d + (p - q).val < 2 * D.length := by omega
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hv
    have hm1 : m = 1 := by nlinarith
    rw [hm1, mul_one] at hm; exact hm
  -- Arc `A1` from `p + 1` to `q` of length `d - 1`.
  obtain ⟨A1, hA1_p, hA1_l, hA1_s⟩ := dv_arc_path hD (p + 1) (d - 1) (by omega)
  have hA1_end : (p + 1) + ((d - 1 : ℕ) : ZMod D.length) = q := by
    have hcast : (d : ZMod D.length) = q - p := ZMod.natCast_zmod_val (q - p)
    have hd1 : ((d - 1 : ℕ) : ZMod D.length) + 1 = (d : ZMod D.length) := by
      norm_cast; exact congrArg (Nat.cast : ℕ → ZMod D.length) (by omega)
    calc (p + 1) + ((d - 1 : ℕ) : ZMod D.length)
        = p + (((d - 1 : ℕ) : ZMod D.length) + 1) := by ring
      _ = p + (q - p) := by rw [hd1, hcast]
      _ = q := by ring
  let A1' : B.Walk (dv D hD (p + 1)) (dv D hD q) := A1.copy rfl (by rw [hA1_end])
  have hA1'_p : A1'.IsPath := by
    rw [Walk.isPath_def]; change (A1.copy rfl _).support.Nodup
    rw [Walk.support_copy]; exact hA1_p.support_nodup
  have hA1'_l : A1'.length = d - 1 := by
    change (A1.copy rfl _).length = d - 1; rw [Walk.length_copy, hA1_l]
  have hA1'_s : ∀ z ∈ A1'.support,
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ d ∧ z = dv D hD (p + (s : ZMod D.length)) := by
    intro z hz
    have hz' : z ∈ A1.support := by
      change z ∈ (A1.copy rfl _).support at hz; rwa [Walk.support_copy] at hz
    obtain ⟨s, hsl, rfl⟩ := hA1_s z hz'
    refine ⟨s + 1, by omega, by omega, ?_⟩
    congr 1; push_cast; ring
  -- Arc `A2` from `q + 1` to `p` of length `D.length - d - 1`.
  obtain ⟨A2, hA2_p, hA2_l, hA2_s⟩ := dv_arc_path hD (q + 1) (D.length - d - 1) (by omega)
  have hA2_end : (q + 1) + ((D.length - d - 1 : ℕ) : ZMod D.length) = p := by
    have hcast : (d : ZMod D.length) = q - p := ZMod.natCast_zmod_val (q - p)
    have htot : ((D.length - d - 1 : ℕ) : ZMod D.length) + (d : ZMod D.length) + 1 =
        (D.length : ZMod D.length) := by
      norm_cast; exact congrArg (Nat.cast : ℕ → ZMod D.length) (by omega)
    have hzero : (D.length : ZMod D.length) = 0 := ZMod.natCast_self D.length
    have htot0 : ((D.length - d - 1 : ℕ) : ZMod D.length) + (q - p) + 1 = 0 := by
      rw [← hcast, htot, hzero]
    calc (q + 1) + ((D.length - d - 1 : ℕ) : ZMod D.length)
        = p + (((D.length - d - 1 : ℕ) : ZMod D.length) + (q - p) + 1) := by ring
      _ = p := by rw [htot0, add_zero]
  let A2' : B.Walk (dv D hD (q + 1)) (dv D hD p) := A2.copy rfl (by rw [hA2_end])
  have hA2'_p : A2'.IsPath := by
    rw [Walk.isPath_def]; change (A2.copy rfl _).support.Nodup
    rw [Walk.support_copy]; exact hA2_p.support_nodup
  have hA2'_l : A2'.length = D.length - d - 1 := by
    change (A2.copy rfl _).length = D.length - d - 1; rw [Walk.length_copy, hA2_l]
  have hA2'_s : ∀ z ∈ A2'.support,
      ∃ s : ℕ, d + 1 ≤ s ∧ s ≤ D.length ∧ z = dv D hD (p + (s : ZMod D.length)) := by
    intro z hz
    have hz' : z ∈ A2.support := by
      change z ∈ (A2.copy rfl _).support at hz; rwa [Walk.support_copy] at hz
    obtain ⟨s, hsl, rfl⟩ := hA2_s z hz'
    refine ⟨d + 1 + s, by omega, by omega, ?_⟩
    have hcast : (d : ZMod D.length) = q - p := ZMod.natCast_zmod_val (q - p)
    congr 1; push_cast; rw [hcast]; ring
  -- `A1'` and `A2'` are vertex-disjoint.
  have hA1A2_disj : ∀ z ∈ A1'.support, z ∉ A2'.support := by
    intro z hz1 hz2
    obtain ⟨s1, hs1_1, hs1_2, rfl⟩ := hA1'_s z hz1
    obtain ⟨s2, hs2_1, hs2_2, hEq⟩ := hA2'_s _ hz2
    have hmod : (s1 : ZMod D.length) = (s2 : ZMod D.length) :=
      add_left_cancel (dv_injective hD hEq)
    have hval1 : ((s1 : ZMod D.length)).val = s1 := ZMod.val_natCast_of_lt (by omega)
    by_cases hs2_eq : s2 = D.length
    · subst hs2_eq
      rw [ZMod.natCast_self] at hmod
      have := congrArg ZMod.val hmod
      rw [hval1, ZMod.val_zero] at this; omega
    · have hval2 : ((s2 : ZMod D.length)).val = s2 := ZMod.val_natCast_of_lt (by omega)
      have := congrArg ZMod.val hmod
      rw [hval1, hval2] at this; omega
  -- Path `P1 : dv (p + 1) → dv p` via `A1'`, `r₁` (`q → r₁ → p`).
  let leg1 : B.Walk (dv D hD q) (dv D hD p) :=
    Walk.cons hr₁q.symm (Walk.cons hpr₁.symm .nil)
  have hleg1_p : leg1.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
    · simp only [Walk.support_nil, List.mem_singleton]; exact hpr₁.ne.symm
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨hr₁q.ne.symm, fun h ↦ hpq (dv_injective hD h).symm⟩
  let P1 : B.Walk (dv D hD (p + 1)) (dv D hD p) := A1'.append leg1
  have hP1_p : P1.IsPath := walk_append_isPath_heavy hA1'_p hleg1_p fun z hz1 hz2 ↦ by
    simp only [leg1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz2
    rcases hz2 with hz_q | hz_r1 | hz_p
    · exact hz_q
    · obtain ⟨s, _, _, hEq⟩ := hA1'_s z hz1
      exact (hr₁ (hz_r1 ▸ hEq ▸ dv_mem_support hD _)).elim
    · exact (hA1A2_disj z hz1 (hz_p ▸ A2'.end_mem_support)).elim
  -- Path `P2 : dv p → dv (p + 1)` via `A2'.reverse`, `r₂` (`q + 1 → r₂ → p + 1`).
  let leg2 : B.Walk (dv D hD (q + 1)) (dv D hD (p + 1)) :=
    Walk.cons hr₂q1.symm (Walk.cons hp1r₂.symm .nil)
  have hleg2_p : leg2.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
    · simp only [Walk.support_nil, List.mem_singleton]; exact hp1r₂.ne.symm
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨hr₂q1.ne.symm, fun h ↦ hpq (add_right_cancel (dv_injective hD h)).symm⟩
  let P2 : B.Walk (dv D hD p) (dv D hD (p + 1)) := A2'.reverse.append leg2
  have hP2_p : P2.IsPath := walk_append_isPath_heavy hA2'_p.reverse hleg2_p fun z hz1 hz2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    simp only [leg2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz2
    rcases hz2 with hz_q1 | hz_r2 | hz_p1
    · exact hz_q1
    · obtain ⟨s, _, _, hEq⟩ := hA2'_s z hz1
      exact (hr₂ (hz_r2 ▸ hEq ▸ dv_mem_support hD _)).elim
    · exact (hA1A2_disj z (hz_p1 ▸ A1'.start_mem_support) hz1).elim
  have hcyc : (P1.append P2).IsCycle := by
    refine isCycle_append_of_disjoint_internal hP1_p hP2_p ?_ ?_ ?_
    · dsimp only [P1, leg1]; rw [Walk.length_append, hA1'_l]; simp
    · dsimp only [P2, leg2]; rw [Walk.length_append, Walk.length_reverse, hA2'_l]; simp
    · intro z hz1 hz2
      dsimp only [P1, P2] at hz1 hz2
      rw [Walk.support_append, List.mem_append] at hz1 hz2
      have hz1' : z ∈ A1'.support ∨ z = r₁ ∨ z = dv D hD p := by
        rcases hz1 with h | h
        · exact Or.inl h
        · right; simpa [leg1] using h
      have hz2' : z ∈ A2'.support ∨ z = r₂ ∨ z = dv D hD (p + 1) := by
        rcases hz2 with h | h
        · rw [Walk.support_reverse, List.mem_reverse] at h; exact Or.inl h
        · right; simpa [leg2] using h
      rcases hz1' with h1 | hz_r1 | hz_p
      · rcases hz2' with h2 | hz_r2 | hz_p1
        · exact (hA1A2_disj z h1 h2).elim
        · obtain ⟨_, _, _, hEq⟩ := hA1'_s z h1
          exact (hr₂ (hz_r2 ▸ hEq ▸ dv_mem_support hD _)).elim
        · exact Or.inl hz_p1
      · rcases hz2' with h2 | hz_r2 | hz_p1
        · obtain ⟨_, _, _, hEq⟩ := hA2'_s z h2
          exact (hr₁ (hz_r1 ▸ hEq ▸ dv_mem_support hD _)).elim
        · exact (hrne (hz_r1.symm.trans hz_r2)).elim
        · exact (hr₁ (hz_r1 ▸ hz_p1 ▸ dv_mem_support hD _)).elim
      · exact Or.inr hz_p
  have hle := hmax _ _ hcyc
  have hlen : (P1.append P2).length = D.length + 2 := by
    dsimp only [P1, P2, leg1, leg2]
    rw [Walk.length_append, Walk.length_append, Walk.length_append, Walk.length_reverse,
      hA1'_l, hA2'_l]
    simp; omega
  omega

/-- Shifted-pairing interval sum bound: if `f0(i) + f1(i + 1) ≤ 2` for all `i ∈ [a, b - 1]`,
then `∑ i ∈ Icc a b, (f0 i + f1 i) ≤ 2 * (b - a) + f1 a + f0 b`. -/
private lemma sum_Icc_le_of_shifted_pair {f0 f1 : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hpair : ∀ i : ℕ, a ≤ i → i < b → f0 i + f1 (i + 1) ≤ 2) :
    ∑ i ∈ Finset.Icc a b, (f0 i + f1 i) ≤ 2 * (b - a) + f1 a + f0 b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp [Finset.Icc_self]; omega
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [Finset.Icc_self]; omega
    · have hab' : a ≤ b := by omega
      have hih := ih hab' (fun i hi1 hi2 ↦ hpair i hi1 (by omega))
      have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hp := hpair b hab' (by omega)
      omega

/-- **Empty-`M`-arc path bound**: in a finite simple graph `B` with a longest simple cycle `D` of
length `t ≥ q + 2` (`4 ≤ q`) and a threshold-`q` Menger matching `(P, R)` with empty reachable
exterior (`Q = ∅`), any two distinct vertices `x, y ∈ M = U_D ∪ {a i}` whose open forward arc
`I = (x, y)` on `D` avoids `M` are connected by a simple `(x, y)`-path in `B` of length at least
`q` whose vertices outside `D` lie in `{r j | a j ∈ B_int}` (hence disjoint from the Menger paths
attached at `x` and `y`). -/
theorem exists_isPath_length_ge_of_empty_M_arc [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q : ℕ} (hq : 4 ≤ q) (ht : q + 2 ≤ D.length)
    {k : ℕ} {a b : Fin k → V} {P : ∀ i : Fin k, B.Walk (a i) (b i)}
    {R : Finset V} {r : Fin k → V}
    (hR_not_UD : ∀ x ∈ R, x ∉ (Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset)
    (ha_WD : ∀ i : Fin k, a i ∈ D.support.toFinset \
      ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset))
    (hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support)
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
    {x_idx y_idx : ZMod D.length} (hxy : x_idx ≠ y_idx)
    (harc_empty : ∀ c : ℕ, 0 < c → c < (y_idx - x_idx).val →
      dv D hD (x_idx + (c : ZMod D.length)) ∉
        ((Finset.univ.filter fun v : V ↦ B.degree v ≤ q) ∩ D.support.toFinset) ∧
      ∀ i : Fin k, a i ≠ dv D hD (x_idx + (c : ZMod D.length))) :
    ∃ Q : B.Walk (dv D hD x_idx) (dv D hD y_idx), Q.IsPath ∧ q ≤ Q.length ∧
      ∀ z ∈ Q.support, z ∈ D.support ∨
        ∃ i : Fin k, z = r i ∧ a i ≠ dv D hD x_idx ∧ a i ≠ dv D hD y_idx := by
  classical
  have : NeZero D.length := ⟨by omega⟩
  have : Fact (1 < D.length) := ⟨by omega⟩
  let t := D.length
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ q
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  let Rout : Finset V := R \ WD
  have hRout_not_D : ∀ z ∈ Rout, z ∉ D.support := by
    intro z hz hzD
    have hzR := (Finset.mem_sdiff.mp hz).1
    have hznotWD := (Finset.mem_sdiff.mp hz).2
    exact hznotWD (Finset.mem_sdiff.mpr ⟨(hDset_mem z).mpr hzD, hR_not_UD z hzR⟩)
  set rlen := (y_idx - x_idx).val
  have hrlen_pos : 0 < rlen := by
    by_contra h0
    have hz : (y_idx - x_idx).val = 0 := by omega
    have hsub0 : y_idx - x_idx = 0 := ZMod.val_injective t (by simpa using hz)
    exact hxy (sub_eq_zero.mp hsub0).symm
  have hrlen_lt : rlen < t := ZMod.val_lt (y_idx - x_idx)
  -- Quick exit 1: forward arc `x_idx → y_idx` already has length `≥ q`.
  by_cases hfwd_ge : q ≤ rlen
  · obtain ⟨arc, hp, hl, hsupp⟩ := dv_arc_path hD x_idx rlen hrlen_lt
    have hend : x_idx + (rlen : ZMod t) = y_idx := by
      have hcast : (rlen : ZMod t) = y_idx - x_idx := ZMod.natCast_zmod_val (y_idx - x_idx)
      rw [hcast]; ring
    let Q : B.Walk (dv D hD x_idx) (dv D hD y_idx) := arc.copy rfl (by rw [hend])
    refine ⟨Q, ?_, ?_, fun z hz ↦ Or.inl ?_⟩
    · rw [Walk.isPath_def]; change (arc.copy rfl _).support.Nodup
      rw [Walk.support_copy]; exact hp.support_nodup
    · change (arc.copy rfl _).length ≥ q; rw [Walk.length_copy, hl]; exact hfwd_ge
    · have hz' : z ∈ arc.support := by
        change z ∈ (arc.copy rfl _).support at hz; rwa [Walk.support_copy] at hz
      obtain ⟨_, _, rfl⟩ := hsupp z hz'
      exact dv_mem_support hD _
  -- Quick exit 2: backward arc `x_idx ← y_idx` (length `t - rlen`) already has length `≥ q`.
  by_cases hbwd_ge : q ≤ t - rlen
  · obtain ⟨arc, hp, hl, hsupp⟩ := dv_arc_path hD y_idx (t - rlen) (by omega)
    have hend : y_idx + ((t - rlen : ℕ) : ZMod t) = x_idx := by
      have hcast : (rlen : ZMod t) = y_idx - x_idx := ZMod.natCast_zmod_val (y_idx - x_idx)
      have htot : ((t - rlen : ℕ) : ZMod t) + (rlen : ZMod t) = (t : ZMod t) := by
        norm_cast; exact congrArg (Nat.cast : ℕ → ZMod t) (by omega)
      have hzero : (t : ZMod t) = 0 := ZMod.natCast_self t
      have htot0 : ((t - rlen : ℕ) : ZMod t) + (y_idx - x_idx) = 0 := by
        rw [← hcast, htot, hzero]
      calc y_idx + ((t - rlen : ℕ) : ZMod t)
          = x_idx + (((t - rlen : ℕ) : ZMod t) + (y_idx - x_idx)) := by ring
        _ = x_idx := by rw [htot0, add_zero]
    let Q : B.Walk (dv D hD x_idx) (dv D hD y_idx) := (arc.copy rfl (by rw [hend])).reverse
    refine ⟨Q, ?_, ?_, fun z hz ↦ Or.inl ?_⟩
    · rw [Walk.isPath_def]; change (arc.copy rfl _).reverse.support.Nodup
      rw [Walk.support_reverse, List.nodup_reverse, Walk.support_copy]; exact hp.support_nodup
    · change (arc.copy rfl _).reverse.length ≥ q
      rw [Walk.length_reverse, Walk.length_copy, hl]; exact hbwd_ge
    · change z ∈ (arc.copy rfl _).reverse.support at hz
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      obtain ⟨s, _, rfl⟩ := hsupp z hz
      exact dv_mem_support hD _
  -- Main regime: `3 ≤ rlen ≤ q - 1`, `2 ≤ s := t - rlen - 1 ≤ q - 2`, `q + 1 ≤ rlen + s`.
  set s := t - rlen - 1
  have hrlen_ge3 : 3 ≤ rlen := by omega
  have hrlen_le : rlen ≤ q - 1 := by omega
  have hs_ge2 : 2 ≤ s := by omega
  have hs_le : s ≤ q - 2 := by omega
  have hts1 : q + 1 ≤ rlen + s := by omega
  -- Coordinates shifted by `u_idx := x_idx + 1`:
  -- `pos 0 = u_idx`, `pos 1 = v_idx`, `pos (rlen - 1) = y_idx`, `pos (rlen + s) = x_idx`.
  let u_idx : ZMod t := x_idx + 1
  let pos : ℕ → ZMod t := fun n ↦ u_idx + (n : ZMod t)
  have hpos_inj : ∀ i j : ℕ, i < t → j < t → pos i = pos j → i = j := by
    intro i j hi hj hEq
    have h1 : (i : ZMod t) = (j : ZMod t) := add_left_cancel hEq
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h2
  have hpos_x : pos (rlen + s) = x_idx := by
    dsimp only [pos, u_idx]
    have h1 : ((rlen + s : ℕ) : ZMod t) + 1 = (t : ZMod t) := by
      norm_cast; exact congrArg (Nat.cast : ℕ → ZMod t) (by omega)
    have h0 : (t : ZMod t) = 0 := ZMod.natCast_self t
    calc (x_idx + 1) + ((rlen + s : ℕ) : ZMod t)
        = x_idx + (((rlen + s : ℕ) : ZMod t) + 1) := by ring
      _ = x_idx := by rw [h1, h0, add_zero]
  have hpos_y : pos (rlen - 1) = y_idx := by
    dsimp only [pos, u_idx]
    have hcast : (rlen : ZMod t) = y_idx - x_idx := ZMod.natCast_zmod_val (y_idx - x_idx)
    have h1 : ((rlen - 1 : ℕ) : ZMod t) + 1 = (rlen : ZMod t) := by
      norm_cast; exact congrArg (Nat.cast : ℕ → ZMod t) (by omega)
    calc (x_idx + 1) + ((rlen - 1 : ℕ) : ZMod t)
        = x_idx + (((rlen - 1 : ℕ) : ZMod t) + 1) := by ring
      _ = x_idx + (y_idx - x_idx) := by rw [h1, hcast]
      _ = y_idx := by ring
  have hpos_I_empty : ∀ c : ℕ, c < rlen - 1 →
      dv D hD (pos c) ∉ UD ∧ ∀ i : Fin k, a i ≠ dv D hD (pos c) := by
    intro c hc
    have hEq : pos c = x_idx + ((c + 1 : ℕ) : ZMod t) := by
      dsimp only [pos, u_idx]; push_cast; ring
    rw [hEq]
    exact harc_empty (c + 1) (by omega) (by omega)
  -- `u := dv (pos 0)` and `v := dv (pos 1)` lie in `WD \ R`.
  have hpos_WD_notR : ∀ c : ℕ, c < rlen - 1 → dv D hD (pos c) ∈ WD \ R := by
    intro c hc
    obtain ⟨hnotUD, hnotA⟩ := hpos_I_empty c hc
    have hWD : dv D hD (pos c) ∈ WD :=
      Finset.mem_sdiff.mpr ⟨(hDset_mem _).mpr (dv_mem_support hD _), hnotUD⟩
    refine Finset.mem_sdiff.mpr ⟨hWD, fun hR ↦ ?_⟩
    rw [hR_eq_img] at hR
    rcases Finset.mem_image.mp hR with ⟨i, _, hi⟩
    have haeq : dv D hD (pos c) = a i :=
      hP_meet_D i _ (hi ▸ hr_supp i) ((hDset_mem _).mpr (dv_mem_support hD _))
    exact hnotA i haeq.symm
  have hu_WD : dv D hD (pos 0) ∈ WD \ R := hpos_WD_notR 0 (by omega)
  have hv_WD : dv D hD (pos 1) ∈ WD \ R := hpos_WD_notR 1 (by omega)
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hj_st : a i ∈ (P j).support := by
      have h : ∀ u : V, u = a j → u ∈ (P j).support := by
        rintro _ rfl; exact (P j).start_mem_support
      exact h (a i) hij
    exact List.disjoint_left.mp (hP_disj hne) (P i).start_mem_support hj_st
  let idxA : Fin k → ZMod t := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose
  have hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose_spec
  have hidxA_inj : Function.Injective idxA := fun i j h ↦
    ha_inj ((hidxA_eq i).symm.trans ((congrArg (dv D hD) h).trans (hidxA_eq j)))
  -- Neighborhood and 2-step sets of `u = dv (pos 0)` and `v = dv (pos 1)`.
  let N0 : Finset (ZMod t) := Finset.univ.filter fun p ↦ B.Adj (dv D hD (pos 0)) (dv D hD p)
  let N1 : Finset (ZMod t) := Finset.univ.filter fun p ↦ B.Adj (dv D hD (pos 1)) (dv D hD p)
  let Z0 : Finset (ZMod t) :=
    (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj (dv D hD (pos 0)) (r i)).image idxA
  let Z1 : Finset (ZMod t) :=
    (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj (dv D hD (pos 1)) (r i)).image idxA
  have hZ0_spec : ∀ p ∈ Z0, ∃ i : Fin k, idxA i = p ∧ r i ∈ Rout ∧
      B.Adj (dv D hD (pos 0)) (r i) ∧ B.Adj (r i) (dv D hD p) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨i, rfl, hiR, hiA, ?_⟩
    rw [hidxA_eq i]; exact (har_adj i hiR).symm
  have hZ1_spec : ∀ p ∈ Z1, ∃ i : Fin k, idxA i = p ∧ r i ∈ Rout ∧
      B.Adj (dv D hD (pos 1)) (r i) ∧ B.Adj (r i) (dv D hD p) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨i, rfl, hiR, hiA, ?_⟩
    rw [hidxA_eq i]; exact (har_adj i hiR).symm
  -- Degree lower bounds: `q + 1 ≤ N0.card + Z0.card` and `q + 1 ≤ N1.card + Z1.card`.
  have hdeg_ge : ∀ (c : ℕ) (hc : c < rlen - 1),
      q + 1 ≤ (Finset.univ.filter fun p : ZMod t ↦ B.Adj (dv D hD (pos c)) (dv D hD p)).card +
        ((Finset.univ.filter fun i : Fin k ↦
          r i ∈ Rout ∧ B.Adj (dv D hD (pos c)) (r i)).image idxA).card := by
    intro c hc
    have hw := hpos_WD_notR c hc
    have hnotU : dv D hD (pos c) ∉ U := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_inter.mpr ⟨h, (hDset_mem _).mpr (dv_mem_support hD _)⟩)
    have hdeg : q + 1 ≤ B.degree (dv D hD (pos c)) := by
      by_contra hlt; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hND : (Finset.univ.filter fun p : ZMod t ↦ B.Adj (dv D hD (pos c)) (dv D hD p)).card =
        (B.neighborFinset (dv D hD (pos c)) ∩ Dset).card := by
      refine Finset.card_bij (fun p _ ↦ dv D hD p) ?_ (fun _ _ _ _ h ↦ dv_injective hD h) ?_
      · intro p hp
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hp).2,
          (hDset_mem _).mpr (dv_mem_support hD p)⟩
      · intro y hy
        obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
        obtain ⟨p, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset _ _).mp hyN⟩, rfl⟩
    have hZR : ((Finset.univ.filter fun i : Fin k ↦
          r i ∈ Rout ∧ B.Adj (dv D hD (pos c)) (r i)).image idxA).card =
        (B.neighborFinset (dv D hD (pos c)) ∩ Rout).card := by
      rw [Finset.card_image_of_injective _ hidxA_inj]
      refine Finset.card_bij (fun i _ ↦ r i) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_
      · intro i hi
        obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr hiA, hiR⟩
      · intro y hy
        obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
        have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
        rw [hR_eq_img] at hyR'
        rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset _ _).mp hyN⟩, rfl⟩
    have hsub : B.neighborFinset (dv D hD (pos c)) ⊆
        (B.neighborFinset (dv D hD (pos c)) ∩ Dset) ∪
          (B.neighborFinset (dv D hD (pos c)) ∩ Rout) := by
      intro y hy
      rcases hWD_nbr_sub _ hw y ((B.mem_neighborFinset _ _).mp hy) with hyD | hyR
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyR⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, ← hND, ← hZR] at hcard
    omega
  have hd0_ge : q + 1 ≤ N0.card + Z0.card := hdeg_ge 0 (by omega)
  have hd1_ge : q + 1 ≤ N1.card + Z1.card := hdeg_ge 1 (by omega)
  -- Local exclusions from `hDmax`:
  -- 1) `Z0 ∩ Z1 = ∅`
  have hZ0_disj_Z1 : Disjoint Z0 Z1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    obtain ⟨i0, hi0, hi0R, hu0, _⟩ := hZ0_spec p hp0
    obtain ⟨i1, hi1, _, hv1, _⟩ := hZ1_spec p hp1
    have hi_eq : i0 = i1 := hidxA_inj (hi0.trans hi1.symm)
    subst hi_eq
    have hne : pos 0 ≠ pos 1 := fun h ↦ by
      have := hpos_inj 0 1 (by omega) (by omega) h; omega
    have hgap := dv_forward_gap_ge hD hDmax hne hu0 hv1.symm .nil Walk.IsPath.nil
      (by simp [hRout_not_D _ hi0R])
    have hdiff : (pos 1 - pos 0).val = 1 := by
      have h1 : pos 1 - pos 0 = (1 : ZMod t) := by dsimp only [pos]; push_cast; ring
      rw [h1]; exact ZMod.val_one t
    omega
  -- 2) `(Z0 + 1) ∩ (N1 ∪ Z1) = ∅` and `(Z1 - 1) ∩ (N0 ∪ Z0) = ∅`:
  have hZ0_succ_not_N1 : ∀ p ∈ Z0, p + 1 ∉ N1 := by
    intro p hp0 hp1
    obtain ⟨i, _, hiR, hur, hrp⟩ := hZ0_spec p hp0
    have hadj : B.Adj (dv D hD (pos 0 + 1)) (dv D hD (p + 1)) := by
      have h1 : pos 0 + 1 = pos 1 := by dsimp only [pos]; push_cast; ring
      rw [h1]; exact (Finset.mem_filter.mp hp1).2
    exact not_adj_succ_of_external_two_path hD hDmax (hRout_not_D _ hiR) hur hrp hadj
  have hZ1_pred_not_N0 : ∀ p ∈ Z1, p - 1 ∉ N0 := by
    intro p hp1 hp0
    obtain ⟨i, _, hiR, hvr, hrp⟩ := hZ1_spec p hp1
    have hadj : B.Adj (dv D hD (pos 1 - 1)) (dv D hD (p - 1)) := by
      have h1 : pos 1 - 1 = pos 0 := by dsimp only [pos]; push_cast; ring
      rw [h1]; exact (Finset.mem_filter.mp hp0).2
    exact not_adj_pred_of_external_two_path hD hDmax (hRout_not_D _ hiR) hvr hrp hadj
  have hZ0_succ_not_Z1 : ∀ p ∈ Z0, p + 1 ∉ Z1 := by
    intro p hp0 hp1
    obtain ⟨i0, hi0, hi0R, hu0, hr0p⟩ := hZ0_spec p hp0
    obtain ⟨i1, hi1, hi1R, hv1, hr1p1⟩ := hZ1_spec (p + 1) hp1
    have hrne : r i0 ≠ r i1 := fun hEq ↦ by
      have hi_eq : i0 = i1 := hr_inj hEq
      have hp_eq : p = p + 1 := hi0.symm.trans ((congrArg idxA hi_eq).trans hi1)
      have h10 : (1 : ZMod t) = 0 := by
        simpa using congrArg (fun z : ZMod t ↦ z - p) hp_eq.symm
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one t] at hv; omega
    have hv1' : B.Adj (dv D hD (pos 0 + 1)) (r i1) := by
      have h1 : pos 0 + 1 = pos 1 := by dsimp only [pos]; push_cast; ring
      rwa [h1]
    have hne_0p : pos 0 ≠ p := fun hEq ↦
      (hpos_I_empty 0 (by omega)).2 i0 (by rw [← hidxA_eq i0, hi0, hEq])
    exact not_external_two_path_succ hD hDmax hne_0p (hRout_not_D _ hi0R) (hRout_not_D _ hi1R) hrne
      hu0 hr0p hv1' hr1p1
  -- Weight functions `f0`, `f1` and universal shifted-pairing bound `f0 p + f1 (p + 1) ≤ 2`.
  let f0 : ZMod t → ℕ := fun p ↦ (if p ∈ N0 then 1 else 0) + (if p ∈ Z0 then 1 else 0)
  let f1 : ZMod t → ℕ := fun p ↦ (if p ∈ N1 then 1 else 0) + (if p ∈ Z1 then 1 else 0)
  have hpair_univ : ∀ p : ZMod t, f0 p + f1 (p + 1) ≤ 2 := by
    intro p
    dsimp only [f0, f1]
    by_cases hp0 : p ∈ Z0
    · have h1 : p + 1 ∉ N1 := hZ0_succ_not_N1 p hp0
      have h2 : p + 1 ∉ Z1 := hZ0_succ_not_Z1 p hp0
      simp only [hp0, ↓reduceIte, h1, h2]
      split_ifs <;> omega
    · by_cases hp1 : p + 1 ∈ Z1
      · have h1 : p ∉ N0 := by
          have := hZ1_pred_not_N0 (p + 1) hp1; simpa using this
        simp only [hp0, ↓reduceIte, hp1, h1]
        split_ifs <;> omega
      · simp only [hp0, ↓reduceIte, hp1]
        split_ifs <;> omega
  -- `pos c ∉ Z0` and `pos c ∉ Z1` for all `c < rlen - 1` (empty-`M`-arc property!).
  have hI_not_Z0 : ∀ c : ℕ, c < rlen - 1 → pos c ∉ Z0 := by
    intro c hc hmem
    obtain ⟨i, hi, _, _, _⟩ := hZ0_spec (pos c) hmem
    exact (hpos_I_empty c hc).2 i ((hidxA_eq i).symm.trans (congrArg (dv D hD) hi))
  have hI_not_Z1 : ∀ c : ℕ, c < rlen - 1 → pos c ∉ Z1 := by
    intro c hc hmem
    obtain ⟨i, hi, _, _, _⟩ := hZ1_spec (pos c) hmem
    exact (hpos_I_empty c hc).2 i ((hidxA_eq i).symm.trans (congrArg (dv D hD) hi))
  -- Total sum identity: `∑ c, (f0 (pos c) + f1 (pos c)) = N0.card + Z0.card + N1.card + Z1.card`.
  have hpos_bij : (Finset.range t).image pos = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn (fun i hi j hj h ↦
      hpos_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h),
      Finset.card_range, ZMod.card]
  have hsum_set : ∀ S : Finset (ZMod t),
      ∑ c ∈ Finset.range t, (if pos c ∈ S then (1 : ℕ) else 0) = S.card := by
    intro S
    have h1 := Finset.sum_image (f := fun p : ZMod t ↦ if p ∈ S then (1 : ℕ) else 0)
      (s := Finset.range t) (g := pos)
      (fun i hi j hj h ↦ hpos_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    rw [hpos_bij] at h1
    rw [← h1]
    simp
  have hsum_all : ∑ c ∈ Finset.range t, (f0 (pos c) + f1 (pos c)) =
      N0.card + Z0.card + N1.card + Z1.card := by
    have h1 : ∀ c, f0 (pos c) + f1 (pos c) =
        ((if pos c ∈ N0 then 1 else 0) + (if pos c ∈ Z0 then 1 else 0)) +
        ((if pos c ∈ N1 then 1 else 0) + (if pos c ∈ Z1 then 1 else 0)) := fun _ ↦ rfl
    simp_rw [h1, Finset.sum_add_distrib, hsum_set]; omega
  -- Split `range t` into `A_idx := range rlen ∪ {rlen + s}` and `B_idx := Ico rlen (rlen + s)`.
  have hrange_split :
      ∑ c ∈ Finset.range t, (f0 (pos c) + f1 (pos c)) =
        (∑ c ∈ Finset.range rlen, (f0 (pos c) + f1 (pos c))) +
        (f0 (pos (rlen + s)) + f1 (pos (rlen + s))) +
        (∑ i ∈ Finset.range s, (f0 (pos (rlen + i)) + f1 (pos (rlen + i)))) := by
    have hsplit1 : Finset.range t = insert (rlen + s) (Finset.range (rlen + s)) := by
      have ht_eq : t = (rlen + s) + 1 := by omega
      rw [ht_eq, Finset.range_add_one]
    rw [hsplit1, Finset.sum_insert (by simp)]
    rw [Finset.sum_range_add]
    omega
  -- Helper: build legs `dv (pos 0) → dv (pos (rlen + i))` and `dv (pos 1) → dv (pos (rlen + j))`.
  let e0 : ℕ → ℕ := fun i ↦ if pos (rlen + i) ∈ Z0 then 1 else 0
  let e1 : ℕ → ℕ := fun j ↦ if pos (rlen + j) ∈ Z1 then 1 else 0
  have hex_leg0 : ∀ i : ℕ, i < s → pos (rlen + i) ∈ N0 ∪ Z0 →
      ∃ L0 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen + i))),
        L0.IsPath ∧ L0.length = 1 + e0 i ∧
        (∀ z ∈ L0.support, z = dv D hD (pos 0) ∨ z = dv D hD (pos (rlen + i)) ∨
          ∃ m : Fin k, z = r m ∧ r m ∈ Rout ∧ idxA m = pos (rlen + i) ∧
            pos (rlen + i) ∈ Z0) := by
    intro i hi hmem
    by_cases hz0 : pos (rlen + i) ∈ Z0
    · obtain ⟨m, hm, hmR, hum, hmp⟩ := hZ0_spec _ hz0
      let L0 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen + i))) :=
        Walk.cons hum (Walk.cons hmp .nil)
      have hne0 : dv D hD (pos 0) ≠ dv D hD (pos (rlen + i)) := fun h ↦ by
        have := hpos_inj 0 (rlen + i) (by omega) (by omega) (dv_injective hD h); omega
      refine ⟨L0, ?_, ?_, fun z hz ↦ ?_⟩
      · refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
        · simp only [Walk.support_nil, List.mem_singleton]; exact hmp.ne
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨hum.ne, hne0⟩
      · simp [L0, e0, hz0]
      · simp only [L0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨m, rfl, hmR, hm, hz0⟩)
        · exact Or.inr (Or.inl rfl)
    · have hn0 : pos (rlen + i) ∈ N0 := (Finset.mem_union.mp hmem).resolve_right hz0
      have hadj : B.Adj (dv D hD (pos 0)) (dv D hD (pos (rlen + i))) := (Finset.mem_filter.mp hn0).2
      refine ⟨Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), ?_, ?_⟩
      · simp [e0, hz0]
      · intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  have hex_leg1 : ∀ j : ℕ, j < s → pos (rlen + j) ∈ N1 ∪ Z1 →
      ∃ L1 : B.Walk (dv D hD (pos 1)) (dv D hD (pos (rlen + j))),
        L1.IsPath ∧ L1.length = 1 + e1 j ∧
        (∀ z ∈ L1.support, z = dv D hD (pos 1) ∨ z = dv D hD (pos (rlen + j)) ∨
          ∃ m : Fin k, z = r m ∧ r m ∈ Rout ∧ idxA m = pos (rlen + j) ∧
            pos (rlen + j) ∈ Z1) := by
    intro j hj hmem
    by_cases hz1 : pos (rlen + j) ∈ Z1
    · obtain ⟨m, hm, hmR, hvm, hmp⟩ := hZ1_spec _ hz1
      let L1 : B.Walk (dv D hD (pos 1)) (dv D hD (pos (rlen + j))) :=
        Walk.cons hvm (Walk.cons hmp .nil)
      have hne1 : dv D hD (pos 1) ≠ dv D hD (pos (rlen + j)) := fun h ↦ by
        have := hpos_inj 1 (rlen + j) (by omega) (by omega) (dv_injective hD h); omega
      refine ⟨L1, ?_, ?_, fun z hz ↦ ?_⟩
      · refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
        · simp only [Walk.support_nil, List.mem_singleton]; exact hmp.ne
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨hvm.ne, hne1⟩
      · simp [L1, e1, hz1]
      · simp only [L1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨m, rfl, hmR, hm, hz1⟩)
        · exact Or.inr (Or.inl rfl)
    · have hn1 : pos (rlen + j) ∈ N1 := (Finset.mem_union.mp hmem).resolve_right hz1
      have hadj : B.Adj (dv D hD (pos 1)) (dv D hD (pos (rlen + j))) := (Finset.mem_filter.mp hn1).2
      refine ⟨Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), ?_, ?_⟩
      · simp [e1, hz1]
      · intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  -- Helper: arc between `pos c₁` and `pos c₂` (`c₁ ≤ c₂ < t`) along `D`.
  have hex_arc : ∀ c₁ c₂ : ℕ, c₁ ≤ c₂ → c₂ < t →
      ∃ arc : B.Walk (dv D hD (pos c₁)) (dv D hD (pos c₂)),
        arc.IsPath ∧ arc.length = c₂ - c₁ ∧
        ∀ z ∈ arc.support, ∃ c : ℕ, c₁ ≤ c ∧ c ≤ c₂ ∧ z = dv D hD (pos c) := by
    intro c₁ c₂ hle hlt
    obtain ⟨arc, hp, hl, hs⟩ := dv_arc_path hD (pos c₁) (c₂ - c₁) (by omega)
    have hend : pos c₁ + ((c₂ - c₁ : ℕ) : ZMod t) = pos c₂ := by
      dsimp only [pos]
      have h1 : ((c₁ : ZMod t) + ((c₂ - c₁ : ℕ) : ZMod t)) = (c₂ : ZMod t) := by
        norm_cast; exact congrArg (Nat.cast : ℕ → ZMod t) (by omega)
      rw [add_assoc, h1]
    refine ⟨arc.copy rfl (by rw [hend]), ?_, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.isPath_def, Walk.support_copy]; exact hp.support_nodup
    · rw [Walk.length_copy, hl]
    · have hz' : z ∈ arc.support := by
        change z ∈ (arc.copy rfl _).support at hz; rwa [Walk.support_copy] at hz
      obtain ⟨δ, hδ, rfl⟩ := hs z hz'
      refine ⟨c₁ + δ, by omega, by omega, ?_⟩
      congr 1; dsimp only [pos]; push_cast; ring
  -- Helper: adjacent edge `dv (pos (rlen + s)) → dv (pos 0)` (i.e. `x_idx → u_idx`) and
  -- `dv (pos 0) → dv (pos 1)` (i.e. `u_idx → v_idx`).
  have hadj_of_len1 : ∀ {u w : V} (p : B.Walk u w), p.length = 1 → B.Adj u w := by
    intro u w p hp
    cases p with
    | nil => simp at hp
    | cons h tail =>
      cases tail with
      | nil => exact h
      | cons _ _ => simp at hp
  have hadj_x0 : B.Adj (dv D hD (pos (rlen + s))) (dv D hD (pos 0)) := by
    obtain ⟨arc, _, hl, _⟩ := dv_arc_path hD (pos (rlen + s)) 1 (by omega)
    have h1 : pos (rlen + s) + ((1 : ℕ) : ZMod t) = pos 0 := by
      rw [hpos_x]; dsimp only [pos, u_idx]; simp
    exact hadj_of_len1 (arc.copy rfl (by rw [h1])) (by rw [Walk.length_copy, hl])
  have hadj_01 : B.Adj (dv D hD (pos 0)) (dv D hD (pos 1)) := by
    obtain ⟨arc, _, hl, _⟩ := dv_arc_path hD (pos 0) 1 (by omega)
    have h1 : pos 0 + ((1 : ℕ) : ZMod t) = pos 1 := by dsimp only [pos]; simp
    exact hadj_of_len1 (arc.copy rfl (by rw [h1])) (by rw [Walk.length_copy, hl])
  -- Helper: prove the goal from any `(dv (pos (rlen + s)), dv (pos (rlen - 1)))`-path.
  have hfinish : ∀ (Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1)))),
      Q.IsPath → q ≤ Q.length →
      (∀ z ∈ Q.support, z ∈ D.support ∨
        ∃ m : Fin k, z = r m ∧ ∃ i : ℕ, i < s ∧ idxA m = pos (rlen + i)) →
      ∃ Q' : B.Walk (dv D hD x_idx) (dv D hD y_idx), Q'.IsPath ∧ q ≤ Q'.length ∧
        ∀ z ∈ Q'.support, z ∈ D.support ∨
          ∃ i : Fin k, z = r i ∧ a i ≠ dv D hD x_idx ∧ a i ≠ dv D hD y_idx := by
    intro Q hQp hQl hQs
    let Q' : B.Walk (dv D hD x_idx) (dv D hD y_idx) :=
      Q.copy (by rw [hpos_x]) (by rw [hpos_y])
    refine ⟨Q', ?_, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.isPath_def]; change (Q.copy _ _).support.Nodup
      rw [Walk.support_copy]; exact hQp.support_nodup
    · change (Q.copy _ _).length ≥ q; rw [Walk.length_copy]; exact hQl
    · have hz' : z ∈ Q.support := by
        change z ∈ (Q.copy _ _).support at hz; rwa [Walk.support_copy] at hz
      rcases hQs z hz' with hD' | ⟨m, rfl, i, hi, hm⟩
      · exact Or.inl hD'
      · refine Or.inr ⟨m, rfl, ?_, ?_⟩
        · intro hEq
          have h1 : pos (rlen + i) = pos (rlen + s) :=
            hm.symm.trans (dv_injective hD ((hidxA_eq m).trans (hEq.trans (by rw [hpos_x]))))
          have := hpos_inj (rlen + i) (rlen + s) (by omega) (by omega) h1; omega
        · intro hEq
          have h1 : pos (rlen + i) = pos (rlen - 1) :=
            hm.symm.trans (dv_injective hD ((hidxA_eq m).trans (hEq.trans (by rw [hpos_y]))))
          have := hpos_inj (rlen + i) (rlen - 1) (by omega) (by omega) h1; omega
  -- Assume for contradiction that no such `(x, y)`-path of length `≥ q` exists.
  by_contra hno
  -- Template 1: for any `i, j < s` with `pos (rlen + i) ∈ N0 ∪ Z0` and `pos (rlen + j) ∈ N1 ∪ Z1`,
  -- `rlen + 1 + (max i j - min i j) + e0 i + e1 j ≤ q - 1`.
  have hT1 : ∀ i j : ℕ, i < s → j < s →
      pos (rlen + i) ∈ N0 ∪ Z0 → pos (rlen + j) ∈ N1 ∪ Z1 →
      rlen + 1 + (max i j - min i j) + e0 i + e1 j ≤ q - 1 := by
    intro i j hi hj hS0 hS1
    by_contra hge
    obtain ⟨L0, hL0_p, hL0_l, hL0_s⟩ := hex_leg0 i hi hS0
    obtain ⟨L1, hL1_p, hL1_l, hL1_s⟩ := hex_leg1 j hj hS1
    obtain ⟨arcA, hA_p, hA_l, hA_s⟩ := hex_arc 1 (rlen - 1) (by omega) (by omega)
    obtain ⟨arcB_raw, hBr_p, hBr_l, hBr_s⟩ :=
      hex_arc (rlen + min i j) (rlen + max i j) (by omega) (by omega)
    -- Build `arcB : dv (pos (rlen + i)) → dv (pos (rlen + j))` (forward or reverse).
    have hex_arcB : ∃ arcB : B.Walk (dv D hD (pos (rlen + i))) (dv D hD (pos (rlen + j))),
        arcB.IsPath ∧ arcB.length = max i j - min i j ∧
        ∀ z ∈ arcB.support,
          ∃ c : ℕ, rlen + min i j ≤ c ∧ c ≤ rlen + max i j ∧ z = dv D hD (pos c) := by
      by_cases hij : i ≤ j
      · have hmin : min i j = i := min_eq_left hij
        have hmax' : max i j = j := max_eq_right hij
        refine ⟨arcB_raw.copy (by rw [hmin]) (by rw [hmax']), ?_, ?_, fun z hz ↦ ?_⟩
        · rw [Walk.isPath_def, Walk.support_copy]; exact hBr_p.support_nodup
        · rw [Walk.length_copy, hBr_l]; omega
        · have hz' : z ∈ arcB_raw.support := by
            change z ∈ (arcB_raw.copy _ _).support at hz; rwa [Walk.support_copy] at hz
          exact hBr_s z hz'
      · have hmin : min i j = j := min_eq_right (by omega)
        have hmax' : max i j = i := max_eq_left (by omega)
        refine ⟨(arcB_raw.copy (by rw [hmin]) (by rw [hmax'])).reverse, ?_, ?_, fun z hz ↦ ?_⟩
        · rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_copy]
          exact hBr_p.support_nodup
        · rw [Walk.length_reverse, Walk.length_copy, hBr_l]; omega
        · change z ∈ (arcB_raw.copy _ _).reverse.support at hz
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
          exact hBr_s z hz
    obtain ⟨arcB, hB_p, hB_l, hB_s⟩ := hex_arcB
    -- Assemble `Q = x → 0 →[L0] b_i →[arcB] b_j →[L1.reverse] 1 →[arcA] y`.
    let Q1 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen + j))) := L0.append arcB
    have hQ1_p : Q1.IsPath := walk_append_isPath_heavy hL0_p hB_p fun z hz1 hz2 ↦ by
      obtain ⟨c, hc1, hc2, rfl⟩ := hB_s z hz2
      rcases hL0_s _ hz1 with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
      · have := hpos_inj c 0 (by omega) (by omega) (dv_injective hD hEq); omega
      · exact hEq
      · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q2 : B.Walk (dv D hD (pos 0)) (dv D hD (pos 1)) := Q1.append L1.reverse
    have hQ2_p : Q2.IsPath := walk_append_isPath_heavy hQ1_p hL1_p.reverse fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      have hz1' : z ∈ L0.support ∨ z ∈ arcB.support := by
        dsimp only [Q1] at hz1
        rw [Walk.support_append, List.mem_append] at hz1
        exact hz1.imp id List.mem_of_mem_tail
      rcases hL1_s z hz2 with rfl | rfl | ⟨m1, rfl, hm1R, hm1, hm1Z1⟩
      · rcases hz1' with h1 | h2
        · rcases hL0_s _ h1 with hEq | hEq | ⟨m0, hEq, hm0R, _, _⟩
          · have := hpos_inj 1 0 (by omega) (by omega) (dv_injective hD hEq); omega
          · have := hpos_inj 1 (rlen + i) (by omega) (by omega) (dv_injective hD hEq); omega
          · exact (hRout_not_D _ hm0R (hEq ▸ dv_mem_support hD _)).elim
        · obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ h2
          have := hpos_inj 1 c (by omega) (by omega) (dv_injective hD hEq); omega
      · rfl
      · rcases hz1' with h1 | h2
        · rcases hL0_s _ h1 with hEq | hEq | ⟨m0, hEq, _, hm0, hm0Z0⟩
          · exact (hRout_not_D _ hm1R (hEq ▸ dv_mem_support hD _)).elim
          · exact (hRout_not_D _ hm1R (hEq ▸ dv_mem_support hD _)).elim
          · have hm_eq : m1 = m0 := hr_inj hEq
            subst hm_eq
            have hp_eq : pos (rlen + i) = pos (rlen + j) := hm0.symm.trans hm1
            exact (Finset.disjoint_left.mp hZ0_disj_Z1 hm0Z0 (hp_eq ▸ hm1Z1)).elim
        · obtain ⟨_, _, _, hEq⟩ := hB_s _ h2
          exact (hRout_not_D _ hm1R (hEq ▸ dv_mem_support hD _)).elim
    let Q3 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen - 1))) := Q2.append arcA
    have hQ3_p : Q3.IsPath := walk_append_isPath_heavy hQ2_p hA_p fun z hz1 hz2 ↦ by
      have hz1' : z ∈ L0.support ∨ z ∈ arcB.support ∨ z ∈ L1.support := by
        dsimp only [Q2, Q1] at hz1
        rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hz1
        rcases hz1 with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_of_mem_tail h))
        · have h' := List.mem_of_mem_tail h
          rw [Walk.support_reverse, List.mem_reverse] at h'
          exact Or.inr (Or.inr h')
      obtain ⟨c, hc1, hc2, rfl⟩ := hA_s z hz2
      rcases hz1' with h | h | h
      · rcases hL0_s _ h with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj c 0 (by omega) (by omega) (dv_injective hD hEq); omega
        · have := hpos_inj c (rlen + i) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
      · obtain ⟨c', hc'1, hc'2, hEq⟩ := hB_s _ h
        have := hpos_inj c c' (by omega) (by omega) (dv_injective hD hEq); omega
      · rcases hL1_s _ h with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · exact hEq
        · have := hpos_inj c (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1))) := Walk.cons hadj_x0 Q3
    have hQ_p : Q.IsPath := Walk.IsPath.cons hQ3_p fun hx ↦ by
      dsimp only [Q3, Q2, Q1] at hx
      rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append,
        Walk.support_append, List.mem_append] at hx
      rcases hx with ((h | h) | h) | h
      · rcases hL0_s _ h with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj (rlen + s) 0 (by omega) (by omega) (dv_injective hD hEq); omega
        · have := hpos_inj (rlen + s) (rlen + i) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
      · obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ (List.mem_of_mem_tail h)
        have := hpos_inj (rlen + s) c (by omega) (by omega) (dv_injective hD hEq); omega
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        rcases hL1_s _ h' with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj (rlen + s) 1 (by omega) (by omega) (dv_injective hD hEq); omega
        · have := hpos_inj (rlen + s) (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
      · obtain ⟨c, hc1, hc2, hEq⟩ := hA_s _ (List.mem_of_mem_tail h)
        have := hpos_inj (rlen + s) c (by omega) (by omega) (dv_injective hD hEq); omega
    have hQ_l : Q.length = rlen + 1 + (max i j - min i j) + e0 i + e1 j := by
      dsimp only [Q, Q3, Q2, Q1]
      rw [Walk.length_cons, Walk.length_append, Walk.length_append, Walk.length_append,
        Walk.length_reverse, hL0_l, hB_l, hL1_l, hA_l]
      omega
    refine hno (hfinish Q hQ_p (by omega) fun z hz ↦ ?_)
    dsimp only [Q, Q3, Q2, Q1] at hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl (dv_mem_support hD _)
    · rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append,
        Walk.support_append, List.mem_append] at hz
      rcases hz with ((h | h) | h) | h
      · rcases hL0_s z h with rfl | rfl | ⟨m, rfl, _, hm, _⟩
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inr ⟨m, rfl, i, hi, hm⟩
      · obtain ⟨_, _, _, rfl⟩ := hB_s z (List.mem_of_mem_tail h)
        exact Or.inl (dv_mem_support hD _)
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        rcases hL1_s z h' with rfl | rfl | ⟨m, rfl, _, hm, _⟩
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inr ⟨m, rfl, j, hj, hm⟩
      · obtain ⟨_, _, _, rfl⟩ := hA_s z (List.mem_of_mem_tail h)
        exact Or.inl (dv_mem_support hD _)
  -- Template 2L: for `j < s`, `pos (rlen + j) ∈ N1 ∪ Z1`, `rlen + s - 1 - j + e1 j ≤ q - 1`.
  have hT2L : ∀ j : ℕ, j < s → pos (rlen + j) ∈ N1 ∪ Z1 → rlen + s - j + e1 j ≤ q := by
    intro j hj hS1
    by_contra hge
    obtain ⟨L1, hL1_p, hL1_l, hL1_s⟩ := hex_leg1 j hj hS1
    obtain ⟨arcB, hB_p, hB_l, hB_s⟩ := hex_arc (rlen + j) (rlen + s) (by omega) (by omega)
    obtain ⟨arcA, hA_p, hA_l, hA_s⟩ := hex_arc 1 (rlen - 1) (by omega) (by omega)
    let Q1 : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos 1)) := arcB.reverse.append L1.reverse
    have hQ1_p : Q1.IsPath := walk_append_isPath_heavy hB_p.reverse hL1_p.reverse fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
      obtain ⟨c, hc1, hc2, rfl⟩ := hB_s z hz1
      rcases hL1_s _ hz2 with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
      · have := hpos_inj c 1 (by omega) (by omega) (dv_injective hD hEq); omega
      · exact hEq
      · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1))) := Q1.append arcA
    have hQ_p : Q.IsPath := walk_append_isPath_heavy hQ1_p hA_p fun z hz1 hz2 ↦ by
      obtain ⟨c, hc1, hc2, rfl⟩ := hA_s z hz2
      dsimp only [Q1] at hz1
      rw [Walk.support_append, List.mem_append] at hz1
      rcases hz1 with h | h
      · rw [Walk.support_reverse, List.mem_reverse] at h
        obtain ⟨c', hc'1, hc'2, hEq⟩ := hB_s _ h
        have := hpos_inj c c' (by omega) (by omega) (dv_injective hD hEq); omega
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        rcases hL1_s _ h' with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · exact hEq
        · have := hpos_inj c (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    have hQ_l : Q.length = rlen + s - 1 - j + e1 j := by
      dsimp only [Q, Q1]
      rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_reverse,
        hB_l, hL1_l, hA_l]
      omega
    refine hno (hfinish Q hQ_p (by omega) fun z hz ↦ ?_)
    dsimp only [Q, Q1] at hz
    rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hz
    rcases hz with (h | h) | h
    · rw [Walk.support_reverse, List.mem_reverse] at h
      obtain ⟨_, _, _, rfl⟩ := hB_s z h; exact Or.inl (dv_mem_support hD _)
    · have h' := List.mem_of_mem_tail h
      rw [Walk.support_reverse, List.mem_reverse] at h'
      rcases hL1_s z h' with rfl | rfl | ⟨m, rfl, _, hm, _⟩
      · exact Or.inl (dv_mem_support hD _)
      · exact Or.inl (dv_mem_support hD _)
      · exact Or.inr ⟨m, rfl, j, hj, hm⟩
    · obtain ⟨_, _, _, rfl⟩ := hA_s z (List.mem_of_mem_tail h)
      exact Or.inl (dv_mem_support hD _)
  -- Template 2_0L: for `i < s`, `pos (rlen + i) ∈ N0 ∪ Z0`, `rlen + s - i + e0 i ≤ q - 1`.
  have hT20L : ∀ i : ℕ, i < s → pos (rlen + i) ∈ N0 ∪ Z0 → rlen + s - i + e0 i ≤ q - 1 := by
    intro i hi hS0
    by_contra hge
    obtain ⟨L0, hL0_p, hL0_l, hL0_s⟩ := hex_leg0 i hi hS0
    obtain ⟨arcB, hB_p, hB_l, hB_s⟩ := hex_arc (rlen + i) (rlen + s) (by omega) (by omega)
    obtain ⟨arcA, hA_p, hA_l, hA_s⟩ := hex_arc 1 (rlen - 1) (by omega) (by omega)
    let Q1 : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos 0)) := arcB.reverse.append L0.reverse
    have hQ1_p : Q1.IsPath := walk_append_isPath_heavy hB_p.reverse hL0_p.reverse fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
      obtain ⟨c, hc1, hc2, rfl⟩ := hB_s z hz1
      rcases hL0_s _ hz2 with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
      · have := hpos_inj c 0 (by omega) (by omega) (dv_injective hD hEq); omega
      · exact hEq
      · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q2 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen - 1))) := Walk.cons hadj_01 arcA
    have hQ2_p : Q2.IsPath := Walk.IsPath.cons hA_p fun h0 ↦ by
      obtain ⟨c, hc1, hc2, hEq⟩ := hA_s _ h0
      have := hpos_inj 0 c (by omega) (by omega) (dv_injective hD hEq); omega
    let Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1))) := Q1.append Q2
    have hQ_p : Q.IsPath := walk_append_isPath_heavy hQ1_p hQ2_p fun z hz1 hz2 ↦ by
      dsimp only [Q1, Q2] at hz1 hz2
      rw [Walk.support_cons, List.mem_cons] at hz2
      rcases hz2 with rfl | hz2
      · rfl
      · obtain ⟨c, hc1, hc2, rfl⟩ := hA_s z hz2
        rw [Walk.support_append, List.mem_append] at hz1
        rcases hz1 with h | h
        · rw [Walk.support_reverse, List.mem_reverse] at h
          obtain ⟨c', hc'1, hc'2, hEq⟩ := hB_s _ h
          have := hpos_inj c c' (by omega) (by omega) (dv_injective hD hEq); omega
        · have h' := List.mem_of_mem_tail h
          rw [Walk.support_reverse, List.mem_reverse] at h'
          rcases hL0_s _ h' with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
          · exact hEq
          · have := hpos_inj c (rlen + i) (by omega) (by omega) (dv_injective hD hEq); omega
          · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    have hQ_l : Q.length = rlen + s - i + e0 i := by
      dsimp only [Q, Q1, Q2]
      rw [Walk.length_append, Walk.length_append, Walk.length_cons, Walk.length_reverse,
        Walk.length_reverse, hB_l, hL0_l, hA_l]
      omega
    refine hno (hfinish Q hQ_p (by omega) fun z hz ↦ ?_)
    dsimp only [Q, Q1, Q2] at hz
    rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hz
    rcases hz with (h | h) | h
    · rw [Walk.support_reverse, List.mem_reverse] at h
      obtain ⟨_, _, _, rfl⟩ := hB_s z h; exact Or.inl (dv_mem_support hD _)
    · have h' := List.mem_of_mem_tail h
      rw [Walk.support_reverse, List.mem_reverse] at h'
      rcases hL0_s z h' with rfl | rfl | ⟨m, rfl, _, hm, _⟩
      · exact Or.inl (dv_mem_support hD _)
      · exact Or.inl (dv_mem_support hD _)
      · exact Or.inr ⟨m, rfl, i, hi, hm⟩
    · have h' := List.mem_of_mem_tail h
      rw [Walk.support_cons, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact Or.inl (dv_mem_support hD _)
      · obtain ⟨_, _, _, rfl⟩ := hA_s z h'; exact Or.inl (dv_mem_support hD _)
  -- Template 2R: for `j < s`, `pos (rlen + j) ∈ N1 ∪ Z1`, `j + 4 + e1 j ≤ q - 1`.
  have hT2R : ∀ j : ℕ, j < s → pos (rlen + j) ∈ N1 ∪ Z1 → j + 4 + e1 j ≤ q - 1 := by
    intro j hj hS1
    by_contra hge
    obtain ⟨L1, hL1_p, hL1_l, hL1_s⟩ := hex_leg1 j hj hS1
    obtain ⟨arcB, hB_p, hB_l, hB_s⟩ := hex_arc (rlen - 1) (rlen + j) (by omega) (by omega)
    let Q1 : B.Walk (dv D hD (pos 1)) (dv D hD (pos (rlen - 1))) := L1.append arcB.reverse
    have hQ1_p : Q1.IsPath := walk_append_isPath_heavy hL1_p hB_p.reverse fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      obtain ⟨c, hc1, hc2, rfl⟩ := hB_s z hz2
      rcases hL1_s _ hz1 with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
      · have := hpos_inj c 1 (by omega) (by omega) (dv_injective hD hEq); omega
      · exact hEq
      · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q2 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen - 1))) := Walk.cons hadj_01 Q1
    have hQ2_p : Q2.IsPath := Walk.IsPath.cons hQ1_p fun h0 ↦ by
      dsimp only [Q1] at h0
      rw [Walk.support_append, List.mem_append] at h0
      rcases h0 with h | h
      · rcases hL1_s _ h with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj 0 1 (by omega) (by omega) (dv_injective hD hEq); omega
        · have := hpos_inj 0 (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ h'
        have := hpos_inj 0 c (by omega) (by omega) (dv_injective hD hEq); omega
    let Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1))) := Walk.cons hadj_x0 Q2
    have hQ_p : Q.IsPath := Walk.IsPath.cons hQ2_p fun hx ↦ by
      dsimp only [Q2, Q1] at hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with hEq | hx
      · have := hpos_inj (rlen + s) 0 (by omega) (by omega) (dv_injective hD hEq); omega
      · rw [Walk.support_append, List.mem_append] at hx
        rcases hx with h | h
        · rcases hL1_s _ h with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
          · have := hpos_inj (rlen + s) 1 (by omega) (by omega) (dv_injective hD hEq); omega
          · have := hpos_inj (rlen + s) (rlen + j) (by omega) (by omega) (dv_injective hD hEq)
            omega
          · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
        · have h' := List.mem_of_mem_tail h
          rw [Walk.support_reverse, List.mem_reverse] at h'
          obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ h'
          have := hpos_inj (rlen + s) c (by omega) (by omega) (dv_injective hD hEq); omega
    have hQ_l : Q.length = j + 4 + e1 j := by
      dsimp only [Q, Q2, Q1]
      rw [Walk.length_cons, Walk.length_cons, Walk.length_append, Walk.length_reverse, hL1_l, hB_l]
      omega
    refine hno (hfinish Q hQ_p (by omega) fun z hz ↦ ?_)
    dsimp only [Q, Q2, Q1] at hz
    rw [Walk.support_cons, List.mem_cons, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inl (dv_mem_support hD _)
    · exact Or.inl (dv_mem_support hD _)
    · rw [Walk.support_append, List.mem_append] at hz
      rcases hz with h | h
      · rcases hL1_s z h with rfl | rfl | ⟨m, rfl, _, hm, _⟩
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inr ⟨m, rfl, j, hj, hm⟩
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        obtain ⟨_, _, _, rfl⟩ := hB_s z h'; exact Or.inl (dv_mem_support hD _)
  -- Template 3N: for `2 ≤ w ≤ rlen - 2`, `pos w ∈ N0`, `j < s`, `pos (rlen + j) ∈ N1 ∪ Z1`,
  -- `w + j + 3 + e1 j ≤ q - 1`.
  have hT3N : ∀ (w j : ℕ), 2 ≤ w → w ≤ rlen - 2 → pos w ∈ N0 →
      j < s → pos (rlen + j) ∈ N1 ∪ Z1 → w + j + 3 + e1 j ≤ q - 1 := by
    intro w j hw1 hw2 hwN0 hj hS1
    by_contra hge
    have h0w : B.Adj (dv D hD (pos 0)) (dv D hD (pos w)) := (Finset.mem_filter.mp hwN0).2
    obtain ⟨arcW, hW_p, hW_l, hW_s⟩ := hex_arc 1 w (by omega) (by omega)
    obtain ⟨L1, hL1_p, hL1_l, hL1_s⟩ := hex_leg1 j hj hS1
    obtain ⟨arcB, hB_p, hB_l, hB_s⟩ := hex_arc (rlen - 1) (rlen + j) (by omega) (by omega)
    let Q1 : B.Walk (dv D hD (pos w)) (dv D hD (pos (rlen + j))) := arcW.reverse.append L1
    have hQ1_p : Q1.IsPath := walk_append_isPath_heavy hW_p.reverse hL1_p fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz1
      obtain ⟨c, hc1, hc2, rfl⟩ := hW_s z hz1
      rcases hL1_s _ hz2 with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
      · exact hEq
      · have := hpos_inj c (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
      · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q2 : B.Walk (dv D hD (pos w)) (dv D hD (pos (rlen - 1))) := Q1.append arcB.reverse
    have hQ2_p : Q2.IsPath := walk_append_isPath_heavy hQ1_p hB_p.reverse fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      obtain ⟨c, hc1, hc2, rfl⟩ := hB_s z hz2
      dsimp only [Q1] at hz1
      rw [Walk.support_append, List.mem_append] at hz1
      rcases hz1 with h | h
      · rw [Walk.support_reverse, List.mem_reverse] at h
        obtain ⟨c', hc'1, hc'2, hEq⟩ := hW_s _ h
        have := hpos_inj c c' (by omega) (by omega) (dv_injective hD hEq); omega
      · rcases hL1_s _ (List.mem_of_mem_tail h) with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj c 1 (by omega) (by omega) (dv_injective hD hEq); omega
        · exact hEq
        · exact (hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)).elim
    let Q3 : B.Walk (dv D hD (pos 0)) (dv D hD (pos (rlen - 1))) := Walk.cons h0w Q2
    have hQ3_p : Q3.IsPath := Walk.IsPath.cons hQ2_p fun h0 ↦ by
      dsimp only [Q2, Q1] at h0
      rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at h0
      rcases h0 with (h | h) | h
      · rw [Walk.support_reverse, List.mem_reverse] at h
        obtain ⟨c, hc1, hc2, hEq⟩ := hW_s _ h
        have := hpos_inj 0 c (by omega) (by omega) (dv_injective hD hEq); omega
      · rcases hL1_s _ (List.mem_of_mem_tail h) with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
        · have := hpos_inj 0 1 (by omega) (by omega) (dv_injective hD hEq); omega
        · have := hpos_inj 0 (rlen + j) (by omega) (by omega) (dv_injective hD hEq); omega
        · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ h'
        have := hpos_inj 0 c (by omega) (by omega) (dv_injective hD hEq); omega
    let Q : B.Walk (dv D hD (pos (rlen + s))) (dv D hD (pos (rlen - 1))) := Walk.cons hadj_x0 Q3
    have hQ_p : Q.IsPath := Walk.IsPath.cons hQ3_p fun hx ↦ by
      dsimp only [Q3, Q2, Q1] at hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with hEq | hx
      · have := hpos_inj (rlen + s) 0 (by omega) (by omega) (dv_injective hD hEq); omega
      · rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hx
        rcases hx with (h | h) | h
        · rw [Walk.support_reverse, List.mem_reverse] at h
          obtain ⟨c, hc1, hc2, hEq⟩ := hW_s _ h
          have := hpos_inj (rlen + s) c (by omega) (by omega) (dv_injective hD hEq); omega
        · rcases hL1_s _ (List.mem_of_mem_tail h) with hEq | hEq | ⟨m, hEq, hmR, _, _⟩
          · have := hpos_inj (rlen + s) 1 (by omega) (by omega) (dv_injective hD hEq); omega
          · have := hpos_inj (rlen + s) (rlen + j) (by omega) (by omega) (dv_injective hD hEq)
            omega
          · exact hRout_not_D _ hmR (hEq ▸ dv_mem_support hD _)
        · have h' := List.mem_of_mem_tail h
          rw [Walk.support_reverse, List.mem_reverse] at h'
          obtain ⟨c, hc1, hc2, hEq⟩ := hB_s _ h'
          have := hpos_inj (rlen + s) c (by omega) (by omega) (dv_injective hD hEq); omega
    have hQ_l : Q.length = w + j + 3 + e1 j := by
      dsimp only [Q, Q3, Q2, Q1]
      rw [Walk.length_cons, Walk.length_cons, Walk.length_append, Walk.length_append,
        Walk.length_reverse, Walk.length_reverse, hW_l, hL1_l, hB_l]
      omega
    refine hno (hfinish Q hQ_p (by omega) fun z hz ↦ ?_)
    dsimp only [Q, Q3, Q2, Q1] at hz
    rw [Walk.support_cons, List.mem_cons, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inl (dv_mem_support hD _)
    · exact Or.inl (dv_mem_support hD _)
    · rw [Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hz
      rcases hz with (h | h) | h
      · rw [Walk.support_reverse, List.mem_reverse] at h
        obtain ⟨_, _, _, rfl⟩ := hW_s z h; exact Or.inl (dv_mem_support hD _)
      · rcases hL1_s z (List.mem_of_mem_tail h) with rfl | rfl | ⟨m, rfl, _, hm, _⟩
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inl (dv_mem_support hD _)
        · exact Or.inr ⟨m, rfl, j, hj, hm⟩
      · have h' := List.mem_of_mem_tail h
        rw [Walk.support_reverse, List.mem_reverse] at h'
        obtain ⟨_, _, _, rfl⟩ := hB_s z h'; exact Or.inl (dv_mem_support hD _)
  -- Bound on `A_idx`: `sum_A ≤ 2 * rlen + 2` (and minus `k0` when `K0` is forbidden from `N0`).
  have hsumA_le : ∀ (K0 : Finset ℕ), K0 ⊆ Finset.Icc 2 (rlen - 2) →
      (∀ w ∈ K0, pos w ∉ N0) →
      (∑ c ∈ Finset.range rlen, (f0 (pos c) + f1 (pos c))) +
        (f0 (pos (rlen + s)) + f1 (pos (rlen + s))) ≤ 2 * rlen + 2 - K0.card := by
    intro K0 hK0_sub hK0_not
    have h0_notN0 : pos 0 ∉ N0 := fun h ↦ B.loopless.irrefl _ (Finset.mem_filter.mp h).2
    have h1_notN1 : pos 1 ∉ N1 := fun h ↦ B.loopless.irrefl _ (Finset.mem_filter.mp h).2
    have hbound_c : ∀ c ∈ Finset.range rlen,
        f0 (pos c) + f1 (pos c) ≤
          (if c = 0 then 1 else if c = 1 then 1 else if c = rlen - 1 then 3
            else if c ∈ K0 then 1 else 2) := by
      intro c hc
      have hc_lt : c < rlen := Finset.mem_range.mp hc
      dsimp only [f0, f1]
      by_cases hc0 : c = 0
      · subst hc0
        have hz0 := hI_not_Z0 0 (by omega)
        have hz1 := hI_not_Z1 0 (by omega)
        simp only [h0_notN0, hz0, hz1, ↓reduceIte]; split_ifs <;> omega
      · by_cases hc1 : c = 1
        · subst hc1
          have hz0 := hI_not_Z0 1 (by omega)
          have hz1 := hI_not_Z1 1 (by omega)
          simp only [hc0, h1_notN1, hz0, hz1, ↓reduceIte]; split_ifs <;> omega
        · by_cases hcr : c = rlen - 1
          · subst hcr
            simp only [hc0, hc1, ↓reduceIte]
            by_cases hz0 : pos (rlen - 1) ∈ Z0
            · have hz1 : pos (rlen - 1) ∉ Z1 := Finset.disjoint_left.mp hZ0_disj_Z1 hz0
              simp only [hz0, hz1, ↓reduceIte]; split_ifs <;> omega
            · simp only [hz0, ↓reduceIte]; split_ifs <;> omega
          · have hc_I : c < rlen - 1 := by omega
            have hz0 := hI_not_Z0 c hc_I
            have hz1 := hI_not_Z1 c hc_I
            simp only [hc0, hc1, hcr, hz0, hz1, ↓reduceIte]
            by_cases hcK : c ∈ K0
            · have hn0 := hK0_not c hcK
              simp only [hcK, hn0, ↓reduceIte]; split_ifs <;> omega
            · simp only [hcK, ↓reduceIte]; split_ifs <;> omega
    have hsum1 := Finset.sum_le_sum hbound_c
    have hsum_rhs : ∑ c ∈ Finset.range rlen,
        (if c = 0 then (1 : ℕ) else if c = 1 then 1 else if c = rlen - 1 then 3
          else if c ∈ K0 then 1 else 2) + K0.card = 2 * rlen - 1 := by
      have hK0_in : K0 ⊆ Finset.range rlen := fun w hw ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (hK0_sub hw)).2; omega)
      have hK0_card_eq : K0.card = ∑ c ∈ Finset.range rlen, if c ∈ K0 then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hK0_in]; simp
      rw [hK0_card_eq, ← Finset.sum_add_distrib]
      have hpt : ∀ c ∈ Finset.range rlen,
          (if c = 0 then (1 : ℕ) else if c = 1 then 1 else if c = rlen - 1 then 3
            else if c ∈ K0 then 1 else 2) + (if c ∈ K0 then 1 else 0) =
          (if c = 0 then 1 else if c = 1 then 1 else if c = rlen - 1 then 3 else 2) := by
        intro c _
        by_cases h0 : c = 0
        · subst h0; have hnot : (0 : ℕ) ∉ K0 := fun h ↦ by
            have := (Finset.mem_Icc.mp (hK0_sub h)).1; omega
          simp [hnot]
        · by_cases h1 : c = 1
          · subst h1; have hnot : (1 : ℕ) ∉ K0 := fun h ↦ by
              have := (Finset.mem_Icc.mp (hK0_sub h)).1; omega
            simp [hnot]
          · by_cases hr' : c = rlen - 1
            · subst hr'; have hnot : rlen - 1 ∉ K0 := fun h ↦ by
                have := (Finset.mem_Icc.mp (hK0_sub h)).2; omega
              simp [h0, h1, hnot]
            · simp only [h0, h1, hr', ↓reduceIte]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt]
      have hsplit : ∑ c ∈ Finset.range rlen,
          (if c = 0 then (1 : ℕ) else if c = 1 then 1 else if c = rlen - 1 then 3 else 2) =
          1 + 1 + 3 + 2 * (rlen - 3) := by
        have hr3 : rlen = (rlen - 1) + 1 := by omega
        have h0_in : 0 ∈ Finset.range rlen := Finset.mem_range.mpr (by omega)
        have h1_in : 1 ∈ (Finset.range rlen).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have hr_in : rlen - 1 ∈ ((Finset.range rlen).erase 0).erase 1 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_range.mpr (by omega)⟩⟩
        rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ h1_in,
          ← Finset.add_sum_erase _ _ hr_in]
        have hconst : ∑ c ∈ (((Finset.range rlen).erase 0).erase 1).erase (rlen - 1),
            (if c = 0 then (1 : ℕ) else if c = 1 then 1 else if c = rlen - 1 then 3 else 2) =
            ∑ _c ∈ (((Finset.range rlen).erase 0).erase 1).erase (rlen - 1), 2 := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hc1 := Finset.ne_of_mem_erase hc
          have hc2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
          have hc3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
          simp [hc1, hc2, hc3]
        rw [hconst, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem h1_in,
          Finset.card_erase_of_mem h0_in, Finset.card_range]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show rlen - 1 ≠ 0 by omega,
          show rlen - 1 ≠ 1 by omega]
        omega
      omega
    have hx_le : f0 (pos (rlen + s)) + f1 (pos (rlen + s)) ≤ 3 := by
      dsimp only [f0, f1]
      by_cases hz0 : pos (rlen + s) ∈ Z0
      · have hz1 : pos (rlen + s) ∉ Z1 := Finset.disjoint_left.mp hZ0_disj_Z1 hz0
        simp only [hz0, hz1, ↓reduceIte]; split_ifs <;> omega
      · simp only [hz0, ↓reduceIte]; split_ifs <;> omega
    have hK0_le : K0.card ≤ rlen - 3 := by
      calc K0.card ≤ (Finset.Icc 2 (rlen - 2)).card := Finset.card_le_card hK0_sub
        _ = rlen - 3 := by rw [Nat.card_Icc]; omega
    omega
  -- Define `SB := {i ∈ range s | pos (rlen + i) ∈ N0 ∪ Z0 ∪ N1 ∪ Z1}`.
  let S0B : Finset ℕ := (Finset.range s).filter fun i ↦ pos (rlen + i) ∈ N0 ∪ Z0
  let S1B : Finset ℕ := (Finset.range s).filter fun i ↦ pos (rlen + i) ∈ N1 ∪ Z1
  let SB : Finset ℕ := S0B ∪ S1B
  have hsumB_eq_SB : ∑ i ∈ Finset.range s, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) =
      ∑ i ∈ SB, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) := by
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun i hi hnot ↦ ?_).symm
    have hnot0 : pos (rlen + i) ∉ N0 ∪ Z0 := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    have hnot1 : pos (rlen + i) ∉ N1 ∪ Z1 := fun h ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    simp only [Finset.mem_union, not_or] at hnot0 hnot1
    simp [f0, f1, hnot0.1, hnot0.2, hnot1.1, hnot1.2]
  have hSB_ne : SB.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA := hsumA_le ∅ (Finset.empty_subset _) (by simp)
    rw [hemp, Finset.sum_empty] at hsumB_eq_SB
    omega
  let a_idx := SB.min' hSB_ne
  let b_idx := SB.max' hSB_ne
  have ha_mem : a_idx ∈ SB := Finset.min'_mem SB hSB_ne
  have hb_mem : b_idx ∈ SB := Finset.max'_mem SB hSB_ne
  have hab : a_idx ≤ b_idx := Finset.min'_le SB b_idx hb_mem
  have ha_lt : a_idx < s := by
    rcases Finset.mem_union.mp ha_mem with h | h <;>
      exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hb_lt : b_idx < s := by
    rcases Finset.mem_union.mp hb_mem with h | h <;>
      exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hSB_sub_Icc : SB ⊆ Finset.Icc a_idx b_idx := fun i hi ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le SB i hi, Finset.le_max' SB i hi⟩
  have hsumB_le_Icc : ∑ i ∈ Finset.range s, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) ≤
      ∑ i ∈ Finset.Icc a_idx b_idx, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) := by
    rw [hsumB_eq_SB]
    exact Finset.sum_le_sum_of_subset hSB_sub_Icc
  have hIcc_bound : ∑ i ∈ Finset.Icc a_idx b_idx, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) ≤
      2 * (b_idx - a_idx) + f1 (pos (rlen + a_idx)) + f0 (pos (rlen + b_idx)) := by
    refine sum_Icc_le_of_shifted_pair hab fun i _ _ ↦ ?_
    have h1 : pos (rlen + (i + 1)) = pos (rlen + i) + 1 := by
      dsimp only [pos]; push_cast; ring
    rw [h1]
    exact hpair_univ (pos (rlen + i))
  have htot_base : 2 * q + 2 ≤
      (∑ c ∈ Finset.range rlen, (f0 (pos c) + f1 (pos c))) +
      (f0 (pos (rlen + s)) + f1 (pos (rlen + s))) +
      (∑ i ∈ Finset.range s, (f0 (pos (rlen + i)) + f1 (pos (rlen + i)))) := by
    rw [← hrange_split, hsum_all]; omega
  have hq1 : (q - 1) + 1 = q := by omega
  have hrs_ge : q + 1 ≤ rlen + s := by omega
  -- Case 1a: `a_idx ∈ S1B` and `b_idx ∈ S0B` (allowing `a_idx = b_idx`).
  by_cases h1a : a_idx ∈ S1B ∧ b_idx ∈ S0B
  · have hT1' := hT1 b_idx a_idx hb_lt ha_lt (Finset.mem_filter.mp h1a.2).2
      (Finset.mem_filter.mp h1a.1).2
    rw [max_eq_left hab, min_eq_right hab] at hT1'
    have hA := hsumA_le ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.sub_zero] at hA
    have hf1a : f1 (pos (rlen + a_idx)) ≤ 1 + e1 a_idx := by
      dsimp only [f1, e1]; split_ifs <;> omega
    have hf0b : f0 (pos (rlen + b_idx)) ≤ 1 + e0 b_idx := by
      dsimp only [f0, e0]; split_ifs <;> omega
    linarith only [htot_base, hA, hsumB_le_Icc, hIcc_bound, hf1a, hf0b, hT1', hq1]
  -- Case 1b: `a_idx ∈ S0B` and `b_idx ∈ S1B` (and not Case 1a).
  by_cases h1b : a_idx ∈ S0B ∧ b_idx ∈ S1B
  · have hT1' := hT1 a_idx b_idx ha_lt hb_lt (Finset.mem_filter.mp h1b.1).2
      (Finset.mem_filter.mp h1b.2).2
    rw [max_eq_right hab, min_eq_left hab] at hT1'
    have hA := hsumA_le ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.sub_zero] at hA
    have hsum_end : f1 (pos (rlen + a_idx)) + f0 (pos (rlen + b_idx)) ≤ 2 := by
      have hnot : a_idx ∉ S1B ∨ b_idx ∉ S0B := not_and_or.mp h1a
      rcases hnot with ha1 | hb0
      · have hnot1 : pos (rlen + a_idx) ∉ N1 ∪ Z1 := fun h ↦
          ha1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, h⟩)
        simp only [Finset.mem_union, not_or] at hnot1
        dsimp only [f0, f1]; simp only [hnot1.1, hnot1.2, ↓reduceIte]; split_ifs <;> omega
      · have hnot0 : pos (rlen + b_idx) ∉ N0 ∪ Z0 := fun h ↦
          hb0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, h⟩)
        simp only [Finset.mem_union, not_or] at hnot0
        dsimp only [f0, f1]; simp only [hnot0.1, hnot0.2, ↓reduceIte]; split_ifs <;> omega
    linarith only [htot_base, hA, hsumB_le_Icc, hIcc_bound, hsum_end, hT1', hq1]
  -- Case 2': `a_idx ∈ S0B \ S1B` and `b_idx ∈ S0B \ S1B`.
  by_cases h2' : a_idx ∈ S0B
  · have hb_not1 : b_idx ∉ S1B := fun hb1 ↦ h1b ⟨h2', hb1⟩
    have ha_not1 : a_idx ∉ S1B := by
      have hb0 : b_idx ∈ S0B := (Finset.mem_union.mp hb_mem).resolve_right hb_not1
      exact fun ha1 ↦ h1a ⟨ha1, hb0⟩
    have hT20 := hT20L a_idx ha_lt (Finset.mem_filter.mp h2').2
    have hA := hsumA_le ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.sub_zero] at hA
    have hf1a : f1 (pos (rlen + a_idx)) = 0 := by
      have hnot1 : pos (rlen + a_idx) ∉ N1 ∪ Z1 := fun h ↦
        ha_not1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, h⟩)
      simp only [Finset.mem_union, not_or] at hnot1
      simp [f1, hnot1.1, hnot1.2]
    have hf0b : f0 (pos (rlen + b_idx)) ≤ 2 := by dsimp only [f0]; split_ifs <;> omega
    have hsub1 : b_idx - a_idx + 1 ≤ s - a_idx := by omega
    have hsub2 : rlen + s - a_idx = rlen + (s - a_idx) := by omega
    linarith only [htot_base, hA, hsumB_le_Icc, hIcc_bound, hf1a, hf0b, hT20, hsub1, hsub2, hq1]
  -- Case 2: `a_idx ∈ S1B \ S0B` and `b_idx ∈ S1B \ S0B`.
  have ha1 : a_idx ∈ S1B := (Finset.mem_union.mp ha_mem).resolve_left h2'
  have hb0_not : b_idx ∉ S0B := fun hb0 ↦ h1a ⟨ha1, hb0⟩
  have hb1 : b_idx ∈ S1B := (Finset.mem_union.mp hb_mem).resolve_left hb0_not
  have hT2L' := hT2L a_idx ha_lt (Finset.mem_filter.mp ha1).2
  have hT2R' := hT2R b_idx hb_lt (Finset.mem_filter.mp hb1).2
  have hf1a : f1 (pos (rlen + a_idx)) ≤ 1 + e1 a_idx := by
    dsimp only [f1, e1]; split_ifs <;> omega
  have hf0b : f0 (pos (rlen + b_idx)) = 0 := by
    have hnot0 : pos (rlen + b_idx) ∉ N0 ∪ Z0 := fun h ↦
      hb0_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, h⟩)
    simp only [Finset.mem_union, not_or] at hnot0
    simp [f0, hnot0.1, hnot0.2]
  have ha_ge : 1 + e1 a_idx ≤ a_idx := by
    have hsub : rlen + s - a_idx + a_idx = rlen + s := by omega
    linarith only [hT2L', hrs_ge, hsub]
  -- Subcase 2.1: `rlen + b_idx + 2 + e1 b_idx ≤ q` (`k0 = 0`).
  by_cases hk0_zero : rlen + b_idx + 2 + e1 b_idx ≤ q
  · have hA := hsumA_le ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.sub_zero] at hA
    have he1a_le : e1 a_idx ≤ 1 := by dsimp only [e1]; split_ifs <;> omega
    have hba : (b_idx - a_idx) + a_idx = b_idx := by omega
    linarith only [htot_base, hA, hsumB_le_Icc, hIcc_bound, hf1a, hf0b, ha_ge, hk0_zero, hba]
  -- Subcase 2.2: `q < rlen + b_idx + 2 + e1 b_idx` (`k0 > 0`).
  -- Forbidden interval `K0 := Icc (q - b_idx - 3 - e1 b_idx) (rlen - 2) ⊆ Icc 2 (rlen - 2)`.
  set W := q - b_idx - 3 - e1 b_idx
  have hW_ge2 : 2 ≤ W := by omega
  have hW_le : W ≤ rlen - 2 := by omega
  let K0 : Finset ℕ := Finset.Icc W (rlen - 2)
  have hK0_sub : K0 ⊆ Finset.Icc 2 (rlen - 2) := fun w hw ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hw).1; omega, (Finset.mem_Icc.mp hw).2⟩
  have hK0_not : ∀ w ∈ K0, pos w ∉ N0 := by
    intro w hw hwN0
    have hw_ge := (Finset.mem_Icc.mp hw).1
    have hw_le := (Finset.mem_Icc.mp hw).2
    have h3 := hT3N w b_idx (by omega) hw_le hwN0 hb_lt (Finset.mem_filter.mp hb1).2
    omega
  have hK0_card : K0.card = rlen + b_idx + 2 + e1 b_idx - q := by
    dsimp only [K0]; rw [Nat.card_Icc]; omega
  have hA := hsumA_le K0 hK0_sub hK0_not
  rw [hK0_card] at hA
  have hA_clean : (∑ c ∈ Finset.range rlen, (f0 (pos c) + f1 (pos c))) +
      (f0 (pos (rlen + s)) + f1 (pos (rlen + s))) + (rlen + b_idx + 2 + e1 b_idx) ≤
      2 * rlen + 2 + q := by
    have h1 : rlen + b_idx + 2 + e1 b_idx - q ≤ 2 * rlen + 2 := by omega
    have h2 : (2 * rlen + 2 - (rlen + b_idx + 2 + e1 b_idx - q)) +
        (rlen + b_idx + 2 + e1 b_idx - q) = 2 * rlen + 2 := Nat.sub_add_cancel h1
    have h3 : (rlen + b_idx + 2 + e1 b_idx - q) + q = rlen + b_idx + 2 + e1 b_idx := by omega
    linarith only [hA, h2, h3]
  -- Check whether `a_idx < b_idx` and `b_idx - 1 ∈ S0B`:
  by_cases hbm1 : a_idx < b_idx ∧ b_idx - 1 ∈ S0B
  · have hT1' := hT1 (b_idx - 1) a_idx (by omega) ha_lt
      (Finset.mem_filter.mp hbm1.2).2 (Finset.mem_filter.mp ha1).2
    rw [max_eq_left (by omega), min_eq_right (by omega)] at hT1'
    have hba1 : (b_idx - 1 - a_idx) + 1 = b_idx - a_idx := by omega
    have hba2 : (b_idx - a_idx) + a_idx = b_idx := by omega
    linarith only [htot_base, hA_clean, hsumB_le_Icc, hIcc_bound, hf1a, hf0b, hT1', ha_ge,
      hba1, hba2, hq1]
  · -- Either `a_idx = b_idx` or `b_idx - 1 ∉ S0B`: in both cases we save `1 - e1 b_idx` at `b_idx`!
    by_cases heq_ab : a_idx = b_idx
    · have hsum_one : ∑ i ∈ Finset.Icc a_idx b_idx, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) ≤
          1 + e1 a_idx := by
        rw [heq_ab, Finset.Icc_self, Finset.sum_singleton, hf0b]
        rw [← heq_ab]; omega
      have hsub2 : rlen + s - a_idx + a_idx = rlen + s := by omega
      have heq_e1 : e1 a_idx = e1 b_idx := by rw [heq_ab]
      linarith only [htot_base, hA_clean, hsumB_le_Icc, hsum_one, hT2L', hrs_ge, hsub2, heq_ab,
        heq_e1, hb_lt]
    · have hbm1_not : b_idx - 1 ∉ S0B := fun h ↦ hbm1 ⟨by omega, h⟩
      have hbm1_f0 : f0 (pos (rlen + (b_idx - 1))) = 0 := by
        have hnot0 : pos (rlen + (b_idx - 1)) ∉ N0 ∪ Z0 := fun h ↦
          hbm1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
        simp only [Finset.mem_union, not_or] at hnot0
        simp [f0, hnot0.1, hnot0.2]
      have hsplit_b : Finset.Icc a_idx b_idx = insert b_idx (Finset.Icc a_idx (b_idx - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_tight : ∑ i ∈ Finset.Icc a_idx b_idx, (f0 (pos (rlen + i)) + f1 (pos (rlen + i))) ≤
          2 * (b_idx - 1 - a_idx) + f1 (pos (rlen + a_idx)) + (1 + e1 b_idx) := by
        rw [hsplit_b, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hpair' := sum_Icc_le_of_shifted_pair (f0 := fun i ↦ f0 (pos (rlen + i)))
          (f1 := fun i ↦ f1 (pos (rlen + i))) (a := a_idx) (b := b_idx - 1) (by omega)
          fun i _ _ ↦ by
            have h1 : pos (rlen + (i + 1)) = pos (rlen + i) + 1 := by
              dsimp only [pos]; push_cast; ring
            rw [h1]; exact hpair_univ (pos (rlen + i))
        rw [hbm1_f0] at hpair'
        have hf1b : f1 (pos (rlen + b_idx)) ≤ 1 + e1 b_idx := by
          dsimp only [f1, e1]; split_ifs <;> omega
        linarith only [hpair', hf0b, hf1b]
      have hba1 : (b_idx - 1 - a_idx) + a_idx + 1 = b_idx := by omega
      have hsub2 : rlen + s - a_idx + a_idx = rlen + s := by omega
      linarith only [htot_base, hA_clean, hsumB_le_Icc, hIcc_tight, hf1a, hT2L', hrs_ge,
        hba1, hsub2, hb_lt]

end PaperLib.SimpleGraph
