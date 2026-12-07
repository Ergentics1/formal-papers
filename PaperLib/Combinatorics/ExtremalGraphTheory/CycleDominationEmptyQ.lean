module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ2
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ3
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ4
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ5
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ6
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationMenger
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing

/-!
# Threshold Menger Matching and Empty Reachable Exterior (`Q = ∅`)

This module proves `exists_menger_matching_and_empty_Q_of_threshold`: in a finite
`2`-vertex-connected simple graph `B` with a longest simple cycle `D` of length `t` satisfying
`4 ≤ t ≤ 2 * q - 2` (`4 ≤ q`), applying Menger's theorem in `B - U_D` between
`W_D = {v ∈ D | deg_B(v) ≥ q + 1}` and `U_out = {v ∉ D | deg_B(v) ≤ q}` yields `k` disjoint paths
and a `k`-separator `R` with empty reachable exterior `Q = ∅`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-! ### 2. Threshold Menger matching and empty reachable exterior (`Q = ∅`) -/

section ThresholdMengerEmptyQ

/-- **Threshold Menger matching with empty reachable exterior**: in a finite `2`-vertex-connected
simple graph `B` with a longest simple cycle `D` of length `t` satisfying `4 ≤ t ≤ 2 * q - 2`
(`4 ≤ q`), applying Menger's theorem in `B - U_D` between `W_D` (vertices on `D` of degree
`≥ q + 1`) and `U_out` (vertices outside `D` of degree `≤ q`) yields `k` pairwise disjoint simple
paths `P i : a i → b i` and a `k`-vertex separator `R = {r 0, ..., r (k-1)}` such that no vertex
outside `D ∪ R` is adjacent to `W_D \ R` and every external separator vertex `r i ∈ R \ W_D` is
directly adjacent to `a i`. -/
theorem exists_menger_matching_and_empty_Q_of_threshold [Fintype V] [DecidableEq V]
    [DecidableRel B.Adj]
    (h2 : B.IsVertexConnected 2)
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {q : ℕ} (hq : 4 ≤ q) (h4 : 4 ≤ D.length) (htq : D.length ≤ 2 * q - 2) :
    let Dset : Finset V := D.support.toFinset
    let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ q
    let UD : Finset V := U ∩ Dset
    let WD : Finset V := Dset \ UD
    let Uout : Finset V := U \ Dset
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i : Fin k, B.Walk (a i) (b i))
      (R : Finset V) (r : Fin k → V),
      R.card = k ∧
      (∀ x ∈ R, x ∉ UD) ∧
      (∀ i : Fin k, a i ∈ WD) ∧
      (∀ i : Fin k, b i ∈ Uout) ∧
      (∀ i : Fin k, (P i).IsPath) ∧
      (∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ Dset → z = a i) ∧
      (Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support) ∧
      (∀ i : Fin k, r i ∈ (P i).support) ∧
      (∀ i : Fin k, r i ∈ R) ∧
      Function.Injective r ∧
      R = Finset.univ.image r ∧
      (∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ R → z = r i) ∧
      (∀ w ∈ WD \ R, ∀ y : V, B.Adj w y → y ∈ Dset ∨ y ∈ R \ WD) ∧
      (∀ i : Fin k, r i ∈ R \ WD → B.Adj (a i) (r i)) := by
  dsimp only
  classical
  have : NeZero D.length := ⟨by omega⟩
  let t := D.length
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ q
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  let Uout : Finset V := U \ Dset
  -- Step 1: Apply Menger's set-to-set theorem in `B' := B.induce (UD : Set V)ᶜ`.
  let B' := B.induce (UD : Set V)ᶜ
  let A' : Finset ↥((UD : Set V)ᶜ) := Finset.univ.filter fun x ↦ x.1 ∈ WD
  let C' : Finset ↥((UD : Set V)ᶜ) := Finset.univ.filter fun x ↦ x.1 ∈ Uout
  obtain ⟨k, a', b', P', R', ha', hb', hP', hint', hdisj', hsep', hR'_card⟩ :=
    exists_paths_setSeparator_card_eq (G := B') A' C'
  let a : Fin k → V := fun i ↦ (a' i).1
  let b : Fin k → V := fun i ↦ (b' i).1
  let P : ∀ i : Fin k, B.Walk (a i) (b i) :=
    fun i ↦ (P' i).map (Embedding.induce (G := B) (UD : Set V)ᶜ).toHom
  let R : Finset V := R'.image Subtype.val
  have hR_card : R.card = k := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hR'_card]
  have hR_not_UD : ∀ x ∈ R, x ∉ UD := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have ha_WD : ∀ i : Fin k, a i ∈ WD := fun i ↦ (Finset.mem_filter.mp (ha' i)).2
  have hb_Uout : ∀ i : Fin k, b i ∈ Uout := fun i ↦ (Finset.mem_filter.mp (hb' i)).2
  have hP_path : ∀ i : Fin k, (P i).IsPath := fun i ↦ (hP' i).map Subtype.val_injective
  have hP_not_UD : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∉ UD := by
    intro i z hz
    obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz
    exact y.2
  have hP_meet_D : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∈ Dset → z = a i := by
    intro i z hz hzD
    obtain ⟨y, hy, rfl⟩ := mem_support_map_induce_menger hz
    by_contra hne
    have hne_a' : y ≠ a' i := fun h ↦ hne (congrArg Subtype.val h)
    have hne_b' : y ≠ b' i := fun h ↦ by
      have h1 : y.1 = b i := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp (hb_Uout i)).2 (h1 ▸ hzD)
    have hnotA := (hint' i y hy hne_a' hne_b').1
    have hyWD : y.1 ∈ WD := Finset.mem_sdiff.mpr ⟨hzD, y.2⟩
    exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyWD⟩)
  have hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support := by
    intro i j hij
    rw [List.disjoint_left]
    intro z hzi hzj
    obtain ⟨yi, hyi, rfl⟩ := mem_support_map_induce_menger hzi
    obtain ⟨yj, hyj, hyeq⟩ := mem_support_map_induce_menger hzj
    have hyij : yi = yj := Subtype.ext hyeq.symm
    exact List.disjoint_left.mp (hdisj' hij) hyi (hyij ▸ hyj)
  have hmem_induce_val : ∀ {s : Set V} {u w : V} {p : B.Walk u w}
      {hp : ∀ x ∈ p.support, x ∈ s} {z : s},
      z ∈ (p.induce s hp).support → z.1 ∈ p.support := by
    intro s u w p hp z hz
    have hmap := Walk.map_induce p hp
    have hmem : ((Embedding.induce (G := B) s).toHom z) ∈
        ((p.induce s hp).map (Embedding.induce (G := B) s).toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨z, hz, rfl⟩
    simpa [hmap] using hmem
  have hsep : ∀ x ∈ WD, ∀ y ∈ Uout, ∀ p : B.Walk x y, (∀ z ∈ p.support, z ∉ UD) →
      ∃ v ∈ p.support, v ∈ R := by
    intro x hx y hy p hp_out
    have hx' : x ∉ UD := (Finset.mem_sdiff.mp hx).2
    have hy' : y ∉ UD := fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h).2
    let p' : B'.Walk ⟨x, hx'⟩ ⟨y, hy'⟩ := p.induce (UD : Set V)ᶜ hp_out
    obtain ⟨v, hv_supp, hv_R'⟩ := hsep' ⟨x, hx'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      ⟨y, hy'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) p'
    exact ⟨v.1, hmem_induce_val hv_supp, Finset.mem_image.mpr ⟨v, hv_R', rfl⟩⟩
  have hPi_hits_R : ∀ i : Fin k, ∃ v ∈ (P i).support, v ∈ R := fun i ↦
    hsep (a i) (ha_WD i) (b i) (hb_Uout i) (P i) (hP_not_UD i)
  let r : Fin k → V := fun i ↦ (hPi_hits_R i).choose
  have hr_supp : ∀ i : Fin k, r i ∈ (P i).support := fun i ↦ (hPi_hits_R i).choose_spec.1
  have hr_mem_R : ∀ i : Fin k, r i ∈ R := fun i ↦ (hPi_hits_R i).choose_spec.2
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact List.disjoint_left.mp (hP_disj hne) (hr_supp i) (hij ▸ hr_supp j)
  have hR_eq_img : R = Finset.univ.image r := by
    refine (Finset.eq_of_subset_of_card_le (s := Finset.univ.image r) (t := R) ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hr_mem_R i
    · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      omega
  have hr_unique_on_P : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∈ R → z = r i := by
    intro i z hz hzR
    rw [hR_eq_img] at hzR
    rcases Finset.mem_image.mp hzR with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; rfl
    · exact (List.disjoint_left.mp (hP_disj hij) hz (hr_supp j)).elim
  let Rout : Finset V := R \ WD
  have hRout_not_D : ∀ x ∈ Rout, x ∉ Dset := by
    intro x hx hxD
    have hxR := (Finset.mem_sdiff.mp hx).1
    have hxnotWD := (Finset.mem_sdiff.mp hx).2
    exact hxnotWD (Finset.mem_sdiff.mpr ⟨hxD, hR_not_UD x hxR⟩)
  let idxA : Fin k → ZMod D.length := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose
  have hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose_spec
  have hidxA_inj : Function.Injective idxA := by
    intro i j hij
    have haeq : a i = a j := (hidxA_eq i).symm.trans ((congrArg (dv D hD) hij).trans (hidxA_eq j))
    by_contra hne
    have hj_st : a i ∈ (P j).support := by
      have h : ∀ u : V, u = a j → u ∈ (P j).support := by
        rintro _ rfl; exact (P j).start_mem_support
      exact h (a i) haeq
    exact List.disjoint_left.mp (hP_disj hne) (P i).start_mem_support hj_st
  -- Step 2: Define `Q` (outside vertices reachable from `WD \ R` in `B - (Dset ∪ R)`)
  -- and prove `Q = ∅` via `d`-cancellation.
  let Q : Finset V := Finset.univ.filter fun x : V ↦
    ∃ (hx : x ∉ (Dset ∪ R : Finset V)) (w : V) (_ : w ∈ WD \ R)
      (z : V) (hz : z ∉ (Dset ∪ R : Finset V)),
      B.Adj w z ∧ (B.induce ((Dset ∪ R : Finset V) : Set V)ᶜ).Reachable ⟨z, hz⟩ ⟨x, hx⟩
  have hQ_out : ∀ x ∈ Q, x ∉ Dset ∧ x ∉ R := fun x hx ↦ by
    obtain ⟨hxnot, _⟩ := (Finset.mem_filter.mp hx).2
    exact not_or.mp (by simpa [Finset.mem_union] using hxnot)
  have hQ_deg : ∀ x ∈ Q, q + 1 ≤ B.degree x := by
    intro x hx
    obtain ⟨hxnot, w, hw, z, hz, hwz, hreach⟩ := (Finset.mem_filter.mp hx).2
    by_contra hlt
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hxUout : x ∈ Uout := Finset.mem_sdiff.mpr ⟨hxU, (hQ_out x hx).1⟩
    obtain ⟨p⟩ := hreach
    let pmap : B.Walk z x := p.map (Embedding.induce _).toHom
    let p0 : B.Walk w x := Walk.cons hwz pmap
    have hp0_out : ∀ v ∈ p0.support, v ∉ UD ∧ v ∉ R := by
      intro v hv
      have hv0 : v = w ∨ v ∈ pmap.support := by
        simpa [p0, Walk.support_cons] using hv
      rcases hv0 with rfl | hv'
      · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2, (Finset.mem_sdiff.mp hw).2⟩
      · obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hv'
        have hyn := not_or.mp (by simpa [Finset.mem_union] using y.2)
        exact ⟨fun h ↦ hyn.1 (Finset.mem_inter.mp h).2, hyn.2⟩
    obtain ⟨v, hv_supp, hv_R⟩ := hsep w (Finset.mem_sdiff.mp hw).1 x hxUout p0
      (fun v hv ↦ (hp0_out v hv).1)
    exact (hp0_out v hv_supp).2 hv_R
  have hQ_nbr_sub : ∀ x ∈ Q, ∀ y : V, B.Adj x y → y ∈ Dset ∨ y ∈ Rout ∨ y ∈ Q := by
    intro x hx y hxy
    by_cases hyD : y ∈ Dset
    · exact Or.inl hyD
    · by_cases hyR : y ∈ R
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hyR, fun h ↦ hyD (Finset.mem_sdiff.mp h).1⟩))
      · right; right
        obtain ⟨hxnot, w, hw, z, hz, hwz, hreach⟩ := (Finset.mem_filter.mp hx).2
        have hynot : y ∉ (Dset ∪ R : Finset V) := by simp [hyD, hyR]
        have hxy' : (B.induce ((Dset ∪ R : Finset V) : Set V)ᶜ).Adj ⟨x, hxnot⟩ ⟨y, hynot⟩ := hxy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hynot, w, hw, z, hz, hwz,
          hreach.trans ⟨Walk.cons hxy' .nil⟩⟩
  -- Reusable spacing helper for `x ∈ Q` and `I ⊆ {i | r i ∈ Rout ∧ B.Adj x (r i) ∧ x ∉ pref i}`.
  have h1_val : (1 : ZMod D.length).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have h2_val : (2 : ZMod D.length).val = 2 := by
    rw [show (2 : ZMod D.length) = ((2 : ℕ) : ZMod D.length) from rfl,
      ZMod.val_natCast_of_lt (by omega)]
  have h3_val : (3 : ZMod D.length).val = 3 := by
    rw [show (3 : ZMod D.length) = ((3 : ℕ) : ZMod D.length) from rfl,
      ZMod.val_natCast_of_lt (by omega)]
  have h1_ne0 : (1 : ZMod D.length) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [h1_val, ZMod.val_zero] at this; omega
  have h2_ne0 : (2 : ZMod D.length) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [h2_val, ZMod.val_zero] at this; omega
  have h3_ne0 : (3 : ZMod D.length) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [h3_val, ZMod.val_zero] at this; omega
  have hex_pref_leg : ∀ (x : V) (hx : x ∈ Q) (i : Fin k),
      r i ∈ Rout → B.Adj x (r i) → x ∉ ((P i).takeUntil (r i) (hr_supp i)).support →
      ∃ (u : V) (L : B.Walk x u), L.IsPath ∧ 1 ≤ L.length ∧ B.Adj u (a i) ∧
        (∀ z ∈ L.support, z ∉ D.support ∧
          (z = x ∨ z ∈ ((P i).takeUntil (r i) (hr_supp i)).support)) := by
    intro x hx i hr_out hxr hx_notPref
    let pref := (P i).takeUntil (r i) (hr_supp i)
    have hpref_path : pref.IsPath := (hP_path i).takeUntil _
    have hpref_pos : 1 ≤ pref.length := by
      by_contra h0
      have heq : a i = r i := Walk.eq_of_length_eq_zero (p := pref) (by omega)
      exact hRout_not_D (r i) hr_out (heq ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
    obtain ⟨u, hau, tail, hpref_def⟩ := walk_cons_of_pos pref hpref_pos
    have htail_path : tail.IsPath := (hpref_def ▸ hpref_path).of_cons
    have htail_inPref : ∀ z ∈ tail.support, z ∈ pref.support ∧ z ≠ a i := by
      intro z hz
      have hz_pref : z ∈ pref.support := by
        rw [hpref_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
      refine ⟨hz_pref, fun hza ↦ ?_⟩
      have hnd := (hpref_def ▸ hpref_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (hza ▸ hz)
    let L : B.Walk x u := Walk.cons hxr tail.reverse
    have hL_path : L.IsPath := Walk.IsPath.cons htail_path.reverse fun hmem ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hx_notPref (htail_inPref x hmem).1
    refine ⟨u, L, hL_path, by simp [L], hau.symm, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with hzx | hz'
    · rw [hzx]; exact ⟨fun h ↦ (hQ_out x hx).1 ((hDset_mem x).mpr h), Or.inl rfl⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hz'
      have h1 := htail_inPref z hz'
      have hzP : z ∈ (P i).support :=
        Walk.support_takeUntil_subset_support (P i) (hr_supp i) h1.1
      exact ⟨fun h ↦ h1.2 (hP_meet_D i z hzP ((hDset_mem z).mpr h)), Or.inr h1.1⟩
  -- For any `x ∈ Q`, `Nx` and `Zx` (from any `I` with `x ∉ pref i`) satisfy the 6 spacing axioms.
  have h6_spacing : ∀ (x : V) (hx : x ∈ Q) (Nx : Finset (ZMod D.length)) (I : Finset (Fin k)),
      (∀ p ∈ Nx, B.Adj x (dv D hD p)) →
      (∀ i ∈ I, r i ∈ Rout ∧ B.Adj x (r i) ∧ x ∉ ((P i).takeUntil (r i) (hr_supp i)).support) →
      let Zx := I.image idxA
      (∀ p ∈ Nx, p + 1 ∉ Nx) ∧
      (∀ p ∈ Nx, p + 1 ∉ Zx) ∧ (∀ p ∈ Nx, p + 2 ∉ Zx) ∧
      (∀ q ∈ Zx, q + 1 ∉ Nx) ∧ (∀ q ∈ Zx, q + 2 ∉ Nx) ∧
      (∀ q ∈ Zx, q + 3 ∉ Zx) := by
    intro x hx Nx I hNx hI Zx
    have hx_notD := (hQ_out x hx).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp hp1
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
        (hNx p hp).symm (hNx (p + 1) hp1) .nil Walk.IsPath.nil
        (by simp [show x ∉ D.support from fun h ↦ hx_notD ((hDset_mem x).mpr h)])
      have hsub : (p + 1) - p = (1 : ZMod D.length) := by ring
      rw [hsub, h1_val] at hgap; simp at hgap
    · intro p hp hq
      rcases Finset.mem_image.mp hq with ⟨i, hi, hiq⟩
      obtain ⟨hr_out, hxr, hx_notP⟩ := hI i hi
      obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_pref_leg x hx i hr_out hxr hx_notP
      have huq : B.Adj u (dv D hD (p + 1)) := by rw [← hiq, hidxA_eq i]; exact hu_adj
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
        (hNx p hp).symm huq L hL_p (fun z hz ↦ (hL_s z hz).1)
      have hsub : (p + 1) - p = (1 : ZMod D.length) := by ring
      rw [hsub, h1_val] at hgap; omega
    · intro p hp hq
      rcases Finset.mem_image.mp hq with ⟨i, hi, hiq⟩
      obtain ⟨hr_out, hxr, hx_notP⟩ := hI i hi
      obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_pref_leg x hx i hr_out hxr hx_notP
      have huq : B.Adj u (dv D hD (p + 2)) := by rw [← hiq, hidxA_eq i]; exact hu_adj
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h2_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
        (hNx p hp).symm huq L hL_p (fun z hz ↦ (hL_s z hz).1)
      have hsub : (p + 2) - p = (2 : ZMod D.length) := by ring
      rw [hsub, h2_val] at hgap; omega
    · intro q hq hp
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      obtain ⟨hr_out, hxr, hx_notP⟩ := hI i hi
      obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_pref_leg x hx i hr_out hxr hx_notP
      have hqu : B.Adj (dv D hD (idxA i)) u := by rw [hidxA_eq i]; exact hu_adj.symm
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
        hqu (hNx _ hp) L.reverse hL_p.reverse
        (fun z hz ↦ (hL_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
      have hsub : (idxA i + 1) - idxA i = (1 : ZMod D.length) := by ring
      rw [hsub, h1_val, Walk.length_reverse] at hgap; omega
    · intro q hq hp
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      obtain ⟨hr_out, hxr, hx_notP⟩ := hI i hi
      obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_pref_leg x hx i hr_out hxr hx_notP
      have hqu : B.Adj (dv D hD (idxA i)) u := by rw [hidxA_eq i]; exact hu_adj.symm
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h2_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
        hqu (hNx _ hp) L.reverse hL_p.reverse
        (fun z hz ↦ (hL_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
      have hsub : (idxA i + 2) - idxA i = (2 : ZMod D.length) := by ring
      rw [hsub, h2_val, Walk.length_reverse] at hgap; omega
    · intro q hq hq3
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hq3 with ⟨j, hj, hjq⟩
      have hij : i ≠ j := fun h ↦ by
        subst h; exact h3_ne0 (add_left_cancel (hjq.symm.trans (add_zero _).symm))
      obtain ⟨hi_r, hi_a, hi_np⟩ := hI i hi
      obtain ⟨hj_r, hj_a, hj_np⟩ := hI j hj
      obtain ⟨ui, Li, hLi_p, hLi_l, hui, hLi_s⟩ := hex_pref_leg x hx i hi_r hi_a hi_np
      obtain ⟨uj, Lj, hLj_p, hLj_l, huj, hLj_s⟩ := hex_pref_leg x hx j hj_r hj_a hj_np
      let Lij : B.Walk ui uj := Li.reverse.append Lj
      have hLij_path : Lij.IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hLi_p.reverse.support_nodup, hLj_p.support_nodup.tail, fun z hzi w hwj hzw ↦ ?_⟩
        subst hzw
        rw [Walk.support_reverse, List.mem_reverse] at hzi
        rcases (hLi_s z hzi).2 with hzx | hzPi
        · have hLj_eq : Lj.support = x :: Lj.support.tail := by
            have h := (List.cons_head_tail (Walk.support_ne_nil Lj)).symm
            rwa [Walk.head_support] at h
          have hnd := hLj_p.support_nodup; rw [hLj_eq, List.nodup_cons] at hnd
          exact hnd.1 (hzx ▸ hwj)
        · rcases (hLj_s z (List.mem_of_mem_tail hwj)).2 with hzx | hzPj
          · exact hi_np (hzx ▸ hzPi)
          · exact List.disjoint_left.mp (hP_disj hij)
              (Walk.support_takeUntil_subset_support _ _ hzPi)
              (Walk.support_takeUntil_subset_support _ _ hzPj)
      have hLij_out : ∀ z ∈ Lij.support, z ∉ D.support := by
        intro z hz
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzi | hzj
        · rw [Walk.support_reverse, List.mem_reverse] at hzi; exact (hLi_s z hzi).1
        · exact (hLj_s z (List.mem_of_mem_tail hzj)).1
      have hqu : B.Adj (dv D hD (idxA i)) ui := by rw [hidxA_eq i]; exact hui.symm
      have huj' : B.Adj uj (dv D hD (idxA i + 3)) := by rw [← hjq, hidxA_eq j]; exact huj
      have hgap := dv_forward_gap_ge hD hDmax
        (fun h ↦ h3_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
        hqu huj' Lij hLij_path hLij_out
      have hsub : (idxA i + 3) - idxA i = (3 : ZMod D.length) := by ring
      rw [hsub, h3_val, Walk.length_append, Walk.length_reverse] at hgap
      omega
  -- Every `x ∈ Q` has `1 ≤ (B.neighborFinset x ∩ Q).card`.
  have hQ_inner_deg : ∀ x ∈ Q, 1 ≤ (B.neighborFinset x ∩ Q).card := by
    intro x hx
    let Nx : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj x (dv D hD p)
    have hNx_card : Nx.card = (B.neighborFinset x ∩ Dset).card := by
      refine Finset.card_bij (fun p _ ↦ dv D hD p) ?_ (fun _ _ _ _ h ↦ dv_injective hD h) ?_
      · intro p hp
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset x _).mpr (Finset.mem_filter.mp hp).2,
          (hDset_mem _).mpr (dv_mem_support hD p)⟩
      · intro y hy
        obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
        obtain ⟨p, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset x _).mp hyN⟩, rfl⟩
    let Sx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj x (r i)
    let Ix : Finset (Fin k) := Sx.filter fun i ↦
      x ∉ ((P i).takeUntil (r i) (hr_supp i)).support
    have hSx_eq : (B.neighborFinset x ∩ Rout).card = Sx.card := by
      refine (Finset.card_bij (fun i _ ↦ r i) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_).symm
      · intro i hi
        obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset x _).mpr hiA, hiR⟩
      · intro y hy
        obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
        have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
        rw [hR_eq_img] at hyR'
        rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset x _).mp hyN⟩, rfl⟩
    have hRout_card : (B.neighborFinset x ∩ Rout).card ≤ Ix.card + 1 := by
      rw [hSx_eq]
      have hdiff_le1 : (Sx \ Ix).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hi_in : x ∈ (P i).support := by
          have hi1 := (Finset.mem_sdiff.mp hi).1
          have hi2 := (Finset.mem_sdiff.mp hi).2
          by_contra hnot
          exact hi2 (Finset.mem_filter.mpr ⟨hi1, fun h ↦
            hnot (Walk.support_takeUntil_subset_support _ _ h)⟩)
        have hj_in : x ∈ (P j).support := by
          have hj1 := (Finset.mem_sdiff.mp hj).1
          have hj2 := (Finset.mem_sdiff.mp hj).2
          by_contra hnot
          exact hj2 (Finset.mem_filter.mpr ⟨hj1, fun h ↦
            hnot (Walk.support_takeUntil_subset_support _ _ h)⟩)
        by_contra hij
        exact List.disjoint_left.mp (hP_disj hij) hi_in hj_in
      have hcard_sdiff : (Sx \ Ix).card + Ix.card = Sx.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Sx)
      omega
    obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ := h6_spacing x hx Nx Ix
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (fun i hi ↦ by
        obtain ⟨hiS, hinot⟩ := Finset.mem_filter.mp hi
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hiS).2
        exact ⟨h1, h2, hinot⟩)
    have hspace := card_add_card_le_half_of_zmod_spacing (t := D.length) h4 Nx (Ix.image idxA)
      hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
    rw [Finset.card_image_of_injective Ix hidxA_inj] at hspace
    have hsub_nbr : B.neighborFinset x ⊆
        (B.neighborFinset x ∩ Dset) ∪ ((B.neighborFinset x ∩ Rout) ∪ (B.neighborFinset x ∩ Q)) := by
      intro y hy
      rcases hQ_nbr_sub x hx y ((B.mem_neighborFinset x y).mp hy) with hyD | hyR | hyQ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyR⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyQ⟩))
    have hcard_tot := Finset.card_le_card hsub_nbr
    have hu1 := Finset.card_union_le (B.neighborFinset x ∩ Dset)
      ((B.neighborFinset x ∩ Rout) ∪ (B.neighborFinset x ∩ Q))
    have hu2 := Finset.card_union_le (B.neighborFinset x ∩ Rout) (B.neighborFinset x ∩ Q)
    have hdx := hQ_deg x hx
    rw [← card_neighborFinset_eq_degree] at hdx
    omega
  -- Prove `Q = ∅` via end-block extraction + `d`-cancellation!
  have hQ_empty : Q = ∅ := by
    by_contra hQ_ne
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ_ne
    let BQ := B.induce (Q : Set V)
    let Q₀ : Finset V := Q.filter fun x ↦ ∃ hx : x ∈ Q, BQ.Reachable ⟨x₀, hx₀⟩ ⟨x, hx⟩
    have hQ₀_sub : Q₀ ⊆ Q := Finset.filter_subset _ Q
    have hQ₀_closed : ∀ x ∈ Q₀, ∀ y ∈ Q, B.Adj x y → y ∈ Q₀ := by
      intro x hx y hy hxy
      obtain ⟨hxQ, hreach⟩ := (Finset.mem_filter.mp hx).2
      have hxy' : BQ.Adj ⟨x, hxQ⟩ ⟨y, hy⟩ := hxy
      exact Finset.mem_filter.mpr ⟨hy, hy, hreach.trans ⟨Walk.cons hxy' .nil⟩⟩
    have hQ₀_conn : (B.induce (Q₀ : Set V)).Connected := by
      have : Nonempty (Q₀ : Set V) :=
        ⟨⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨hxQ, hrx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyQ, hry⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := hrx.symm.trans hry
      refine ⟨(p.map (Embedding.induce _).toHom).induce (Q₀ : Set V) fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_support_map_induce_menger hz
      exact Finset.mem_filter.mpr ⟨w.2, w.2, hrx.trans ⟨p.takeUntil w hw⟩⟩
    have hQ₀_deg1 : ∀ x : (Q₀ : Set V), 1 ≤ (B.induce (Q₀ : Set V)).degree x := by
      intro x
      have hsub : B.neighborFinset x.1 ∩ Q ⊆
          ((B.induce (Q₀ : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        obtain ⟨hyN, hyQ⟩ := Finset.mem_inter.mp hy
        have hyQ₀ := hQ₀_closed x.1 x.2 y hyQ ((B.mem_neighborFinset x.1 y).mp hyN)
        rw [Finset.mem_map]
        exact ⟨⟨y, hyQ₀⟩,
          (mem_neighborFinset _ x ⟨y, hyQ₀⟩).mpr ((B.mem_neighborFinset x.1 y).mp hyN), rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
      exact (hQ_inner_deg x.1 (hQ₀_sub x.2)).trans hle
    have hQ₀_card2 : 2 ≤ Fintype.card (Q₀ : Set V) := by
      have h1 := hQ₀_deg1 ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩
      have h2' := (B.induce (Q₀ : Set V)).degree_lt_card_verts
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩
      omega
    obtain ⟨S', c₀'0, hc₀'0_S', hS'_card2, hS'_closed0, hS'_type0, hS'_pref1, hS'_pref2⟩ :=
      exists_preferred_end_block hQ₀_conn hQ₀_card2 (fun x ↦ ∃ p, B.Adj x.1 (dv D hD p))
    let S : Finset V := S'.image Subtype.val
    have hS_card : S.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS_sub_Q₀ : S ⊆ Q₀ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hS_sub_Q : S ⊆ Q := fun x hx ↦ hQ₀_sub (hS_sub_Q₀ hx)
    have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx hxD ↦
      (hQ_out x (hS_sub_Q hx)).1 ((hDset_mem x).mpr hxD)
    have hS_iso : ((B.induce (Q₀ : Set V)).induce (S' : Set (Q₀ : Set V))) ≃g
        (B.induce (S : Set V)) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, hS_sub_Q₀ y.2⟩, by
          rcases Finset.mem_image.mp y.2 with ⟨z, hz, hzeq⟩
          exact (Subtype.ext hzeq : z = ⟨y.1, hS_sub_Q₀ y.2⟩) ▸ hz⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
        map_rel_iff' := Iff.rfl }
    have hS_deg_eq : ∀ x : (S : Set V),
        (B.induce (S : Set V)).degree x = (B.neighborFinset x.1 ∩ S).card := by
      intro x
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro y hy
        exact Finset.mem_inter.mpr
          ⟨(B.mem_neighborFinset x.1 y.1).mpr ((mem_neighborFinset _ x y).mp hy), y.2⟩
      · intro y hy
        obtain ⟨hyN, hyS⟩ := Finset.mem_inter.mp hy
        exact ⟨⟨y, hyS⟩, (mem_neighborFinset _ x ⟨y, hyS⟩).mpr
          ((B.mem_neighborFinset x.1 y).mp hyN), rfl⟩
    obtain ⟨c₀', hc₀'_S', hS'_closed, hS'_type, v, hvS, hv_ne_c₀, hv_min_er, hv_min_all,
        hS_pref1, hS_pref2⟩ :
        ∃ (c₀' : (Q₀ : Set V)), c₀' ∈ S' ∧
          (∀ x ∈ S', x ≠ c₀' → ∀ y : (Q₀ : Set V), (B.induce (Q₀ : Set V)).Adj x y → y ∈ S') ∧
          ((S'.card = 2 ∧ ∃ u ∈ S', u ≠ c₀' ∧ (B.induce (Q₀ : Set V)).Adj c₀' u) ∨
            ((B.induce (Q₀ : Set V)).induce (S' : Set (Q₀ : Set V))).IsVertexConnected 2) ∧
          ∃ v ∈ S, v ≠ c₀'.1 ∧
            (∀ x ∈ S.erase c₀'.1, (B.neighborFinset v ∩ S).card ≤ (B.neighborFinset x ∩ S).card) ∧
            ((∀ x ∈ Q₀, x ∈ S) → ∀ x ∈ S,
              (B.neighborFinset v ∩ S).card ≤ (B.neighborFinset x ∩ S).card) ∧
            ((∀ x ∈ S, x ≠ c₀'.1 → ∀ p, ¬B.Adj x (dv D hD p)) ∨ (∀ x ∈ Q₀, x ∈ S) ∨
              (∃ y ∈ Q₀, y ∉ S ∧ ∃ p, B.Adj y (dv D hD p))) ∧
            ((∀ x ∈ S, x ≠ c₀'.1 → ∀ p, ¬B.Adj x (dv D hD p)) ∨ (∀ x ∈ Q₀, x ∈ S) ∨
              (B.induce (S : Set V)).IsVertexConnected 2 ∨
              (∃ v₂ ∈ Q₀, v₂ ∉ S ∧ (B.neighborFinset v₂ ∩ Q₀).card = 1 ∧
                ∃ p₂, B.Adj v₂ (dv D hD p₂))) := by
      by_cases hS_all : ∀ x ∈ Q₀, x ∈ S
      · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvS, hv_min⟩ := Finset.exists_min_image S
          (fun x ↦ (B.neighborFinset x ∩ S).card) hS_ne
        have hEr_ne : (S.erase v).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hvS]; omega)
        obtain ⟨c, hc_er⟩ := hEr_ne
        have hc_ne_v : c ≠ v := (Finset.mem_erase.mp hc_er).1
        have hcS : c ∈ S := (Finset.mem_erase.mp hc_er).2
        have hcS' : (⟨c, hS_sub_Q₀ hcS⟩ : (Q₀ : Set V)) ∈ S' := by
          rcases Finset.mem_image.mp hcS with ⟨z, hz, hzeq⟩
          exact (Subtype.ext hzeq : z = ⟨c, hS_sub_Q₀ hcS⟩) ▸ hz
        have hS'_all : ∀ y : (Q₀ : Set V), y ∈ S' := fun y ↦ by
          rcases Finset.mem_image.mp (hS_all y.1 y.2) with ⟨z, hz, hzeq⟩
          exact (Subtype.ext hzeq : z = y) ▸ hz
        refine ⟨⟨c, hS_sub_Q₀ hcS⟩, hcS', fun _ _ _ y _ ↦ hS'_all y, ?_, v, hvS, hc_ne_v.symm,
          fun x hx ↦ hv_min x (Finset.mem_of_mem_erase hx), fun _ ↦ hv_min,
          Or.inr (Or.inl hS_all), Or.inr (Or.inl hS_all)⟩
        rcases hS'_type0 with ⟨h2c, u0, hu0, hu0ne, hadj0⟩ | h2conn
        · refine Or.inl ⟨h2c, ⟨v, hS_sub_Q₀ hvS⟩, hS'_all _,
            fun h ↦ hc_ne_v (congrArg Subtype.val h).symm, ?_⟩
          have hPair : S' = {c₀'0, u0} :=
            (Finset.eq_of_subset_of_card_le (s := {c₀'0, u0}) (t := S') (fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hc₀'0_S'
              · exact hu0)
              (by rw [Finset.card_pair hu0ne.symm, h2c])).symm
          have h1 := hS'_all ⟨c, hS_sub_Q₀ hcS⟩; have h2 := hS'_all ⟨v, hS_sub_Q₀ hvS⟩
          rw [hPair, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
          · exact (hc_ne_v (congrArg Subtype.val (h1a.trans h2a.symm))).elim
          · rw [h1a, h2b]; exact hadj0
          · rw [h1b, h2a]; exact hadj0.symm
          · exact (hc_ne_v (congrArg Subtype.val (h1b.trans h2b.symm))).elim
        · exact Or.inr h2conn
      · have hc₀S0 : c₀'0.1 ∈ S := Finset.mem_image.mpr ⟨c₀'0, hc₀'0_S', rfl⟩
        have hEr_ne : (S.erase c₀'0.1).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hc₀S0]; omega)
        obtain ⟨v, hv_er, hv_min⟩ := Finset.exists_min_image (S.erase c₀'0.1)
          (fun x ↦ (B.neighborFinset x ∩ S).card) hEr_ne
        refine ⟨c₀'0, hc₀'0_S', hS'_closed0, hS'_type0, v, (Finset.mem_erase.mp hv_er).2,
          (Finset.mem_erase.mp hv_er).1, hv_min, fun h ↦ (hS_all h).elim, ?_, ?_⟩
        · rcases hS'_pref1 with hnoD | hall | ⟨y, hy_notS', p, hadj⟩
          · exact Or.inl fun x hx hxne p hadj ↦ by
              rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
              exact hnoD z hz (fun h ↦ hxne (congrArg Subtype.val h)) ⟨p, hadj⟩
          · exact Or.inr (Or.inl fun x hx ↦ Finset.mem_image.mpr ⟨⟨x, hx⟩, hall _, rfl⟩)
          · exact Or.inr (Or.inr ⟨y.1, y.2, fun hyS ↦ by
              rcases Finset.mem_image.mp hyS with ⟨z, hz, hzeq⟩
              exact hy_notS' ((Subtype.ext hzeq : z = y) ▸ hz), p, hadj⟩)
        · rcases hS'_pref2 with hnoD | hall | h2c | ⟨v₂, hv₂_notS', hv₂_deg, p₂, hadj⟩
          · exact Or.inl fun x hx hxne p hadj ↦ by
              rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
              exact hnoD z hz (fun h ↦ hxne (congrArg Subtype.val h)) ⟨p, hadj⟩
          · exact Or.inr (Or.inl fun x hx ↦ Finset.mem_image.mpr ⟨⟨x, hx⟩, hall _, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl (hS_iso.symm.isVertexConnected_iff.mp h2c)))
          · refine Or.inr (Or.inr (Or.inr ⟨v₂.1, v₂.2, fun hv₂S ↦ by
              rcases Finset.mem_image.mp hv₂S with ⟨z, hz, hzeq⟩
              exact hv₂_notS' ((Subtype.ext hzeq : z = v₂) ▸ hz), ?_, p₂, hadj⟩))
            rw [← hv₂_deg]
            refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_
              (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
            · intro y hy
              exact (mem_neighborFinset _ v₂ _).mpr ((B.mem_neighborFinset v₂.1 y).mp
                (Finset.mem_inter.mp hy).1)
            · intro y hy
              exact ⟨y.1, Finset.mem_inter.mpr ⟨(B.mem_neighborFinset v₂.1 y.1).mpr
                ((mem_neighborFinset _ v₂ y).mp hy), y.2⟩, rfl⟩
    have hc₀S : c₀'.1 ∈ S := Finset.mem_image.mpr ⟨c₀', hc₀'_S', rfl⟩
    have hS_nbr_eq : ∀ x ∈ S, x ≠ c₀'.1 →
        B.neighborFinset x ∩ Q = B.neighborFinset x ∩ S := by
      intro x hx hxne
      ext y
      simp only [Finset.mem_inter]
      refine ⟨fun ⟨hyN, hyQ⟩ ↦ ⟨hyN, ?_⟩, fun ⟨hyN, hyS⟩ ↦ ⟨hyN, hS_sub_Q hyS⟩⟩
      have hx_in_S' : (⟨x, hS_sub_Q₀ hx⟩ : (Q₀ : Set V)) ∈ S' := by
        rcases Finset.mem_image.mp hx with ⟨z, hz, hzeq⟩
        exact (Subtype.ext hzeq : z = ⟨x, hS_sub_Q₀ hx⟩) ▸ hz
      have hyQ₀ := hQ₀_closed x (hS_sub_Q₀ hx) y hyQ ((B.mem_neighborFinset x y).mp hyN)
      have hyS' := hS'_closed _ hx_in_S' (fun h ↦ hxne (congrArg Subtype.val h)) ⟨y, hyQ₀⟩
        ((B.mem_neighborFinset x y).mp hyN)
      exact Finset.mem_image.mpr ⟨⟨y, hyQ₀⟩, hyS', rfl⟩
    have hvQ : v ∈ Q := hS_sub_Q hvS
    set d := (B.neighborFinset v ∩ S).card
    have hd_pos : 1 ≤ d := by
      have h1 := hQ_inner_deg v hvQ
      rw [hS_nbr_eq v hvS hv_ne_c₀] at h1
      exact h1
    have hS_deg_ge : ∀ x : (S : Set V), x.1 ≠ c₀'.1 → d ≤ (B.induce (S : Set V)).degree x := by
      intro x hxne
      rw [hS_deg_eq x]
      exact hv_min_er x.1 (Finset.mem_erase.mpr ⟨hxne, x.2⟩)
    -- Every distinct pair `u ≠ w ∈ S` has a simple `(u, w)`-path in `S` of length `≥ d`.
    have hS_path : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
        ∃ Qp : B.Walk u w, Qp.IsPath ∧ d ≤ Qp.length ∧ ∀ z ∈ Qp.support, z ∈ S := by
      rcases hS'_type with ⟨hS'2, u', hu'S', hu'ne, hcu'⟩ | hS'_2conn
      · have hd1 : d = 1 := by
          have hlt := (B.induce (S : Set V)).degree_lt_card_verts ⟨v, hvS⟩
          rw [hS_deg_eq ⟨v, hvS⟩] at hlt
          have hcardS : Fintype.card (S : Set V) = S.card := by simp
          rw [hcardS, hS_card, hS'2] at hlt
          dsimp only at hlt; dsimp only [d]; omega
        have hPair : S = {c₀'.1, u'.1} := by
          refine (Finset.eq_of_subset_of_card_le (s := {c₀'.1, u'.1}) (t := S) ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hc₀S
            · exact Finset.mem_image.mpr ⟨u', hu'S', rfl⟩
          · rw [Finset.card_pair (fun h ↦ hu'ne (Subtype.ext h.symm)), hS_card, hS'2]
        intro u hu w hw huw
        rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hu hw
        have hcuB : B.Adj c₀'.1 u'.1 := hcu'
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · exact (huw rfl).elim
        · exact ⟨Walk.cons hcuB .nil,
            Walk.IsPath.cons Walk.IsPath.nil (by simp [huw]), by simp [hd1], fun z hz ↦ by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rw [hPair]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz⟩
        · exact ⟨Walk.cons hcuB.symm .nil,
            Walk.IsPath.cons Walk.IsPath.nil (by simp [huw]), by simp [hd1], fun z hz ↦ by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rw [hPair]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz.symm⟩
        · exact (huw rfl).elim
      · have hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2 :=
          hS_iso.symm.isVertexConnected_iff.mp hS'_2conn
        intro u hu w hw huw
        by_cases hd1 : d = 1
        · have hpre := (isVertexConnected_iff.mp hS_2conn).2 (s := ∅) (by simp)
          obtain ⟨p⟩ := hpre ⟨⟨u, hu⟩, by simp⟩ ⟨⟨w, hw⟩, by simp⟩
          let pP := p.toPath
          let p1 := pP.1.map (Embedding.induce (G := B.induce (S : Set V)) _).toHom
          let pS : B.Walk u w := p1.map (Embedding.induce (S : Set V)).toHom
          have hpS_path : pS.IsPath :=
            (pP.2.map Subtype.val_injective).map Subtype.val_injective
          have hpS_pos : 1 ≤ pS.length := by
            by_contra h0; exact huw (Walk.eq_of_length_eq_zero (p := pS) (by omega))
          refine ⟨pS, hpS_path, by omega, fun z hz ↦ ?_⟩
          obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz
          exact y.2
        · obtain ⟨p, hp, hplen⟩ := exists_isPath_length_ge_of_isVertexConnected_two_except_one
            hS_2conn ⟨c₀'.1, hc₀S⟩ (by omega : 2 ≤ d)
            (fun x hx ↦ hS_deg_ge x (fun h ↦ hx (Subtype.ext h)))
            (x := ⟨u, hu⟩) (y := ⟨w, hw⟩) (fun h ↦ huw (congrArg Subtype.val h))
          let pB : B.Walk u w := p.map (Embedding.induce (S : Set V)).toHom
          have hpB_len : pB.length = p.length := Walk.length_map _ p
          refine ⟨pB, hp.map Subtype.val_injective, by rw [hpB_len]; exact hplen, fun z hz ↦ ?_⟩
          obtain ⟨y, _, rfl⟩ := mem_support_map_induce_menger hz
          exact y.2
    -- Gluing `S` to `D` via two disjoint paths gives `d + (t + 1) / 2 + 2 ≤ t`, so `2 * d + 4 ≤ t`.
    have h2d4 : 2 * d + 4 ≤ D.length := by
      obtain ⟨w, C, hC, hClen⟩ := exists_cycle_of_two_disjoint_paths_from_set_to_cycle h2 hD
        (by omega : 2 ≤ S.card) hS_disj_D hS_path
      have hmax := hDmax w C hC
      omega
    -- Now specialize to `v ∈ S \ {c₀'}` and count `Nv` and `Sv`.
    let Nv : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj v (dv D hD p)
    have hNv_card : Nv.card = (B.neighborFinset v ∩ Dset).card := by
      refine Finset.card_bij (fun p _ ↦ dv D hD p) ?_ (fun _ _ _ _ h ↦ dv_injective hD h) ?_
      · intro p hp
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hp).2,
          (hDset_mem _).mpr (dv_mem_support hD p)⟩
      · intro y hy
        obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
        obtain ⟨p, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset v _).mp hyN⟩, rfl⟩
    let Sv : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj v (r i)
    have hSv_card : (B.neighborFinset v ∩ Rout).card = Sv.card := by
      refine (Finset.card_bij (fun i _ ↦ r i) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_).symm
      · intro i hi
        obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset v _).mpr hiA, hiR⟩
      · intro y hy
        obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
        have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
        rw [hR_eq_img] at hyR'
        rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset v _).mp hyN⟩, rfl⟩
    have hv_deg_tot : q + 1 ≤ d + Nv.card + Sv.card := by
      have hsub_nbr : B.neighborFinset v ⊆
          (B.neighborFinset v ∩ Dset) ∪
            ((B.neighborFinset v ∩ Rout) ∪ (B.neighborFinset v ∩ Q)) := by
        intro y hy
        rcases hQ_nbr_sub v hvQ y ((B.mem_neighborFinset v y).mp hy) with hyD | hyR | hyQ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyR⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyQ⟩))
      have hcard_tot := Finset.card_le_card hsub_nbr
      have hu1 := Finset.card_union_le (B.neighborFinset v ∩ Dset)
        ((B.neighborFinset v ∩ Rout) ∪ (B.neighborFinset v ∩ Q))
      have hu2 := Finset.card_union_le (B.neighborFinset v ∩ Rout) (B.neighborFinset v ∩ Q)
      have hdv := hQ_deg v hvQ
      rw [← card_neighborFinset_eq_degree] at hdv
      rw [hS_nbr_eq v hvS hv_ne_c₀] at hcard_tot hu1 hu2
      dsimp only [d]; omega
    have hQ₀_disj_D : ∀ x ∈ Q₀, x ∉ D.support := fun x hx hxD ↦
      (hQ_out x (hQ₀_sub hx)).1 ((hDset_mem x).mpr hxD)
    have hS_closed_V : ∀ x ∈ S, x ≠ c₀'.1 → ∀ y ∈ Q₀, B.Adj x y → y ∈ S :=
      fun x hx hxne y hy hxy ↦ by
      have hx' : (⟨x, hS_sub_Q₀ hx⟩ : (Q₀ : Set V)) ∈ S' := by
        rcases Finset.mem_image.mp hx with ⟨z, hz, hzeq⟩
        exact (Subtype.ext hzeq : z = ⟨x, hS_sub_Q₀ hx⟩) ▸ hz
      exact Finset.mem_image.mpr ⟨⟨y, hy⟩,
        hS'_closed _ hx' (fun h ↦ hxne (congrArg Subtype.val h)) ⟨y, hy⟩ hxy, rfl⟩
    have hQ₀_deg_tot : ∀ s ∈ Q₀,
        q + 1 ≤ (B.neighborFinset s ∩ Q₀).card +
          (Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)).card +
          (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)).card := by
      intro s hsQ₀
      have hsQ := hQ₀_sub hsQ₀
      have h1 : (Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)).card =
          (B.neighborFinset s ∩ Dset).card :=
        Finset.card_bij (fun p _ ↦ dv D hD p)
          (fun p hp ↦ Finset.mem_inter.mpr ⟨(B.mem_neighborFinset s _).mpr
            (Finset.mem_filter.mp hp).2, (hDset_mem _).mpr (dv_mem_support hD p)⟩)
          (fun _ _ _ _ h ↦ dv_injective hD h)
          (fun y hy ↦ by
            obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
            obtain ⟨p, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
            exact ⟨p, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (B.mem_neighborFinset s _).mp hyN⟩, rfl⟩)
      have h2 : (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)).card =
          (B.neighborFinset s ∩ Rout).card :=
        Finset.card_bij (fun i _ ↦ r i)
          (fun i hi ↦ Finset.mem_inter.mpr ⟨(B.mem_neighborFinset s _).mpr
            (Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hi).2.1⟩)
          (fun _ _ _ _ h ↦ hr_inj h)
          (fun y hy ↦ by
            obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
            have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
            rw [hR_eq_img] at hyR'; rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
            exact ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset s _).mp hyN⟩, rfl⟩)
      have h3 : B.neighborFinset s ∩ Q = B.neighborFinset s ∩ Q₀ := by
        ext y; simp only [Finset.mem_inter]
        exact ⟨fun ⟨hN, hQ⟩ ↦ ⟨hN, hQ₀_closed s hsQ₀ y hQ ((B.mem_neighborFinset s y).mp hN)⟩,
          fun ⟨hN, hQ⟩ ↦ ⟨hN, hQ₀_sub hQ⟩⟩
      have hsub : B.neighborFinset s ⊆ (B.neighborFinset s ∩ Dset) ∪
          ((B.neighborFinset s ∩ Rout) ∪ (B.neighborFinset s ∩ Q)) := fun y hy ↦ by
        rcases hQ_nbr_sub s hsQ y ((B.mem_neighborFinset s y).mp hy) with hyD | hyR | hyQ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyR⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyQ⟩))
      have hct := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le (B.neighborFinset s ∩ Dset)
        ((B.neighborFinset s ∩ Rout) ∪ (B.neighborFinset s ∩ Q))
      have hu2 := Finset.card_union_le (B.neighborFinset s ∩ Rout) (B.neighborFinset s ∩ Q)
      have hds := hQ_deg s hsQ; rw [← card_neighborFinset_eq_degree] at hds
      rw [h3] at hct hu1 hu2; omega
    -- Partition `Iv := {i ∈ Sv | v ∉ pref i}` into `Ihit` (hits `S`) and `J` (disjoint from `S`).
    let Iv : Finset (Fin k) := Sv.filter fun i ↦
      v ∉ ((P i).takeUntil (r i) (hr_supp i)).support
    have hSv_le_Iv : Sv.card ≤ Iv.card + 1 := by
      have hdiff_le1 : (Sv \ Iv).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hi_in : v ∈ (P i).support := by
          have hi1 := (Finset.mem_sdiff.mp hi).1
          have hi2 := (Finset.mem_sdiff.mp hi).2
          by_contra hnot
          exact hi2 (Finset.mem_filter.mpr ⟨hi1, fun h ↦
            hnot (Walk.support_takeUntil_subset_support _ _ h)⟩)
        have hj_in : v ∈ (P j).support := by
          have hj1 := (Finset.mem_sdiff.mp hj).1
          have hj2 := (Finset.mem_sdiff.mp hj).2
          by_contra hnot
          exact hj2 (Finset.mem_filter.mpr ⟨hj1, fun h ↦
            hnot (Walk.support_takeUntil_subset_support _ _ h)⟩)
        by_contra hij
        exact List.disjoint_left.mp (hP_disj hij) hi_in hj_in
      have hcard_sdiff : (Sv \ Iv).card + Iv.card = Sv.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Sv)
      omega
    let Ihit : Finset (Fin k) := Iv.filter fun i ↦
      ∃ z ∈ ((P i).takeUntil (r i) (hr_supp i)).support, z ∈ S
    let J : Finset (Fin k) := Iv \ Ihit
    have hIv_split : Ihit.card + J.card = Iv.card := by
      have h1 : J.card + Ihit.card = Iv.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Iv)
      omega
    -- Reusable bridge distance lemma: given a vertex `h0 : ZMod D.length`, a vertex `s0 ∈ S \ {v}`,
    -- and a simple path `K : B.Walk u0 s0` with `B.Adj (dv D hD h0) u0` outside `D.support`,
    -- meeting `S` only at `s0`, every `p ∈ Nv` with `p ≠ h0` has distance `≥ d + 2` from `h0`,
    -- and every `j ∈ J` with `pref j` disjoint from `K.support` has distance `≥ d + 3` from `h0`.
    have hbridge_N_len : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
        s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
        K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
        d + 2 + K.length ≤ (p - h0).val ∧ d + 2 + K.length ≤ (h0 - p).val := by
      intro h0 p s0 u0 K hs0S hs0v hph0 hvp hh0u hKp hKout hKmeetS
      obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s0 hs0S v hvS hs0v
      let L : B.Walk u0 v := K.append Qp
      have hL_path : L.IsPath :=
        walk_append_isPath hKp hQp_p fun z hzk hzq ↦ hKmeetS z hzk (hQp_S z hzq)
      have hL_out : ∀ z ∈ L.support, z ∉ D.support := by
        intro z hz
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzk | hzq
        · exact hKout z hzk
        · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzq))
      have hL_len : d + K.length ≤ L.length := by rw [Walk.length_append]; omega
      have h1 := dv_forward_gap_ge hD hDmax hph0.symm hh0u hvp L hL_path hL_out
      have h2' := dv_forward_gap_ge hD hDmax hph0 hvp.symm hh0u.symm L.reverse hL_path.reverse
        (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
      rw [Walk.length_reverse] at h2'
      omega
    have hbridge_N : ∀ (h0 p : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0),
        s0 ∈ S → s0 ≠ v → p ≠ h0 → B.Adj v (dv D hD p) → B.Adj (dv D hD h0) u0 →
        K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
        d + 2 ≤ (p - h0).val ∧ d + 2 ≤ (h0 - p).val := fun h0 p s0 u0 K a b c d1 e f g h ↦ by
      have := hbridge_N_len h0 p s0 u0 K a b c d1 e f g h; omega
    have hbridge_J_len : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
        s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
        K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
        (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
        d + 3 + K.length ≤ (idxA j - h0).val ∧ d + 3 + K.length ≤ (h0 - idxA j).val := by
      intro h0 s0 u0 K j hs0S hs0v hj hjh0 hh0u hKp hKout hKmeetS hKdisjJ
      have hjIv : j ∈ Iv := (Finset.mem_sdiff.mp hj).1
      have hj_noS : ∀ z ∈ ((P j).takeUntil (r j) (hr_supp j)).support, z ∉ S := fun z hz hzS ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjIv, z, hz, hzS⟩)
      obtain ⟨hjS, hj_notP⟩ := Finset.mem_filter.mp hjIv
      obtain ⟨hjr_out, hv_rj⟩ := (Finset.mem_filter.mp hjS).2
      obtain ⟨uj, Lj, hLj_p, hLj_l, huj, hLj_s⟩ := hex_pref_leg v hvQ j hjr_out hv_rj hj_notP
      obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s0 hs0S v hvS hs0v
      let KQ : B.Walk u0 v := K.append Qp
      have hKQ_path : KQ.IsPath :=
        walk_append_isPath hKp hQp_p fun z hzk hzq ↦ hKmeetS z hzk (hQp_S z hzq)
      let L : B.Walk u0 uj := KQ.append Lj
      have hL_path : L.IsPath := walk_append_isPath hKQ_path hLj_p fun z hzk hzl ↦ by
        rcases (hLj_s z hzl).2 with rfl | hzP
        · rfl
        · rw [Walk.support_append, List.mem_append] at hzk
          rcases hzk with hzk1 | hzk2
          · exact (hKdisjJ z hzk1 hzP).elim
          · exact (hj_noS z hzP (hQp_S z (List.mem_of_mem_tail hzk2))).elim
      have hL_out : ∀ z ∈ L.support, z ∉ D.support := by
        intro z hz
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzk | hzl
        · rw [Walk.support_append, List.mem_append] at hzk
          rcases hzk with hzk1 | hzk2
          · exact hKout z hzk1
          · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hzk2))
        · exact (hLj_s z (List.mem_of_mem_tail hzl)).1
      have hL_len : d + 1 + K.length ≤ L.length := by
        rw [Walk.length_append, Walk.length_append]; omega
      have huj' : B.Adj uj (dv D hD (idxA j)) := by rw [hidxA_eq j]; exact huj
      have h1 := dv_forward_gap_ge hD hDmax hjh0.symm hh0u huj' L hL_path hL_out
      have h2' := dv_forward_gap_ge hD hDmax hjh0 huj'.symm hh0u.symm L.reverse hL_path.reverse
        (fun z hz ↦ hL_out z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
      rw [Walk.length_reverse] at h2'
      omega
    have hbridge_J : ∀ (h0 : ZMod D.length) (s0 u0 : V) (K : B.Walk u0 s0) (j : Fin k),
        s0 ∈ S → s0 ≠ v → j ∈ J → idxA j ≠ h0 → B.Adj (dv D hD h0) u0 →
        K.IsPath → (∀ z ∈ K.support, z ∉ D.support) → (∀ z ∈ K.support, z ∈ S → z = s0) →
        (∀ z ∈ K.support, z ∉ ((P j).takeUntil (r j) (hr_supp j)).support) →
        d + 3 ≤ (idxA j - h0).val ∧ d + 3 ≤ (h0 - idxA j).val :=
      fun h0 s0 u0 K j a b c d1 e f g h i ↦ by
      have := hbridge_J_len h0 s0 u0 K j a b c d1 e f g h i; omega
    -- Case split on `Ihit = ∅` vs `Ihit.Nonempty`!
    by_cases hIhit_empty : Ihit = ∅
    · -- Case 1: `Ihit = ∅`, so `J = Iv`. Find a path in `B - {v}` from `c₀'` to `Dset`.
      have hJ_card : J.card = Iv.card := by
        rw [hIhit_empty, Finset.card_empty, zero_add] at hIv_split; exact hIv_split
      have hreach_ext := (isVertexConnected_iff.mp h2).2 (s := {v}) (by simp)
        ⟨c₀'.1, by simp [hv_ne_c₀.symm]⟩
        ⟨v₀, by simp [show v₀ ≠ v from fun h ↦
          (hQ_out v hvQ).1 ((hDset_mem v).mpr (h ▸ D.start_mem_support))]⟩
      obtain ⟨p_raw⟩ := hreach_ext
      let p_ext : B.Walk c₀'.1 v₀ := p_raw.toPath.1.map (Embedding.induce ({v} : Set V)ᶜ).toHom
      have hp_ext_path : p_ext.IsPath := p_raw.toPath.2.map Subtype.val_injective
      have hp_ext_no_v : v ∉ p_ext.support := fun h ↦ by
        obtain ⟨y, _, hy⟩ := mem_support_map_induce_menger h
        exact y.2 (by simpa using hy)
      -- Take the last vertex of `p_ext` in `S` (first vertex of `p_ext.reverse` in `S`).
      have hex_S_rev : ∃ z ∈ p_ext.reverse.support, z ∈ S :=
        ⟨c₀'.1, by rw [Walk.support_reverse, List.mem_reverse]; exact p_ext.start_mem_support, hc₀S⟩
      obtain ⟨s_ext, hs_ext_rev, hs_ext_S, hs_ext_last⟩ :=
        exists_first_mem_walk p_ext.reverse (fun z ↦ z ∈ S) hex_S_rev
      have hs_ext_ne_v : s_ext ≠ v := fun h ↦
        hp_ext_no_v (by
          rw [Walk.support_reverse, List.mem_reverse] at hs_ext_rev; exact h ▸ hs_ext_rev)
      -- Walk forward from `s_ext` to `v₀` via `(p_ext.reverse.takeUntil s_ext hs_ext_rev).reverse`.
      let p_fwd : B.Walk s_ext v₀ := (p_ext.reverse.takeUntil s_ext hs_ext_rev).reverse
      have hp_fwd_path : p_fwd.IsPath := (hp_ext_path.reverse.takeUntil _).reverse
      have hp_fwd_meet_S : ∀ z ∈ p_fwd.support, z ∈ S → z = s_ext := by
        intro z hz hzS
        rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hs_ext_last z hz hzS
      -- Stop `p_fwd` at its first vertex `w_hit` in `Dset ∪ ⋃_{j ∈ J} (pref j).support`.
      let hitPred : V → Prop := fun z ↦
        z ∈ Dset ∨ ∃ j ∈ J, z ∈ ((P j).takeUntil (r j) (hr_supp j)).support
      have hex_hit : ∃ z ∈ p_fwd.support, hitPred z :=
        ⟨v₀, p_fwd.end_mem_support, Or.inl ((hDset_mem v₀).mpr D.start_mem_support)⟩
      obtain ⟨w_hit, hw_hit_supp, hw_hit_P, hw_hit_first⟩ :=
        exists_first_mem_walk p_fwd hitPred hex_hit
      let K_raw : B.Walk s_ext w_hit := p_fwd.takeUntil w_hit hw_hit_supp
      have hK_raw_path : K_raw.IsPath := hp_fwd_path.takeUntil _
      have hK_raw_meetS : ∀ z ∈ K_raw.support, z ∈ S → z = s_ext := fun z hz hzS ↦
        hp_fwd_meet_S z (Walk.support_takeUntil_subset_support _ _ hz) hzS
      by_cases hw_D : w_hit ∈ Dset
      · -- Subcase 1a: `w_hit ∈ Dset`!
        obtain ⟨h0, hh0_eq⟩ := exists_dv_eq hD ((hDset_mem w_hit).mp hw_D)
        have hK_pos : 1 ≤ K_raw.reverse.length := by
          by_contra h0l
          have heq : w_hit = s_ext := Walk.eq_of_length_eq_zero (p := K_raw.reverse) (by omega)
          exact hS_disj_D s_ext hs_ext_S ((hDset_mem _).mp (heq ▸ hw_D))
        obtain ⟨u0, hwu0, K0, hK0_def⟩ := walk_cons_of_pos K_raw.reverse hK_pos
        have hK0_path : K0.IsPath := (hK0_def ▸ hK_raw_path.reverse).of_cons
        have hK0_in_raw : ∀ z ∈ K0.support, z ∈ K_raw.support ∧ z ≠ w_hit := by
          intro z hz
          have hz1 : z ∈ K_raw.reverse.support := by
            rw [hK0_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          refine ⟨by rwa [Walk.support_reverse, List.mem_reverse] at hz1, fun hEq ↦ ?_⟩
          have hnd := (hK0_def ▸ hK_raw_path.reverse).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hEq ▸ hz)
        have hK0_out : ∀ z ∈ K0.support, z ∉ D.support := fun z hz hzD ↦
          (hK0_in_raw z hz).2 (hw_hit_first z (hK0_in_raw z hz).1 (Or.inl ((hDset_mem z).mpr hzD)))
        have hK0_disjJ : ∀ j ∈ J, ∀ z ∈ K0.support,
            z ∉ ((P j).takeUntil (r j) (hr_supp j)).support := fun j hj z hz hzP ↦
          (hK0_in_raw z hz).2 (hw_hit_first z (hK0_in_raw z hz).1 (Or.inr ⟨j, hj, hzP⟩))
        have hK0_meetS : ∀ z ∈ K0.support, z ∈ S → z = s_ext := fun z hz hzS ↦
          hK_raw_meetS z (hK0_in_raw z hz).1 hzS
        have hh0u0 : B.Adj (dv D hD h0) u0 := hh0_eq.symm ▸ hwu0
        let Hset : Finset (ZMod D.length) := {h0}
        let N' : Finset (ZMod D.length) := Nv.erase h0
        let J' : Finset (Fin k) := J.filter fun j ↦ idxA j ≠ h0
        let Z' : Finset (ZMod D.length) := J'.image idxA
        have hZ'_card : Z'.card = J'.card := Finset.card_image_of_injective J' hidxA_inj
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
        obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ := h6_spacing v hvQ N' J'
          (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2)
          (fun j hj ↦ by
            obtain ⟨hjS, hnot⟩ :=
              Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hjS).2
            exact ⟨h1, h2, hnot⟩)
        have hbound := card_add_card_add_hit_le_sub_two_mul hd_pos h2d4 Hset N' Z'
          (Finset.singleton_nonempty h0)
          (fun h1 hh1 h2 hh2 hne ↦ by
            rw [Finset.mem_singleton] at hh1 hh2; exact (hne (hh1.trans hh2.symm)).elim)
          (fun h hh p hp ↦ by
            rw [Finset.mem_singleton] at hh; subst h
            exact hbridge_N h0 p s_ext u0 K0 hs_ext_S hs_ext_ne_v
              (Finset.mem_erase.mp hp).1
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
              hh0u0 hK0_path hK0_out hK0_meetS)
          (fun h hh q' hq' ↦ by
            rw [Finset.mem_singleton] at hh; subst h
            rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
            obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
            exact hbridge_J h0 s_ext u0 K0 j hs_ext_S hs_ext_ne_v hjJ hjne
              hh0u0 hK0_path hK0_out hK0_meetS (hK0_disjJ j hjJ))
          hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
        have hNv_le : Nv.card ≤ N'.card + 1 := by
          dsimp only [N']
          by_cases hm : h0 ∈ Nv
          · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨h0, hm⟩; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [Finset.card_singleton, hZ'_card] at hbound
        by_cases ht_lt : D.length ≤ 2 * q - 3
        · omega
        · rcases hS_pref1 with hnoD | hS_all_or_ext
          · have hNv0 : Nv.card = 0 := Finset.card_eq_zero.mpr
              (Finset.eq_empty_iff_forall_notMem.mpr
              fun p hp ↦ hnoD v hvS hv_ne_c₀ p (Finset.mem_filter.mp hp).2)
            omega
          · exact false_of_case1a_tight hD hDmax hq (by omega) hd_pos h2d4 hc₀S hvS hv_ne_c₀ rfl
              hS_sub_Q₀ hQ₀_conn hS_closed_V hQ₀_disj_D
              (hS'_type.imp (fun h ↦ by omega) (fun h ↦ hS_iso.symm.isVertexConnected_iff.mp h))
              hS_deg_eq hS_all_or_ext
              (fun z hz hzD ↦ hRout_not_D z hz ((hDset_mem z).mpr hzD))
              hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
              (fun h ↦ hP_disj h) hidxA_eq hidxA_inj
              (fun hAll s hsS ↦ by
                have hEq : B.neighborFinset s ∩ Q₀ = B.neighborFinset s ∩ S := by
                  ext y; simp only [Finset.mem_inter]
                  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, hAll y b⟩, fun ⟨a, b⟩ ↦ ⟨a, hS_sub_Q₀ b⟩⟩
                have := hQ₀_deg_tot s (hS_sub_Q₀ hsS); rwa [hEq] at this)
              hv_min_all rfl rfl
              (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1)
              (fun j hj z hz hzS ↦ (Finset.mem_sdiff.mp hj).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, z, hz, hzS⟩))
              (fun j hjSv hjnov ↦ Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨hjSv, hjnov⟩, by change j ∉ Ihit; rw [hIhit_empty]; simp⟩)
              hv_deg_tot (by change Sv.card ≤ J.card + 1; omega)
              (fun N1 J1 hN1 hJ1 ↦ h6_spacing v hvQ N1 J1
                (fun p hp ↦ (Finset.mem_filter.mp (hN1 hp)).2)
                (fun j hj ↦ by
                  obtain ⟨hjS, hnot⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hJ1 hj)).1
                  exact ⟨(Finset.mem_filter.mp hjS).2.1, (Finset.mem_filter.mp hjS).2.2, hnot⟩))
              hbridge_N_len hbridge_J_len
              (fun s hsS ↦ hex_pref_leg s (hS_sub_Q hsS))
              h0 s_ext u0 K0 hs_ext_S hs_ext_ne_v hh0u0 hK0_path hK0_out hK0_meetS hK0_disjJ
      · -- Subcase 1b: `w_hit ∉ Dset` and `w_hit ∈ (pref j0).support` for some `j0 ∈ J`!
        obtain ⟨j0, hj0, hw_Pj0⟩ := hw_hit_P.resolve_left hw_D
        exact false_of_case1b hD hq htq hd_pos h2d4 hs_ext_S hs_ext_ne_v
          (fun h ↦ hw_D ((hDset_mem _).mpr h)) K_raw hK_raw_path hK_raw_meetS
          (fun i ↦ (hDset_mem _).mp (Finset.mem_sdiff.mp (ha_WD i)).1)
          hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
          (fun h ↦ hP_disj h) hidxA_eq hidxA_inj
          (fun p hp ↦ (Finset.mem_filter.mp hp).2) hj0 hw_Pj0
          (fun j hj z hz hzS ↦ (Finset.mem_sdiff.mp hj).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, z, hz, hzS⟩))
          (fun z hz h ↦ hw_hit_first z hz (h.imp (hDset_mem z).mpr id))
          (by change q ≤ d + Nv.card + J.card; omega)
          (fun N1 J1 hN1 hJ1 ↦ h6_spacing v hvQ N1 J1
            (fun p hp ↦ (Finset.mem_filter.mp (hN1 hp)).2)
            (fun j hj ↦ by
              obtain ⟨hjS, hnot⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hJ1 hj)).1
              exact ⟨(Finset.mem_filter.mp hjS).2.1, (Finset.mem_filter.mp hjS).2.2, hnot⟩))
          hbridge_N_len hbridge_J_len
    · -- Case 2: `Ihit.Nonempty`!
      have hIhit_ne : Ihit.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIhit_empty
      -- For every `i ∈ Ihit`, extract the prefix of `pref i` up to its first hit `s_i ∈ S \ {v}`.
      have hex_hit_leg : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
          s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
          (∀ z ∈ K_i.support, z ∉ D.support) ∧
          (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
          (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support) := by
        intro i hi
        obtain ⟨hiIv, hhit⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiSv, hv_notPref⟩ := Finset.mem_filter.mp hiIv
        let prefi := (P i).takeUntil (r i) (hr_supp i)
        obtain ⟨s_i, hs_supp, hs_S, hs_first⟩ :=
          exists_first_mem_walk prefi (fun z ↦ z ∈ S) hhit
        have hs_ne_v : s_i ≠ v := fun h ↦ hv_notPref (h ▸ hs_supp)
        let K_raw := prefi.takeUntil s_i hs_supp
        have hK_raw_path : K_raw.IsPath := ((hP_path i).takeUntil _).takeUntil _
        have hK_pos : 1 ≤ K_raw.length := by
          by_contra h0l
          have heq : a i = s_i := Walk.eq_of_length_eq_zero (p := K_raw) (by omega)
          exact hS_disj_D s_i hs_S (heq ▸ (hDset_mem _).mp (Finset.mem_sdiff.mp (ha_WD i)).1)
        obtain ⟨u_i, hau_i, K_i, hKi_def⟩ := walk_cons_of_pos K_raw hK_pos
        have hKi_path : K_i.IsPath := (hKi_def ▸ hK_raw_path).of_cons
        have hKi_in_raw : ∀ z ∈ K_i.support, z ∈ K_raw.support ∧ z ≠ a i := by
          intro z hz
          have hz1 : z ∈ K_raw.support := by
            rw [hKi_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          refine ⟨hz1, fun hEq ↦ ?_⟩
          have hnd := (hKi_def ▸ hK_raw_path).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hEq ▸ hz)
        refine ⟨s_i, u_i, K_i, hs_S, hs_ne_v, (hidxA_eq i).symm ▸ hau_i, hKi_path,
          fun z hz hzD ↦ (hKi_in_raw z hz).2 (hP_meet_D i z
            (Walk.support_takeUntil_subset_support (P i) (hr_supp i)
              (Walk.support_takeUntil_subset_support prefi hs_supp (hKi_in_raw z hz).1))
            ((hDset_mem z).mpr hzD)),
          fun z hz hzS ↦ hs_first z (hKi_in_raw z hz).1 hzS,
          fun z hz ↦ Walk.support_takeUntil_subset_support prefi hs_supp (hKi_in_raw z hz).1⟩
      -- Define `Hset := Ihit.image idxA`, `N' := Nv \ Hset`, `Z' := J.image idxA`.
      let Hset : Finset (ZMod D.length) := Ihit.image idxA
      let N' : Finset (ZMod D.length) := Nv \ Hset
      let Z' : Finset (ZMod D.length) := J.image idxA
      have hH_card : Hset.card = Ihit.card := Finset.card_image_of_injective _ hidxA_inj
      have hZ'_card : Z'.card = J.card := Finset.card_image_of_injective _ hidxA_inj
      have hH_ne : Hset.Nonempty := hIhit_ne.image idxA
      have hHH : ∀ h1 ∈ Hset, ∀ h2 ∈ Hset, h1 ≠ h2 → d + 2 ≤ (h2 - h1).val := by
        intro h1 hh1 h2 hh2 hne
        rcases Finset.mem_image.mp hh1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hh2 with ⟨i2, hi2, rfl⟩
        have hi12 : i1 ≠ i2 := fun h ↦ hne (congrArg idxA h)
        obtain ⟨s1, u1, K1, hs1S, _, hu1, hK1p, hK1out, hK1mS, hK1inP⟩ := hex_hit_leg i1 hi1
        obtain ⟨s2, u2, K2, hs2S, _, hu2, hK2p, hK2out, hK2mS, hK2inP⟩ := hex_hit_leg i2 hi2
        have hs12 : s1 ≠ s2 := fun hEq ↦
          List.disjoint_left.mp (hP_disj hi12)
            (Walk.support_takeUntil_subset_support _ _ (hK1inP s1 K1.end_mem_support))
            (Walk.support_takeUntil_subset_support _ _ (hK2inP s1 (hEq ▸ K2.end_mem_support)))
        obtain ⟨Qp, hQp_p, hQp_l, hQp_S⟩ := hS_path s1 hs1S s2 hs2S hs12
        let KQ : B.Walk u1 s2 := K1.append Qp
        have hKQ_path : KQ.IsPath :=
          walk_append_isPath hK1p hQp_p fun z hzk hzq ↦ hK1mS z hzk (hQp_S z hzq)
        let L : B.Walk u1 u2 := KQ.append K2.reverse
        have hL_path : L.IsPath := walk_append_isPath hKQ_path hK2p.reverse fun z hzk hzk2 ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hzk2
          rw [Walk.support_append, List.mem_append] at hzk
          rcases hzk with hz1 | hz2
          · exact (List.disjoint_left.mp (hP_disj hi12)
              (Walk.support_takeUntil_subset_support _ _ (hK1inP z hz1))
              (Walk.support_takeUntil_subset_support _ _ (hK2inP z hzk2))).elim
          · exact hK2mS z hzk2 (hQp_S z (List.mem_of_mem_tail hz2))
        have hL_out : ∀ z ∈ L.support, z ∉ D.support := by
          intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzk | hzk2
          · rw [Walk.support_append, List.mem_append] at hzk
            rcases hzk with hz1 | hz2
            · exact hK1out z hz1
            · exact hS_disj_D z (hQp_S z (List.mem_of_mem_tail hz2))
          · have hm := List.mem_of_mem_tail hzk2
            rw [Walk.support_reverse, List.mem_reverse] at hm
            exact hK2out z hm
        have hgap := dv_forward_gap_ge hD hDmax hne hu1 hu2.symm L hL_path hL_out
        rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at hgap
        omega
      have hHN : ∀ h ∈ Hset, ∀ p ∈ N', d + 2 ≤ (p - h).val ∧ d + 2 ≤ (h - p).val := by
        intro h hh p hp
        rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
        obtain ⟨s_i, u_i, K_i, hs_S, hs_v, hu_i, hKp, hKout, hKmS, _⟩ := hex_hit_leg i hi
        have hpne : p ≠ idxA i := fun hEq ↦ (Finset.mem_sdiff.mp hp).2 (hEq ▸ hh)
        exact hbridge_N (idxA i) p s_i u_i K_i hs_S hs_v hpne
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2 hu_i hKp hKout hKmS
      have hHZ : ∀ h ∈ Hset, ∀ q' ∈ Z', d + 3 ≤ (q' - h).val ∧ d + 3 ≤ (h - q').val := by
        intro h hh q' hq'
        rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩
        have hij : j ≠ i := fun hEq ↦ (Finset.mem_sdiff.mp hj).2 (hEq ▸ hi)
        obtain ⟨s_i, u_i, K_i, hs_S, hs_v, hu_i, hKp, hKout, hKmS, hKinP⟩ := hex_hit_leg i hi
        exact hbridge_J (idxA i) s_i u_i K_i j hs_S hs_v hj (fun hEq ↦ hij (hidxA_inj hEq))
          hu_i hKp hKout hKmS (fun z hz hzPj ↦ List.disjoint_left.mp (hP_disj hij)
            (Walk.support_takeUntil_subset_support _ _ hzPj)
            (Walk.support_takeUntil_subset_support _ _ (hKinP z hz)))
      obtain ⟨hNN, hNZ1, hNZ2, hZN1, hZN2, hZZ3⟩ := h6_spacing v hvQ N' J
        (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
        (fun j hj ↦ by
          obtain ⟨hjS, hnot⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hjS).2
          exact ⟨h1, h2, hnot⟩)
      have hNv_le : Nv.card ≤ N'.card + Hset.card := by
        have hsub : Nv ⊆ N' ∪ Hset := fun p hp ↦ by
          by_cases h : p ∈ Hset
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases hd1 : d = 1
      · -- Subcase 2a: `d = 1`. Then `S` is not `2`-connected, so `S = {c₀', v}` and `H.card = 1`.
        have hH1 : Hset.card = 1 := by
          rcases hS'_type with ⟨hS'2, u', hu'S', hu'ne, _⟩ | hS'_2conn
          · rw [hH_card]
            have hPair : S = {c₀'.1, v} := by
              refine (Finset.eq_of_subset_of_card_le (s := {c₀'.1, v}) (t := S) ?_ ?_).symm
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hc₀S
                · exact hvS
              · rw [Finset.card_pair hv_ne_c₀.symm, hS_card, hS'2]
            have hle1 : Ihit.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun i1 hi1 i2 hi2 ↦ ?_
              obtain ⟨s1, _, K1, hs1S, hs1v, _, _, _, _, hK1P⟩ := hex_hit_leg i1 hi1
              obtain ⟨s2, _, K2, hs2S, hs2v, _, _, _, _, hK2P⟩ := hex_hit_leg i2 hi2
              rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hs1S hs2S
              have hs1_eq : s1 = c₀'.1 := hs1S.resolve_right hs1v
              have hs2_eq : s2 = c₀'.1 := hs2S.resolve_right hs2v
              by_contra hne
              exact List.disjoint_left.mp (hP_disj hne)
                (Walk.support_takeUntil_subset_support _ _ (hK1P s1 K1.end_mem_support))
                (Walk.support_takeUntil_subset_support _ _
                  (hK2P s1 ((hs1_eq.trans hs2_eq.symm) ▸ K2.end_mem_support)))
            have hpos := hIhit_ne.card_pos
            omega
          · -- Contradiction: `B[S]` is `2`-connected so `deg_S(v) ≥ 2`, contradicting `d = 1`!
            exfalso
            have hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2 :=
              hS_iso.symm.isVertexConnected_iff.mp hS'_2conn
            have : Nontrivial (S : Set V) :=
              ⟨⟨⟨v, hvS⟩, ⟨c₀'.1, hc₀S⟩, fun h ↦ hv_ne_c₀ (congrArg Subtype.val h)⟩⟩
            have hedge := hS_2conn.isEdgeConnected
            have hdeg2 : 2 ≤ (B.induce (S : Set V)).degree ⟨v, hvS⟩ := by
              exact_mod_cast hedge.le_degree (u := ⟨v, hvS⟩)
            rw [hS_deg_eq ⟨v, hvS⟩] at hdeg2
            dsimp only at hdeg2
            dsimp only [d] at hd1; omega
        have hbound := card_add_card_add_hit_le_sub_two_mul hd_pos h2d4 Hset N' Z'
          hH_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
        by_cases ht_lt : D.length ≤ 2 * q - 3
        · omega
        · have hPair_adj : S = {c₀'.1, v} ∧ B.Adj c₀'.1 v := by
            rcases hS'_type with ⟨hS'2, u', hu'S', hu'ne, hcu'⟩ | hS'_2conn
            · have hPair : S = {c₀'.1, v} :=
                (Finset.eq_of_subset_of_card_le (s := {c₀'.1, v}) (t := S) (fun z hz ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hc₀S
                  · exact hvS)
                  (by rw [Finset.card_pair hv_ne_c₀.symm, hS_card, hS'2])).symm
              have hu'in : u'.1 ∈ S := Finset.mem_image.mpr ⟨u', hu'S', rfl⟩
              rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hu'in
              have hu'eq : u'.1 = v := hu'in.resolve_left fun h ↦ hu'ne (Subtype.ext h)
              exact ⟨hPair, hu'eq ▸ hcu'⟩
            · exfalso
              have hS2 := hS_iso.symm.isVertexConnected_iff.mp hS'_2conn
              have : Nontrivial (S : Set V) :=
                ⟨⟨⟨v, hvS⟩, ⟨c₀'.1, hc₀S⟩, fun h ↦ hv_ne_c₀ (congrArg Subtype.val h)⟩⟩
              have hdeg2 : 2 ≤ (B.induce (S : Set V)).degree ⟨v, hvS⟩ := by
                exact_mod_cast hS2.isEdgeConnected.le_degree (u := ⟨v, hvS⟩)
              rw [hS_deg_eq ⟨v, hvS⟩] at hdeg2; dsimp only at hdeg2; dsimp only [d] at hd1; omega
          rcases hS_pref2 with hnoD | hS_all | h2c | hv2
          · have hNv0 : Nv.card = 0 := Finset.card_eq_zero.mpr
              (Finset.eq_empty_iff_forall_notMem.mpr
              fun p hp ↦ hnoD v hvS hv_ne_c₀ p (Finset.mem_filter.mp hp).2)
            omega
          · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp (by omega : Ihit.card = 1)
            exact false_of_case2a_tight hD hDmax hq (by omega) hv_ne_c₀ hPair_adj.2 hPair_adj.1
              hS_sub_Q₀ hQ₀_conn hS_closed_V hQ₀_disj_D
              (fun x hx hxr ↦ (hQ_out x (hQ₀_sub hx)).2 (Finset.mem_sdiff.mp hxr).1)
              (fun z hz hzD ↦ hRout_not_D z hz ((hDset_mem z).mpr hzD))
              hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
              (fun h ↦ hP_disj h) hidxA_eq hidxA_inj (Or.inl hS_all) hQ₀_deg_tot rfl rfl rfl hi0_eq
              (Finset.filter_subset _ Iv) rfl rfl rfl rfl
              (fun j hj z hz hzS ↦ (Finset.mem_sdiff.mp hj).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, z, hz, hzS⟩))
              (by change q + 1 ≤ 1 + Nv.card + Sv.card; omega) hSv_le_Iv
              (fun h hh p hp ↦ by have := hHN h hh p hp; omega)
              (fun h hh q' hq' ↦ by have := hHZ h hh q' hq'; omega)
              (fun x hx ↦ h6_spacing x (hQ₀_sub hx))
              (fun h0 p s0 u0 K a b c d1 e f g h ↦ by
                have := hbridge_N_len h0 p s0 u0 K a b c d1 e f g h; omega)
              (fun h0 s0 u0 K j a b c d1 e f g h i ↦ by
                have := hbridge_J_len h0 s0 u0 K j a b c d1 e f g h i; omega)
              hex_hit_leg (fun s hsQ₀ ↦ hex_pref_leg s (hQ₀_sub hsQ₀))
          · exfalso
            have : Nontrivial (S : Set V) :=
              ⟨⟨⟨v, hvS⟩, ⟨c₀'.1, hc₀S⟩, fun h ↦ hv_ne_c₀ (congrArg Subtype.val h)⟩⟩
            have hdeg2 : 2 ≤ (B.induce (S : Set V)).degree ⟨v, hvS⟩ := by
              exact_mod_cast h2c.isEdgeConnected.le_degree (u := ⟨v, hvS⟩)
            rw [hS_deg_eq ⟨v, hvS⟩] at hdeg2; dsimp only at hdeg2; dsimp only [d] at hd1; omega
          · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp (by omega : Ihit.card = 1)
            exact false_of_case2a_tight hD hDmax hq (by omega) hv_ne_c₀ hPair_adj.2 hPair_adj.1
              hS_sub_Q₀ hQ₀_conn hS_closed_V hQ₀_disj_D
              (fun x hx hxr ↦ (hQ_out x (hQ₀_sub hx)).2 (Finset.mem_sdiff.mp hxr).1)
              (fun z hz hzD ↦ hRout_not_D z hz ((hDset_mem z).mpr hzD))
              hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
              (fun h ↦ hP_disj h) hidxA_eq hidxA_inj (Or.inr hv2) hQ₀_deg_tot rfl rfl rfl hi0_eq
              (Finset.filter_subset _ Iv) rfl rfl rfl rfl
              (fun j hj z hz hzS ↦ (Finset.mem_sdiff.mp hj).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, z, hz, hzS⟩))
              (by change q + 1 ≤ 1 + Nv.card + Sv.card; omega) hSv_le_Iv
              (fun h hh p hp ↦ by have := hHN h hh p hp; omega)
              (fun h hh q' hq' ↦ by have := hHZ h hh q' hq'; omega)
              (fun x hx ↦ h6_spacing x (hQ₀_sub hx))
              (fun h0 p s0 u0 K a b c d1 e f g h ↦ by
                have := hbridge_N_len h0 p s0 u0 K a b c d1 e f g h; omega)
              (fun h0 s0 u0 K j a b c d1 e f g h i ↦ by
                have := hbridge_J_len h0 s0 u0 K j a b c d1 e f g h i; omega)
              hex_hit_leg (fun s hsQ₀ ↦ hex_pref_leg s (hQ₀_sub hsQ₀))
      · -- Subcase 2b: `2 ≤ d`!
        have hd2 : 2 ≤ d := by omega
        have hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2 := by
          rcases hS'_type with ⟨hS'2, _, _, _, _⟩ | h2c
          · exfalso
            have hlt := (B.induce (S : Set V)).degree_lt_card_verts ⟨v, hvS⟩
            rw [hS_deg_eq ⟨v, hvS⟩] at hlt
            have hcardS : Fintype.card (S : Set V) = S.card := by simp
            rw [hcardS, hS_card, hS'2] at hlt; dsimp only at hlt; dsimp only [d] at hd2; omega
          · exact hS_iso.symm.isVertexConnected_iff.mp h2c
        have hS_deg_tot_all : (∀ x ∈ Q₀, x ∈ S) → ∀ s ∈ S,
            q + 1 ≤ (B.neighborFinset s ∩ S).card +
              (Finset.univ.filter fun p ↦ B.Adj s (dv D hD p)).card +
              (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj s (r i)).card :=
          fun hAll s hsS ↦ by
            have hEq : B.neighborFinset s ∩ Q₀ = B.neighborFinset s ∩ S := by
              ext y; simp only [Finset.mem_inter]
              exact ⟨fun ⟨a, b⟩ ↦ ⟨a, hAll y b⟩, fun ⟨a, b⟩ ↦ ⟨a, hS_sub_Q₀ b⟩⟩
            have := hQ₀_deg_tot s (hS_sub_Q₀ hsS); rwa [hEq] at this
        by_cases hNZ_ne : N'.Nonempty ∨ Z'.Nonempty
        · have hstrong := card_add_card_le_sub_of_hit_ge_two hd2 h2d4 Hset N' Z'
            hH_ne hNZ_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
          by_cases ht_lt : D.length ≤ 2 * q - 3
          · omega
          · rcases hS_pref1 with hnoD | hS_all_or_ext
            · have hNv0 : Nv.card = 0 := Finset.card_eq_zero.mpr
                (Finset.eq_empty_iff_forall_notMem.mpr
                fun p hp ↦ hnoD v hvS hv_ne_c₀ p (Finset.mem_filter.mp hp).2)
              have := hH_ne.card_pos; omega
            · exact false_of_case2b_nz_tight hD hDmax hq (by omega) hd2 h2d4
                hc₀S hvS hv_ne_c₀
                hS_sub_Q₀ hQ₀_conn hS_closed_V hQ₀_disj_D hS_2conn hS_deg_eq hS_all_or_ext
                (fun x hx hxr ↦ (hQ_out x (hS_sub_Q hx)).2 (Finset.mem_sdiff.mp hxr).1)
                (fun z hz hzD ↦ hRout_not_D z hz ((hDset_mem z).mpr hzD))
                hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
                (fun h ↦ hP_disj h) hidxA_eq hidxA_inj hS_deg_tot_all hv_min_all
                rfl rfl rfl rfl rfl rfl
                hIhit_ne (Finset.filter_subset _ Iv) rfl
                (fun j hj z hz hzS ↦ (Finset.mem_sdiff.mp hj).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, z, hz, hzS⟩))
                hNZ_ne hv_deg_tot hSv_le_Iv hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
                hS_path hbridge_N_len hbridge_J_len hex_hit_leg
                (fun s hsS ↦ hex_pref_leg s (hS_sub_Q hsS))
        · -- `N' = ∅` and `Z' = ∅`!
          have hN'_empty : N' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ_ne (Or.inl h)
          have hZ'_empty : Z' = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNZ_ne (Or.inr h)
          have hN'_0 : N'.card = 0 := by rw [hN'_empty, Finset.card_empty]
          have hZ'_0 : Z'.card = 0 := by rw [hZ'_empty, Finset.card_empty]
          have hpack := card_hit_mul_le_of_spacing hd_pos h2d4 Hset N' Z'
            hH_ne hHH hHN hHZ hNN hNZ1 hNZ2 hZN1 hZN2 hZZ3
          by_cases hH1 : Hset.card = 1
          · omega
          · have hH2 : 2 ≤ Hset.card := by have := hH_ne.card_pos; omega
            have hprod : 0 ≤ (Hset.card - 2) * (d - 2) := Nat.zero_le _
            have hlin : 2 * d + 4 * Hset.card ≤ Hset.card * (d + 2) + 4 := by
              have hmul : (Hset.card - 2) * (d - 2) + 2 * d + 2 * Hset.card =
                  Hset.card * d + 4 := by
                zify [hH2, hd2]; ring
              have : Hset.card * (d + 2) = Hset.card * d + 2 * Hset.card := by ring
              omega
            -- Check whether `Sv \ Iv` is empty or nonempty (`∃ i*, v ∈ (pref i*).support`).
            by_cases hSv_eq : Sv.card ≤ Iv.card
            · by_cases ht_lt : D.length ≤ 2 * q - 3
              · omega
              · rcases hS_pref1 with hnoD | hS_all_or_ext
                · have hNv0 : Nv.card = 0 := Finset.card_eq_zero.mpr
                    (Finset.eq_empty_iff_forall_notMem.mpr
                      fun p hp ↦ hnoD v hvS hv_ne_c₀ p (Finset.mem_filter.mp hp).2)
                  omega
                · have hex_hit_leg_nor : ∀ i ∈ Ihit, ∃ (s_i u_i : V) (K_i : B.Walk u_i s_i),
                      s_i ∈ S ∧ s_i ≠ v ∧ B.Adj (dv D hD (idxA i)) u_i ∧ K_i.IsPath ∧
                      (∀ z ∈ K_i.support, z ∉ D.support) ∧
                      (∀ z ∈ K_i.support, z ∈ S → z = s_i) ∧
                      (∀ z ∈ K_i.support, z ∈ ((P i).takeUntil (r i) (hr_supp i)).support) ∧
                      r i ∉ K_i.support := fun i hi ↦ by
                    obtain ⟨hiIv, hhit⟩ := Finset.mem_filter.mp hi
                    obtain ⟨hiSv, hi_nov⟩ := Finset.mem_filter.mp hiIv
                    have hriR : r i ∈ Rout := (Finset.mem_filter.mp hiSv).2.1
                    let prefi := (P i).takeUntil (r i) (hr_supp i)
                    obtain ⟨s_i, hs_supp, hs_S, hs_first⟩ :=
                      exists_first_mem_walk prefi (fun z ↦ z ∈ S) hhit
                    have hs_ne_v : s_i ≠ v := fun h ↦ hi_nov (h ▸ hs_supp)
                    let K_raw := prefi.takeUntil s_i hs_supp
                    have hK_raw_p : K_raw.IsPath := ((hP_path i).takeUntil _).takeUntil _
                    have hK_pos : 1 ≤ K_raw.length := by
                      by_contra h0l
                      exact hS_disj_D s_i hs_S
                        ((Walk.eq_of_length_eq_zero (p := K_raw) (by omega)) ▸
                        (hDset_mem _).mp (Finset.mem_sdiff.mp (ha_WD i)).1)
                    obtain ⟨u_i, hau_i, K_i, hKi_def⟩ := walk_cons_of_pos K_raw hK_pos
                    have hKi_in : ∀ z ∈ K_i.support, z ∈ K_raw.support ∧ z ≠ a i := fun z hz ↦ by
                      have hz1 : z ∈ K_raw.support := by
                        rw [hKi_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
                      refine ⟨hz1, fun hEq ↦ ?_⟩
                      have hnd := (hKi_def ▸ hK_raw_p).support_nodup
                      rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hEq ▸ hz)
                    refine ⟨s_i, u_i, K_i, hs_S, hs_ne_v, (hidxA_eq i).symm ▸ hau_i,
                      (hKi_def ▸ hK_raw_p).of_cons,
                      fun z hz hzD ↦ (hKi_in z hz).2 (hP_meet_D i z
                        (Walk.support_takeUntil_subset_support (P i) (hr_supp i)
                          (Walk.support_takeUntil_subset_support prefi hs_supp (hKi_in z hz).1))
                        ((hDset_mem z).mpr hzD)),
                      fun z hz hzS ↦ hs_first z (hKi_in z hz).1 hzS,
                      fun z hz ↦
                        Walk.support_takeUntil_subset_support prefi hs_supp (hKi_in z hz).1,
                      fun hrK ↦ ?_⟩
                    have hnd := ((hP_path i).takeUntil (hr_supp i)).support_nodup
                    have hsp := Walk.take_spec prefi hs_supp
                    have hsupp : prefi.support =
                        K_raw.support ++ (prefi.dropUntil s_i hs_supp).support.tail := by
                      conv_lhs => rw [← hsp, Walk.support_append]
                    rw [hsupp, List.nodup_append] at hnd
                    have hrend := (prefi.dropUntil s_i hs_supp).end_mem_support
                    have hcons := (List.cons_head_tail
                      (Walk.support_ne_nil (prefi.dropUntil s_i hs_supp))).symm
                    rw [Walk.head_support] at hcons; rw [hcons, List.mem_cons] at hrend
                    rcases hrend with hEq | htail
                    · exact (hQ_out s_i (hS_sub_Q hs_S)).2
                        (hEq ▸ (Finset.mem_sdiff.mp hriR).1)
                    · exact hnd.2.2 (r i) (hKi_in (r i) hrK).1 (r i) htail rfl
                  exact false_of_case2b_empty_tight hD hDmax hq (by omega) hd2 h2d4
                    hc₀S hvS hv_ne_c₀
                    hS_sub_Q₀ hQ₀_conn hS_closed_V hQ₀_disj_D hS_2conn hS_deg_eq hS_all_or_ext
                    (fun z hz hzD ↦ hRout_not_D z hz ((hDset_mem z).mpr hzD))
                    (fun z hz hzS ↦ (hQ_out z (hS_sub_Q hzS)).2 (Finset.mem_sdiff.mp hz).1)
                    hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
                    (fun h ↦ hP_disj h) hidxA_eq hidxA_inj hS_deg_tot_all hv_min_all rfl rfl rfl hH2
                    (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
                    (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
                    (Finset.sdiff_eq_empty_iff_subset.mp hN'_empty)
                    (by have : J.card = 0 := by rw [← hZ'_card, hZ'_0]
                        change Sv.card ≤ Ihit.card; omega)
                    hv_deg_tot hHH hS_path hex_hit_leg_nor
                    (fun s hsS ↦ hex_pref_leg s (hS_sub_Q hsS))
            · -- `Sv \ Iv` is nonempty: pick `i* ∈ Sv \ Iv` (`v ∈ (pref i*).support`).
              exact false_of_case2b_empty_istar hD hDmax hq htq hd2 h2d4 h3_ne0 hvS hS_disj_D
                (fun i ↦ (hDset_mem _).mp (Finset.mem_sdiff.mp (ha_WD i)).1)
                hP_path hr_supp (fun i z hz hzD ↦ hP_meet_D i z hz ((hDset_mem z).mpr hzD))
                (fun h ↦ hP_disj h) hidxA_eq hidxA_inj rfl rfl (Finset.filter_subset _ Iv) rfl
                (Finset.sdiff_eq_empty_iff_subset.mp hN'_empty) hH2 hH_card
                (by have : J.card = 0 := by rw [← hZ'_card, hZ'_0]
                    change Iv.card = Ihit.card; omega)
                (by change Iv.card < Sv.card; omega) hSv_le_Iv hv_deg_tot hHH hS_path hex_hit_leg
  -- Step 3: Consequences of `Q = ∅`!
  have hWD_nbr_sub : ∀ w ∈ WD \ R, ∀ y : V, B.Adj w y → y ∈ Dset ∨ y ∈ Rout := by
    intro w hw y hwy
    by_cases hyD : y ∈ Dset
    · exact Or.inl hyD
    · by_cases hyR : y ∈ R
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hyR, fun h ↦ hyD (Finset.mem_sdiff.mp h).1⟩)
      · exfalso
        have hynot : y ∉ (Dset ∪ R : Finset V) := by simp [hyD, hyR]
        have hyQ : y ∈ Q := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hynot, w, hw, y, hynot, hwy, Reachable.refl _⟩
        rw [hQ_empty] at hyQ
        exact Finset.notMem_empty y hyQ
  have har_adj : ∀ i : Fin k, r i ∈ Rout → B.Adj (a i) (r i) := by
    intro i hiRout
    let pref := (P i).takeUntil (r i) (hr_supp i)
    have hpref_pos : 1 ≤ pref.length := by
      by_contra h0
      have heq : a i = r i := Walk.eq_of_length_eq_zero (p := pref) (by omega)
      exact hRout_not_D (r i) hiRout (heq ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
    have hai_notR : a i ∉ R := fun h ↦
      hRout_not_D (r i) hiRout
        ((hr_unique_on_P i (a i) (P i).start_mem_support h) ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
    let z := pref.getVert 1
    have haz : B.Adj (a i) z := by
      have h := pref.adj_getVert_succ (i := 0) (by omega)
      simpa [z, pref] using h
    have hz_inP : z ∈ (P i).support :=
      Walk.support_takeUntil_subset_support (P i) (hr_supp i) (Walk.getVert_mem_support pref 1)
    have hz_ne_a : z ≠ a i := haz.ne'
    have hz_notD : z ∉ Dset := fun hzD ↦ hz_ne_a (hP_meet_D i z hz_inP hzD)
    rcases hWD_nbr_sub (a i) (Finset.mem_sdiff.mpr ⟨ha_WD i, hai_notR⟩) z haz with hzD | hzRout
    · exact (hz_notD hzD).elim
    · have hzr : z = r i := hr_unique_on_P i z hz_inP (Finset.mem_sdiff.mp hzRout).1
      exact hzr ▸ haz
  exact ⟨k, a, b, P, R, r, hR_card, hR_not_UD, ha_WD, hb_Uout, hP_path, hP_meet_D, hP_disj,
    hr_supp, hr_mem_R, hr_inj, hR_eq_img, hr_unique_on_P, hWD_nbr_sub, har_adj⟩

end ThresholdMengerEmptyQ

end PaperLib.SimpleGraph
