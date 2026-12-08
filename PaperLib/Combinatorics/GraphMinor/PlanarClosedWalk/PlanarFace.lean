module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarLink

/-!
# Face-Corner Geometry, Chordlessness, and Tripod Helpers in 3-Connected Planar Maps

This module develops the facial geometry needed for Whitney's unique embedding theorem on finite
3-connected genus-0 planar maps:

1. **Off-cycle side color (`IsCycleSide.eq_false_of_faceWalk`)**: every off-cycle dart starting on
   a simple facial cycle `F = R.faceWalk d₀` has color `false` under any Jordan side coloring of
   `F` in `R`.
2. **Chordlessness (`RotationScheme.IsPlanarMap.faceWalk_no_chord_of_threeConnected`)**: no edge
   connects two non-consecutive vertices of any facial cycle `F = R.faceWalk d₀` in a finite
   3-connected planar map.
3. **Component attachment obstructions**: tripod extraction (`exists_tripod_of_component`), no
   alternating 4-tuples (`not_alternating_four_of_components`), two-path simple cycles
   (`isClosedSeqWalk_cycle_of_two_paths`), and avoiding-arc paths (`exists_cycle_arc_avoiding`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- Every 3-vertex-connected graph is 2-vertex-connected. -/
lemma IsVertexConnected.two_of_three {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) :
    G.IsVertexConnected 2 := by
  rw [isVertexConnected_iff] at h3 ⊢
  exact ⟨le_trans (by decide) h3.1, fun {T} hT ↦ h3.2 (lt_trans hT (by decide))⟩

/-! ### 1. Face-Corner Darts and Off-Cycle Side Color -/

section FaceSide

/-- The `i`-th forward dart of a finite facial walk `F = R.faceWalk d₀` belongs to
`cycleOrderedPairs F`. -/
lemma facePerm_pow_mem_cycleOrderedPairs [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₀ : G.Dart) {i : ℕ} (hi : i < (R.faceWalk d₀).length) :
    ((R.facePerm ^ i) d₀).toProd ∈ cycleOrderedPairs (R.faceWalk d₀) := by
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  have hlen : (R.faceWalk d₀).length = R.faceLen d₀ := R.length_faceWalk d₀
  refine ⟨i, hi, Prod.ext (R.getElem_faceWalk d₀ hi).symm ?_⟩
  rw [R.getElem_faceWalk d₀ (Nat.mod_lt _ (by omega))]
  have hstep : ((R.facePerm ^ (i + 1)) d₀).fst = ((R.facePerm ^ i) d₀).snd := by
    rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm _
  by_cases hlt : i + 1 < (R.faceWalk d₀).length
  · rw [Nat.mod_eq_of_lt hlt, hstep]
  · have heq : i + 1 = R.faceLen d₀ := by omega
    have hmod : (i + 1) % (R.faceWalk d₀).length = 0 := by
      rw [hlen, heq, Nat.mod_self]
    rw [hmod, pow_zero, Equiv.Perm.one_apply]
    exact (by rw [← hstep, heq, R.pow_faceLen_facePerm hfin] : ((R.facePerm ^ i) d₀).snd = d₀.fst)

/-- For a finite facial walk `F = R.faceWalk d₀` and index `i < F.length`, the incoming face dart
reversed (`d_bwd`) rotates under `R.rot` directly to the outgoing face dart (`d_fwd`). -/
lemma faceWalk_corner_darts [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    (d₀ : G.Dart) {i : ℕ} (hi : i < (R.faceWalk d₀).length) :
    let F := R.faceWalk d₀
    let j := (i + F.length - 1) % F.length
    let d_fwd := (R.facePerm ^ i) d₀
    let d_bwd := ((R.facePerm ^ j) d₀).symm
    d_fwd.fst = F[i]'hi ∧ d_bwd.fst = F[i]'hi ∧
    d_fwd.toProd ∈ cycleOrderedPairs F ∧ d_bwd.symm.toProd ∈ cycleOrderedPairs F ∧
    R.rot d_bwd = d_fwd := by
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  have hlen : (R.faceWalk d₀).length = R.faceLen d₀ := R.length_faceWalk d₀
  have hpos : 0 < (R.faceWalk d₀).length := by omega
  let F := R.faceWalk d₀
  have hFlen : F.length = R.faceLen d₀ := hlen
  let j := (i + F.length - 1) % F.length
  have hj : j < F.length := Nat.mod_lt _ hpos
  let d_fwd := (R.facePerm ^ i) d₀
  let d_bwd := ((R.facePerm ^ j) d₀).symm
  have hrot_eq : R.rot d_bwd = d_fwd := by
    change R.facePerm ((R.facePerm ^ j) d₀) = (R.facePerm ^ i) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hi0 : i = 0
    · subst hi0
      have hj_eq : j = F.length - 1 := by
        dsimp only [j]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hj_eq, Nat.sub_add_cancel (by omega), hFlen, R.pow_faceLen_facePerm hfin]; rfl
    · have hj_eq : j = i - 1 := by
        dsimp only [j]
        have : i + F.length - 1 = (i - 1) + F.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj_eq, Nat.sub_add_cancel (by omega)]
  have hfwd_fst : d_fwd.fst = F[i]'hi := (R.getElem_faceWalk d₀ hi).symm
  have hbwd_fst : d_bwd.fst = F[i]'hi := by
    rw [← R.fst_rot d_bwd, hrot_eq, hfwd_fst]
  have hfwd_mem : d_fwd.toProd ∈ cycleOrderedPairs F :=
    facePerm_pow_mem_cycleOrderedPairs R d₀ hi
  have hbwd_mem : d_bwd.symm.toProd ∈ cycleOrderedPairs F := by
    rw [show d_bwd.symm = (R.facePerm ^ j) d₀ from Dart.symm_symm _]
    exact facePerm_pow_mem_cycleOrderedPairs R d₀ hj
  exact ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot_eq⟩

/-- For a simple facial cycle `F = R.faceWalk d₀`, every off-cycle dart starting on `F` receives
color `false` under any Jordan side coloring of `F` in `R`. -/
lemma IsCycleSide.eq_false_of_faceWalk [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {d₀ : G.Dart} (hnd : (R.faceWalk d₀).Nodup) (hlen : 3 ≤ (R.faceWalk d₀).length)
    {χ : G.Dart → Bool} (hχ : IsCycleSide R (R.faceWalk d₀) χ)
    {d : G.Dart} (hfst : d.fst ∈ R.faceWalk d₀) (hoff : d.edge ∉ cycleEdgeSet (R.faceWalk d₀)) :
    χ d = false := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hfst
  obtain ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot_eq⟩ := faceWalk_corner_darts R d₀ hi
  let d_fwd := (R.facePerm ^ i) d₀
  let d_bwd := ((R.facePerm ^ ((i + (R.faceWalk d₀).length - 1) % (R.faceWalk d₀).length)) d₀).symm
  obtain ⟨k₁, k₂, hk1_pos, _, _, _, _, hcol2, hmid1, _, hcov⟩ :=
    hχ.rot_arc_colors hnd hlen (hbwd_fst.trans hfwd_fst.symm) hfwd_mem hbwd_mem
  have hk1_one : k₁ = 1 := by
    by_contra hne1
    have h1lt : 1 < k₁ := by omega
    exact (hmid1 1 le_rfl h1lt).2 (by rw [pow_one]; exact hrot_eq)
  rcases hcov d (hget.symm.trans hfwd_fst.symm) with
      ⟨m, hm1, hmle, hmeq⟩ | ⟨m, hm1, hmle, hmeq⟩
  · exfalso
    have hm_eq : m = 1 := by omega
    rw [hm_eq, pow_one, hrot_eq] at hmeq
    subst hmeq
    exact hoff ⟨d_fwd.toProd, hfwd_mem, rfl⟩
  · rw [← hmeq]
    exact hcol2 m hm1 hmle

end FaceSide

/-! ### 2. Walk-Extraction Helpers and Chordlessness of Faces -/

section Chordless

/-- Every walk's support starts with its source vertex followed by its tail. -/
lemma walk_support_eq_cons_tail {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

/-- The first dart of a nonempty walk starts at the walk's source vertex. -/
lemma walk_head_darts_fst {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (h : w.darts ≠ []) :
    (w.darts.head h).fst = u := by
  cases w with
  | nil => exact (h rfl).elim
  | cons _ _ => rfl

/-- The edge of the first dart of a nonempty walk belongs to `w.edges`. -/
lemma walk_head_darts_edge_mem {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (h : w.darts ≠ []) :
    (w.darts.head h).edge ∈ w.edges := by
  cases w with
  | nil => exact (h rfl).elim
  | cons _ _ => simp

/-- The unique edge of a length-1 walk equals `s(u, v)`. -/
lemma walk_edge_of_length_one {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (h : w.length = 1)
    {e : Sym2 V} (he : e ∈ w.edges) : e = s(u, v) := by
  cases w with
  | nil => simp at h
  | cons _ r =>
    cases r with
    | nil => simpa using he
    | cons _ _ => simp at h

/-- First hit of a set `T` along a walk from `u` to `v ∈ T`. -/
lemma exists_first_hit_walk {G : SimpleGraph V} {T : Set V} {u v : V}
    (p : G.Walk u v) (hv : v ∈ T) :
    ∃ (w : V) (q : G.Walk u w), w ∈ T ∧
      (∀ x ∈ q.support.dropLast, x ∉ T) ∧
      (∀ x ∈ q.support, x ∈ p.support) := by
  classical
  induction p with
  | nil =>
    exact ⟨_, Walk.nil, hv, by simp, fun _ hx ↦ hx⟩
  | @cons a b c hab r ih =>
    by_cases ha : a ∈ T
    · exact ⟨a, Walk.nil, ha, by simp, fun x hx ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hx
        rw [hx]; exact Walk.start_mem_support _⟩
    · obtain ⟨w, q, hwT, hdrop, hsub⟩ := ih hv
      refine ⟨w, Walk.cons hab q, hwT, ?_, ?_⟩
      · intro x hx
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q),
          List.mem_cons] at hx
        rcases hx with hxa | hx'
        · rw [hxa]; exact ha
        · exact hdrop x hx'
      · intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with hxa | hx'
        · exact Or.inl hxa
        · exact Or.inr (hsub x hx')

/-- Every vertex of a path's `support.tail.dropLast` differs from both endpoints. -/
lemma ne_endpoints_of_mem_path_int {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {x : V} (hx : x ∈ p.support.tail.dropLast) :
    x ≠ u ∧ x ≠ v := by
  have hnd : p.support.Nodup := hp.support_nodup
  cases p with
  | nil => simp at hx
  | cons hab q =>
    have hsup : (Walk.cons hab q).support = u :: q.support := rfl
    rw [hsup, List.tail_cons] at hx
    rw [hsup, List.nodup_cons] at hnd
    have hxq : x ∈ q.support := List.dropLast_subset _ hx
    refine ⟨fun hxu ↦ hnd.1 (hxu ▸ hxq), fun hxv ↦ ?_⟩
    have hq_nd : q.support.Nodup := hnd.2
    have hq_last : q.support = q.support.dropLast ++ [v] := by
      have hne : q.support ≠ [] := Walk.support_ne_nil q
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [Walk.getLast_support]
    rw [hq_last, List.nodup_append] at hq_nd
    exact hq_nd.2.2 x hx v (List.mem_singleton_self v) hxv

/-- If a walk `p` starts at `u`, ends at `v`, and avoids `S` on `p.support.tail.dropLast`, then
its shortened path `p.toPath` also avoids `S` on its internal vertices. -/
lemma toPath_int_subset_int [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {x : V} (hx : x ∈ p.toPath.1.support.tail.dropLast) :
    x ∈ p.support.tail.dropLast := by
  have hpath : p.toPath.1.IsPath := p.toPath.2
  have ⟨hxu, hxv⟩ := ne_endpoints_of_mem_path_int hpath hx
  have hx_mem : x ∈ p.support :=
    Walk.support_toPath_subset_support p (List.mem_of_mem_tail (List.dropLast_subset _ hx))
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx_mem
    exact (hxu hx_mem).elim
  | cons hab q =>
    simp only [Walk.support_cons, List.mem_cons] at hx_mem
    rcases hx_mem with rfl | hxq
    · exact (hxu rfl).elim
    · simp only [Walk.support_cons, List.tail_cons]
      have hq_eq : q.support = q.support.dropLast ++ [v] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q)]
        rw [Walk.getLast_support]
      rw [hq_eq, List.mem_append, List.mem_singleton] at hxq
      rcases hxq with h | rfl
      · exact h
      · exact (hxv rfl).elim

/-- In a walk of length at least `2`, every edge has at least one endpoint in
`support.tail.dropLast`. -/
lemma exists_int_mem_of_mem_edges_of_two_le {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges)
    (h2 : 2 ≤ p.length) : ∃ x ∈ e, x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp at h2
  | @cons _ b _ hab q =>
    cases q with
    | nil => simp at h2
    | @cons _ d _ hbd r =>
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨b, Sym2.mem_mk_right u b, ?_⟩
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      · by_cases hr : r.length = 0
        · cases r with
          | nil =>
            simp only [Walk.edges_nil, List.not_mem_nil, or_false] at he'
            subst he'
            refine ⟨b, Sym2.mem_mk_left b v, ?_⟩
            simp [Walk.support_cons, Walk.support_nil]
          | cons _ _ => simp at hr
        · have he_q : e ∈ (Walk.cons hbd r).edges := by
            rw [Walk.edges_cons, List.mem_cons]; exact he'
          obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le
            (Walk.cons hbd r) he_q (by simp; omega)
          refine ⟨x, hxe, ?_⟩
          simp only [Walk.support_cons, List.tail_cons,
            List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r), List.mem_cons]
          exact Or.inr hxint

/-- Two vertices `L[i]` and `L[j]` of a simple cycle `L` lie in `cycleEdgeSet L` iff their
indices are cyclic neighbors mod `L.length`. -/
lemma mem_cycleEdgeSet_getElem_iff {L : List V} (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    s(L[i]'hi, L[j]'hj) ∈ cycleEdgeSet L ↔
      (i + 1) % L.length = j ∨ (j + 1) % L.length = i := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨k, hk, hp⟩, hsym⟩
    have ha : a = L[k]'hk := congrArg Prod.fst hp
    have hb : b = L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
    rw [ha, hb, Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hki : k = i := hnd.getElem_inj_iff.mp h1.symm
      have hkj : (k + 1) % L.length = j := hnd.getElem_inj_iff.mp h2.symm
      exact Or.inl (hki ▸ hkj)
    · have hkj : k = j := hnd.getElem_inj_iff.mp h2.symm
      have hki : (k + 1) % L.length = i := hnd.getElem_inj_iff.mp h1.symm
      exact Or.inr (hkj ▸ hki)
  · rintro (h | h)
    · exact ⟨(L[i]'hi, L[j]'hj), ⟨i, hi, Prod.ext rfl (by simp [h])⟩, rfl⟩
    · rw [Sym2.eq_swap]
      exact ⟨(L[j]'hj, L[i]'hi), ⟨j, hj, Prod.ext rfl (by simp [h])⟩, rfl⟩

/-- **Chordlessness of Faces**: in a finite 3-connected planar map `(G, R)`, no edge connects two
non-consecutive vertices of any facial cycle `F = R.faceWalk d₀`. -/
theorem RotationScheme.IsPlanarMap.faceWalk_no_chord_of_threeConnected
    [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (h3 : G.IsVertexConnected 3) (d₀ : G.Dart)
    {u v : V} (hu : u ∈ R.faceWalk d₀) (hv : v ∈ R.faceWalk d₀) (hadj : G.Adj u v) :
    s(u, v) ∈ cycleEdgeSet (R.faceWalk d₀) := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  change u ∈ F at hu
  change v ∈ F at hv
  change s(u, v) ∈ cycleEdgeSet F
  by_contra hnot
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hv
  have hne_ij : i₀ ≠ j₀ := fun h ↦ hadj.ne (by subst h; rfl)
  suffices hmain : ∀ {i j : ℕ} (hi : i < F.length) (hj : j < F.length),
      i < j → G.Adj (F[i]'hi) (F[j]'hj) → s(F[i]'hi, F[j]'hj) ∉ cycleEdgeSet F → False by
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hmain hi₀ hj₀ hlt hadj hnot
    · exact hmain hj₀ hi₀ hgt hadj.symm (by rwa [Sym2.eq_swap])
  intro i j hi hj hij hadj' hnot'
  have hnot_consec := (mem_cycleEdgeSet_getElem_iff hnd hlen hi hj).not.mp hnot'
  push Not at hnot_consec
  have hj_gt : i + 1 < j := by
    have : (i + 1) % F.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hne : i + 1 ≠ j := this ▸ hnot_consec.1
    omega
  have hnot_wrap : ¬ (i = 0 ∧ j = F.length - 1) := by
    rintro ⟨rfl, rfl⟩
    have : (F.length - 1 + 1) % F.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact hnot_consec.2 this
  let a : ℕ := i + 1
  have ha : a < F.length := by omega
  let b : ℕ := if 0 < i then 0 else F.length - 1
  have hb : b < F.length := by dsimp only [b]; split_ifs <;> omega
  have hb_out : b < i ∨ j < b := by dsimp only [b]; split_ifs <;> omega
  let A₁ : Set V := {x | ∃ k, ∃ hk : k < F.length, i < k ∧ k < j ∧ x = F[k]'hk}
  let A₂ : Set V := {x | ∃ k, ∃ hk : k < F.length, (k < i ∨ j < k) ∧ x = F[k]'hk}
  have ha_mem : F[a]'ha ∈ A₁ := ⟨a, ha, by omega, hj_gt, rfl⟩
  have hb_mem : F[b]'hb ∈ A₂ := ⟨b, hb, hb_out, rfl⟩
  let S : Set V := {F[i]'hi, F[j]'hj}
  have hS_lt : S.encard < 3 := by
    have hle : S.encard ≤ 2 := by
      calc S.encard ≤ ({F[j]'hj} : Set V).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; decide
    exact lt_of_le_of_lt hle (by decide)
  have ha_notS : F[a]'ha ∉ S := by
    rintro (h | h) <;> (have := hnd.getElem_inj_iff.mp h; omega)
  have hb_notS : F[b]'hb ∉ S := by
    rintro (h | h) <;> (have := hnd.getElem_inj_iff.mp h; omega)
  obtain ⟨p₀, hp₀⟩ := isVertexReachable_iff_exists_walk.mp
    (h3.isVertexReachable (F[a]'ha) (F[b]'hb)) hS_lt ha_notS hb_notS
  obtain ⟨w₂, q₁, hw₂, hq₁_drop, hq₁_sub⟩ := exists_first_hit_walk p₀ hb_mem
  obtain ⟨w₁, q₂rev, hw₁, hq₂_drop, hq₂_sub⟩ := exists_first_hit_walk q₁.reverse ha_mem
  let q₂ : G.Walk w₁ w₂ := q₂rev.reverse
  let Q : G.Walk w₁ w₂ := q₂.toPath.1
  have hQ_path : Q.IsPath := q₂.toPath.2
  obtain ⟨k₁, hk₁, hk1_gt, hk1_lt, rfl⟩ := hw₁
  obtain ⟨k₂, hk₂, hk2_out, rfl⟩ := hw₂
  have hne_k12 : F[k₁]'hk₁ ≠ F[k₂]'hk₂ := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  have hQ_ne : Q.darts ≠ [] := by
    intro hnil
    exact hne_k12 (Walk.eq_of_length_eq_zero
      (by simpa [Walk.length_darts] using congrArg List.length hnil))
  have hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ F := by
    intro x hx hxF
    have hx_q2 : x ∈ q₂.support.tail.dropLast := toPath_int_subset_int q₂ hx
    have hx_q2_mem : x ∈ q₂.support := List.mem_of_mem_tail (List.dropLast_subset _ hx_q2)
    have hx_q1_mem : x ∈ q₁.support := by
      have : x ∈ q₂rev.support := by rwa [Walk.support_reverse, List.mem_reverse] at hx_q2_mem
      have : x ∈ q₁.reverse.support := hq₂_sub x this
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hx_notS : x ∉ S := hp₀ x (hq₁_sub x hx_q1_mem)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxF
    have hm_nei : m ≠ i := fun h ↦ hx_notS (Or.inl (by subst h; rfl))
    have hm_nej : m ≠ j := fun h ↦ hx_notS (Or.inr (by subst h; rfl))
    by_cases hm_in : i < m ∧ m < j
    · have hx_q2rev_drop : F[m]'hm ∈ q₂rev.support.dropLast := by
        have hx_in_tail : F[m]'hm ∈ q₂.support.tail := List.dropLast_subset _ hx_q2
        have hrev_tail : q₂.support.tail = q₂rev.support.dropLast.reverse := by
          rw [show q₂ = q₂rev.reverse from rfl, Walk.support_reverse, List.tail_reverse]
        rw [hrev_tail, List.mem_reverse] at hx_in_tail
        exact hx_in_tail
      exact hq₂_drop _ hx_q2rev_drop ⟨m, hm, hm_in.1, hm_in.2, rfl⟩
    · have hm_out : m < i ∨ j < m := by omega
      have hne_end : F[m]'hm ≠ F[k₂]'hk₂ := (ne_endpoints_of_mem_path_int hQ_path hx).2
      have hq1_eq : q₁.support = q₁.support.dropLast ++ [F[k₂]'hk₂] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q₁)]
        rw [Walk.getLast_support]
      rw [hq1_eq, List.mem_append, List.mem_singleton] at hx_q1_mem
      rcases hx_q1_mem with hdrop | hend
      · exact hq₁_drop _ hdrop ⟨m, hm, hm_out, rfl⟩
      · exact hne_end hend
  have hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet F := by
    intro e he hmem
    by_cases hlen2 : 2 ≤ Q.length
    · obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q he hlen2
      induction e using Sym2.ind with
      | _ u' v' =>
        have hboth := mem_of_mem_cycleEdgeSet hmem
        simp only [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hQ_int _ hxint hboth.1
        · exact hQ_int _ hxint hboth.2
    · have hlen1 : Q.length = 1 := by
        have : 0 < Q.length := by
          rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hQ_ne
        omega
      rw [walk_edge_of_length_one Q hlen1 he] at hmem
      rcases (mem_cycleEdgeSet_getElem_iff hnd hlen hk₁ hk₂).mp hmem with h1 | h2
      · have : (k₁ + 1) % F.length = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
        rw [this] at h1; omega
      · rcases hk2_out with hk2_lt | hk2_gt
        · have : (k₂ + 1) % F.length = k₂ + 1 := Nat.mod_eq_of_lt (by omega)
          rw [this] at h2; omega
        · by_cases hlast : k₂ + 1 < F.length
          · rw [Nat.mod_eq_of_lt hlast] at h2; omega
          · have : (k₂ + 1) % F.length = 0 := by
              rw [show k₂ + 1 = F.length by omega, Nat.mod_self]
            rw [this] at h2; omega
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hcl hnd hlen
  let P : G.Walk (F[i]'hi) (F[j]'hj) := Walk.cons hadj' Walk.nil
  have hP_path : P.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj'.ne])
  have hP_ne : P.darts ≠ [] := by simp [P]
  have hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet F := by
    intro e he; simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    exact he ▸ hnot'
  have hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ F := by simp [P]
  have hP_col : χ (P.darts.head hP_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst P hP_ne]; exact List.getElem_mem hi)
      (hP_edges _ (walk_head_darts_edge_mem P hP_ne))
  rcases hk2_out with hk2_lt | hk2_gt
  · let Qr := Q.reverse
    have hQr_ne : Qr.darts ≠ [] := by simp [Qr, Walk.darts_reverse, hQ_ne]
    have hQr_edges : ∀ e ∈ Qr.edges, e ∉ cycleEdgeSet F := fun e he ↦ by
      rw [Walk.edges_reverse, List.mem_reverse] at he; exact hQ_edges e he
    have hQr_int : ∀ x ∈ Qr.support.tail.dropLast, x ∉ F := fun x hx ↦ by
      rw [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast,
        List.mem_reverse] at hx
      exact hQ_int x hx
    have hQr_col : χ (Qr.darts.head hQr_ne) = false :=
      hχ.eq_false_of_faceWalk hnd hlen
        (by rw [walk_head_darts_fst Qr hQr_ne]; exact List.getElem_mem hk₂)
        (hQr_edges _ (walk_head_darts_edge_mem Qr hQr_ne))
    have hdisj : ∀ x ∈ Qr.support.tail.dropLast, x ∉ P.support := fun x hx hmem ↦ by
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hQr_int _ hx (List.getElem_mem hi)
      · exact hQr_int _ hx (List.getElem_mem hj)
    exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hk2_lt hk1_gt hk1_lt hj
      Qr hQ_path.reverse hQr_ne hQr_edges hQr_int P hP_path hP_ne hP_edges hP_int hdisj
      (hQr_col.trans hP_col.symm)
  · have hQ_col : χ (Q.darts.head hQ_ne) = false :=
      hχ.eq_false_of_faceWalk hnd hlen
        (by rw [walk_head_darts_fst Q hQ_ne]; exact List.getElem_mem hk₁)
        (hQ_edges _ (walk_head_darts_edge_mem Q hQ_ne))
    exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hk1_gt hk1_lt hk2_gt hk₂
      P hP_path hP_ne hP_edges hP_int Q hQ_path hQ_ne hQ_edges hQ_int (by simp [P])
      (hP_col.trans hQ_col.symm)

end Chordless

/-! ### 3. Induced Walks, Tripods, Alternating 4-Tuples, and Cycle Arcs -/

section ComponentObstructions

/-- Lift a walk in `G.induce T` to a walk in `G` whose support stays inside `T`. -/
def liftInduceWalk {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) : G.Walk u.1 v.1 :=
  p.map (Embedding.induce T).toHom

lemma liftInduceWalk_support {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) :
    (liftInduceWalk p).support = p.support.map Subtype.val :=
  Walk.support_map _ p

lemma liftInduceWalk_isPath {G : SimpleGraph V} {T : Set V} {u v : T}
    {p : (G.induce T).Walk u v} (hp : p.IsPath) : (liftInduceWalk p).IsPath := by
  rw [Walk.isPath_def, liftInduceWalk_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma liftInduceWalk_mem {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) : x ∈ T := by
  rw [liftInduceWalk_support, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

lemma liftInduceWalk_comp {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) :
    (G.induce T).connectedComponentMk ⟨x, liftInduceWalk_mem p hx⟩ =
      (G.induce T).connectedComponentMk u := by
  classical
  rw [liftInduceWalk_support, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ConnectedComponent.sound (p.takeUntil y hy).reachable.symm

/-- Appending a single edge `(w, u)` to a path `r : G.Walk z w` whose support avoids `u`. -/
lemma isPath_concat_of_not_mem {G : SimpleGraph V} {z w u : V}
    {r : G.Walk z w} (hr : r.IsPath) (hadj : G.Adj w u) (hu : u ∉ r.support) :
    (r.concat hadj).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
  refine ⟨hr.support_nodup, List.nodup_singleton u, fun a ha b hb hab ↦ ?_⟩
  simp only [List.mem_singleton] at hb
  exact hu (hb ▸ hab ▸ ha)

/-- **Tripod Lemma**: given a connected component `C` of `G.induce Sᶜ` and three pairwise distinct
vertices `u₁, u₂, u₃ ∈ S` each adjacent to `C`, there exists `z ∈ C` and three paths from `z` to
`u₁, u₂, u₃` staying in `C` except at their endpoints and sharing only `z`. -/
lemma exists_tripod_of_component {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hu₃ : u₃ ∈ S)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hw₁ : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₁)
    (hw₂ : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₂)
    (hw₃ : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₃) :
    ∃ (z : V) (hz : z ∉ S)
      (π₁ : G.Walk z u₁) (π₂ : G.Walk z u₂) (π₃ : G.Walk z u₃),
      (G.induce Sᶜ).connectedComponentMk ⟨z, hz⟩ = C ∧
      π₁.IsPath ∧ π₂.IsPath ∧ π₃.IsPath ∧
      π₁.darts ≠ [] ∧ π₂.darts ≠ [] ∧ π₃.darts ≠ [] ∧
      (∀ x ∈ π₁.support.dropLast, ∃ hx : x ∉ S,
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C) ∧
      (∀ x ∈ π₂.support.dropLast, ∃ hx : x ∉ S,
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C) ∧
      (∀ x ∈ π₃.support.dropLast, ∃ hx : x ∉ S,
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C) ∧
      (∀ x ∈ π₁.support.tail, x ∉ π₂.support) ∧
      (∀ x ∈ π₁.support.tail, x ∉ π₃.support) ∧
      (∀ x ∈ π₂.support.tail, x ∉ π₃.support) := by
  classical
  obtain ⟨w₁, hw₁C, hadj₁⟩ := hw₁
  obtain ⟨w₂, hw₂C, hadj₂⟩ := hw₂
  obtain ⟨w₃, hw₃C, hadj₃⟩ := hw₃
  obtain ⟨p12_raw⟩ := ConnectedComponent.exact (hw₁C.trans hw₂C.symm)
  let p12 : (G.induce Sᶜ).Walk w₁ w₂ := p12_raw.toPath.1
  have hp12_path : p12.IsPath := p12_raw.toPath.2
  obtain ⟨q31_raw⟩ := ConnectedComponent.exact (hw₃C.trans hw₁C.symm)
  let T12 : Set (Sᶜ : Set V) := {x | x ∈ p12.support}
  obtain ⟨z, q3z_raw, hz12, hq3z_drop, _⟩ :=
    exists_first_hit_walk q31_raw (show w₁ ∈ T12 from Walk.start_mem_support p12)
  let q3z : (G.induce Sᶜ).Walk w₃ z := q3z_raw.toPath.1
  have hq3z_path : q3z.IsPath := q3z_raw.toPath.2
  have hzC : (G.induce Sᶜ).connectedComponentMk z = C :=
    (ConnectedComponent.sound (p12.takeUntil z hz12).reachable.symm).trans hw₁C
  let r₁_ind : (G.induce Sᶜ).Walk z w₁ := (p12.takeUntil z hz12).reverse
  let r₂_ind : (G.induce Sᶜ).Walk z w₂ := p12.dropUntil z hz12
  let r₃_ind : (G.induce Sᶜ).Walk z w₃ := q3z.reverse
  have hr1_path : r₁_ind.IsPath := (hp12_path.takeUntil hz12).reverse
  have hr2_path : r₂_ind.IsPath := hp12_path.dropUntil hz12
  have hr3_path : r₃_ind.IsPath := hq3z_path.reverse
  let r₁ : G.Walk z.1 w₁.1 := liftInduceWalk r₁_ind
  let r₂ : G.Walk z.1 w₂.1 := liftInduceWalk r₂_ind
  let r₃ : G.Walk z.1 w₃.1 := liftInduceWalk r₃_ind
  let π₁ : G.Walk z.1 u₁ := r₁.concat hadj₁
  let π₂ : G.Walk z.1 u₂ := r₂.concat hadj₂
  let π₃ : G.Walk z.1 u₃ := r₃.concat hadj₃
  have hu_not_r : ∀ {w : (Sᶜ : Set V)} (r : (G.induce Sᶜ).Walk z w) {u : V},
      u ∈ S → u ∉ (liftInduceWalk r).support := fun {_} r {_} hu hmem ↦
    liftInduceWalk_mem r hmem hu
  have hπ1_path : π₁.IsPath :=
    isPath_concat_of_not_mem (liftInduceWalk_isPath hr1_path) hadj₁ (hu_not_r r₁_ind hu₁)
  have hπ2_path : π₂.IsPath :=
    isPath_concat_of_not_mem (liftInduceWalk_isPath hr2_path) hadj₂ (hu_not_r r₂_ind hu₂)
  have hπ3_path : π₃.IsPath :=
    isPath_concat_of_not_mem (liftInduceWalk_isPath hr3_path) hadj₃ (hu_not_r r₃_ind hu₃)
  have hπ1_ne : π₁.darts ≠ [] := by simp [π₁, Walk.darts_concat]
  have hπ2_ne : π₂.darts ≠ [] := by simp [π₂, Walk.darts_concat]
  have hπ3_ne : π₃.darts ≠ [] := by simp [π₃, Walk.darts_concat]
  have hdrop_eq : ∀ {w : (Sᶜ : Set V)} (r : (G.induce Sᶜ).Walk z w) {u : V} (hadj : G.Adj w.1 u),
      ((liftInduceWalk r).concat hadj).support.dropLast = (liftInduceWalk r).support :=
    fun {_} r {_} hadj ↦ by rw [Walk.support_concat, List.dropLast_concat]
  have hdrop_C : ∀ {w : (Sᶜ : Set V)} (r : (G.induce Sᶜ).Walk z w) {u : V} (hadj : G.Adj w.1 u),
      ∀ x ∈ ((liftInduceWalk r).concat hadj).support.dropLast,
        ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C := by
    intro w r u hadj x hx
    rw [hdrop_eq] at hx
    exact ⟨liftInduceWalk_mem r hx, (liftInduceWalk_comp r hx).trans hzC⟩
  have hr12_disj : ∀ y ∈ r₁_ind.support.tail, y ∉ r₂_ind.support := by
    intro y hy1 hy2
    have hsplit : p12.support = (p12.takeUntil z hz12).support.dropLast ++ r₂_ind.support := by
      have happ := Walk.take_spec p12 hz12
      have hsup := congrArg Walk.support happ
      rw [Walk.support_append] at hsup
      have htail : r₂_ind.support = z :: r₂_ind.support.tail := walk_support_eq_cons_tail r₂_ind
      have hdl : (p12.takeUntil z hz12).support =
          (p12.takeUntil z hz12).support.dropLast ++ [z] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil _)]
        rw [Walk.getLast_support]
      calc p12.support
          = (p12.takeUntil z hz12).support ++ r₂_ind.support.tail := hsup.symm
        _ = ((p12.takeUntil z hz12).support.dropLast ++ [z]) ++ r₂_ind.support.tail := by
            conv_lhs => rw [hdl]
        _ = (p12.takeUntil z hz12).support.dropLast ++ r₂_ind.support := by
            rw [List.append_assoc, List.singleton_append, ← htail]
    have hnd12 := hp12_path.support_nodup
    rw [hsplit, List.nodup_append] at hnd12
    have hy_dl : y ∈ (p12.takeUntil z hz12).support.dropLast := by
      have : r₁_ind.support.tail = (p12.takeUntil z hz12).support.dropLast.reverse := by
        rw [Walk.support_reverse, List.tail_reverse]
      rw [this, List.mem_reverse] at hy1
      exact hy1
    exact hnd12.2.2 y hy_dl y hy2 rfl
  have hr3_disj : ∀ y ∈ r₃_ind.support.tail, y ∉ p12.support := by
    intro y hy3 hyp12
    have htail : r₃_ind.support.tail = q3z.support.dropLast.reverse := by
      rw [Walk.support_reverse, List.tail_reverse]
    rw [htail, List.mem_reverse] at hy3
    have hy_ne_z : y ≠ z := by
      intro hyz
      have hnd3 := hq3z_path.support_nodup
      have hq3_eq : q3z.support = q3z.support.dropLast ++ [z] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q3z)]
        rw [Walk.getLast_support]
      rw [hq3_eq, List.nodup_append] at hnd3
      exact hnd3.2.2 y hy3 z (List.mem_singleton_self z) hyz
    have hy_raw : y ∈ q3z_raw.support :=
      Walk.support_toPath_subset_support q3z_raw (List.dropLast_subset _ hy3)
    have hraw_eq : q3z_raw.support = q3z_raw.support.dropLast ++ [z] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q3z_raw)]
      rw [Walk.getLast_support]
    rw [hraw_eq, List.mem_append, List.mem_singleton] at hy_raw
    rcases hy_raw with hdl | hend
    · exact hq3z_drop y hdl hyp12
    · exact hy_ne_z hend
  have htail_concat : ∀ {w : (Sᶜ : Set V)} (r : (G.induce Sᶜ).Walk z w) {u : V}
      (hadj : G.Adj w.1 u) {x : V},
      x ∈ ((liftInduceWalk r).concat hadj).support.tail ↔
        (∃ y ∈ r.support.tail, y.1 = x) ∨ x = u := by
    intro w r u hadj x
    have hne : (liftInduceWalk r).support ≠ [] := Walk.support_ne_nil _
    rw [Walk.support_concat, List.tail_append_of_ne_nil hne, List.mem_append, List.mem_singleton,
      liftInduceWalk_support, ← List.map_tail, List.mem_map]
  have hmem_concat : ∀ {w : (Sᶜ : Set V)} (r : (G.induce Sᶜ).Walk z w) {u : V}
      (hadj : G.Adj w.1 u) {x : V},
      x ∈ ((liftInduceWalk r).concat hadj).support ↔
        (∃ y ∈ r.support, y.1 = x) ∨ x = u := by
    intro w r u hadj x
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, liftInduceWalk_support,
      List.mem_map]
  refine ⟨z.1, z.2, π₁, π₂, π₃, hzC, hπ1_path, hπ2_path, hπ3_path, hπ1_ne, hπ2_ne, hπ3_ne,
    hdrop_C r₁_ind hadj₁, hdrop_C r₂_ind hadj₂, hdrop_C r₃_ind hadj₃, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [htail_concat] at hx1; rw [hmem_concat] at hx2
    rcases hx1 with ⟨y, hy1, rfl⟩ | rfl
    · rcases hx2 with ⟨y', hy2, hyy'⟩ | hyu
      · exact hr12_disj y hy1 (Subtype.ext hyy'.symm ▸ hy2)
      · exact y.2 (hyu ▸ hu₂)
    · rcases hx2 with ⟨y', _, hy'⟩ | h
      · exact y'.2 (hy' ▸ hu₁)
      · exact h12 h
  · intro x hx1 hx3
    rw [htail_concat] at hx1; rw [hmem_concat] at hx3
    rcases hx1 with ⟨y, hy1, rfl⟩ | rfl
    · rcases hx3 with ⟨y', hy3, hyy'⟩ | hyu
      · have hy_p12 : y ∈ p12.support := by
          have : y ∈ r₁_ind.support := List.mem_of_mem_tail hy1
          rw [Walk.support_reverse, List.mem_reverse] at this
          exact Walk.support_takeUntil_subset_support p12 hz12 this
        have hy_ne_z : y ≠ z := by
          have hnd1 := hr1_path.support_nodup
          have hcons : r₁_ind.support = z :: r₁_ind.support.tail := by cases r₁_ind <;> rfl
          rw [hcons, List.nodup_cons] at hnd1
          exact fun h ↦ hnd1.1 (h ▸ hy1)
        have hcons3 : r₃_ind.support = z :: r₃_ind.support.tail := by cases r₃_ind <;> rfl
        rw [hcons3, List.mem_cons] at hy3
        rcases hy3 with rfl | hy3'
        · exact hy_ne_z (Subtype.ext hyy'.symm)
        · exact hr3_disj y (Subtype.ext hyy'.symm ▸ hy3') hy_p12
      · exact y.2 (hyu ▸ hu₃)
    · rcases hx3 with ⟨y', _, hy'⟩ | h
      · exact y'.2 (hy' ▸ hu₁)
      · exact h13 h
  · intro x hx2 hx3
    rw [htail_concat] at hx2; rw [hmem_concat] at hx3
    rcases hx2 with ⟨y, hy2, rfl⟩ | rfl
    · rcases hx3 with ⟨y', hy3, hyy'⟩ | hyu
      · have hy_p12 : y ∈ p12.support :=
          Walk.support_dropUntil_subset_support p12 hz12 (List.mem_of_mem_tail hy2)
        have hy_ne_z : y ≠ z := by
          have hnd2 := hr2_path.support_nodup
          have hcons : r₂_ind.support = z :: r₂_ind.support.tail := by cases r₂_ind <;> rfl
          rw [hcons, List.nodup_cons] at hnd2
          exact fun h ↦ hnd2.1 (h ▸ hy2)
        have hcons3 : r₃_ind.support = z :: r₃_ind.support.tail := by cases r₃_ind <;> rfl
        rw [hcons3, List.mem_cons] at hy3
        rcases hy3 with rfl | hy3'
        · exact hy_ne_z (Subtype.ext hyy'.symm)
        · exact hr3_disj y (Subtype.ext hyy'.symm ▸ hy3') hy_p12
      · exact y.2 (hyu ▸ hu₃)
    · rcases hx3 with ⟨y', _, hy'⟩ | h
      · exact y'.2 (hy' ▸ hu₂)
      · exact h23 h

/-- Build a path between two vertices `u, v ∈ S` whose internal vertices lie inside a single
component `C` of `G.induce Sᶜ`. -/
lemma exists_path_through_component {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hw₁ : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj u w.1)
    (hw₂ : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 v) :
    ∃ (P : G.Walk u v), P.IsPath ∧ P.darts ≠ [] ∧ 2 ≤ P.length ∧
      (∀ x ∈ P.support.tail.dropLast, ∃ hx : x ∉ S,
        (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C) := by
  classical
  obtain ⟨w₁, hw₁C, hadj₁⟩ := hw₁
  obtain ⟨w₂, hw₂C, hadj₂⟩ := hw₂
  obtain ⟨p_raw⟩ := ConnectedComponent.exact (hw₁C.trans hw₂C.symm)
  let p_ind := p_raw.toPath.1
  have hp_path : p_ind.IsPath := p_raw.toPath.2
  let r : G.Walk w₁.1 w₂.1 := liftInduceWalk p_ind
  let P : G.Walk u v := Walk.cons hadj₁ (r.concat hadj₂)
  have hr_path : r.IsPath := liftInduceWalk_isPath hp_path
  have hrc_path : (r.concat hadj₂).IsPath :=
    isPath_concat_of_not_mem hr_path hadj₂ (fun h ↦ liftInduceWalk_mem p_ind h hv)
  have hP_path : P.IsPath := Walk.IsPath.cons hrc_path (by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | rfl)
    · exact liftInduceWalk_mem p_ind h hu
    · exact huv rfl)
  refine ⟨P, hP_path, by simp [P], by simp [P, Walk.length_concat], ?_⟩
  intro x hx
  have htd : P.support.tail.dropLast = r.support := by
    simp only [P, Walk.support_cons, List.tail_cons, Walk.support_concat, List.dropLast_concat]
  rw [htd] at hx
  exact ⟨liftInduceWalk_mem p_ind hx, (liftInduceWalk_comp p_ind hx).trans hw₁C⟩

/-- **No Alternating 4-Tuple**: two distinct components of `G - V(F)` cannot attach to four
alternating vertices of a facial cycle `F = R.faceWalk d₀`. -/
lemma not_alternating_four_of_components [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (h3 : G.IsVertexConnected 3) (d₀ : G.Dart)
    {C₁ C₂ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent} (hC : C₁ ≠ C₂)
    {i₁ i₂ i₃ i₄ : ℕ} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hi34 : i₃ < i₄)
    (hi4 : i₄ < (R.faceWalk d₀).length)
    (h1 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj ((R.faceWalk d₀)[i₁]'(by omega)) w.1)
    (h2 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj ((R.faceWalk d₀)[i₂]'(by omega)) w.1)
    (h3' : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj ((R.faceWalk d₀)[i₃]'(by omega)) w.1)
    (h4 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj ((R.faceWalk d₀)[i₄]'hi4) w.1) : False := by
  have h2c : G.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2c d₀
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  have hFlen : F.length = (R.faceWalk d₀).length := rfl
  let S : Set V := {v | v ∈ F}
  have hne13 : F[i₁]'(by omega) ≠ F[i₃]'(by omega) := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  have hne24 : F[i₂]'(by omega) ≠ F[i₄]'hi4 := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  obtain ⟨P, hP_path, hP_ne, hP_len2, hP_intC⟩ :=
    exists_path_through_component (S := S) C₁ (List.getElem_mem (by omega))
      (List.getElem_mem (by omega)) hne13 h1 (by
        obtain ⟨w, hw, ha⟩ := h3'; exact ⟨w, hw, ha.symm⟩)
  obtain ⟨Q, hQ_path, hQ_ne, hQ_len2, hQ_intC⟩ :=
    exists_path_through_component (S := S) C₂ (List.getElem_mem (by omega))
      (List.getElem_mem hi4) hne24 h2 (by
        obtain ⟨w, hw, ha⟩ := h4; exact ⟨w, hw, ha.symm⟩)
  have hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ F := fun x hx ↦ (hP_intC x hx).1
  have hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ F := fun x hx ↦ (hQ_intC x hx).1
  have hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet F := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le P he hP_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hP_int _ hxint hboth.1
      · exact hP_int _ hxint hboth.2
  have hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet F := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q he hQ_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hQ_int _ hxint hboth.1
      · exact hQ_int _ hxint hboth.2
  have hdisj : ∀ x ∈ P.support.tail.dropLast, x ∉ Q.support := fun x hx hxQ ↦ by
    obtain ⟨hx_notF, hxC1⟩ := hP_intC x hx
    have hne2 : x ≠ F[i₂]'(by omega) := fun h ↦ hx_notF (h ▸ List.getElem_mem (by omega))
    have hne4 : x ≠ F[i₄]'hi4 := fun h ↦ hx_notF (h ▸ List.getElem_mem hi4)
    have hx_Qint : x ∈ Q.support.tail.dropLast := by
      have hcons : Q.support = (F[i₂]'(by omega)) :: Q.support.tail := walk_support_eq_cons_tail Q
      rw [hcons, List.mem_cons] at hxQ
      rcases hxQ with rfl | hxt
      · exact (hne2 rfl).elim
      · have hne_t : Q.support.tail ≠ [] := by
          intro hnil
          have hlen1 : Q.support.length = 1 := by rw [hcons, hnil]; rfl
          rw [Walk.length_support] at hlen1; omega
        have hlast_t : Q.support.tail.getLast hne_t = F[i₄]'hi4 := by
          have h1 : ((F[i₂]'(by omega)) :: Q.support.tail).getLast (by simp) =
              Q.support.tail.getLast hne_t := List.getLast_cons hne_t
          rw [← h1]
          have h2 : ((F[i₂]'(by omega)) :: Q.support.tail).getLast (by simp) =
              Q.support.getLast (Walk.support_ne_nil Q) := by
            simp only [← hcons]
          rw [h2, Walk.getLast_support]
        have ht_eq : Q.support.tail = Q.support.tail.dropLast ++ [F[i₄]'hi4] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne_t]
          rw [hlast_t]
        rw [ht_eq, List.mem_append, List.mem_singleton] at hxt
        rcases hxt with h | rfl
        · exact h
        · exact (hne4 rfl).elim
    obtain ⟨_, hxC2⟩ := hQ_intC x hx_Qint
    exact hC (hxC1.symm.trans hxC2)
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hcl hnd hlen
  have hP_col : χ (P.darts.head hP_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst P hP_ne]; exact List.getElem_mem (by omega))
      (hP_edges _ (walk_head_darts_edge_mem P hP_ne))
  have hQ_col : χ (Q.darts.head hQ_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst Q hQ_ne]; exact List.getElem_mem (by omega))
      (hQ_edges _ (walk_head_darts_edge_mem Q hQ_ne))
  exact hP.not_same_side_crossing_paths hcl hnd hlen hχ hi12 hi23 hi34 hi4
    P hP_path hP_ne hP_edges hP_int Q hQ_path hQ_ne hQ_edges hQ_int hdisj
    (hP_col.trans hQ_col.symm)

/-- Build a simple cycle `K = P₁.support.dropLast ++ P₂.support.dropLast` from two internally
disjoint paths `P₁ : G.Walk a b` and `P₂ : G.Walk b a` (`a ≠ b`). -/
lemma isClosedSeqWalk_cycle_of_two_paths {G : SimpleGraph V} {a b : V}
    (P₁ : G.Walk a b) (P₂ : G.Walk b a) (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (h1ne : P₁.darts ≠ []) (h2ne : P₂.darts ≠ [])
    (hdisj : ∀ x ∈ P₁.support.tail.dropLast, x ∉ P₂.support) :
    let K := P₁.support.dropLast ++ P₂.support.dropLast
    G.IsClosedSeqWalk K ∧ K.Nodup := by
  let K := P₁.support.dropLast ++ P₂.support.dropLast
  have h1_len : 1 ≤ P₁.support.dropLast.length := by
    rw [List.length_dropLast, Walk.length_support]; simp only [Nat.add_sub_cancel]
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr h1ne
  have h2_len : 1 ≤ P₂.support.dropLast.length := by
    rw [List.length_dropLast, Walk.length_support]; simp only [Nat.add_sub_cancel]
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr h2ne
  have h1_ne : P₁.support.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h2_ne : P₂.support.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hK_nd : K.Nodup := by
    rw [List.nodup_append]
    refine ⟨hP₁.support_nodup.sublist (List.dropLast_sublist _),
      hP₂.support_nodup.sublist (List.dropLast_sublist _), ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have hcons1 : P₁.support.dropLast = a :: P₁.support.tail.dropLast := by
      cases P₁ with
      | nil => exact (h1ne rfl).elim
      | cons _ r => simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
    rw [hcons1, List.mem_cons] at hx1
    rcases hx1 with rfl | hx_int
    · have hnd2 := hP₂.support_nodup
      have heq2 : P₂.support = P₂.support.dropLast ++ [x] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil P₂)]
        rw [Walk.getLast_support]
      rw [heq2, List.nodup_append] at hnd2
      exact hnd2.2.2 x hy2 x (List.mem_singleton_self x) rfl
    · exact hdisj x hx_int (List.dropLast_subset _ hy2)
  have hchain_sup : ∀ {u v : V} (w : G.Walk u v),
      List.IsChain (fun x y ↦ x = y ∨ G.Adj x y) w.support := by
    intro u v w
    induction w with
    | nil => simp
    | @cons x y z hxy r ih =>
      rw [Walk.support_cons]
      cases r with
      | nil => exact List.isChain_cons_cons.mpr ⟨Or.inr hxy, List.isChain_singleton y⟩
      | cons hyz r' => exact List.isChain_cons_cons.mpr ⟨Or.inr hxy, ih⟩
  have hlast_adj : ∀ {u v : V} (w : G.Walk u v) (hne : w.support.dropLast ≠ []),
      G.Adj (w.support.dropLast.getLast hne) v := by
    intro u v w
    induction w with
    | nil => intro h; exact (h rfl).elim
    | @cons x y z hxy r ih =>
      intro hne
      cases r with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil y []),
          List.dropLast_singleton, List.getLast_singleton]
        exact hxy
      | cons hyz r' =>
        have hr_ne : (Walk.cons hyz r').support.dropLast ≠ [] := by
          simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r')]
        have hcons_dl : (Walk.cons hxy (Walk.cons hyz r')).support.dropLast =
            x :: (Walk.cons hyz r').support.dropLast := by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
        simp only [hcons_dl, List.getLast_cons hr_ne]
        exact ih hr_ne
  have hhead_dl : ∀ {u v : V} (w : G.Walk u v) (hne : w.support.dropLast ≠ []),
      w.support.dropLast.head hne = u := by
    intro u v w hne
    cases w with
    | nil => exact (hne rfl).elim
    | cons _ r => simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
  have hch1 : List.IsChain (fun x y ↦ x = y ∨ G.Adj x y) P₁.support.dropLast := by
    have hsup_eq : P₁.support = P₁.support.dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil P₁)]
      rw [Walk.getLast_support]
    have hch := hchain_sup P₁
    rw [hsup_eq, List.isChain_append] at hch
    exact hch.1
  have hch2 : List.IsChain (fun x y ↦ x = y ∨ G.Adj x y) P₂.support.dropLast := by
    have hsup_eq : P₂.support = P₂.support.dropLast ++ [a] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil P₂)]
      rw [Walk.getLast_support]
    have hch := hchain_sup P₂
    rw [hsup_eq, List.isChain_append] at hch
    exact hch.1
  have hK_ne : K ≠ [] := List.append_ne_nil_of_left_ne_nil h1_ne _
  refine ⟨⟨hK_ne, ?_, ?_⟩, hK_nd⟩
  · rw [List.isChain_append]
    refine ⟨hch1, hch2, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast h1_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h2_ne, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hhead_dl P₂ h2_ne]
    exact Or.inr (hlast_adj P₁ h1_ne)
  · rw [List.head_append_of_ne_nil h1_ne, List.getLast_append_of_ne_nil _ h2_ne,
      hhead_dl P₁ h1_ne]
    exact Or.inr (hlast_adj P₂ h2_ne).symm

/-- Extract an arc path along a simple cycle `L` between `L[a]` and `L[b]` (`a < b`) avoiding
a third vertex `L[c]` (`c ≠ a`, `c ≠ b`). -/
lemma exists_cycle_arc_avoiding {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {a b c : ℕ} (ha : a < L.length) (hb : b < L.length) (hc : c < L.length)
    (hab : a < b) (_hca : c ≠ a) (hcb : c ≠ b) :
    ∃ (P : G.Walk (L[a]'ha) (L[b]'hb)),
      P.darts ≠ [] ∧ P.IsPath ∧
      (∀ x ∈ P.support.tail.dropLast, x ∈ L ∧ x ≠ L[a]'ha ∧ x ≠ L[b]'hb ∧ x ≠ L[c]'hc) ∧
      (∀ e ∈ P.edges, e ∈ cycleEdgeSet L) := by
  classical
  by_cases hc_in : a < c ∧ c < b
  · have hwrap_mod : (L.length - 1 + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hwrap_pair : (L[L.length - 1]'(by omega), L[0]'(by omega)) ∈ cycleOrderedPairs L :=
      ⟨L.length - 1, by omega, Prod.ext rfl (by dsimp only; congr 1; exact hwrap_mod.symm)⟩
    have hadj_wrap : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) :=
      cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hwrap_pair, rfl⟩
    have hq1 : ∃ q₁ : G.Walk (L[b]'hb) (L[L.length - 1]'(by omega)),
        q₁.IsPath ∧ (∀ x ∈ q₁.support, ∃ k, ∃ hk : k < L.length, b ≤ k ∧ x = L[k]'hk) ∧
        (∀ e ∈ q₁.edges, e ∈ cycleEdgeSet L) := by
      by_cases hb_last : b = L.length - 1
      · refine ⟨Walk.nil.copy rfl (by congr 1), by simp, ?_, by simp⟩
        intro x hx; rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
        exact ⟨b, hb, le_rfl, hx⟩
      · obtain ⟨q, _, _, hq_sup, hq_ed⟩ :=
          exists_cycle_arc_walk hcl hnd hlen (a := b) (b := L.length - 1) (by omega) (by omega)
        refine ⟨q.toPath.1, q.toPath.2, ?_, ?_⟩
        · intro x hx
          have hx' := Walk.support_toPath_subset_support q hx
          have hcons : q.support = (L[b]'hb) :: q.support.tail := walk_support_eq_cons_tail q
          rw [hcons, List.mem_cons] at hx'
          rcases hx' with rfl | hxt
          · exact ⟨b, hb, le_rfl, rfl⟩
          · obtain ⟨k, hk, hbk, _, rfl⟩ := hq_sup x hxt
            exact ⟨k, hk, by omega, rfl⟩
        · intro e he
          have he' := Walk.edges_toPath_subset_edges q he
          obtain ⟨k, hk, _, _, rfl⟩ := hq_ed e he'
          exact ⟨(L[k]'(by omega), L[k + 1]'hk),
            ⟨k, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt hk])⟩, rfl⟩
    have hq2 : ∃ q₂ : G.Walk (L[0]'(by omega)) (L[a]'ha),
        q₂.IsPath ∧ (∀ x ∈ q₂.support, ∃ k, ∃ hk : k < L.length, k ≤ a ∧ x = L[k]'hk) ∧
        (∀ e ∈ q₂.edges, e ∈ cycleEdgeSet L) := by
      by_cases ha0 : a = 0
      · refine ⟨Walk.nil.copy rfl (by congr 1; exact ha0.symm), by simp, ?_, by simp⟩
        intro x hx; rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
        exact ⟨0, by omega, by omega, hx⟩
      · obtain ⟨q, _, _, hq_sup, hq_ed⟩ :=
          exists_cycle_arc_walk hcl hnd hlen (a := 0) (b := a) (by omega) ha
        refine ⟨q.toPath.1, q.toPath.2, ?_, ?_⟩
        · intro x hx
          have hx' := Walk.support_toPath_subset_support q hx
          have hcons : q.support = (L[0]'(by omega)) :: q.support.tail :=
            walk_support_eq_cons_tail q
          rw [hcons, List.mem_cons] at hx'
          rcases hx' with rfl | hxt
          · exact ⟨0, by omega, by omega, rfl⟩
          · obtain ⟨k, hk, _, hka, rfl⟩ := hq_sup x hxt
            exact ⟨k, hk, hka, rfl⟩
        · intro e he
          have he' := Walk.edges_toPath_subset_edges q he
          obtain ⟨k, hk, _, _, rfl⟩ := hq_ed e he'
          exact ⟨(L[k]'(by omega), L[k + 1]'hk),
            ⟨k, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt hk])⟩, rfl⟩
    obtain ⟨q₁, hq1_p, hq1_sup, hq1_ed⟩ := hq1
    obtain ⟨q₂, hq2_p, hq2_sup, hq2_ed⟩ := hq2
    let Q : G.Walk (L[b]'hb) (L[a]'ha) := q₁.append (Walk.cons hadj_wrap q₂)
    have hQ_path : Q.IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      have htail_r : (Walk.cons hadj_wrap q₂).support.tail = q₂.support := rfl
      rw [htail_r, List.nodup_append]
      refine ⟨hq1_p.support_nodup, hq2_p.support_nodup, fun x hx1 y hy2 hxy ↦ ?_⟩
      obtain ⟨k1, hk1, hbk1, hx1eq⟩ := hq1_sup x hx1
      obtain ⟨k2, hk2, hk2a, hy2eq⟩ := hq2_sup y hy2
      have := hnd.getElem_inj_iff.mp (hx1eq.symm.trans (hxy.trans hy2eq)); omega
    let P := Q.reverse
    have hP_ne : P.darts ≠ [] := by
      intro hnil
      have hlen0 := Walk.eq_of_length_eq_zero
        (by simpa [Walk.length_darts] using congrArg List.length hnil)
      have := hnd.getElem_inj_iff.mp hlen0; omega
    refine ⟨P, hP_ne, hQ_path.reverse, ?_, ?_⟩
    · intro x hx
      have ⟨hxa, hxb⟩ := ne_endpoints_of_mem_path_int hQ_path.reverse hx
      have hxQ : x ∈ Q.support := by
        have := List.mem_of_mem_tail (List.dropLast_subset _ hx)
        rwa [Walk.support_reverse, List.mem_reverse] at this
      rw [Walk.support_append, List.mem_append] at hxQ
      rcases hxQ with hx1 | hx2
      · obtain ⟨k, hk, hbk, rfl⟩ := hq1_sup x hx1
        exact ⟨List.getElem_mem hk, hxa, hxb, fun h ↦ by
          have := hnd.getElem_inj_iff.mp h; omega⟩
      · obtain ⟨k, hk, hka, rfl⟩ := hq2_sup x hx2
        exact ⟨List.getElem_mem hk, hxa, hxb, fun h ↦ by
          have := hnd.getElem_inj_iff.mp h; omega⟩
    · intro e he
      rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append] at he
      rcases he with he1 | he2
      · exact hq1_ed e he1
      · simp only [Walk.edges_cons, List.mem_cons] at he2
        rcases he2 with rfl | he2'
        · exact ⟨_, hwrap_pair, rfl⟩
        · exact hq2_ed e he2'
  · obtain ⟨q, _, _, hq_sup, hq_ed⟩ := exists_cycle_arc_walk hcl hnd hlen hab hb
    let P := q.toPath.1
    have hP_ne : P.darts ≠ [] := by
      intro hnil
      have hlen0 := Walk.eq_of_length_eq_zero
        (by simpa [Walk.length_darts] using congrArg List.length hnil)
      have := hnd.getElem_inj_iff.mp hlen0; omega
    refine ⟨P, hP_ne, q.toPath.2, ?_, ?_⟩
    · intro x hx
      have ⟨hxa, hxb⟩ := ne_endpoints_of_mem_path_int q.toPath.2 hx
      have hx_q : x ∈ q.support :=
        Walk.support_toPath_subset_support q (List.mem_of_mem_tail (List.dropLast_subset _ hx))
      have hcons : q.support = (L[a]'ha) :: q.support.tail := walk_support_eq_cons_tail q
      rw [hcons, List.mem_cons] at hx_q
      rcases hx_q with rfl | hxt
      · exact (hxa rfl).elim
      · obtain ⟨k, hk, hak, hkb, rfl⟩ := hq_sup x hxt
        exact ⟨List.getElem_mem hk, hxa, hxb, fun h ↦ by
          have := hnd.getElem_inj_iff.mp h; omega⟩
    · intro e he
      have he' := Walk.edges_toPath_subset_edges q he
      obtain ⟨k, hk, _, _, rfl⟩ := hq_ed e he'
      exact ⟨(L[k]'(by omega), L[k + 1]'hk),
        ⟨k, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt hk])⟩, rfl⟩

end ComponentObstructions

end SimpleGraph
