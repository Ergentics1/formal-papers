module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.ThomassenMinor

/-!
# Simple Face Cycles and the Link Cycle Lemma in Finite Planar Maps

This module establishes two key structural properties of finite genus-0 planar maps needed for
Thomassen's inductive proof of Wagner's / Kuratowski's planarity theorem:

1. **Simple Face Cycles** (`RotationScheme.IsPlanarMap.faceWalk_nodup_of_twoConnected`): in any
   finite 2-connected planar map `(G, R)`, every facial walk `R.faceWalk d` is a simple cycle
   (`Nodup` and length `≥ 3`).
2. **Vertex Deletion and the Link Cycle Lemma** (`exists_link_faceWalk`): in any finite 3-connected
   planar map `(G, R)`, deleting a vertex `z` yields a genus-0 planar map `(G.induce {z}ᶜ, R')`
   having a single simple facial cycle `R'.faceWalk d₀` that contains every neighbor of `z` in `G`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Simple Face Cycles in 2-Connected Planar Maps -/

section SimpleFaceCycles

variable {V : Type*}

/-- In a finite 2-connected graph, every vertex `u` has a neighbor distinct from any given `v`. -/
lemma IsVertexConnected.exists_adj_ne [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (u v : V) : ∃ w : V, w ≠ v ∧ G.Adj u w := by
  classical
  have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard
  have hex_x : ∃ x : V, x ≠ u ∧ x ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set V) ⊆ ({u, v} : Set V) := fun x _ ↦ by
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (hall x hxu)
    have hle : Nat.card V ≤ ({u, v} : Set V).ncard := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({u, v} : Set V).ncard ≤ 2 := by
      calc ({u, v} : Set V).ncard ≤ ({v} : Set V).ncard + 1 := Set.ncard_insert_le u {v}
        _ = 2 := by simp
    omega
  obtain ⟨x, hxu, hxv⟩ := hex_x
  have hS : ({v} : Set V).encard < 2 := by rw [Set.encard_singleton]; decide
  have huv : u ≠ v ∨ u = v := ne_or_eq u v
  rcases huv with huv | rfl
  · obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable u x)
      hS (by simpa using huv) (by simpa using hxv)
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ =>
      exact ⟨w, fun h ↦ hp w (by simp [Walk.start_mem_support]) (by simpa using h), huw⟩
  · obtain ⟨p⟩ := (h2.connected (by decide)) u x
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ => exact ⟨w, huw.ne', huw⟩

/-- In a finite 2-connected graph, no dart is a fixed point of any rotation scheme. -/
lemma RotationScheme.rot_ne_self_of_twoConnected [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (h2 : G.IsVertexConnected 2) (d : G.Dart) : R.rot d ≠ d := by
  intro hfix
  obtain ⟨w, hw, hadj⟩ := h2.exists_adj_ne d.fst d.snd
  let d' : G.Dart := ⟨(d.fst, w), hadj⟩
  obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (show d.fst = d'.fst from rfl)
  have hpow : ∀ z : ℤ, (R.rot ^ z) d = d := by
    intro z
    induction z using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, ih, hfix]
    | pred n ih =>
      have hinv : R.rot⁻¹ d = d := by
        apply R.rot.injective
        change R.rot (R.rot.symm d) = R.rot d
        rw [R.rot.apply_symm_apply, hfix]
      rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, ih, hinv]
  rw [hpow] at hk
  exact hw (congrArg (fun x : G.Dart ↦ x.snd) hk.symm)

/-- Extracting the minimal prefix of a walk from `u ∉ L` to `v ∈ L` that first hits `L`. -/
private lemma exists_first_hit_prefix {G : SimpleGraph V} {L : List V} {u v : V}
    (p : G.Walk u v) (hu : u ∉ L) (hv : v ∈ L) :
    ∃ (w : V) (q : G.Walk u w), w ∈ L ∧ q.darts ≠ [] ∧
      (∀ x ∈ q.support.dropLast, x ∉ L) ∧
      (∀ x ∈ q.support, x ∈ p.support) := by
  classical
  induction p with
  | nil => exact (hu hv).elim
  | @cons a b c hab q' ih =>
    by_cases hb : b ∈ L
    · refine ⟨b, Walk.cons hab Walk.nil, hb, by simp, ?_, ?_⟩
      · intro x hx; simp only [Walk.support_cons, Walk.support_nil, List.dropLast_cons_of_ne_nil
          (List.cons_ne_nil b []), List.dropLast_singleton, List.mem_singleton] at hx
        exact hx ▸ hu
      · intro x hx
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl
        · exact Walk.start_mem_support _
        · simp [Walk.start_mem_support]
    · obtain ⟨w, r, hwL, hr_ne, hr_drop, hr_sub⟩ := ih hb hv
      refine ⟨w, Walk.cons hab r, hwL, by simp, ?_, ?_⟩
      · intro x hx
        have hsup_ne : r.support ≠ [] := Walk.support_ne_nil r
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hsup_ne, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hu
        · exact hr_drop x hx'
      · intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (hr_sub x hx')

/-- Every dart of a walk has its source vertex in `q.support.dropLast`. -/
private lemma dart_fst_mem_support_dropLast {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) {d : G.Dart} (hd : d ∈ q.darts) : d.fst ∈ q.support.dropLast := by
  induction q with
  | nil => simp at hd
  | @cons a b c hab r ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r), List.mem_cons]
    rcases hd with rfl | hd'
    · exact Or.inl rfl
    · exact Or.inr (ih hd')

/-- The edge list of a walk is the map of `Dart.edge` over its dart list. -/
private lemma walk_edges_eq_map_darts {G : SimpleGraph V} {u v : V} (q : G.Walk u v) :
    q.edges = q.darts.map Dart.edge := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.edges_cons, Walk.darts_cons, ih]

/-- The last dart of a nonempty walk ends at the target endpoint. -/
private lemma walk_darts_getLast_snd {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    (hq : q.darts ≠ []) : (q.darts.getLast hq).snd = v := by
  induction q with
  | nil => exact (hq rfl).elim
  | @cons a b c hab r ih =>
    cases r with
    | nil => simp
    | cons hbc r' =>
      have hr_ne : (Walk.cons hbc r').darts ≠ [] := by simp
      simp only [Walk.darts_cons]
      exact ih hr_ne

/-- Every edge of a walk whose `support.dropLast` avoids `L` avoids `cycleEdgeSet L`. -/
private lemma walk_edges_not_mem_cycleEdgeSet {G : SimpleGraph V} {L : List V} {u v : V}
    (q : G.Walk u v) (hdrop : ∀ x ∈ q.support.dropLast, x ∉ L) :
    ∀ e ∈ q.edges, e ∉ cycleEdgeSet L := by
  intro e he hmem
  rw [walk_edges_eq_map_darts, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  exact hdrop d.fst (dart_fst_mem_support_dropLast q hd) (mem_of_mem_cycleEdgeSet hmem).1

/-- **Simple Face Cycles Theorem**: in any finite 2-connected genus-0 planar map `(G, R)`, every
facial walk `R.faceWalk d` is a simple cycle (`Nodup` and length at least `3`). -/
theorem RotationScheme.IsPlanarMap.faceWalk_nodup_of_twoConnected [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    (R.faceWalk d).Nodup ∧ 3 ≤ (R.faceWalk d).length := by
  classical
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  have hrot_ne : ∀ d' : G.Dart, R.rot d' ≠ d' := R.rot_ne_self_of_twoConnected h2
  have hlen3 : 3 ≤ (R.faceWalk d).length := by
    rw [R.length_faceWalk]
    exact R.three_le_faceLen_of_rot_ne hfin (hrot_ne d.symm)
  refine ⟨?_, hlen3⟩
  let n := R.faceLen d
  let f : ℕ → G.Dart := fun k ↦ (R.facePerm ^ k) d
  have hf_succ : ∀ k : ℕ, f (k + 1) = R.facePerm (f k) := fun k ↦ by
    dsimp only [f]; rw [pow_succ', Equiv.Perm.mul_apply]
  have hf_fst_succ : ∀ k : ℕ, (f (k + 1)).fst = (f k).snd := fun k ↦ by
    rw [hf_succ, R.fst_facePerm]
  by_contra hnotnd
  -- Extract minimum positive repetition gap `m` among indices `< n`
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ m < n ∧ ∃ i : ℕ, i + m < n ∧ (f i).fst = (f (i + m)).fst
  have hP_ex : ∃ m, P m := by
    rw [List.nodup_iff_injective_getElem] at hnotnd
    simp only [Function.Injective] at hnotnd
    push Not at hnotnd
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, heq, hne⟩ := hnotnd
    have hne' : a ≠ b := fun h ↦ hne (Fin.ext h)
    rw [R.length_faceWalk] at ha hb
    rw [R.getElem_faceWalk, R.getElem_faceWalk] at heq
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨b - a, by omega, by omega, a, by omega,
        by simpa [Nat.add_sub_cancel' hlt.le] using heq⟩
    · exact ⟨a - b, by omega, by omega, b, by omega,
        by simpa [Nat.add_sub_cancel' hgt.le] using heq.symm⟩
  let hdec : DecidablePred P := Classical.decPred P
  let m := @Nat.find P hdec hP_ex
  obtain ⟨hm1, hmn, i, him, hfst_eq⟩ : P m := @Nat.find_spec P hdec hP_ex
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have hfi : (f i).fst = (f i).snd := by
      have : (f i).fst = (f (i + 1)).fst := h1 ▸ hfst_eq
      rwa [hf_fst_succ] at this
    exact (f i).adj.ne hfi
  have hm_ne2 : m ≠ 2 := by
    intro h2m
    have hfi : (f i).fst = (f (i + 2)).fst := h2m ▸ hfst_eq
    rw [hf_fst_succ] at hfi
    have hsymm : f (i + 1) = (f i).symm :=
      Dart.ext _ _ (Prod.ext (hf_fst_succ i) hfi.symm)
    have hfix : R.rot (f i).symm = (f i).symm := by
      rw [← RotationScheme.facePerm_apply, ← hf_succ, hsymm]
    exact hrot_ne (f i).symm hfix
  have hm3 : 3 ≤ m := by omega
  -- Form the simple subcycle `Lsub` of length `m`
  let Lsub : List V := (List.range m).map (fun t ↦ (f (i + t)).fst)
  have hLsub_len : Lsub.length = m := by simp [Lsub]
  have hLsub_get : ∀ (t : ℕ) (ht : t < Lsub.length), Lsub[t]'ht = (f (i + t)).fst := by
    intro t ht; simp [Lsub]
  have hLsub_nd : Lsub.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Fin.ext
    dsimp only at heq ⊢
    rw [hLsub_get, hLsub_get] at heq
    have ha' : a < m := hLsub_len ▸ ha
    have hb' : b < m := hLsub_len ▸ hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact @Nat.find_min P hdec hP_ex (b - a) (by change b - a < m; omega)
        ⟨by omega, by omega, i + a, by omega,
          by simpa [add_assoc, Nat.add_sub_cancel' hlt.le] using heq⟩
    · exact @Nat.find_min P hdec hP_ex (a - b) (by change a - b < m; omega)
        ⟨by omega, by omega, i + b, by omega,
          by simpa [add_assoc, Nat.add_sub_cancel' hgt.le] using heq.symm⟩
  have hLsub_cl : G.IsClosedSeqWalk Lsub := by
    have hne : Lsub ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨hne, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro t ht
      rw [hLsub_get, hLsub_get, ← add_assoc, hf_fst_succ]
      exact Or.inr (f (i + t)).adj
    · rw [List.head_eq_getElem_zero, List.getLast_eq_getElem, hLsub_get, hLsub_get]
      have hlast : (f (i + (Lsub.length - 1))).snd = (f (i + 0)).fst := by
        rw [← hf_fst_succ, add_assoc, hLsub_len, Nat.sub_add_cancel (by omega), add_zero]
        exact hfst_eq.symm
      rw [← hlast]
      exact Or.inr (f (i + (Lsub.length - 1))).adj.symm
  have hf_mem_pairs : ∀ (t : ℕ), t < m → (f (i + t)).toProd ∈ cycleOrderedPairs Lsub := by
    intro t ht
    refine ⟨t, by rw [hLsub_len]; exact ht, ?_⟩
    apply Prod.ext
    · exact (hLsub_get t (by rw [hLsub_len]; exact ht)).symm
    · dsimp only
      rw [hLsub_get]
      by_cases hlast : t + 1 < m
      · rw [hLsub_len, Nat.mod_eq_of_lt hlast, ← add_assoc, hf_fst_succ]
      · have ht_eq : t + 1 = m := by omega
        rw [hLsub_len, ht_eq, Nat.mod_self, add_zero]
        have hfim : (f i).fst = (f (i + m)).fst := hfst_eq
        rw [hfim, ← ht_eq, ← add_assoc, hf_fst_succ]
  -- Apply Combinatorial Jordan Curve Theorem to `Lsub`
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hLsub_cl hLsub_nd (by omega)
  have hχ_f : ∀ k : ℕ, χ (f k) = true := by
    have hχ_const : ∀ k : ℕ, χ (f k) = χ d := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [hf_succ, hχ.1, ih]
    have hχ_i : χ (f i) = true := hχ.2.2.2 (f i) (by simpa using hf_mem_pairs 0 (by omega))
    intro k; rw [hχ_const k, ← hχ_const i, hχ_i]
  -- The departing dart `f (i + m)` from `Lsub[0]` does not lie in `cycleEdgeSet Lsub`
  have hfm_not_cyc : (f (i + m)).edge ∉ cycleEdgeSet Lsub := by
    intro hmem
    have hfwd0 : (f i).toProd ∈ cycleOrderedPairs Lsub := by
      simpa using hf_mem_pairs 0 (by omega)
    have hbwd0 : (f (i + (m - 1))).symm.symm.toProd ∈ cycleOrderedPairs Lsub := by
      simpa using hf_mem_pairs (m - 1) (by omega)
    have hfst_b0 : (f (i + (m - 1))).symm.fst = (f i).fst := by
      change (f (i + (m - 1))).snd = (f i).fst
      rw [← hf_fst_succ, add_assoc, Nat.sub_add_cancel (by omega)]
      exact hfst_eq.symm
    rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hLsub_nd hfst_b0 hfst_eq.symm hfwd0 hbwd0 hmem
      with heq | heq
    · have hpow_eq : (R.facePerm ^ m) d = d := by
        apply (R.facePerm ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        exact heq
      exact R.pow_ne_self_of_lt_faceLen hfin (by omega) hmn hpow_eq
    · have hstep : f (i + m) = R.rot (f (i + (m - 1))).symm := by
        rw [show i + m = i + (m - 1) + 1 by omega, hf_succ, RotationScheme.facePerm_apply]
      exact hrot_ne (f (i + (m - 1))).symm (hstep.symm.trans heq)
  -- At every `Lsub[t]` (`1 ≤ t < m`), the ONLY dart with `χ = true` has edge in `cycleEdgeSet Lsub`
  have honly_cyc : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htm : t < m) (d' : G.Dart),
      d'.fst = Lsub[t]'(by rw [hLsub_len]; exact htm) → χ d' = true →
      d'.edge ∈ cycleEdgeSet Lsub := by
    intro t ht1 htm d' hfst' hcol'
    let d_bwd : G.Dart := (f (i + (t - 1))).symm
    let d_fwd : G.Dart := f (i + t)
    have hrot_bf : R.rot d_bwd = d_fwd := by
      dsimp only [d_bwd, d_fwd]
      rw [← RotationScheme.facePerm_apply, ← hf_succ, show i + (t - 1) + 1 = i + t by omega]
    have hfst_bf : d_bwd.fst = d_fwd.fst := by
      rw [← R.fst_rot d_bwd, hrot_bf]
    have hfwd_t : d_fwd.toProd ∈ cycleOrderedPairs Lsub := hf_mem_pairs t htm
    have hbwd_t : d_bwd.symm.toProd ∈ cycleOrderedPairs Lsub := by
      simpa [d_bwd] using hf_mem_pairs (t - 1) (by omega)
    obtain ⟨k₁, k₂, hk1_pos, _, hk1_eq, _, _, hcol_f, hne_k1, _, hcov⟩ :=
      hχ.rot_arc_colors hLsub_nd (by omega) hfst_bf hfwd_t hbwd_t
    have hk1_one : k₁ = 1 := by
      by_contra hne1
      exact (hne_k1 1 le_rfl (by omega)).2 (by simpa using hrot_bf)
    have hfst_d' : d'.fst = d_fwd.fst := by
      rw [hfst', hLsub_get]
    rcases hcov d' hfst_d' with ⟨r, hr1, hrk1, rfl⟩ | ⟨r, hr1, hrk2, rfl⟩
    · have hr_eq : r = 1 := by omega
      rw [hr_eq, pow_one, hrot_bf]
      exact (dart_edge_mem_cycleEdgeSet_iff d_fwd).mpr (Or.inl hfwd_t)
    · exact absurd (hcol_f r hr1 hrk2) (by rw [hcol']; decide)
  -- Let `w₀ := (f (i + m)).snd`; show `χ (f (i + m)).symm = true` and `w₀ ∉ Lsub`
  let d_dep : G.Dart := f (i + m)
  have hcol_symm : χ d_dep.symm = true := by
    rw [hχ.2.1 d_dep hfm_not_cyc]; exact hχ_f (i + m)
  have hw0_not : d_dep.snd ∉ Lsub := by
    intro hw_mem
    obtain ⟨t, ht, ht_eq⟩ := List.getElem_of_mem hw_mem
    have htm : t < m := by omega
    by_cases ht0 : t = 0
    · subst ht0
      rw [hLsub_get, add_zero, hfst_eq] at ht_eq
      exact d_dep.adj.ne ht_eq
    · have hcyc := honly_cyc t (by omega) htm d_dep.symm ht_eq.symm hcol_symm
      rw [Dart.edge_symm] at hcyc
      exact hfm_not_cyc hcyc
  -- By 2-connectivity, avoid `v := Lsub[0]` to walk from `d_dep.snd` to `Lsub[1]`
  let v0 : V := Lsub[0]'(by omega)
  let v1 : V := Lsub[1]'(by omega)
  have hS1 : ({v0} : Set V).encard < 2 := by rw [Set.encard_singleton]; decide
  have hw0_ne_v0 : d_dep.snd ∉ ({v0} : Set V) := fun h ↦
    hw0_not (by rw [Set.mem_singleton_iff.mp h]; exact List.getElem_mem _)
  have hv1_ne_v0 : v1 ∉ ({v0} : Set V) := by
    simp only [Set.mem_singleton_iff, v1, v0]
    intro h
    have := hLsub_nd.getElem_inj_iff.mp h
    omega
  obtain ⟨p, hp_av⟩ := isVertexReachable_iff_exists_walk.mp
    (h2.isVertexReachable d_dep.snd v1) hS1 hw0_ne_v0 hv1_ne_v0
  obtain ⟨u, q, huL, hq_ne, hq_drop, hq_sub⟩ :=
    exists_first_hit_prefix p hw0_not (List.getElem_mem _)
  -- Last reversed dart of `q` starts at `u = Lsub[t]` (`1 ≤ t < m`) with `χ = true` and off `Lsub`
  have hq_edges : ∀ e ∈ q.edges, e ∉ cycleEdgeSet Lsub :=
    walk_edges_not_mem_cycleEdgeSet q hq_drop
  have hq_int : ∀ x ∈ q.support.tail.dropLast, x ∉ Lsub := fun x hx ↦
    hq_drop x (List.mem_of_mem_tail (by rwa [← List.tail_dropLast] at hx))
  have hhead_fst : (q.darts.head hq_ne).fst = d_dep.snd := by
    cases q with
    | nil => exact (hq_ne rfl).elim
    | cons _ _ => rfl
  have hlast_snd : (q.darts.getLast hq_ne).snd = u := walk_darts_getLast_snd q hq_ne
  have hcol_head : χ (q.darts.head hq_ne) = true := by
    rw [← hcol_symm]
    exact hχ.eq_of_fst_eq_of_not_mem hhead_fst (hhead_fst.symm ▸ hw0_not)
  have hcol_last : χ (q.darts.getLast hq_ne).symm = true := by
    rw [← hχ.eq_last_dart_of_walk q hq_ne hq_edges hq_int, hcol_head]
  have hlast_not_cyc : (q.darts.getLast hq_ne).symm.edge ∉ cycleEdgeSet Lsub := by
    rw [Dart.edge_symm]
    have hmem_e : (q.darts.getLast hq_ne).edge ∈ q.edges := by
      rw [walk_edges_eq_map_darts, List.mem_map]
      exact ⟨q.darts.getLast hq_ne, List.getLast_mem hq_ne, rfl⟩
    exact hq_edges _ hmem_e
  obtain ⟨t, ht, ht_eq⟩ := List.getElem_of_mem huL
  have htm : t < m := by omega
  have ht_ne0 : t ≠ 0 := by
    intro h0; subst h0
    have hu_in_p : u ∈ p.support := hq_sub u (Walk.end_mem_support q)
    exact hp_av u hu_in_p (Set.mem_singleton_iff.mpr ht_eq.symm)
  exact hlast_not_cyc (honly_cyc t (by omega) htm (q.darts.getLast hq_ne).symm
    (hlast_snd.trans ht_eq.symm) hcol_last)

end SimpleFaceCycles

end SimpleGraph

/-! ### 2. Vertex Deletion and the Link Cycle Lemma -/

namespace PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk

open SimpleGraph

/-- Deleting a single vertex from a `(k + 1)`-connected graph yields a `k`-connected graph. -/
lemma isVertexConnected_induce_compl_singleton {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected (k + 1)) (z : V) :
    (G.induce ({z}ᶜ : Set V)).IsVertexConnected k := by
  classical
  rw [isVertexConnected_iff]
  have hcardG : k + 1 + 1 ≤ Nat.card V := hk.add_one_le_natCard
  have hcardC : Nat.card ({z}ᶜ : Set V) + 1 = Nat.card V := by
    have h1 : (({z}ᶜ : Set V) : Set V).ncard + 1 = (Set.univ : Set V).ncard := by
      have h := Set.ncard_sdiff_singleton_add_one (Set.mem_univ z) (Set.toFinite _)
      rwa [Set.compl_eq_univ_sdiff]
    simpa [Set.ncard_def, Set.ncard_univ] using h1
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]; exact_mod_cast (show k + 1 ≤ Nat.card ({z}ᶜ : Set V) by omega)
  · let S : Set V := insert z (Subtype.val '' T)
    have hS_lt : S.encard < (k + 1 : ℕ) := by
      have himg : (Subtype.val '' T).encard = T.encard :=
        Subtype.val_injective.encard_image T
      have hle : S.encard ≤ T.encard + 1 := by
        simpa [S, himg] using Set.encard_insert_le (Subtype.val '' T) z
      have hfin : T.encard ≠ ⊤ := fun htop ↦ by
        rw [htop] at hT; exact not_top_lt hT
      lift T.encard to ℕ using hfin with m
      have hle' : S.encard ≠ ⊤ := fun htop ↦ by
        rw [htop] at hle; simp at hle
      lift S.encard to ℕ using hle' with s
      norm_cast at hT hle ⊢; omega
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have huS : u.1 ∉ S := by
      intro hmem
      rcases Set.mem_insert_iff.mp hmem with hzu | ⟨w, hwT, hwu⟩
      · exact u.2 hzu
      · exact hu (Subtype.ext hwu ▸ hwT)
    have hvS : v.1 ∉ S := by
      intro hmem
      rcases Set.mem_insert_iff.mp hmem with hzv | ⟨w, hwT, hwv⟩
      · exact v.2 hzv
      · exact hv (Subtype.ext hwv ▸ hwT)
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (hk.isVertexReachable u.1 v.1)
      hS_lt huS hvS
    have hp_compl : ∀ x ∈ p.support, x ∈ ({z}ᶜ : Set V) := fun x hx hxz ↦
      hp x hx (Set.mem_insert_iff.mpr (Or.inl hxz))
    let p1 : (G.induce ({z}ᶜ : Set V)).Walk u v := p.induce ({z}ᶜ : Set V) hp_compl
    have hp1_T : ∀ x ∈ p1.support, x ∈ (Tᶜ : Set ({z}ᶜ : Set V)) := fun x hx hxT ↦ by
      have hx_in : x.1 ∈ p.support := by
        have hmap : p1.support.map Subtype.val = p.support := by
          rw [Walk.support_induce]; simp
        rw [← hmap, List.mem_map]; exact ⟨x, hx, rfl⟩
      exact hp x.1 hx_in (Set.mem_insert_iff.mpr (Or.inr ⟨x, hxT, rfl⟩))
    exact ⟨p1.induce (Tᶜ : Set ({z}ᶜ : Set V)) hp1_T⟩

end PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk

namespace SimpleGraph

section LinkCycle

variable {V : Type*}

private lemma natCard_option {α : Type*} [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} α), Nat.card_sum,
    @Nat.card_unique PUnit.{1} _ _]

/-- Removing an isolated vertex from a finite genus-0 planar map preserves
`RotationScheme.IsPlanarMap` and the local rotation permutation on all remaining darts. -/
private lemma isPlanarMap_induce_compl_isolated [Finite V] {G₀ : SimpleGraph V} {z : V}
    (hiso : ∀ w : V, ¬ G₀.Adj z w) {R₀ : G₀.RotationScheme} (hP : R₀.IsPlanarMap) :
    ∃ R' : (G₀.induce ({z}ᶜ : Set V)).RotationScheme, R'.IsPlanarMap ∧
      ∀ d : (G₀.induce ({z}ᶜ : Set V)).Dart,
        ((R'.rot d).fst.1, (R'.rot d).snd.1) = (R₀.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).toProd := by
  classical
  let G' := G₀.induce ({z}ᶜ : Set V)
  have hd_ne : ∀ d : G₀.Dart, d.fst ≠ z ∧ d.snd ≠ z := fun d ↦
    ⟨fun h ↦ hiso d.snd (h ▸ d.adj), fun h ↦ hiso d.fst (h ▸ d.adj.symm)⟩
  let eD : G'.Dart ≃ G₀.Dart :=
    { toFun := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
      invFun := fun d ↦ ⟨(⟨d.fst, (hd_ne d).1⟩, ⟨d.snd, (hd_ne d).2⟩), d.adj⟩
      left_inv := fun _ ↦ Dart.ext _ _ (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun _ ↦ Dart.ext _ _ rfl }
  let R' : G'.RotationScheme :=
    { rot := eD.symm.permCongr R₀.rot
      fst_rot := fun d ↦ Subtype.ext (R₀.fst_rot (eD d))
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        obtain ⟨k, hk⟩ := R₀.sameCycle_of_fst_eq (d₁ := eD d₁) (d₂ := eD d₂)
          (congrArg Subtype.val hfst)
        refine ⟨k, ?_⟩
        have hpow : (eD.symm.permCongr R₀.rot) ^ k = eD.symm.permCongr (R₀.rot ^ k) :=
          (map_zpow (Equiv.permCongrHom eD.symm) R₀.rot k).symm
        rw [hpow]; simp [Equiv.permCongr_apply, hk] }
  have hrot_eq : ∀ d : G'.Dart,
      ((R'.rot d).fst.1, (R'.rot d).snd.1) = (R₀.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).toProd :=
    fun _ ↦ rfl
  -- Compare `V, E, F, iso, comp` between `(G', R')` and `(G₀, R₀)`
  have hV : Nat.card ({z}ᶜ : Set V) + 1 = Nat.card V := by
    have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ z) (Set.toFinite _)
    rw [← Set.compl_eq_univ_sdiff] at h1
    simpa [Set.ncard_def, Set.ncard_univ] using h1
  have hE : Nat.card G'.edgeSet = Nat.card G₀.edgeSet := by
    let fE : G'.edgeSet → G₀.edgeSet := fun ⟨e, he⟩ ↦
      ⟨e.map Subtype.val, by induction e using Sym2.ind with | _ u v => exact he⟩
    have hbij : Function.Bijective fE := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      · induction e using Sym2.ind with
        | _ u v =>
          have hu : u ≠ z := fun h ↦ hiso v (h ▸ he)
          have hv : v ≠ z := fun h ↦ hiso u (h ▸ he.symm)
          exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩, Subtype.ext rfl⟩
    exact Nat.card_congr (Equiv.ofBijective fE hbij)
  have hiso_eq : isoCount G' + 1 = isoCount G₀ := by
    let eI : Option {v : ({z}ᶜ : Set V) // ∀ w, ¬ G'.Adj v w} ≃
        {v : V // ∀ w, ¬ G₀.Adj v w} :=
      { toFun := fun o ↦ match o with
          | none => ⟨z, hiso⟩
          | some ⟨v, hv⟩ => ⟨v.1, fun w hadj ↦
              hv ⟨w, fun hwz ↦ hiso v.1 (hwz ▸ hadj.symm)⟩ hadj⟩
        invFun := fun ⟨v, hv⟩ ↦ if h : v = z then none else some ⟨⟨v, h⟩, fun w hadj ↦ hv w.1 hadj⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some v =>
            have hvz : v.1.1 ≠ z := v.1.2
            change (if h : v.1.1 = z then none else _) = some v
            rw [dite_eq_right_of_eq_false (eq_false hvz)]
        right_inv := fun ⟨v, hv⟩ ↦ by
          by_cases h : v = z
          · subst h; simp
          · simp [dite_eq_right_of_eq_false (eq_false h)] }
    change Nat.card {v : ({z}ᶜ : Set V) // ∀ w, ¬ G'.Adj v w} + 1 =
      Nat.card {v : V // ∀ w, ¬ G₀.Adj v w}
    rw [← Nat.card_congr eI, natCard_option]
  have hF : R'.faceCount + 1 = R₀.faceCount := by
    have hfp : R'.facePerm = eD.symm.permCongr R₀.facePerm := by
      apply Equiv.ext; intro d
      have hsymm : eD d.symm = (eD d).symm := rfl
      simp only [RotationScheme.facePerm_apply, R', Equiv.permCongr_apply, Equiv.symm_symm, hsymm]
    change permOrbitCount R'.facePerm + isoCount G' + 1 =
      permOrbitCount R₀.facePerm + isoCount G₀
    rw [hfp, permOrbitCount_congr eD.symm R₀.facePerm]
    omega
  have hcomp_eq : compCount G' + 1 = compCount G₀ := by
    let fC : G'.ConnectedComponent → G₀.ConnectedComponent :=
      ConnectedComponent.map (Embedding.induce ({z}ᶜ : Set V)).toHom
    have hreach_z : ∀ w : V, G₀.Reachable z w → w = z := fun w ⟨p⟩ ↦ by
      cases p with
      | nil => rfl
      | cons hadj _ => exact (hiso _ hadj).elim
    have hwalk_av : ∀ {a b : V} (p : G₀.Walk a b), a ≠ z → ∀ x ∈ p.support, x ≠ z := by
      intro a b p
      induction p with
      | nil => intro ha x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ha
      | @cons a b c hab q ih =>
        intro ha x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact ih (fun hbz ↦ hiso a (hbz ▸ hab.symm)) x hx'
    have hreach_iff' : ∀ u v : ({z}ᶜ : Set V), G'.Reachable u v ↔ G₀.Reachable u.1 v.1 :=
      fun u v ↦ ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce ({z}ᶜ : Set V)).toHom⟩,
        fun ⟨p⟩ ↦ ⟨p.induce ({z}ᶜ : Set V) (hwalk_av p u.2)⟩⟩
    let eC : Option G'.ConnectedComponent ≃ G₀.ConnectedComponent :=
      { toFun := fun o ↦ match o with
          | none => G₀.connectedComponentMk z
          | some c => fC c
        invFun := fun c ↦ if h : c = G₀.connectedComponentMk z then none else
          some (G'.connectedComponentMk ⟨c.exists_rep.choose, fun hcz ↦ by
            have hrep : G₀.connectedComponentMk c.exists_rep.choose = c := c.exists_rep.choose_spec
            exact h (hrep.symm.trans (congrArg G₀.connectedComponentMk hcz))⟩)
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some c =>
            obtain ⟨u, rfl⟩ := c.exists_rep
            have hne : fC (G'.connectedComponentMk u) ≠ G₀.connectedComponentMk z := fun h ↦
              u.2 (hreach_z u.1 (ConnectedComponent.eq.mp h).symm)
            change (if h : fC (G'.connectedComponentMk u) = G₀.connectedComponentMk z then none
              else _) = _
            rw [dite_eq_right_of_eq_false (eq_false hne)]
            congr 1
            apply ConnectedComponent.eq.mpr
            rw [hreach_iff']
            have hrep :
                G₀.connectedComponentMk (fC (G'.connectedComponentMk u)).exists_rep.choose =
                G₀.connectedComponentMk u.1 :=
              (fC (G'.connectedComponentMk u)).exists_rep.choose_spec
            exact ConnectedComponent.eq.mp hrep
        right_inv := fun c ↦ by
          dsimp only
          by_cases h : c = G₀.connectedComponentMk z
          · rw [dite_eq_left_of_eq_true (eq_true h)]; exact h.symm
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            exact c.exists_rep.choose_spec }
    change Nat.card G'.ConnectedComponent + 1 = Nat.card G₀.ConnectedComponent
    rw [← Nat.card_congr eC, natCard_option]
  refine ⟨R', ?_, hrot_eq⟩
  rw [isPlanarMap_iff] at hP ⊢
  have hP' : (Nat.card V : ℤ) - (Nat.card G₀.edgeSet : ℤ) + (R₀.faceCount : ℤ) =
      2 * (compCount G₀ : ℤ) := hP
  change (Nat.card ({z}ᶜ : Set V) : ℤ) - (Nat.card G'.edgeSet : ℤ) + (R'.faceCount : ℤ) =
    2 * (compCount G' : ℤ)
  omega

/-- Deleting all edges incident to a vertex `z` from a finite genus-0 planar map `(G, R)` yields
a genus-0 planar map on `G.induce {z}ᶜ` whose rotation at every `v ≠ z` agrees with `R.rot`,
skipping only the unique dart `(v, z)` when `G.Adj v z`. -/
theorem exists_deleteVertex_planarMap [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : R.IsPlanarMap) (h2 : G.IsVertexConnected 2) (z : V) :
    ∃ R' : (G.induce ({z}ᶜ : Set V)).RotationScheme, R'.IsPlanarMap ∧
      ∀ d : (G.induce ({z}ᶜ : Set V)).Dart,
        let dG : G.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩
        ((R.rot dG).snd = z → ((R'.rot d).fst.1, (R'.rot d).snd.1) = (R.rot (R.rot dG)).toProd) ∧
        ((R.rot dG).snd ≠ z → ((R'.rot d).fst.1, (R'.rot d).snd.1) = (R.rot dG).toProd) := by
  classical
  have hrot_ne : ∀ d' : G.Dart, R.rot d' ≠ d' := R.rot_ne_self_of_twoConnected h2
  -- Inductive step deleting edges incident to `z` one by one
  have hstep : ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme) (hle : K ≤ G),
      (∀ u v, u ≠ z → v ≠ z → (K.Adj u v ↔ G.Adj u v)) →
      RK.IsPlanarMap → Nat.card {w : V | K.Adj z w} = n →
      (∀ (d : K.Dart), d.fst ≠ z →
        let dG : G.Dart := ⟨(d.fst, d.snd), hle d.adj⟩
        (K.Adj d.fst z → (RK.rot d).toProd = (R.rot dG).toProd) ∧
        (¬ K.Adj d.fst z → (RK.rot d).toProd =
          if (R.rot dG).snd = z then (R.rot (R.rot dG)).toProd else (R.rot dG).toProd)) →
      ∃ (K₀ : SimpleGraph V) (RK₀ : K₀.RotationScheme) (hle₀ : K₀ ≤ G),
        (∀ u v, u ≠ z → v ≠ z → (K₀.Adj u v ↔ G.Adj u v)) ∧
        (∀ w, ¬ K₀.Adj z w) ∧ RK₀.IsPlanarMap ∧
        ∀ (d : K₀.Dart),
          let dG : G.Dart := ⟨(d.fst, d.snd), hle₀ d.adj⟩
          (RK₀.rot d).toProd =
            if (R.rot dG).snd = z then (R.rot (R.rot dG)).toProd else (R.rot dG).toProd := by
    intro n
    induction n with
    | zero =>
      intro K RK hle hiff hPK hcard hinv
      have hiso : ∀ w, ¬ K.Adj z w := fun w hadj ↦ by
        have hpos : 0 < Nat.card {w : V | K.Adj z w} :=
          Nat.card_pos_iff.mpr ⟨⟨w, hadj⟩, Set.toFinite _⟩
        omega
      refine ⟨K, RK, hle, hiff, hiso, hPK, fun d ↦ ?_⟩
      have hne_z : d.fst ≠ z := fun h ↦ hiso d.snd (h ▸ d.adj)
      have hnot_adj : ¬ K.Adj d.fst z := fun h ↦ hiso d.fst h.symm
      exact (hinv d hne_z).2 hnot_adj
    | succ n ih =>
      intro K RK hle hiff hPK hcard hinv
      have hpos : 0 < Nat.card {w : V | K.Adj z w} := by omega
      obtain ⟨⟨w, hzw⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      let d₁ : K.Dart := ⟨(z, w), hzw⟩
      let K' := K.deleteEdges {d₁.edge}
      let RK' := RK.deleteEdgeDart d₁
      have hle' : K' ≤ G := fun u v huv ↦ hle (deleteEdges_adj.mp huv).1
      have hiff' : ∀ u v, u ≠ z → v ≠ z → (K'.Adj u v ↔ G.Adj u v) := fun u v hu hv ↦ by
        rw [deleteEdges_adj, hiff u v hu hv]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hse ↦ ?_⟩⟩
        have hmem : z ∈ s(u, v) := hse ▸ Sym2.mem_mk_left z w
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact hu rfl
        · exact hv rfl
      have hPK' : RK'.IsPlanarMap := (hPK.deleteEdgeDart d₁).1
      have hcard' : Nat.card {u : V | K'.Adj z u} = n := by
        have hset : {u : V | K'.Adj z u} = {u : V | K.Adj z u} \ {w} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, K', deleteEdges_adj,
            d₁, Dart.edge]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun huw ↦ h2 (by rw [huw])⟩
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun h ↦ ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨_, huw⟩ | ⟨_, huz⟩
            · exact h2 huw
            · exact h1.ne huz.symm
        have hnc := Set.ncard_sdiff_singleton_add_one (show w ∈ {u : V | K.Adj z u} from hzw)
          (Set.toFinite _)
        rw [← hset, Set.ncard_def, Set.ncard_def] at hnc
        change Nat.card {u : V | K'.Adj z u} + 1 = Nat.card {u : V | K.Adj z u} at hnc
        omega
      have hinv' : ∀ (d : K'.Dart), d.fst ≠ z →
          let dG : G.Dart := ⟨(d.fst, d.snd), hle' d.adj⟩
          (K'.Adj d.fst z → (RK'.rot d).toProd = (R.rot dG).toProd) ∧
          (¬ K'.Adj d.fst z → (RK'.rot d).toProd =
            if (R.rot dG).snd = z then (R.rot (R.rot dG)).toProd else (R.rot dG).toProd) := by
        intro d hne_z
        let dK : K.Dart := (deleteEdgeDartEquiv K d₁.edge d).1
        have hdK_ne : dK.edge ≠ d₁.edge := (deleteEdgeDartEquiv K d₁.edge d).2
        have hdK_fst : dK.fst = d.fst := rfl
        have hdK_snd : dK.snd = d.snd := rfl
        have hrot_amb : (RK'.rot d).toProd = (deleteEdgeAmbientRot RK d₁ dK).toProd := rfl
        -- Since `dK.fst ≠ z = d₁.fst`, the swap `(d₁, RK.rot d₁)` does not affect `RK.rot dK`
        have hr1_eq : (Equiv.swap d₁ (RK.rot d₁) * RK.rot) dK = RK.rot dK := by
          change Equiv.swap d₁ (RK.rot d₁) (RK.rot dK) = RK.rot dK
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; exact hne_z ((RK.fst_rot dK).symm.trans (congrArg (fun x : K.Dart ↦ x.fst) h))
          · intro h
            exact hne_z ((RK.fst_rot dK).symm.trans
              ((congrArg (fun x : K.Dart ↦ x.fst) h).trans (RK.fst_rot d₁)))
        have hamb : deleteEdgeAmbientRot RK d₁ dK =
            Equiv.swap d₁.symm (RK.rot d₁.symm) (RK.rot dK) := by
          change Equiv.swap d₁.symm (RK.rot d₁.symm) ((Equiv.swap d₁ (RK.rot d₁) * RK.rot) dK) = _
          rw [hr1_eq]
        have hne_symm : dK ≠ d₁.symm := fun h ↦ hdK_ne (by rw [h, Dart.edge_symm])
        have hne_rot_symm : RK.rot dK ≠ RK.rot d₁.symm := fun h ↦ hne_symm (RK.rot.injective h)
        by_cases hfw : d.fst = w
        · -- Here `K.Adj d.fst z` held (`hzw.symm`), and `¬ K'.Adj d.fst z` now holds
          have hnot_K' : ¬ K'.Adj d.fst z := by
            intro h; exact (deleteEdges_adj.mp h).2 (by rw [hfw]; exact Sym2.eq_swap)
          refine ⟨fun h ↦ (hnot_K' h).elim, fun _ ↦ ?_⟩
          have hK_adj : K.Adj dK.fst z := by rw [hdK_fst, hfw]; exact hzw.symm
          have hRK_dK : (RK.rot dK).toProd = (R.rot ⟨(d.fst, d.snd), hle' d.adj⟩).toProd :=
            (hinv dK hne_z).1 hK_adj
          rw [hrot_amb, hamb]
          by_cases hsz : (R.rot ⟨(d.fst, d.snd), hle' d.adj⟩).snd = z
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hsz)]
            have heq_symm : RK.rot dK = d₁.symm := Dart.ext _ _ (Prod.ext
              ((RK.fst_rot dK).trans (hdK_fst.trans hfw))
              ((congrArg Prod.snd hRK_dK).trans hsz))
            rw [heq_symm, Equiv.swap_apply_left]
            have hRK_d1s := (hinv d₁.symm hzw.ne').1 hzw.symm
            have hd1s_eq : (⟨(d₁.symm.fst, d₁.symm.snd), hle d₁.symm.adj⟩ : G.Dart) =
                R.rot ⟨(d.fst, d.snd), hle' d.adj⟩ :=
              Dart.ext _ _ (Prod.ext
                (hfw.symm.trans (R.fst_rot ⟨(d.fst, d.snd), hle' d.adj⟩).symm) hsz.symm)
            rw [hRK_d1s, hd1s_eq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)]
            have hne_d1s : RK.rot dK ≠ d₁.symm := fun h ↦
              hsz ((congrArg Prod.snd hRK_dK).symm.trans (congrArg (fun x : K.Dart ↦ x.snd) h))
            rw [Equiv.swap_apply_of_ne_of_ne hne_d1s hne_rot_symm]
            exact hRK_dK
        · -- `d.fst ≠ w`, so neither `RK.rot dK` nor `d₁.symm` share `.fst`
          have hne_d1s : RK.rot dK ≠ d₁.symm := fun h ↦
            hfw ((RK.fst_rot dK).symm.trans (congrArg (fun x : K.Dart ↦ x.fst) h))
          have hrot_same : (RK'.rot d).toProd = (RK.rot dK).toProd := by
            rw [hrot_amb, hamb, Equiv.swap_apply_of_ne_of_ne hne_d1s hne_rot_symm]
          have hadj_iff : K'.Adj d.fst z ↔ K.Adj d.fst z := by
            rw [deleteEdges_adj]
            refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hse ↦ ?_⟩⟩
            rcases Sym2.eq_iff.mp hse with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_z h1
            · exact hfw h1
          rw [hrot_same, hadj_iff]
          exact hinv dK hne_z
      exact ih K' RK' hle' hiff' hPK' hcard' hinv'
  -- Run the induction starting from `(G, R)`
  obtain ⟨K₀, RK₀, hle₀, hiff₀, hiso₀, hPK₀, hrot₀⟩ :=
    hstep _ G R le_rfl (fun _ _ _ _ ↦ Iff.rfl) hP rfl (fun d _ ↦
      ⟨fun _ ↦ rfl, fun hnot ↦ by
        have hsz : (R.rot d).snd ≠ z := fun h ↦ hnot (h ▸ (R.fst_rot d ▸ (R.rot d).adj))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)]⟩)
  -- Drop the isolated vertex `z` from `K₀` and identify `K₀.induce {z}ᶜ = G.induce {z}ᶜ`
  obtain ⟨R_K, hPR_K, hrot_K⟩ := isPlanarMap_induce_compl_isolated hiso₀ hPK₀
  have hEq : K₀.induce ({z}ᶜ : Set V) = G.induce ({z}ᶜ : Set V) := by
    ext u v; exact hiff₀ u.1 v.1 u.2 v.2
  let eG : K₀.induce ({z}ᶜ : Set V) ≃g G.induce ({z}ᶜ : Set V) := isoOfEq hEq
  refine ⟨eG.mapRotationScheme R_K, (eG.isPlanarMap_mapRotationScheme (R := R_K)).mpr hPR_K, ?_⟩
  intro d
  let dK : (K₀.induce ({z}ᶜ : Set V)).Dart := eG.dartEquiv.symm d
  have h1 : ((eG.mapRotationScheme R_K).rot d).fst.1 = (R_K.rot dK).fst.1 := rfl
  have h2 : ((eG.mapRotationScheme R_K).rot d).snd.1 = (R_K.rot dK).snd.1 := rfl
  have hrot_d : (RK₀.rot ⟨(dK.fst.1, dK.snd.1), dK.adj⟩).toProd =
      if (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd = z
      then (R.rot (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩)).toProd
      else (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).toProd := by
    have h0 := hrot₀ ⟨(dK.fst.1, dK.snd.1), dK.adj⟩
    have hdG : (⟨(dK.fst.1, dK.snd.1), hle₀ dK.adj⟩ : G.Dart) = ⟨(d.fst.1, d.snd.1), d.adj⟩ :=
      Dart.ext _ _ rfl
    simpa only [hdG] using h0
  refine ⟨fun hsz ↦ ?_, fun hnsz ↦ ?_⟩
  · rw [h1, h2, hrot_K dK, hrot_d, ite_eq_left_of_eq_true _ _ (eq_true hsz)]
  · rw [h1, h2, hrot_K dK, hrot_d, ite_eq_right_of_eq_false _ _ (eq_false hnsz)]

/-- **Link Cycle Lemma**: in a finite 3-connected genus-0 planar map `(G, R)`, deleting a vertex `z`
produces a genus-0 planar map `(G.induce {z}ᶜ, R')` with a simple facial cycle `R'.faceWalk d₀`
that contains every neighbor of `z` in `G`. -/
theorem exists_link_faceWalk [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : R.IsPlanarMap) (h3 : G.IsVertexConnected 3) (z : V) :
    ∃ (R' : (G.induce ({z}ᶜ : Set V)).RotationScheme) (d₀ : (G.induce ({z}ᶜ : Set V)).Dart),
      R'.IsPlanarMap ∧ (R'.faceWalk d₀).Nodup ∧ 3 ≤ (R'.faceWalk d₀).length ∧
      ∀ (v : ({z}ᶜ : Set V)), G.Adj z v.1 → v ∈ R'.faceWalk d₀ := by
  classical
  have h2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun {T} hT ↦ h3.2 (lt_trans hT (by decide))⟩
  have h2' : (G.induce ({z}ᶜ : Set V)).IsVertexConnected 2 :=
    open PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk in
    isVertexConnected_induce_compl_singleton h3 z
  have hrot_ne : ∀ d' : G.Dart, R.rot d' ≠ d' := R.rot_ne_self_of_twoConnected h2
  obtain ⟨R', hP', hrot'⟩ := exists_deleteVertex_planarMap hP h2 z
  let G' := G.induce ({z}ᶜ : Set V)
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let liftD : G'.Dart → G.Dart := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
  have hlift_inj : Function.Injective liftD := fun d₁ d₂ h ↦
    Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg (fun x : G.Dart ↦ x.fst) h))
      (Subtype.ext (congrArg (fun x : G.Dart ↦ x.snd) h)))
  -- Explicit formula for `liftD (R'.facePerm d)`
  have hface_step : ∀ d : G'.Dart,
      liftD (R'.facePerm d) =
        if (R.facePerm (liftD d)).snd = z
        then R.facePerm (R.facePerm (liftD d)).symm
        else R.facePerm (liftD d) := by
    intro d
    apply Dart.ext
    change ((R'.rot d.symm).fst.1, (R'.rot d.symm).snd.1) = _
    by_cases hsz : (R.facePerm (liftD d)).snd = z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsz)]
      exact (hrot' d.symm).1 hsz
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)]
      exact (hrot' d.symm).2 hsz
  -- Helper: for any dart `dz` leaving `z`, `R.facePerm dz` lifts to a dart `linkDart dz` of `G'`
  have hfp_avoids : ∀ dz : G.Dart, dz.fst = z →
      (R.facePerm dz).fst ≠ z ∧ (R.facePerm dz).snd ≠ z := by
    intro dz hdz
    have hL := hP.faceWalk_nodup_of_twoConnected h2 dz
    have h1 : (R.facePerm dz).fst ≠ z := by rw [R.fst_facePerm, ← hdz]; exact dz.adj.ne'
    have h2z : (R.facePerm dz).snd ≠ z := by
      intro hsz
      have hfst2 : ((R.facePerm ^ 2) dz).fst = ((R.facePerm ^ 0) dz).fst := by
        rw [pow_two, Equiv.Perm.mul_apply, R.fst_facePerm, hsz, pow_zero]; exact hdz.symm
      have h0 : 0 < (R.faceWalk dz).length := by omega
      have h2l : 2 < (R.faceWalk dz).length := by omega
      have hget : (R.faceWalk dz)[2]'h2l = (R.faceWalk dz)[0]'h0 := by
        rw [R.getElem_faceWalk, R.getElem_faceWalk]; exact hfst2
      have := hL.1.getElem_inj_iff.mp hget
      omega
    exact ⟨h1, h2z⟩
  let linkDart : {dz : G.Dart // dz.fst = z} → G'.Dart := fun dz ↦
    ⟨(⟨(R.facePerm dz.1).fst, (hfp_avoids dz.1 dz.2).1⟩,
      ⟨(R.facePerm dz.1).snd, (hfp_avoids dz.1 dz.2).2⟩), (R.facePerm dz.1).adj⟩
  have hlift_link : ∀ dz : {dz : G.Dart // dz.fst = z}, liftD (linkDart dz) = R.facePerm dz.1 :=
    fun _ ↦ Dart.ext _ _ rfl
  -- Key lemma: `linkDart dz` and `linkDart (R.rot⁻¹ dz)` lie in the same `R'.facePerm`-orbit!
  have hsame_rot_inv : ∀ dz : {dz : G.Dart // dz.fst = z},
      R'.facePerm.SameCycle (linkDart dz)
        (linkDart ⟨R.rot⁻¹ dz.1, by
          have := R.fst_rot (R.rot⁻¹ dz.1)
          rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply] at this
          exact this.symm.trans dz.2⟩) := by
    intro dz
    have hfin := R.hasFiniteFace_of_finite dz.1
    obtain ⟨hnd_z, hlen_z⟩ := hP.faceWalk_nodup_of_twoConnected h2 dz.1
    rw [R.length_faceWalk] at hlen_z
    let L := R.faceLen dz.1
    have hpow_ne_z : ∀ k, 1 ≤ k → k < L → ((R.facePerm ^ k) dz.1).fst ≠ z := by
      intro k hk1 hkL heq
      have hget : (R.faceWalk dz.1)[k]'(by rw [R.length_faceWalk]; exact hkL) =
          (R.faceWalk dz.1)[0]'(by rw [R.length_faceWalk]; omega) := by
        rw [R.getElem_faceWalk, R.getElem_faceWalk, pow_zero]
        exact heq.trans dz.2.symm
      have := hnd_z.getElem_inj_iff.mp hget
      omega
    -- By induction on `t ≤ L - 3`, `liftD` maps `(R'.facePerm ^ t) (linkDart dz)` to
    -- `(R.facePerm ^ (t + 1)) dz`.
    have htrace : ∀ t, t ≤ L - 3 →
        liftD ((R'.facePerm ^ t) (linkDart dz)) = (R.facePerm ^ (t + 1)) dz.1 := by
      intro t
      induction t with
      | zero => intro _; simp [hlift_link]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hface_step, hprev]
        have hnext_eq : R.facePerm ((R.facePerm ^ (t + 1)) dz.1) = (R.facePerm ^ (t + 2)) dz.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
        have hnsz : (R.facePerm ((R.facePerm ^ (t + 1)) dz.1)).snd ≠ z := by
          rw [hnext_eq, ← R.fst_facePerm, ← Equiv.Perm.mul_apply, ← pow_succ']
          exact hpow_ne_z (t + 3) (by omega) (by omega)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnsz), hnext_eq]
    -- One more step from `t = L - 3` hits `linkDart (R.rot⁻¹ dz)`!
    have hjump : (R'.facePerm ^ (L - 2)) (linkDart dz) =
        linkDart ⟨R.rot⁻¹ dz.1, by
          have := R.fst_rot (R.rot⁻¹ dz.1)
          rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply] at this
          exact this.symm.trans dz.2⟩ := by
      apply hlift_inj
      rw [show L - 2 = (L - 3) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hface_step,
        htrace (L - 3) le_rfl]
      have hL1 : R.facePerm ((R.facePerm ^ (L - 3 + 1)) dz.1) = (R.facePerm ^ (L - 1)) dz.1 := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show L - 3 + 1 + 1 = L - 1 by omega]
      have hsz : (R.facePerm ((R.facePerm ^ (L - 3 + 1)) dz.1)).snd = z := by
        rw [hL1, ← R.fst_facePerm, ← Equiv.Perm.mul_apply, ← pow_succ',
          Nat.sub_add_cancel (by omega), R.pow_faceLen_facePerm hfin, dz.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsz), hL1, hlift_link]
      congr 1
      apply R.rot.injective
      change R.rot ((R.facePerm ^ (L - 1)) dz.1).symm = R.rot (R.rot.symm dz.1)
      rw [R.rot.apply_symm_apply, ← RotationScheme.facePerm_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', Nat.sub_add_cancel (by omega), R.pow_faceLen_facePerm hfin]
    exact ⟨(L - 2 : ℕ), hjump⟩
  -- Therefore ALL `linkDart dz` lie in the SAME `R'.facePerm`-orbit!
  have hall_same : ∀ dz₁ dz₂ : {dz : G.Dart // dz.fst = z},
      R'.facePerm.SameCycle (linkDart dz₁) (linkDart dz₂) := by
    intro dz₁ dz₂
    obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (dz₁.2.trans dz₂.2.symm)
    have hpow : ∀ (m : ℤ) (a : {dz : G.Dart // dz.fst = z}),
        ∃ b : {dz : G.Dart // dz.fst = z}, b.1 = (R.rot ^ m) a.1 ∧
          R'.facePerm.SameCycle (linkDart a) (linkDart b) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro a; exact ⟨a, rfl, .rfl⟩
      | succ n ih =>
        intro a
        obtain ⟨b, hb1, hb2⟩ := ih a
        let c : {dz : G.Dart // dz.fst = z} :=
          ⟨R.rot b.1, (R.fst_rot b.1).trans b.2⟩
        have hstep_sc : R'.facePerm.SameCycle (linkDart c) (linkDart b) := by
          have hs := hsame_rot_inv c
          have hinv : ∀ h, (⟨R.rot⁻¹ c.1, h⟩ : {dz : G.Dart // dz.fst = z}) = b :=
            fun _ ↦ Subtype.ext (by simp [c])
          rw [hinv] at hs
          exact hs
        refine ⟨c, ?_, hb2.trans hstep_sc.symm⟩
        change R.rot b.1 = (R.rot ^ ((n : ℤ) + 1)) a.1
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hb1]
      | pred n ih =>
        intro a
        obtain ⟨b, hb1, hb2⟩ := ih a
        let c : {dz : G.Dart // dz.fst = z} :=
          ⟨R.rot⁻¹ b.1, by
            have := R.fst_rot (R.rot⁻¹ b.1)
            rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply] at this
            exact this.symm.trans b.2⟩
        refine ⟨c, ?_, hb2.trans (hsame_rot_inv b)⟩
        change R.rot⁻¹ b.1 = (R.rot ^ (-(n : ℤ) - 1)) a.1
        rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, hb1]
    obtain ⟨b, hb1, hb2⟩ := hpow k dz₁
    have hbeq : b = dz₂ := Subtype.ext (hb1.trans hk)
    exact hbeq ▸ hb2
  -- Pick any neighbor `w₀` of `z` (exists by 2-connectivity) to define `d₀`
  obtain ⟨w₀, _, hzw₀⟩ := h2.exists_adj_ne z z
  let dz₀ : {dz : G.Dart // dz.fst = z} := ⟨⟨(z, w₀), hzw₀⟩, rfl⟩
  let d₀ : G'.Dart := linkDart dz₀
  obtain ⟨hnd₀, hlen₀⟩ := hP'.faceWalk_nodup_of_twoConnected h2' d₀
  refine ⟨R', d₀, hP', hnd₀, hlen₀, fun v hzv ↦ ?_⟩
  let dzv : {dz : G.Dart // dz.fst = z} := ⟨⟨(z, v.1), hzv⟩, rfl⟩
  have hsc := hall_same dz₀ dzv
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have hfin₀ : R'.HasFiniteFace d₀ := R'.hasFiniteFace_of_finite d₀
  let r := k % R'.faceLen d₀
  have hr : r < (R'.faceWalk d₀).length := by
    rw [R'.length_faceWalk]; exact Nat.mod_lt k (R'.faceLen_pos hfin₀)
  have hv_eq : (R'.faceWalk d₀)[r]'hr = v := by
    rw [R'.getElem_faceWalk, R'.pow_facePerm_mod_faceLen hfin₀, hk]
    apply Subtype.ext
    change (R.facePerm dzv.1).fst = v.1
    rw [R.fst_facePerm]
  exact hv_eq ▸ List.getElem_mem hr

end LinkCycle

end SimpleGraph
