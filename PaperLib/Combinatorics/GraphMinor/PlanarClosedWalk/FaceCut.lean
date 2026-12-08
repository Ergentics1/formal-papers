module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.DunwoodyTree

/-!
# Face-Cut Contiguity in 3-Connected Locally Planar Maps

This module proves that in a 3-connected, locally finite graph `G` equipped with a locally planar
rotation scheme `R`, no tight edge cut `A` can alternate four times along a finite facial cycle
`R.faceWalk d₀` (`face_cut_no_alternating_four`). Consequently, every finite face crossed by a
tight cut `A` has at most one exit dart (`face_cut_unique_exit`) and a unique re-entry dart
(`face_cut_existsUnique_reentry`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Face-Cut Contiguity -/

section FaceCutContiguity

variable {V : Type*}

/-- Lift a finite face `R.faceWalk d₀` into a local planar approximation
`(componentContract G B, RB)`. -/
lemma lift_faceWalk_to_componentContract {G : SimpleGraph V} {R : G.RotationScheme}
    {S B : Set V} (hSB : ∀ v ∈ S, v ∈ B ∧ ∀ w : V, G.Adj v w → w ∈ B)
    {RB : (componentContract G B).RotationScheme}
    (hagree : ∀ (d : G.Dart) (hv : d.fst ∈ S),
      let hvB : d.fst ∈ B := (hSB d.fst hv).1
      let hwB : d.snd ∈ B := (hSB d.fst hv).2 d.snd d.adj
      let hrB : (R.rot d).snd ∈ B :=
        (hSB d.fst hv).2 (R.rot d).snd ((R.fst_rot d) ▸ (R.rot d).adj)
      let dB : (componentContract G B).Dart :=
        ⟨(.inl ⟨d.fst, hvB⟩, .inl ⟨d.snd, hwB⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩
      (RB.rot dB).fst = .inl ⟨d.fst, hvB⟩ ∧ (RB.rot dB).snd = .inl ⟨(R.rot d).snd, hrB⟩)
    [Finite (CompContractV G B)]
    {d₀ : G.Dart} (hfin : R.HasFiniteFace d₀) (hFsub : ∀ v ∈ R.faceWalk d₀, v ∈ S) :
    let hd₀ : d₀.fst ∈ S := hFsub d₀.fst (by
      rw [← R.head_faceWalk hfin]; exact List.head_mem (R.faceWalk_ne_nil hfin))
    let d₀B : (componentContract G B).Dart :=
      ⟨(.inl ⟨d₀.fst, (hSB d₀.fst hd₀).1⟩,
        .inl ⟨d₀.snd, (hSB d₀.fst hd₀).2 d₀.snd d₀.adj⟩),
        (componentContract_adj_inl_inl _ _).mpr d₀.adj⟩
    RB.faceLen d₀B = R.faceLen d₀ ∧
    (RB.faceWalk d₀B).length = (R.faceWalk d₀).length ∧
    (∀ k : ℕ, (RB.facePerm ^ k) d₀B =
      ⟨(.inl ⟨((R.facePerm ^ k) d₀).fst,
          (hSB _ (hFsub _ (by
            have hlt : k % R.faceLen d₀ < (R.faceWalk d₀).length := by
              rw [R.length_faceWalk]; exact Nat.mod_lt _ (R.faceLen_pos hfin)
            rw [← R.pow_facePerm_mod_faceLen hfin k, ← R.getElem_faceWalk d₀ hlt]
            exact List.getElem_mem hlt))).1⟩,
        .inl ⟨((R.facePerm ^ k) d₀).snd,
          (hSB _ (hFsub _ (by
            have hlt : k % R.faceLen d₀ < (R.faceWalk d₀).length := by
              rw [R.length_faceWalk]; exact Nat.mod_lt _ (R.faceLen_pos hfin)
            rw [← R.pow_facePerm_mod_faceLen hfin k, ← R.getElem_faceWalk d₀ hlt]
            exact List.getElem_mem hlt))).2 _ ((R.facePerm ^ k) d₀).adj⟩),
        (componentContract_adj_inl_inl _ _).mpr ((R.facePerm ^ k) d₀).adj⟩) ∧
    (∀ (k : ℕ) (hk : k < (R.faceWalk d₀).length) (hkB : k < (RB.faceWalk d₀B).length),
      (RB.faceWalk d₀B)[k]'hkB =
        .inl ⟨(R.faceWalk d₀)[k]'hk, (hSB _ (hFsub _ (List.getElem_mem hk))).1⟩) := by
  intro hd₀ d₀B
  have hverts : ∀ k : ℕ, ((R.facePerm ^ k) d₀).fst ∈ S := fun k ↦ by
    have hlt : k % R.faceLen d₀ < (R.faceWalk d₀).length := by
      rw [R.length_faceWalk]; exact Nat.mod_lt _ (R.faceLen_pos hfin)
    rw [← R.pow_facePerm_mod_faceLen hfin k, ← R.getElem_faceWalk d₀ hlt]
    exact hFsub _ (List.getElem_mem hlt)
  have hpow : ∀ k : ℕ, (RB.facePerm ^ k) d₀B =
      ⟨(.inl ⟨((R.facePerm ^ k) d₀).fst, (hSB _ (hverts k)).1⟩,
        .inl ⟨((R.facePerm ^ k) d₀).snd,
          (hSB _ (hverts k)).2 _ ((R.facePerm ^ k) d₀).adj⟩),
        (componentContract_adj_inl_inl _ _).mpr ((R.facePerm ^ k) d₀).adj⟩ := fun k ↦
    IsLocalPlanarScheme.facePerm_pow_agree hSB hagree d₀ k hd₀ (fun j _ ↦ hverts j)
  have hlen_eq : RB.faceLen d₀B = R.faceLen d₀ := by
    have hfinB := RB.hasFiniteFace_of_finite d₀B
    apply le_antisymm
    · have h1 : (RB.facePerm ^ R.faceLen d₀) d₀B = d₀B := by
        rw [hpow]; apply Dart.ext; apply Prod.ext
        · exact congrArg Sum.inl (Subtype.ext
            (congrArg (fun z : G.Dart ↦ z.fst) (R.pow_faceLen_facePerm hfin)))
        · exact congrArg Sum.inl (Subtype.ext
            (congrArg (fun z : G.Dart ↦ z.snd) (R.pow_faceLen_facePerm hfin)))
      by_contra hlt; push Not at hlt
      exact RB.pow_ne_self_of_lt_faceLen hfinB (R.faceLen_pos hfin) hlt h1
    · have h1 : (R.facePerm ^ RB.faceLen d₀B) d₀ = d₀ := by
        have hB1 := RB.pow_faceLen_facePerm hfinB
        rw [hpow] at hB1
        apply Dart.ext; apply Prod.ext
        · exact congrArg Subtype.val
            (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.fst) hB1))
        · exact congrArg Subtype.val
            (Sum.inl.inj (congrArg (fun z : (componentContract G B).Dart ↦ z.snd) hB1))
      by_contra hlt; push Not at hlt
      exact R.pow_ne_self_of_lt_faceLen hfin (RB.faceLen_pos hfinB) hlt h1
  refine ⟨hlen_eq, by rw [RB.length_faceWalk, R.length_faceWalk, hlen_eq], hpow, ?_⟩
  intro k hk hkB
  rw [RB.getElem_faceWalk d₀B hkB, hpow k]
  exact congrArg Sum.inl (Subtype.ext (R.getElem_faceWalk d₀ hk).symm)

/-- Given a walk from `J₁` to `J₂` (two disjoint subsets of a cycle `L`) that meets `L` only
within `J₁ ∪ J₂`, extract a simple subpath from some `a' ∈ J₁` to some `b' ∈ J₂` whose internal
vertices all lie outside `L`. -/
private lemma extract_arc_jump_path {W : Type*} {H : SimpleGraph W}
    {L : List W} {J₁ J₂ : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ J₁) (hb : b ∈ J₂)
    (hmeet : ∀ x ∈ p.support, x ∈ L → x ∈ J₁ ∨ x ∈ J₂) :
    ∃ (a' b' : W), a' ∈ J₁ ∧ b' ∈ J₂ ∧
      ∃ (q : H.Walk a' b'), q.IsPath ∧
        (∀ x ∈ q.support, x ∈ p.support) ∧
        (∀ x ∈ q.support.tail.dropLast, x ∉ L) := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing a b p with
  | _ n ih =>
    let q := p.toPath
    have hq_path : q.1.IsPath := q.2
    have hq_sub : ∀ x ∈ q.1.support, x ∈ p.support := fun x hx ↦
      Walk.support_toPath_subset_support p hx
    have hq_le : q.1.length ≤ n := hlen ▸ Walk.length_bypass_le_length p
    by_cases hhit : ∃ x ∈ q.1.support.tail.dropLast, x ∈ L
    · obtain ⟨x, hxint, hxL⟩ := hhit
      have hxsupp : x ∈ q.1.support :=
        List.mem_of_mem_tail (List.mem_of_mem_dropLast hxint)
      have hne_a : x ≠ a := (ne_endpoints_of_mem_path_int hq_path hxint).1
      have hne_b : x ≠ b := (ne_endpoints_of_mem_path_int hq_path hxint).2
      let q₁ := q.1.takeUntil x hxsupp
      let q₂ := q.1.dropUntil x hxsupp
      have hsum : q₁.length + q₂.length = q.1.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hpos1 : 0 < q₁.length := by
        cases hq1 : q₁ with
        | nil => exact (hne_a rfl).elim
        | cons _ _ => exact Nat.succ_pos _
      have hpos2 : 0 < q₂.length := by
        cases hq2 : q₂ with
        | nil => exact (hne_b rfl).elim
        | cons _ _ => exact Nat.succ_pos _
      rcases hmeet x (hq_sub x hxsupp) hxL with hxJ1 | hxJ2
      · have hlt2 : q₂.length < n := by omega
        obtain ⟨a', b', ha', hb', r, hr_path, hr_sub, hr_int⟩ :=
          ih q₂.length hlt2 q₂ hxJ1 hb
            (fun y hy hyL ↦
              hmeet y (hq_sub y (Walk.support_dropUntil_subset_support q.1 hxsupp hy)) hyL)
            rfl
        exact ⟨a', b', ha', hb', r, hr_path,
          fun y hy ↦ hq_sub y (Walk.support_dropUntil_subset_support q.1 hxsupp (hr_sub y hy)),
          hr_int⟩
      · have hlt1 : q₁.length < n := by omega
        obtain ⟨a', b', ha', hb', r, hr_path, hr_sub, hr_int⟩ :=
          ih q₁.length hlt1 q₁ ha hxJ2
            (fun y hy hyL ↦
              hmeet y (hq_sub y (Walk.support_takeUntil_subset_support q.1 hxsupp hy)) hyL)
            rfl
        exact ⟨a', b', ha', hb', r, hr_path,
          fun y hy ↦ hq_sub y (Walk.support_takeUntil_subset_support q.1 hxsupp (hr_sub y hy)),
          hr_int⟩
    · push Not at hhit
      exact ⟨a, b, ha, hb, q.1, hq_path, hq_sub, hhit⟩

/-- Helper: in a finite 3-connected planar map `(H, R)`, no two vertex-disjoint off-face paths can
connect an alternating quadruple `F[a₁], F[a₂], F[a₃], F[a₄]` on a facial cycle
`F = R.faceWalk d`. -/
private lemma not_crossing_off_face_paths {W : Type*} [Finite W] {H : SimpleGraph W}
    {R : H.RotationScheme} (hP : R.IsPlanarMap) (h3 : H.IsVertexConnected 3) (d₀ : H.Dart)
    {a₁ a₂ a₃ a₄ : ℕ} (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (ha34 : a₃ < a₄)
    (ha4 : a₄ < (R.faceWalk d₀).length)
    (P : H.Walk ((R.faceWalk d₀)[a₁]'(by omega)) ((R.faceWalk d₀)[a₃]'(by omega)))
    (hP_path : P.IsPath) (hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ R.faceWalk d₀)
    (Q : H.Walk ((R.faceWalk d₀)[a₂]'(by omega)) ((R.faceWalk d₀)[a₄]'ha4))
    (hQ_path : Q.IsPath) (hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ R.faceWalk d₀)
    (hdisj : ∀ x ∈ P.support, x ∉ Q.support) : False := by
  let F := R.faceWalk d₀
  have hFlen : F.length = (R.faceWalk d₀).length := rfl
  have h2 : H.IsVertexConnected 2 := h3.two_of_three
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  have hcl : H.IsClosedSeqWalk F := R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  have hoff_edges : ∀ {i j : ℕ} (hi : i < F.length) (hj : j < F.length)
      (hnonadj : (i + 1) % F.length ≠ j ∧ (j + 1) % F.length ≠ i)
      (hne : i ≠ j) (w : H.Walk (F[i]'hi) (F[j]'hj))
      (_ : ∀ x ∈ w.support.tail.dropLast, x ∉ F),
      w.darts ≠ [] ∧ ∀ e ∈ w.edges, e ∉ cycleEdgeSet F := by
    intro i j hi hj hnonadj hne w hw_int
    have hne_v : F[i]'hi ≠ F[j]'hj := fun h ↦ hne (hnd.getElem_inj_iff.mp h)
    have hlen_ge : ∀ {u v : W} (p : H.Walk u v), u = F[i]'hi → v = F[j]'hj →
        p.darts ≠ [] ∧ 2 ≤ p.length := by
      intro u v p hu hv
      cases p with
      | nil => exact (hne_v (hu.symm.trans hv)).elim
      | @cons _ b _ hadj rest =>
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        cases rest with
        | nil =>
          exfalso
          rw [hu, hv] at hadj
          have hmem := hP.faceWalk_no_chord_of_threeConnected h3 d₀
            (List.getElem_mem hi) (List.getElem_mem hj) hadj
          rcases (mem_cycleEdgeSet_getElem_iff hnd hlen hi hj).mp hmem with h | h
          · exact hnonadj.1 h
          · exact hnonadj.2 h
        | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨hne_d, hlen2⟩ := hlen_ge w rfl rfl
    refine ⟨hne_d, fun e he hmem ↦ ?_⟩
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le w he hlen2
    induction e using Sym2.ind with
    | _ u v =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hw_int _ hxint hboth.1
      · exact hw_int _ hxint hboth.2
  have hP_nonadj : (a₁ + 1) % F.length ≠ a₃ ∧ (a₃ + 1) % F.length ≠ a₁ := by
    have h1 : (a₁ + 1) % F.length = a₁ + 1 := Nat.mod_eq_of_lt (by omega)
    have h2' : (a₃ + 1) % F.length = a₃ + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hQ_nonadj : (a₂ + 1) % F.length ≠ a₄ ∧ (a₄ + 1) % F.length ≠ a₂ := by
    have h1 : (a₂ + 1) % F.length = a₂ + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases h : a₄ + 1 = F.length
    · have h2' : (a₄ + 1) % F.length = 0 := by rw [h, Nat.mod_self]
      omega
    · have h2' : (a₄ + 1) % F.length = a₄ + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  obtain ⟨hP_ne, hP_edges⟩ :=
    hoff_edges (by omega) (by omega) hP_nonadj (by omega) P hP_int
  obtain ⟨hQ_ne, hQ_edges⟩ :=
    hoff_edges (by omega) ha4 hQ_nonadj (by omega) Q hQ_int
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hcl hnd hlen
  have hP_col : χ (P.darts.head hP_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst P hP_ne]; exact List.getElem_mem (by omega))
      (hP_edges _ (walk_head_darts_edge_mem P hP_ne))
  have hQ_col : χ (Q.darts.head hQ_ne) = false :=
    hχ.eq_false_of_faceWalk hnd hlen
      (by rw [walk_head_darts_fst Q hQ_ne]; exact List.getElem_mem (by omega))
      (hQ_edges _ (walk_head_darts_edge_mem Q hQ_ne))
  exact hP.not_same_side_crossing_paths hcl hnd hlen hχ ha12 ha23 ha34 ha4
    P hP_path hP_ne hP_edges hP_int Q hQ_path hQ_ne hQ_edges hQ_int
    (fun x hx ↦ hdisj x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)))
    (hP_col.trans hQ_col.symm)

/-- **No Alternating Quadruple on a Finite Face**: in a 3-connected, locally finite graph with a
locally planar rotation scheme `R`, a tight cut `A` cannot alternate four times along a finite
facial cycle `R.faceWalk d₀`. -/
theorem face_cut_no_alternating_four {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {A : Set V} (hA : G.IsTightCut A) {d₀ : G.Dart} (hfin : R.HasFiniteFace d₀)
    {i₁ i₂ i₃ i₄ : ℕ} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hi34 : i₃ < i₄)
    (hi4 : i₄ < (R.faceWalk d₀).length)
    (h1 : (R.faceWalk d₀)[i₁]'(by omega) ∈ A)
    (h2 : (R.faceWalk d₀)[i₂]'(by omega) ∉ A)
    (h3' : (R.faceWalk d₀)[i₃]'(by omega) ∈ A)
    (h4 : (R.faceWalk d₀)[i₄]'hi4 ∉ A) : False := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  let F := R.faceWalk d₀
  have hF_len : F.length = (R.faceWalk d₀).length := rfl
  obtain ⟨wA⟩ := hA.2.2.2.1.preconnected ⟨F[i₁]'(by omega), h1⟩ ⟨F[i₃]'(by omega), h3'⟩
  obtain ⟨wAc⟩ := hA.2.2.2.2.preconnected ⟨F[i₂]'(by omega), h2⟩ ⟨F[i₄]'hi4, h4⟩
  let P : G.Walk (F[i₁]'(by omega)) (F[i₃]'(by omega)) :=
    wA.map { toFun := Subtype.val, map_rel' := id }
  let Q : G.Walk (F[i₂]'(by omega)) (F[i₄]'hi4) :=
    wAc.map { toFun := Subtype.val, map_rel' := id }
  have hP_in_A : ∀ x ∈ P.support, x ∈ A := by
    intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  have hQ_in_Ac : ∀ x ∈ Q.support, x ∉ A := by
    intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  let S : Set V := {v | v ∈ F} ∪ {v | v ∈ P.support} ∪ {v | v ∈ Q.support}
  have hSfin : S.Finite :=
    ((List.finite_toSet F).union (List.finite_toSet P.support)).union (List.finite_toSet Q.support)
  obtain ⟨B, hBsub, hBfin, hB4, hB2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G hSfin)
  have hSB := closedNbhd_spec hBsub
  have hBne : B.Nonempty := ⟨F[i₁]'(by omega),
    (hSB _ (Or.inl (Or.inl (List.getElem_mem (by omega))))).1⟩
  have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin hBne
  let H := componentContract G B
  have hH3 : H.IsVertexConnected 3 := isVertexConnected_three_componentContract h3 hB4 hB2
  obtain ⟨RB, hPRB, hagree⟩ := hL S B hSfin hBfin hB4 hB2 hSB
  have hFsub : ∀ v ∈ R.faceWalk d₀, v ∈ S := fun v hv ↦ Or.inl (Or.inl hv)
  have hd₀ : d₀.fst ∈ S := hFsub d₀.fst (by
    rw [← R.head_faceWalk hfin]; exact List.head_mem (R.faceWalk_ne_nil hfin))
  let d₀B : H.Dart :=
    ⟨(.inl ⟨d₀.fst, (hSB d₀.fst hd₀).1⟩, .inl ⟨d₀.snd, (hSB d₀.fst hd₀).2 d₀.snd d₀.adj⟩),
      (componentContract_adj_inl_inl _ _).mpr d₀.adj⟩
  obtain ⟨_, hlenFB, _, hgetFB⟩ :=
    lift_faceWalk_to_componentContract hSB hagree hfin hFsub
  let FB := RB.faceWalk d₀B
  obtain ⟨hndB, _⟩ := hPRB.faceWalk_nodup_of_twoConnected hH3.two_of_three d₀B
  have hFB_len : FB.length = F.length := hlenFB
  -- Lift `P` and `Q` into `H` via `Sum.inl`.
  let ι : G.induce B →g H :=
    { toFun := fun x ↦ .inl x
      map_rel' := fun hadj ↦ (componentContract_adj_inl_inl _ _).mpr hadj }
  let P_ind : (G.induce B).Walk ⟨F[i₁]'(by omega), (hSB _ (hFsub _ (List.getElem_mem _))).1⟩
      ⟨F[i₃]'(by omega), (hSB _ (hFsub _ (List.getElem_mem _))).1⟩ :=
    P.induce B (fun x hx ↦ (hSB x (Or.inl (Or.inr hx))).1)
  let Q_ind : (G.induce B).Walk ⟨F[i₂]'(by omega), (hSB _ (hFsub _ (List.getElem_mem _))).1⟩
      ⟨F[i₄]'hi4, (hSB _ (hFsub _ (List.getElem_mem _))).1⟩ :=
    Q.induce B (fun x hx ↦ (hSB x (Or.inr hx)).1)
  have hi1B : i₁ < FB.length := by omega
  have hi2B : i₂ < FB.length := by omega
  have hi3B : i₃ < FB.length := by omega
  have hi4B : i₄ < FB.length := by omega
  let P_B : H.Walk (FB[i₁]'hi1B) (FB[i₃]'hi3B) :=
    (P_ind.map ι).copy (hgetFB i₁ (by omega) hi1B).symm (hgetFB i₃ (by omega) hi3B).symm
  let Q_B : H.Walk (FB[i₂]'hi2B) (FB[i₄]'hi4B) :=
    (Q_ind.map ι).copy (hgetFB i₂ (by omega) hi2B).symm (hgetFB i₄ hi4 hi4B).symm
  have hPB_A : ∀ w ∈ P_B.support, ∃ v ∈ A, ∃ hvB : v ∈ B, w = .inl ⟨v, hvB⟩ := by
    intro w hw
    rw [Walk.support_copy, Walk.support_map] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hxP : x.1 ∈ P.support := by
      have : x ∈ P_ind.support := hx
      have hmap := Walk.support_induce P (fun y hy ↦ (hSB y (Or.inl (Or.inr hy))).1)
      have h1 : x.1 ∈ P_ind.support.map Subtype.val := List.mem_map.mpr ⟨x, this, rfl⟩
      have h2 : P_ind.support.map Subtype.val = P.support := by simp [P_ind, hmap]
      exact h2 ▸ h1
    exact ⟨x.1, hP_in_A x.1 hxP, x.2, rfl⟩
  have hQB_Ac : ∀ w ∈ Q_B.support, ∃ v ∉ A, ∃ hvB : v ∈ B, w = .inl ⟨v, hvB⟩ := by
    intro w hw
    rw [Walk.support_copy, Walk.support_map] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hxQ : x.1 ∈ Q.support := by
      have hmap := Walk.support_induce Q (fun y hy ↦ (hSB y (Or.inr hy)).1)
      have h1 : x.1 ∈ Q_ind.support.map Subtype.val := List.mem_map.mpr ⟨x, hx, rfl⟩
      have h2 : Q_ind.support.map Subtype.val = Q.support := by simp [Q_ind, hmap]
      exact h2 ▸ h1
    exact ⟨x.1, hQ_in_Ac x.1 hxQ, x.2, rfl⟩
  -- Extract an off-face subpath `P'` of `P_B` jumping between the two arcs separated by `i₂, i₄`.
  let J₁ : Set (CompContractV G B) :=
    {w | ∃ (k : ℕ) (hk : k < FB.length), (k < i₂ ∨ i₄ < k) ∧ w = FB[k]'hk}
  let J₂ : Set (CompContractV G B) :=
    {w | ∃ (k : ℕ) (hk : k < FB.length), (i₂ < k ∧ k < i₄) ∧ w = FB[k]'hk}
  obtain ⟨u₁, u₃, ⟨j₁, hj1B, hj1_arc, rfl⟩, ⟨j₃, hj3B, hj3_arc, rfl⟩, P', hP'_path, hP'_sub,
      hP'_int⟩ :=
    extract_arc_jump_path (L := FB) (J₁ := J₁) (J₂ := J₂) P_B
      ⟨i₁, hi1B, Or.inl hi12, rfl⟩ ⟨i₃, hi3B, ⟨hi23, hi34⟩, rfl⟩ (fun w hw hwFB ↦ by
        obtain ⟨v, hvA, hvB, rfl⟩ := hPB_A w hw
        obtain ⟨k, hkB, hk_eq⟩ := List.mem_iff_getElem.mp hwFB
        have hkv : F[k]'(by omega) = v := by
          have := hgetFB k (by omega) hkB
          rw [hk_eq] at this
          exact congrArg Subtype.val (Sum.inl.inj this.symm)
        have hkne2 : k ≠ i₂ := fun h ↦ h2 (h ▸ hkv.symm ▸ hvA)
        have hkne4 : k ≠ i₄ := fun h ↦ h4 (h ▸ hkv.symm ▸ hvA)
        by_cases hlt2 : k < i₂
        · exact Or.inl ⟨k, hkB, Or.inl hlt2, hk_eq.symm⟩
        · by_cases hlt4 : k < i₄
          · exact Or.inr ⟨k, hkB, ⟨by omega, hlt4⟩, hk_eq.symm⟩
          · exact Or.inl ⟨k, hkB, Or.inr (by omega), hk_eq.symm⟩)
  have hj1_inA : F[j₁]'(by omega) ∈ A := by
    obtain ⟨v, hvA, _, hv_eq⟩ := hPB_A (FB[j₁]'hj1B) (hP'_sub _ P'.start_mem_support)
    have h1 := hgetFB j₁ (by omega) hj1B
    rw [hv_eq] at h1
    have : v = F[j₁]'(by omega) := congrArg Subtype.val (Sum.inl.inj h1)
    exact this ▸ hvA
  have hj3_inA : F[j₃]'(by omega) ∈ A := by
    obtain ⟨v, hvA, _, hv_eq⟩ := hPB_A (FB[j₃]'hj3B) (hP'_sub _ P'.end_mem_support)
    have h1 := hgetFB j₃ (by omega) hj3B
    rw [hv_eq] at h1
    have : v = F[j₃]'(by omega) := congrArg Subtype.val (Sum.inl.inj h1)
    exact this ▸ hvA
  have hrev_int : ∀ {u v : CompContractV G B} (w : H.Walk u v),
      (∀ x ∈ w.support.tail.dropLast, x ∉ FB) →
      ∀ x ∈ w.reverse.support.tail.dropLast, x ∉ FB := fun w hw x hx ↦ by
    rw [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast,
      List.mem_reverse] at hx
    exact hw x hx
  have hdisj_PQ : ∀ x ∈ P'.support, x ∉ Q_B.support := fun x hxP hxQ ↦ by
    obtain ⟨v₁, hv₁A, _, rfl⟩ := hPB_A x (hP'_sub x hxP)
    obtain ⟨v₂, hv₂Ac, _, hveq⟩ := hQB_Ac _ hxQ
    have hv12 : v₁ = v₂ := congrArg Subtype.val (Sum.inl.inj hveq)
    exact hv₂Ac (hv12 ▸ hv₁A)
  -- Split on whether `j₁ < i₂` or `i₄ < j₁`, extract `Q'` from `Q_B`, and apply non-crossing.
  rcases hj1_arc with hj1_lt | hj1_gt
  · let K₁ : Set (CompContractV G B) :=
      {w | ∃ (k : ℕ) (hk : k < FB.length), (j₁ < k ∧ k < j₃) ∧ w = FB[k]'hk}
    let K₂ : Set (CompContractV G B) :=
      {w | ∃ (k : ℕ) (hk : k < FB.length), (k < j₁ ∨ j₃ < k) ∧ w = FB[k]'hk}
    obtain ⟨w₂, w₄, ⟨j₂, hj2B, hj2_arc, rfl⟩, ⟨j₄, hj4B, hj4_arc, rfl⟩, Q', hQ'_path, hQ'_sub,
        hQ'_int⟩ :=
      extract_arc_jump_path (L := FB) (J₁ := K₁) (J₂ := K₂) Q_B
        ⟨i₂, hi2B, ⟨hj1_lt, hj3_arc.1⟩, rfl⟩ ⟨i₄, hi4B, Or.inr hj3_arc.2, rfl⟩ (fun w hw hwFB ↦ by
          obtain ⟨v, hvAc, _, rfl⟩ := hQB_Ac w hw
          obtain ⟨k, hkB, hk_eq⟩ := List.mem_iff_getElem.mp hwFB
          have hkv : F[k]'(by omega) = v := by
            have := hgetFB k (by omega) hkB
            rw [hk_eq] at this
            exact congrArg Subtype.val (Sum.inl.inj this.symm)
          have hkne1 : k ≠ j₁ := fun h ↦ hvAc (hkv ▸ h ▸ hj1_inA)
          have hkne3 : k ≠ j₃ := fun h ↦ hvAc (hkv ▸ h ▸ hj3_inA)
          by_cases hlt1 : k < j₁
          · exact Or.inr ⟨k, hkB, Or.inl hlt1, hk_eq.symm⟩
          · by_cases hlt3 : k < j₃
            · exact Or.inl ⟨k, hkB, ⟨by omega, hlt3⟩, hk_eq.symm⟩
            · exact Or.inr ⟨k, hkB, Or.inr (by omega), hk_eq.symm⟩)
    rcases hj4_arc with hj4_lt | hj4_gt
    · exact not_crossing_off_face_paths hPRB hH3 d₀B hj4_lt hj2_arc.1 hj2_arc.2 hj3B
        Q'.reverse hQ'_path.reverse (hrev_int Q' hQ'_int) P' hP'_path hP'_int
        (fun x hxQ hxP ↦ hdisj_PQ x hxP
          (hQ'_sub x (by rwa [Walk.support_reverse, List.mem_reverse] at hxQ)))
    · exact not_crossing_off_face_paths hPRB hH3 d₀B hj2_arc.1 hj2_arc.2 hj4_gt hj4B
        P' hP'_path hP'_int Q' hQ'_path hQ'_int
        (fun x hxP hxQ ↦ hdisj_PQ x hxP (hQ'_sub x hxQ))
  · let K₁ : Set (CompContractV G B) :=
      {w | ∃ (k : ℕ) (hk : k < FB.length), (k < j₃ ∨ j₁ < k) ∧ w = FB[k]'hk}
    let K₂ : Set (CompContractV G B) :=
      {w | ∃ (k : ℕ) (hk : k < FB.length), (j₃ < k ∧ k < j₁) ∧ w = FB[k]'hk}
    obtain ⟨w₂, w₄, ⟨j₂, hj2B, hj2_arc, rfl⟩, ⟨j₄, hj4B, hj4_arc, rfl⟩, Q', hQ'_path, hQ'_sub,
        hQ'_int⟩ :=
      extract_arc_jump_path (L := FB) (J₁ := K₁) (J₂ := K₂) Q_B
        ⟨i₂, hi2B, Or.inl hj3_arc.1, rfl⟩ ⟨i₄, hi4B, ⟨hj3_arc.2, hj1_gt⟩, rfl⟩ (fun w hw hwFB ↦ by
          obtain ⟨v, hvAc, _, rfl⟩ := hQB_Ac w hw
          obtain ⟨k, hkB, hk_eq⟩ := List.mem_iff_getElem.mp hwFB
          have hkv : F[k]'(by omega) = v := by
            have := hgetFB k (by omega) hkB
            rw [hk_eq] at this
            exact congrArg Subtype.val (Sum.inl.inj this.symm)
          have hkne1 : k ≠ j₁ := fun h ↦ hvAc (hkv ▸ h ▸ hj1_inA)
          have hkne3 : k ≠ j₃ := fun h ↦ hvAc (hkv ▸ h ▸ hj3_inA)
          by_cases hlt3 : k < j₃
          · exact Or.inl ⟨k, hkB, Or.inl hlt3, hk_eq.symm⟩
          · by_cases hlt1 : k < j₁
            · exact Or.inr ⟨k, hkB, ⟨by omega, hlt1⟩, hk_eq.symm⟩
            · exact Or.inl ⟨k, hkB, Or.inr (by omega), hk_eq.symm⟩)
    rcases hj2_arc with hj2_lt | hj2_gt
    · exact not_crossing_off_face_paths hPRB hH3 d₀B hj2_lt hj4_arc.1 hj4_arc.2 hj1B
        Q' hQ'_path hQ'_int P'.reverse hP'_path.reverse (hrev_int P' hP'_int)
        (fun x hxQ hxP ↦ hdisj_PQ x
          (by rwa [Walk.support_reverse, List.mem_reverse] at hxP) (hQ'_sub x hxQ))
    · exact not_crossing_off_face_paths hPRB hH3 d₀B hj4_arc.1 hj4_arc.2 hj2_gt hj2B
        P'.reverse hP'_path.reverse (hrev_int P' hP'_int)
        Q'.reverse hQ'_path.reverse (hrev_int Q' hQ'_int)
        (fun x hxP hxQ ↦ hdisj_PQ x
          (by rwa [Walk.support_reverse, List.mem_reverse] at hxP)
          (hQ'_sub x (by rwa [Walk.support_reverse, List.mem_reverse] at hxQ)))

/-- **Uniqueness of Face Crossings**: along any finite face `R.faceWalk d₀`, a tight cut `A` has
at most one dart leaving `A` (`fst ∈ A ∧ snd ∉ A`) and at most one dart entering `A`. -/
theorem face_cut_unique_exit {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {A : Set V} (hA : G.IsTightCut A) {d₀ : G.Dart} (hfin : R.HasFiniteFace d₀)
    {k₁ k₂ : ℕ} (hk1 : k₁ < R.faceLen d₀) (hk2 : k₂ < R.faceLen d₀)
    (h1 : ((R.facePerm ^ k₁) d₀).fst ∈ A ∧ ((R.facePerm ^ k₁) d₀).snd ∉ A)
    (h2 : ((R.facePerm ^ k₂) d₀).fst ∈ A ∧ ((R.facePerm ^ k₂) d₀).snd ∉ A) :
    k₁ = k₂ := by
  let n := R.faceLen d₀
  have hlen : (R.faceWalk d₀).length = n := R.length_faceWalk d₀
  have hget_fst : ∀ {k : ℕ} (hk : k < n),
      (R.faceWalk d₀)[k]'(by omega) = ((R.facePerm ^ k) d₀).fst := fun hk ↦
    R.getElem_faceWalk d₀ (by omega)
  have hget_snd : ∀ {k : ℕ} (hk : k < n),
      (R.faceWalk d₀)[(k + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) =
        ((R.facePerm ^ k) d₀).snd := fun {k} hk ↦ by
    rw [R.getElem_faceWalk d₀ (by rw [hlen]; exact Nat.mod_lt _ (by omega)),
      R.pow_facePerm_mod_faceLen hfin (k + 1), pow_succ', Equiv.Perm.mul_apply, R.fst_facePerm]
  suffices hlt_absurd : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a < b →
      ((R.facePerm ^ a) d₀).fst ∈ A → ((R.facePerm ^ a) d₀).snd ∉ A →
      ((R.facePerm ^ b) d₀).fst ∈ A → ((R.facePerm ^ b) d₀).snd ∉ A → False by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact (hlt_absurd hk1 hk2 hlt h1.1 h1.2 h2.1 h2.2).elim
    · exact heq
    · exact (hlt_absurd hk2 hk1 hgt h2.1 h2.2 h1.1 h1.2).elim
  intro a b ha hb hab ha1 ha2 hb1 hb2
  have ha1' : (R.faceWalk d₀)[a]'(by omega) ∈ A := by rwa [hget_fst ha]
  have ha2' : (R.faceWalk d₀)[a + 1]'(by omega) ∉ A := by
    have hmod : (a + 1) % n = a + 1 := Nat.mod_eq_of_lt (by omega)
    have := hget_snd ha
    simp only [hmod] at this
    rwa [this]
  have hb1' : (R.faceWalk d₀)[b]'(by omega) ∈ A := by rwa [hget_fst hb]
  have ha1_lt_b : a + 1 < b := by
    by_contra hge
    have heq : a + 1 = b := by omega
    subst heq; exact ha2' hb1'
  by_cases hb1_lt : b + 1 < n
  · have hb2' : (R.faceWalk d₀)[b + 1]'(by omega) ∉ A := by
      have hmod : (b + 1) % n = b + 1 := Nat.mod_eq_of_lt hb1_lt
      have := hget_snd hb
      simp only [hmod] at this
      rwa [this]
    exact face_cut_no_alternating_four h3 hL hA hfin (Nat.lt_succ_self a) ha1_lt_b
      (Nat.lt_succ_self b) (by omega) ha1' ha2' hb1' hb2'
  · have hb_eq : b + 1 = n := by omega
    have h0_notA : (R.faceWalk d₀)[0]'(by omega) ∉ A := by
      have hmod : (b + 1) % n = 0 := by rw [hb_eq, Nat.mod_self]
      have := hget_snd hb
      simp only [hmod] at this
      rwa [this]
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0; exact h0_notA ha1'
    exact face_cut_no_alternating_four h3 hL hA.compl hfin ha_pos (Nat.lt_succ_self a) ha1_lt_b
      (by omega) h0_notA (by simp only [Set.mem_compl_iff, not_not]; exact ha1') ha2'
      (by simp only [Set.mem_compl_iff, not_not]; exact hb1')

/-- **Existence and Uniqueness of Opposite Face Crossing**: if a dart `d` crosses out of a tight
cut `A` (`d.fst ∈ A ∧ d.snd ∉ A`) on a finite face `R.faceWalk d`, then there is a unique index
`k < R.faceLen d` where the face re-enters `A`. -/
theorem face_cut_existsUnique_reentry {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {A : Set V} (hA : G.IsTightCut A) {d : G.Dart} (hfin : R.HasFiniteFace d)
    (hd : d.fst ∈ A ∧ d.snd ∉ A) :
    ∃! k : ℕ, k < R.faceLen d ∧
      ((R.facePerm ^ k) d).fst ∉ A ∧ ((R.facePerm ^ k) d).snd ∈ A := by
  classical
  let n := R.faceLen d
  have hnpos : 0 < n := R.faceLen_pos hfin
  have hP_ex : ∃ j : ℕ, 1 ≤ j ∧ ((R.facePerm ^ j) d).fst ∈ A :=
    ⟨n, hnpos, by rw [R.pow_faceLen_facePerm hfin]; exact hd.1⟩
  let j₀ := Nat.find hP_ex
  have hj₀ : 1 ≤ j₀ ∧ ((R.facePerm ^ j₀) d).fst ∈ A := Nat.find_spec hP_ex
  have hj₀_le : j₀ ≤ n :=
    Nat.find_min' hP_ex ⟨hnpos, by rw [R.pow_faceLen_facePerm hfin]; exact hd.1⟩
  have hj₀_ne1 : j₀ ≠ 1 := by
    intro h1
    have hmem := hj₀.2
    rw [h1, pow_one, R.fst_facePerm] at hmem
    exact hd.2 hmem
  have hj₀_ge2 : 2 ≤ j₀ := by omega
  let k₀ := j₀ - 1
  have hk₀_lt : k₀ < n := by omega
  have hk₀_fst : ((R.facePerm ^ k₀) d).fst ∉ A := by
    intro hmem
    exact Nat.find_min hP_ex (show k₀ < j₀ by omega) ⟨by omega, hmem⟩
  have hk₀_snd : ((R.facePerm ^ k₀) d).snd ∈ A := by
    have hstep : ((R.facePerm ^ k₀) d).snd = ((R.facePerm ^ j₀) d).fst := by
      have : j₀ = k₀ + 1 := by omega
      rw [this, pow_succ', Equiv.Perm.mul_apply, R.fst_facePerm]
    rw [hstep]; exact hj₀.2
  refine ⟨k₀, ⟨hk₀_lt, hk₀_fst, hk₀_snd⟩, ?_⟩
  rintro k ⟨hk_lt, hk_fst, hk_snd⟩
  exact face_cut_unique_exit h3 hL hA.compl hfin hk_lt hk₀_lt
    ⟨hk_fst, by simp only [Set.mem_compl_iff, not_not]; exact hk_snd⟩
    ⟨hk₀_fst, by simp only [Set.mem_compl_iff, not_not]; exact hk₀_snd⟩

end FaceCutContiguity


end SimpleGraph
