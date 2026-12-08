/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessTutte

/-!
# Whitney–Thomassen Spherical Embedding of Finite 3-Connected Wagner-Planar Graphs

This module completes the (under standard Lean axioms) Thomassen induction proving that every finite
$3$-vertex-connected Wagner-planar simple graph admits a spherical combinatorial rotation map
(`exists_spherical_rotationMap_of_threeConnected_isWagnerPlanar`):

1. **Rim-Cycle Facial Paths & Minor Models**: around a contracted vertex $z$ of a spherical
   $3$-connected map, deleting $z$ from its incident faces yields internally disjoint simple paths
   whose half-open cyclic arcs assemble $K_5$ (from $3$ common neighbors) or $K_{3,3}$ (from an
   alternating $4$-tuple).
2. **Thomassen Induction** (`exists_spherical_rotationMap_of_threeConnected_isWagnerPlanar`):
   expand $z$ via `expandVertexMap` and restore the at most $2$ extra edges across distinct faces
   via `addFaceEdgeMap`.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

/-! ### Section 4: Rim-Cycle Facial Paths & Minor Models -/

section RimPathsAndMinors

variable {V : Type u}

private lemma cyclicDist_of_le {k : ℕ} {a b : Fin k} (h : a.1 ≤ b.1) :
    cyclicDist k a b = b.1 - a.1 := by
  rw [cyclicDist_def, show b.1 + k - a.1 = (b.1 - a.1) + k by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicDist_of_gt {k : ℕ} {a b : Fin k} (h : b.1 < a.1) :
    cyclicDist k a b = b.1 + k - a.1 := by
  rw [cyclicDist_def]
  exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicDist_zero_left {k : ℕ} (hk : 0 < k) (j : Fin k) :
    cyclicDist k ⟨0, hk⟩ j = j.1 := by
  rw [cyclicDist_of_le (Nat.zero_le _), Nat.sub_zero]

private lemma permCycleDist_iterate_eq {α : Type*} [Finite α] (σ : Equiv.Perm α) (d₀ : α)
    (a b : Fin (Function.minimalPeriod (σ : α → α) d₀)) :
    let k := Function.minimalPeriod (σ : α → α) d₀
    have hsc : σ.SameCycle ((σ^[a.1]) d₀) ((σ^[b.1]) d₀) :=
      (Equiv.Perm.SameCycle.symm ⟨(a.1 : ℤ), rfl⟩).trans ⟨(b.1 : ℤ), rfl⟩
    permCycleDist σ ((σ^[a.1]) d₀) ((σ^[b.1]) d₀) hsc = cyclicDist k a b := by
  intro k hsc
  have hper : d₀ ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts d₀
  have hkpos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hper_k : (σ^[k]) d₀ = d₀ := Function.isPeriodicPt_minimalPeriod (σ : α → α) d₀
  have hhit : (σ^[cyclicDist k a b]) ((σ^[a.1]) d₀) = (σ^[b.1]) d₀ := by
    rw [← Function.iterate_add_apply]
    by_cases hle : a.1 ≤ b.1
    · rw [cyclicDist_of_le hle, show b.1 - a.1 + a.1 = b.1 by omega]
    · rw [cyclicDist_of_gt (by omega), show b.1 + k - a.1 + a.1 = b.1 + k by omega,
        Function.iterate_add_apply, hper_k]
  have hle_cd : permCycleDist σ ((σ^[a.1]) d₀) ((σ^[b.1]) d₀) hsc ≤ cyclicDist k a b :=
    permCycleDist_le σ hsc hhit
  by_contra hne
  set r := permCycleDist σ ((σ^[a.1]) d₀) ((σ^[b.1]) d₀) hsc
  have hrlt : r < cyclicDist k a b := by omega
  have heq : (σ^[r + a.1]) d₀ = (σ^[cyclicDist k a b + a.1]) d₀ := by
    rw [Function.iterate_add_apply, iterate_permCycleDist, Function.iterate_add_apply, hhit]
  have hdiff : Function.IsPeriodicPt (σ : α → α) (cyclicDist k a b - r) d₀ := by
    change (σ^[cyclicDist k a b - r]) d₀ = d₀
    apply σ.injective.iterate (r + a.1)
    rw [← Function.iterate_add_apply,
      show r + a.1 + (cyclicDist k a b - r) = cyclicDist k a b + a.1 by omega]
    exact heq.symm
  have hmin : k ≤ cyclicDist k a b - r := hdiff.minimalPeriod_le (by omega)
  have hlt_k : cyclicDist k a b < k := cyclicDist_lt a b
  omega

private lemma walk_exists_penult {G : SimpleGraph V} {u w : V} (p : G.Walk u w) (hne : u ≠ w) :
    ∃ a ∈ p.support, a ≠ w ∧ G.Adj a w := by
  cases hrev : p.reverse with
  | nil => exact (hne rfl).elim
  | @cons _ a _ hadj q =>
    refine ⟨a, ?_, hadj.ne.symm, hadj.symm⟩
    have ha : a ∈ p.reverse.support := by
      rw [hrev]; exact List.mem_cons_of_mem _ q.start_mem_support
    rwa [Walk.support_reverse, List.mem_reverse] at ha

private lemma not_mem_takeUntil_of_isPath_end [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.IsPath) (hw : w ∈ p.support) (hneq : w ≠ v) :
    v ∉ (p.takeUntil w hw).support := by
  intro hv
  have happ := p.take_spec hw
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← happ, Walk.support_append] at hnodup
  cases hdrop : p.dropUntil w hw with
  | nil => exact hneq rfl
  | @cons _ b _ hadj q =>
    rw [hdrop] at hnodup
    have hv_tail : v ∈ (Walk.cons hadj q).support.tail := by
      simp only [Walk.support_cons, List.tail_cons]
      exact q.end_mem_support
    exact (List.nodup_append.mp hnodup).2.2 v hv v hv_tail rfl

private lemma rim_no_three_common_and_no_alternating [Finite V] {G : SimpleGraph V}
    (hplan : G.IsWagnerPlanar) {x y : V} (hxy : G.Adj x y)
    {H' : SimpleGraph {v : V // v ≠ y}} (hH' : H' = contractEdgeSubtype G x y)
    (h3' : H'.IsVertexConnected 3) {M₁ : RotationMap H'} (hM₁ : M₁.IsSpherical)
    (d₀ : H'.Dart) (hd₀ : d₀.fst = ⟨x, hxy.ne⟩) :
    let k := Function.minimalPeriod (M₁.rot : H'.Dart → H'.Dart) d₀
    let v : Fin k → {v : V // v ≠ y} := fun i ↦ ((M₁.rot^[i.1]) d₀).snd
    (¬ ∃ i₀ i₁ i₂ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧
      (G.Adj x (v i₀).1 ∧ G.Adj y (v i₀).1) ∧
      (G.Adj x (v i₁).1 ∧ G.Adj y (v i₁).1) ∧
      (G.Adj x (v i₂).1 ∧ G.Adj y (v i₂).1)) ∧
    (¬ ∃ i₀ i₁ i₂ i₃ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
      ((G.Adj x (v i₀).1 ∧ G.Adj y (v i₁).1 ∧
          G.Adj x (v i₂).1 ∧ G.Adj y (v i₃).1) ∨
       (G.Adj y (v i₀).1 ∧ G.Adj x (v i₁).1 ∧
          G.Adj y (v i₂).1 ∧ G.Adj x (v i₃).1))) := by
  classical
  let _ : Finite H'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let z : {v : V // v ≠ y} := ⟨x, hxy.ne⟩
  let k := Function.minimalPeriod (M₁.rot : H'.Dart → H'.Dart) d₀
  have hper0 : d₀ ∈ Function.periodicPts (M₁.rot : H'.Dart → H'.Dart) :=
    M₁.rot.injective.mem_periodicPts d₀
  have hkpos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper0
  -- k ≥ 3 because H'.degree z ≥ 3
  have hk3 : 3 ≤ k := by
    cases nonempty_fintype {v : V // v ≠ y}
    have hdeg := h3'.three_le_degree_of_three z
    have hcard_le : (H'.neighborFinset z).card ≤ k := by
      let f : {w // w ∈ H'.neighborFinset z} → Fin k := fun w ↦ by
        let dw : H'.Dart := ⟨(z, w.1), (mem_neighborFinset H' z w.1).mp w.2⟩
        have hsc : M₁.rot.SameCycle d₀ dw := M₁.sameCycle_rot hd₀
        exact ⟨permCycleDist M₁.rot d₀ dw hsc, permCycleDist_lt_minimalPeriod M₁.rot hsc⟩
      have hfinj : Function.Injective f := by
        intro w₁ w₂ heq
        have hv : (f w₁).1 = (f w₂).1 := congrArg Fin.val heq
        let d1 : H'.Dart := ⟨(z, w₁.1), (mem_neighborFinset H' z w₁.1).mp w₁.2⟩
        let d2 : H'.Dart := ⟨(z, w₂.1), (mem_neighborFinset H' z w₂.1).mp w₂.2⟩
        have h1 := iterate_permCycleDist M₁.rot (M₁.sameCycle_rot (d₁ := d₀) (d₂ := d1) hd₀)
        have h2 := iterate_permCycleDist M₁.rot (M₁.sameCycle_rot (d₁ := d₀) (d₂ := d2) hd₀)
        have hd_eq : d1 = d2 := by
          rw [← h1, ← h2]; exact congrArg (fun n ↦ (M₁.rot^[n]) d₀) hv
        exact Subtype.ext (congrArg (fun e : H'.Dart ↦ e.snd) hd_eq)
      have hle := Fintype.card_le_of_injective f hfinj
      rwa [Fintype.card_coe, Fintype.card_fin] at hle
    rw [card_neighborFinset_eq_degree] at hcard_le
    exact le_trans hdeg hcard_le
  let d : Fin k → H'.Dart := fun i ↦ (M₁.rot^[i.1]) d₀
  let v : Fin k → {v : V // v ≠ y} := fun i ↦ (d i).snd
  let next : Fin k → Fin k := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
  have hd_fst : ∀ i, (d i).fst = z := fun i ↦ by
    have hsc : M₁.rot.SameCycle d₀ (d i) := ⟨(i.1 : ℤ), rfl⟩
    exact (M₁.sameCycle_rot_iff.mp hsc).symm.trans hd₀
  have hd_inj : Function.Injective d := by
    intro i j hij
    have heq := permCycleDist_iterate_eq M₁.rot d₀ ⟨0, hkpos⟩ i
    have heq' := permCycleDist_iterate_eq M₁.rot d₀ ⟨0, hkpos⟩ j
    have hdi : permCycleDist M₁.rot d₀ (d i)
        (M₁.sameCycle_rot (hd₀.trans (hd_fst i).symm)) = i.1 := by
      simpa only [d, k, cyclicDist_zero_left hkpos, Function.iterate_zero_apply] using heq
    have hdj : permCycleDist M₁.rot d₀ (d j)
        (M₁.sameCycle_rot (hd₀.trans (hd_fst j).symm)) = j.1 := by
      simpa only [d, k, cyclicDist_zero_left hkpos, Function.iterate_zero_apply] using heq'
    apply Fin.ext
    rw [← hdi, ← hdj]; congr 1
  have hv_inj : Function.Injective v := fun i j hij ↦
    hd_inj (Dart.ext _ _ (Prod.ext ((hd_fst i).trans (hd_fst j).symm) hij))
  have hv_ne_z : ∀ i, v i ≠ z := fun i h ↦
    H'.ne_of_adj (d i).adj ((hd_fst i).trans h.symm)
  have hd_next : ∀ i, d (next i) = M₁.rot (d i) := by
    intro i
    simp only [d, next]
    by_cases h : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt h, Function.iterate_succ_apply']
    · have hk1 : i.1 + 1 = k := by have := i.2; omega
      rw [hk1, Nat.mod_self, Function.iterate_zero_apply,
        ← Function.iterate_succ_apply' (M₁.rot : H'.Dart → H'.Dart) i.1 d₀,
        show i.1.succ = k from hk1]
      exact (Function.isPeriodicPt_minimalPeriod (M₁.rot : H'.Dart → H'.Dart) d₀).symm
  have hnext_inj : Function.Injective next := fun i j hij ↦
    hd_inj (M₁.rot.injective ((hd_next i).symm.trans ((congrArg d hij).trans (hd_next j))))
  have h2' : H'.IsVertexConnected 2 := isVertexConnected_two_of_three h3'
  have hcard3' : 3 ≤ Nat.card {v : V // v ≠ y} := by
    have := h3'.four_le_natCard_of_three; omega
  -- Face f i := M₁.faceOf (d (next i)), and facial path Q i from v i to v (next i)
  let f : Fin k → M₁.Face := fun i ↦ M₁.faceOf (d (next i))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsc : M₁.facePerm.SameCycle (d (next i)) (d (next j)) := M₁.faceOf_eq_iff.mp hij
    exact hnext_inj (hd_inj (hM₁.not_sameCycle_facePerm_of_twoConnected h2'
      ((hd_fst (next i)).trans (hd_fst (next j)).symm) hsc))
  have hface_symm : ∀ i, M₁.facePerm (d i).symm = d (next i) := fun i ↦ by
    rw [RotationMap.facePerm_apply]; exact (hd_next i).symm
  let m : Fin k → ℕ := fun i ↦
    Function.minimalPeriod (M₁.facePerm : H'.Dart → H'.Dart) (d (next i))
  have hcyc : ∀ i, (M₁.faceCycle (d (next i))).IsCycle := fun i ↦
    hM₁.isCycle_faceCycle h2' hcard3' (d (next i))
  have hm3 : ∀ i, 3 ≤ m i := fun i ↦ by
    have h := (hcyc i).three_le_length
    rwa [M₁.faceCycle_length] at h
  have hpen_dart : ∀ i, (M₁.facePerm^[m i - 2]) (M₁.facePerm (d (next i))) = (d i).symm := by
    intro i
    apply M₁.facePerm.injective
    rw [← Function.iterate_succ_apply' (M₁.facePerm : H'.Dart → H'.Dart) (m i - 2),
      ← Function.iterate_succ_apply (M₁.facePerm : H'.Dart → H'.Dart) (m i - 2 + 1),
      show (m i - 2 + 1).succ = m i by have := hm3 i; omega,
      Function.isPeriodicPt_minimalPeriod (M₁.facePerm : H'.Dart → H'.Dart) (d (next i)),
      hface_symm]
  have hstart_fst : ∀ i, (M₁.facePerm (d (next i))).fst = v (next i) :=
    fun i ↦ M₁.fst_facePerm (d (next i))
  have hpen_fst : ∀ i, ((M₁.facePerm^[m i - 2]) (M₁.facePerm (d (next i)))).fst = v i :=
    fun i ↦ congrArg (fun e : H'.Dart ↦ e.fst) (hpen_dart i)
  let Qfwd : ∀ i : Fin k, H'.Walk (v (next i)) (v i) := fun i ↦
    (M₁.faceWalkAux (m i - 2) (M₁.facePerm (d (next i)))).copy (hstart_fst i) (hpen_fst i)
  let Q : ∀ i : Fin k, H'.Walk (v i) (v (next i)) := fun i ↦ (Qfwd i).reverse
  have hwalk_tail : ∀ {a b : {v : V // v ≠ y}} (p : H'.Walk a b),
      p.support.tail = p.darts.map (fun e : H'.Dart ↦ e.snd) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons u w t h q ih =>
      simp only [Walk.support_cons, List.tail_cons, Walk.darts_cons, List.map_cons]
      cases q with
      | nil => rfl
      | cons => simpa [Walk.support_cons, Walk.darts_cons] using ih
  have htail_eq_all : ∀ i, (M₁.faceCycle (d (next i))).support.tail =
      (List.range (m i)).map (fun r ↦ ((M₁.facePerm^[r + 1]) (d (next i))).fst) := by
    intro i
    rw [hwalk_tail, M₁.faceCycle_darts, List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact (M₁.fst_facePerm _).symm
  -- Exact characterization of (Q i).support and IsPath
  have hQ_sup_iff : ∀ i w, w ∈ (Q i).support ↔ w ≠ z ∧ M₁.inFace (f i) w := by
    intro i w
    have hmi := hm3 i
    have hQrev : w ∈ (Q i).support ↔ w ∈ (Qfwd i).support := by
      simp [Q, Walk.support_reverse]
    rw [hQrev]
    dsimp only [Qfwd]
    rw [Walk.support_copy, RotationMap.faceWalkAux_support, List.mem_map]
    simp only [List.mem_range]
    have hnodup : (M₁.faceCycle (d (next i))).support.tail.Nodup :=
      (hcyc i).support_nodup
    have htail_eq := htail_eq_all i
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrf : ((M₁.facePerm^[r]) (M₁.facePerm (d (next i)))).fst =
          ((M₁.facePerm^[r + 1]) (d (next i))).fst := by
        rw [Function.iterate_succ_apply]
      rw [hrf]
      refine ⟨?_, ⟨(M₁.facePerm^[r + 1]) (d (next i)),
        M₁.faceOf_facePerm_iterate (r + 1) (d (next i)), rfl⟩⟩
      intro heq
      -- Both r and m i - 1 appear in List.range (m i) with the same image z!
      have hlast : ((M₁.facePerm^[m i]) (d (next i))).fst = z := by
        rw [Function.isPeriodicPt_minimalPeriod (M₁.facePerm : H'.Dart → H'.Dart) (d (next i))]
        exact hd_fst (next i)
      rw [htail_eq, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
      have hrr : r = m i - 1 := hnodup r (List.mem_range.mpr (by omega))
        (m i - 1) (List.mem_range.mpr (by omega)) (by
          rw [show m i - 1 + 1 = m i by omega, hlast]; exact heq)
      omega
    · rintro ⟨hwz, d', hd', rfl⟩
      have hd'_mem : d' ∈ (M₁.faceCycle (d (next i))).darts :=
        (M₁.mem_faceCycle_darts_iff _ _).mpr (M₁.faceOf_eq_iff.mp hd').symm
      rw [M₁.faceCycle_darts, List.mem_map] at hd'_mem
      obtain ⟨t, ht, htd'⟩ := hd'_mem
      rw [List.mem_range] at ht
      change t < m i at ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hwz (by simpa [← htd'] using hd_fst (next i))
      refine ⟨t - 1, by omega, ?_⟩
      rw [← Function.iterate_succ_apply, show (t - 1).succ = t by omega, htd']
  have hQ_isPath : ∀ i, (Q i).IsPath := by
    intro i
    have hmi := hm3 i
    apply Walk.IsPath.reverse
    rw [Walk.isPath_def]
    have hnodup : (M₁.faceCycle (d (next i))).support.tail.Nodup := (hcyc i).support_nodup
    have htail_eq := htail_eq_all i
    have hQ_eq : (Qfwd i).support =
        (List.range (m i - 1)).map (fun r ↦ ((M₁.facePerm^[r + 1]) (d (next i))).fst) := by
      dsimp only [Qfwd]
      rw [Walk.support_copy, RotationMap.faceWalkAux_support,
        show m i - 2 + 1 = m i - 1 by omega]
      apply List.map_congr_left
      intro r _; rw [Function.iterate_succ_apply]
    rw [htail_eq, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
    rw [hQ_eq, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    exact hnodup a (List.mem_range.mpr (by have := List.mem_range.mp ha; omega))
      b (List.mem_range.mpr (by have := List.mem_range.mp hb; omega)) heq
  -- Which v j lie on Q i? ONLY i and next i!
  have hv_mem_Q : ∀ i j, v j ∈ (Q i).support → j = i ∨ j = next i := by
    intro i j hmem
    obtain ⟨_, hinf⟩ := (hQ_sup_iff i (v j)).mp hmem
    have hinf_z : M₁.inFace (f i) z := ⟨d (next i), rfl, hd_fst (next i)⟩
    have hadj_zj : H'.Adj z (v j) := (hd_fst j) ▸ (d j).adj
    obtain ⟨e, hef, he_edge⟩ := hM₁.face_isInduced_of_threeConnected h3' hinf_z hinf hadj_zj
    have hed : e = d j ∨ e = (d j).symm := by
      have hsym := Sym2.eq_iff.mp he_edge
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Dart.ext _ _ (Prod.ext (h1.trans (hd_fst j).symm) h2)
      · right; exact Dart.ext _ _ (Prod.ext h1 (h2.trans (hd_fst j).symm))
    rcases hed with rfl | rfl
    · right
      have hsc : M₁.facePerm.SameCycle (d j) (d (next i)) := M₁.faceOf_eq_iff.mp hef
      exact hd_inj (hM₁.not_sameCycle_facePerm_of_twoConnected h2'
        ((hd_fst j).trans (hd_fst (next i)).symm) hsc)
    · left
      have hfj : f j = f i := by
        change M₁.faceOf (d (next j)) = f i
        rw [← hface_symm j, M₁.faceOf_facePerm]
        exact hef
      exact hf_inj hfj
  -- Intersection of Q i and Q j for i ≠ j
  have hQ_inter : ∀ {i j : Fin k}, i ≠ j → ∀ w ∈ (Q i).support, w ∈ (Q j).support →
      (j = next i ∧ w = v (next i)) ∨ (i = next j ∧ w = v i) := by
    intro i j hij w hwi hwj
    obtain ⟨hwz, hinfi⟩ := (hQ_sup_iff i w).mp hwi
    obtain ⟨_, hinfj⟩ := (hQ_sup_iff j w).mp hwj
    have hinfi_z : M₁.inFace (f i) z := ⟨d (next i), rfl, hd_fst (next i)⟩
    have hinfj_z : M₁.inFace (f j) z := ⟨d (next j), rfl, hd_fst (next j)⟩
    obtain ⟨⟨e, _, he_edge⟩, _, _⟩ :=
      hM₁.faces_inter_of_threeConnected h3' (hf_inj.ne hij) hwz.symm hinfi_z hinfj_z hinfi hinfj
    have hadj_zw : H'.Adj z w := by
      rcases Sym2.eq_iff.mp he_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ e.adj
      · exact h1 ▸ h2 ▸ e.adj.symm
    let dw : H'.Dart := ⟨(z, w), hadj_zw⟩
    have hsc : M₁.rot.SameCycle d₀ dw := M₁.sameCycle_rot hd₀
    let r : Fin k :=
      ⟨permCycleDist M₁.rot d₀ dw hsc, permCycleDist_lt_minimalPeriod M₁.rot hsc⟩
    have hwr : w = v r := by
      have h1 := iterate_permCycleDist M₁.rot hsc
      exact (congrArg (fun e : H'.Dart ↦ e.snd) h1).symm
    rw [hwr] at hwi hwj ⊢
    rcases hv_mem_Q i r hwi with hri | hri <;> rcases hv_mem_Q j r hwj with hrj | hrj
    · exact (hij (hri.symm.trans hrj)).elim
    · exact Or.inr ⟨hri.symm.trans hrj, congrArg v hri⟩
    · exact Or.inl ⟨hrj.symm.trans hri, congrArg v hri⟩
    · exact (hij (hnext_inj (hri.symm.trans hrj))).elim
  -- Lift any H'-walk avoiding z to a G-walk inside a subset S ⊆ V
  have hlift_walk : ∀ {a b : {v : V // v ≠ y}} (p : H'.Walk a b) {S : Set V},
      (∀ u ∈ p.support, u ≠ z) → (hsub : ∀ u ∈ p.support, u.1 ∈ S) →
      (G.induce S).Reachable ⟨a.1, hsub a p.start_mem_support⟩
        ⟨b.1, hsub b p.end_mem_support⟩ := by
    intro a b p S hnoz hsub
    induction p with
    | nil => exact Reachable.refl _
    | @cons u₁ u₂ u₃ hadj q ih =>
      have hu1 : u₁.1 ≠ x := fun h ↦ hnoz u₁ List.mem_cons_self (Subtype.ext h)
      have hu2 : u₂.1 ≠ x := fun h ↦
        hnoz u₂ (List.mem_cons_of_mem _ q.start_mem_support) (Subtype.ext h)
      rw [hH'] at hadj
      have hadjG : G.Adj u₁.1 u₂.1 := by
        rcases hadj.2 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hu1 h).elim
        · exact (hu2 h).elim
      exact (Adj.reachable (G := G.induce S)
        (u := ⟨u₁.1, hsub u₁ List.mem_cons_self⟩)
        (v := ⟨u₂.1, hsub u₂ (List.mem_cons_of_mem _ q.start_mem_support)⟩) hadjG).trans
        (ih (fun u hu ↦ hnoz u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hsub u (List.mem_cons_of_mem _ hu)))
  -- Half-open cyclic rim arc Arc a b (for a ≠ b)
  let Arc (a b : Fin k) : Set V :=
    (⋃ (j : Fin k) (_ : cyclicDist k a j < cyclicDist k a b),
      Subtype.val '' ({u : {v : V // v ≠ y} | u ∈ (Q j).support})) \ {(v b).1}
  have hArc_va : ∀ {a b : Fin k}, a ≠ b → (v a).1 ∈ Arc a b := by
    intro a b hab
    refine ⟨Set.mem_iUnion₂.mpr ⟨a, ?_, ⟨v a, (Q a).start_mem_support, rfl⟩⟩, fun h ↦
      hab (hv_inj (Subtype.ext h))⟩
    rw [cyclicDist_self]
    by_contra h0
    exact hab ((cyclicDist_eq_zero_iff a b).mp (by omega)).symm
  have hArc_not_x : ∀ a b, x ∉ Arc a b := by
    intro a b hx
    obtain ⟨hmem, _⟩ := hx
    obtain ⟨j, _, u, hu, hux⟩ := Set.mem_iUnion₂.mp hmem
    exact ((hQ_sup_iff j u).mp hu).1 (Subtype.ext hux)
  have hArc_not_y : ∀ a b, y ∉ Arc a b := by
    intro a b hy
    obtain ⟨hmem, _⟩ := hy
    obtain ⟨j, _, u, _, huy⟩ := Set.mem_iUnion₂.mp hmem
    exact u.2 huy
  have hcyclicDist_next : ∀ (a j : Fin k), next j ≠ a →
      cyclicDist k a (next j) = cyclicDist k a j + 1 := by
    intro a j hne
    have hna : (j.1 + 1) % k ≠ a.1 := fun h ↦ hne (Fin.ext h)
    by_cases hj1 : j.1 + 1 < k
    · have hnv : (next j).1 = j.1 + 1 := Nat.mod_eq_of_lt hj1
      by_cases hle : a.1 ≤ j.1
      · rw [cyclicDist_of_le (by omega), cyclicDist_of_le hle, hnv]; omega
      · rw [cyclicDist_of_gt (by omega), cyclicDist_of_gt (by omega), hnv]; omega
    · have hmod : (j.1 + 1) % k = 0 := by
        rw [show j.1 + 1 = k by omega, Nat.mod_self]
      have hnv : (next j).1 = 0 := hmod
      have ha0 : 0 < a.1 := by omega
      rw [cyclicDist_of_gt (by omega), cyclicDist_of_le (by omega), hnv]; omega
  have hArc_adj_vb : ∀ {a b : Fin k}, a ≠ b → ∃ w ∈ Arc a b, G.Adj w (v b).1 := by
    intro a b hab
    let j : Fin k := ⟨(b.1 + k - 1) % k, Nat.mod_lt _ hkpos⟩
    have hnj : next j = b := by
      apply Fin.ext
      change ((b.1 + k - 1) % k + 1) % k = b.1
      by_cases hb0 : b.1 = 0
      · have h1 : (b.1 + k - 1) % k = k - 1 := by
          rw [hb0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self, hb0]
      · have h1 : (b.1 + k - 1) % k = b.1 - 1 := by
          rw [show b.1 + k - 1 = (b.1 - 1) + k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show b.1 - 1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
    have hdj : cyclicDist k a j < cyclicDist k a b := by
      have hstep := hcyclicDist_next a j (by rw [hnj]; exact hab.symm)
      rw [hnj] at hstep; omega
    have hvne : v j ≠ v (next j) := hv_inj.ne (by
      intro h; have := congrArg Fin.val h; simp only [next] at this
      by_cases hj : j.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hj] at this; omega
      · have hj1 : j.1 + 1 = k := by have := j.2; omega
        rw [hj1, Nat.mod_self] at this; omega)
    obtain ⟨p, hpQ, hpne, hpadj⟩ := walk_exists_penult (Q j) hvne
    have hnoz_p : p ≠ z := ((hQ_sup_iff j p).mp hpQ).1
    have hnoz_b : v (next j) ≠ z := hv_ne_z (next j)
    rw [hH'] at hpadj
    have hpadjG : G.Adj p.1 (v b).1 := by
      rw [← hnj]
      rcases hpadj.2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hnoz_p (Subtype.ext h)).elim
      · exact (hnoz_b (Subtype.ext h)).elim
    refine ⟨p.1, ⟨Set.mem_iUnion₂.mpr ⟨j, hdj, ⟨p, hpQ, rfl⟩⟩,
      fun h ↦ hpne (hnj ▸ Subtype.ext h)⟩, hpadjG⟩
  have hArc_conn : ∀ {a b : Fin k}, a ≠ b → (G.induce (Arc a b)).Connected := by
    intro a b hab
    refine { preconnected := fun s t ↦ ?_, nonempty := ⟨⟨(v a).1, hArc_va hab⟩⟩ }
    have hrot0 : paRotF a ⟨0, hkpos⟩ = a := by
      apply Fin.ext
      rw [rotFin_apply_val]; dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt a.2]
    have hstep_v : ∀ (n : ℕ) (hn : n < cyclicDist k a b),
        ∃ hmem : (v (paRotF a ⟨n, lt_trans hn (cyclicDist_lt a b)⟩)).1 ∈ Arc a b,
          (G.induce (Arc a b)).Reachable ⟨(v a).1, hArc_va hab⟩
            ⟨(v (paRotF a ⟨n, lt_trans hn (cyclicDist_lt a b)⟩)).1, hmem⟩ := by
      intro n
      induction n with
      | zero =>
        intro _
        have hm0 : (v (paRotF a ⟨0, hkpos⟩)).1 ∈ Arc a b := by rw [hrot0]; exact hArc_va hab
        refine ⟨hm0, ?_⟩
        have heq : (⟨(v (paRotF a ⟨0, hkpos⟩)).1, hm0⟩ : Arc a b) =
            ⟨(v a).1, hArc_va hab⟩ := Subtype.ext (congrArg (fun j ↦ (v j).1) hrot0)
        rw [heq]
      | succ r ih =>
        intro hr
        obtain ⟨hm, hreach⟩ := ih (by omega)
        let j : Fin k := paRotF a ⟨r, lt_trans (by omega) (cyclicDist_lt a b)⟩
        let j' : Fin k := paRotF a ⟨r + 1, lt_trans hr (cyclicDist_lt a b)⟩
        have hnj : next j = j' := by
          apply Fin.ext
          change (j.1 + 1) % k = j'.1
          rw [show j.1 = (r + a.1) % k from rotFin_apply_val _ _,
            show j'.1 = (r + 1 + a.1) % k from rotFin_apply_val _ _,
            Nat.mod_add_mod, show r + a.1 + 1 = r + 1 + a.1 by omega]
        have hdj : cyclicDist k a j = r := by
          conv_lhs => rw [← hrot0]
          rw [cyclicDist_rotFin, cyclicDist_zero_left hkpos]
        have hdj' : cyclicDist k a j' = r + 1 := by
          conv_lhs => rw [← hrot0]
          rw [cyclicDist_rotFin, cyclicDist_zero_left hkpos]
        have hQsub : ∀ u ∈ (Q j).support, u.1 ∈ Arc a b := by
          intro u hu
          refine ⟨Set.mem_iUnion₂.mpr ⟨j, by omega, ⟨u, hu, rfl⟩⟩, fun h ↦ ?_⟩
          have hub : u = v b := Subtype.ext h
          rcases hv_mem_Q j b (hub ▸ hu) with hbj | hbj
          · rw [← hbj] at hdj; omega
          · rw [hnj] at hbj; rw [← hbj] at hdj'; omega
        have hstep := hlift_walk (Q j) (fun u hu ↦ ((hQ_sup_iff j u).mp hu).1) hQsub
        have hm' : (v j').1 ∈ Arc a b := hnj ▸ hQsub (v (next j)) (Q j).end_mem_support
        refine ⟨hm', hreach.trans ?_⟩
        have heq1 : (⟨(v j).1, hm⟩ : Arc a b) =
            ⟨(v j).1, hQsub (v j) (Q j).start_mem_support⟩ := Subtype.ext rfl
        have heq2 : (⟨(v (next j)).1, hQsub (v (next j)) (Q j).end_mem_support⟩ : Arc a b) =
            ⟨(v j').1, hm'⟩ := Subtype.ext (congrArg (fun i ↦ (v i).1) hnj)
        rw [heq1, ← heq2]
        exact hstep
    have hto : ∀ s : Arc a b, (G.induce (Arc a b)).Reachable ⟨(v a).1, hArc_va hab⟩ s := by
      intro s
      obtain ⟨hmem, hneb⟩ := s.2
      obtain ⟨j, hdj, u, huQ, hus⟩ := Set.mem_iUnion₂.mp hmem
      have hj_eq : j = paRotF a ⟨cyclicDist k a j, lt_trans hdj (cyclicDist_lt a b)⟩ := by
        apply Fin.ext
        rw [rotFin_apply_val]; dsimp only
        by_cases hle : a.1 ≤ j.1
        · rw [cyclicDist_of_le hle, show j.1 - a.1 + a.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
        · rw [cyclicDist_of_gt (by omega), show j.1 + k - a.1 + a.1 = j.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      obtain ⟨hmj, hreach_j⟩ := hstep_v (cyclicDist k a j) hdj
      have hmj' : (v j).1 ∈ Arc a b := by rw [hj_eq]; exact hmj
      have hreach_vj : (G.induce (Arc a b)).Reachable ⟨(v a).1, hArc_va hab⟩
          ⟨(v j).1, hmj'⟩ := by
        have heq : (⟨(v j).1, hmj'⟩ : Arc a b) =
            ⟨(v (paRotF a ⟨cyclicDist k a j, lt_trans hdj (cyclicDist_lt a b)⟩)).1, hmj⟩ :=
          Subtype.ext (congrArg (fun r ↦ (v r).1) hj_eq)
        rw [heq]; exact hreach_j
      have hpsub : ∀ w ∈ ((Q j).takeUntil u huQ).support, w.1 ∈ Arc a b := by
        intro w hw
        have hwQ : w ∈ (Q j).support := Walk.support_takeUntil_subset_support (Q j) huQ hw
        refine ⟨Set.mem_iUnion₂.mpr ⟨j, hdj, ⟨w, hwQ, rfl⟩⟩, fun hwb ↦ ?_⟩
        have hwb' : w = v b := Subtype.ext hwb
        rcases hv_mem_Q j b (hwb' ▸ hwQ) with rfl | hbj
        · omega
        · have hub_ne : u ≠ v (next j) := fun heq ↦
            hneb (hus.symm.trans (congrArg Subtype.val (heq.trans (congrArg v hbj.symm))))
          have hmem_end : v (next j) ∈ ((Q j).takeUntil u huQ).support := by
            have hweq : w = v (next j) := hwb'.trans (congrArg v hbj)
            exact hweq ▸ hw
          exact not_mem_takeUntil_of_isPath_end (Q j) (hQ_isPath j) huQ hub_ne hmem_end
      have hwalk_u := hlift_walk ((Q j).takeUntil u huQ)
        (fun w hw ↦ ((hQ_sup_iff j w).mp
          (Walk.support_takeUntil_subset_support (Q j) huQ hw)).1) hpsub
      have hfin : (⟨u.1, hpsub u ((Q j).takeUntil u huQ).end_mem_support⟩ : Arc a b) = s :=
        Subtype.ext hus
      exact hreach_vj.trans (hfin ▸ hwalk_u)
    exact (hto s).symm.trans (hto t)
  have hArc_disj : ∀ {a₁ b₁ a₂ b₂ : Fin k},
      (∀ j : Fin k, ¬ (cyclicDist k a₁ j < cyclicDist k a₁ b₁ ∧
        cyclicDist k a₂ j < cyclicDist k a₂ b₂)) →
      Disjoint (Arc a₁ b₁) (Arc a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hdisj
    rw [Set.disjoint_left]
    intro w hw1 hw2
    obtain ⟨hm1, hnb1⟩ := hw1
    obtain ⟨hm2, hnb2⟩ := hw2
    obtain ⟨j₁, hj₁, u₁, hu₁Q, hu₁w⟩ := Set.mem_iUnion₂.mp hm1
    obtain ⟨j₂, hj₂, u₂, hu₂Q, hu₂w⟩ := Set.mem_iUnion₂.mp hm2
    have hu_eq : u₁ = u₂ := Subtype.ext (hu₁w.trans hu₂w.symm)
    subst hu_eq
    have hjne : j₁ ≠ j₂ := fun h ↦ hdisj j₁ ⟨hj₁, h ▸ hj₂⟩
    have hnext_dist : ∀ (a b j : Fin k), cyclicDist k a j < cyclicDist k a b →
        next j = b ∨ cyclicDist k a (next j) < cyclicDist k a b := by
      intro a b j hlt
      by_cases hjb : next j = b
      · exact Or.inl hjb
      · right
        have hja : next j ≠ a := by
          intro h
          have h1 : (j.1 + 1) % k = a.1 := congrArg Fin.val h
          have hdj_max : cyclicDist k a j = k - 1 := by
            by_cases hj1 : j.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hj1] at h1
              rw [cyclicDist_of_gt (by omega)]; omega
            · have hj1' : j.1 + 1 = k := by have := j.2; omega
              rw [hj1', Nat.mod_self] at h1
              rw [cyclicDist_of_le (by omega)]; omega
          have := cyclicDist_lt a b; omega
        have hstep := hcyclicDist_next a j hja
        have hne_db : cyclicDist k a (next j) ≠ cyclicDist k a b := fun heq ↦ by
          have h2 : permCycleDist M₁.rot (d a) (d (next j))
              (M₁.sameCycle_rot ((hd_fst a).trans (hd_fst (next j)).symm)) =
              cyclicDist k a (next j) := permCycleDist_iterate_eq M₁.rot d₀ a (next j)
          have h3 : permCycleDist M₁.rot (d a) (d b)
              (M₁.sameCycle_rot ((hd_fst a).trans (hd_fst b).symm)) =
              cyclicDist k a b := permCycleDist_iterate_eq M₁.rot d₀ a b
          have h4 := congrArg (fun n ↦ (M₁.rot^[n]) (d a)) (h2.trans (heq.trans h3.symm))
          rw [iterate_permCycleDist, iterate_permCycleDist] at h4
          exact hjb (hd_inj h4)
        omega
    rcases hQ_inter hjne u₁ hu₁Q hu₂Q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hnext_dist a₁ b₁ j₁ hj₁ with h1 | h2
      · exact hnb1 (hu₁w.symm.trans (congrArg (fun r ↦ (v r).1) h1))
      · exact hdisj (next j₁) ⟨h2, hj₂⟩
    · rcases hnext_dist a₂ b₂ j₂ hj₂ with h1 | h2
      · exact hnb2 (hu₁w.symm.trans (congrArg (fun r ↦ (v r).1) h1))
      · exact hdisj (next j₂) ⟨hj₁, h2⟩
  -- Helper: cyclic intervals between strictly increasing points are pairwise disjoint
  have hint_disj : ∀ {p q r s : Fin k},
      (p < q ∧ q ≤ r ∧ r < s) →
      ∀ j : Fin k, ¬ (cyclicDist k p j < cyclicDist k p q ∧
        cyclicDist k r j < cyclicDist k r s) := by
    intro p q r s ⟨hpq, hqr, hrs⟩ j ⟨h1, h2⟩
    have hpq' : p.1 < q.1 := hpq
    have hqr' : q.1 ≤ r.1 := hqr
    have hrs' : r.1 < s.1 := hrs
    have hdpq : cyclicDist k p q = q.1 - p.1 := cyclicDist_of_le (le_of_lt hpq')
    have hdrs : cyclicDist k r s = s.1 - r.1 := cyclicDist_of_le (le_of_lt hrs')
    rw [hdpq] at h1; rw [hdrs] at h2
    have hj_lt_q : j.1 < q.1 := by
      by_cases hjp : p.1 ≤ j.1
      · rw [cyclicDist_of_le hjp] at h1; omega
      · rw [cyclicDist_of_gt (by omega)] at h1; omega
    rw [cyclicDist_of_gt (by omega)] at h2
    have := s.2; omega
  have hint_disj_wrap : ∀ {p a b r : Fin k}, p ≤ a → a < b → b ≤ r →
      ∀ j : Fin k, ¬ (cyclicDist k a j < cyclicDist k a b ∧
        cyclicDist k r j < cyclicDist k r p) := by
    intro p a b r hpa hab hbr j ⟨h1, h2⟩
    have hpa' : p.1 ≤ a.1 := hpa
    have hab' : a.1 < b.1 := hab
    have hbr' : b.1 ≤ r.1 := hbr
    have hdab : cyclicDist k a b = b.1 - a.1 := cyclicDist_of_le (le_of_lt hab')
    have hdrp : cyclicDist k r p = p.1 + k - r.1 := cyclicDist_of_gt (by omega)
    rw [hdab] at h1; rw [hdrp] at h2
    have hjab : a.1 ≤ j.1 ∧ j.1 < b.1 := by
      by_cases h : a.1 ≤ j.1
      · rw [cyclicDist_of_le h] at h1; omega
      · rw [cyclicDist_of_gt (by omega)] at h1; omega
    rw [cyclicDist_of_gt (by omega)] at h2; omega
  have hsingle_conn : ∀ w : V, (G.induce ({w} : Set V)).Connected := fun w ↦
    { preconnected := fun a b ↦ by
        have heq : a = b := Subtype.ext (a.2.trans b.2.symm)
        subst heq; exact Reachable.refl _
      nonempty := ⟨⟨w, rfl⟩⟩ }
  constructor
  · -- Part A: 3 common neighbors → K_5 minor
    rintro ⟨i₀, i₁, i₂, h01, h12, ⟨hx0, hy0⟩, ⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
    apply hplan.not_isMinor_completeGraph_fin5
    let B : Fin 5 → Set V
      | ⟨0, _⟩ => {x}
      | ⟨1, _⟩ => {y}
      | ⟨2, _⟩ => Arc i₀ i₁
      | ⟨3, _⟩ => Arc i₁ i₂
      | ⟨4, _⟩ => Arc i₂ i₀
    have h02 := lt_trans h01 h12
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro u; fin_cases u
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
      · exact ⟨(v i₀).1, hArc_va h01.ne⟩
      · exact ⟨(v i₁).1, hArc_va h12.ne⟩
      · exact ⟨(v i₂).1, hArc_va h02.ne'⟩
    · intro u; fin_cases u
      · exact hsingle_conn x
      · exact hsingle_conn y
      · exact hArc_conn h01.ne
      · exact hArc_conn h12.ne
      · exact hArc_conn h02.ne'
    · intro a b hab
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      · exact Set.disjoint_singleton.mpr hxy.ne
      · exact Set.disjoint_singleton_left.mpr (hArc_not_x i₀ i₁)
      · exact Set.disjoint_singleton_left.mpr (hArc_not_x i₁ i₂)
      · exact Set.disjoint_singleton_left.mpr (hArc_not_x i₂ i₀)
      · exact Set.disjoint_singleton.mpr hxy.ne.symm
      · exact Set.disjoint_singleton_left.mpr (hArc_not_y i₀ i₁)
      · exact Set.disjoint_singleton_left.mpr (hArc_not_y i₁ i₂)
      · exact Set.disjoint_singleton_left.mpr (hArc_not_y i₂ i₀)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_x i₀ i₁)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_y i₀ i₁)
      · exact hArc_disj (hint_disj ⟨h01, le_rfl, h12⟩)
      · exact hArc_disj (hint_disj_wrap le_rfl h01 h12.le)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_x i₁ i₂)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_y i₁ i₂)
      · exact (hArc_disj (hint_disj ⟨h01, le_rfl, h12⟩)).symm
      · exact hArc_disj (hint_disj_wrap h01.le h12 le_rfl)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_x i₂ i₀)
      · exact Set.disjoint_singleton_right.mpr (hArc_not_y i₂ i₀)
      · exact (hArc_disj (hint_disj_wrap le_rfl h01 h12.le)).symm
      · exact (hArc_disj (hint_disj_wrap h01.le h12 le_rfl)).symm
    · intro a b hab
      obtain ⟨w01, hw01, hadj01⟩ := hArc_adj_vb h01.ne
      obtain ⟨w12, hw12, hadj12⟩ := hArc_adj_vb h12.ne
      obtain ⟨w20, hw20, hadj20⟩ := hArc_adj_vb h02.ne'
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      · exact ⟨x, rfl, y, rfl, hxy⟩
      · exact ⟨x, rfl, (v i₀).1, hArc_va h01.ne, hx0⟩
      · exact ⟨x, rfl, (v i₁).1, hArc_va h12.ne, hx1⟩
      · exact ⟨x, rfl, (v i₂).1, hArc_va h02.ne', hx2⟩
      · exact ⟨y, rfl, x, rfl, hxy.symm⟩
      · exact ⟨y, rfl, (v i₀).1, hArc_va h01.ne, hy0⟩
      · exact ⟨y, rfl, (v i₁).1, hArc_va h12.ne, hy1⟩
      · exact ⟨y, rfl, (v i₂).1, hArc_va h02.ne', hy2⟩
      · exact ⟨(v i₀).1, hArc_va h01.ne, x, rfl, hx0.symm⟩
      · exact ⟨(v i₀).1, hArc_va h01.ne, y, rfl, hy0.symm⟩
      · exact ⟨w01, hw01, (v i₁).1, hArc_va h12.ne, hadj01⟩
      · exact ⟨(v i₀).1, hArc_va h01.ne, w20, hw20, hadj20.symm⟩
      · exact ⟨(v i₁).1, hArc_va h12.ne, x, rfl, hx1.symm⟩
      · exact ⟨(v i₁).1, hArc_va h12.ne, y, rfl, hy1.symm⟩
      · exact ⟨(v i₁).1, hArc_va h12.ne, w01, hw01, hadj01.symm⟩
      · exact ⟨w12, hw12, (v i₂).1, hArc_va h02.ne', hadj12⟩
      · exact ⟨(v i₂).1, hArc_va h02.ne', x, rfl, hx2.symm⟩
      · exact ⟨(v i₂).1, hArc_va h02.ne', y, rfl, hy2.symm⟩
      · exact ⟨w20, hw20, (v i₀).1, hArc_va h01.ne, hadj20⟩
      · exact ⟨(v i₂).1, hArc_va h02.ne', w12, hw12, hadj12.symm⟩
  · -- Part B: alternating 4-tuple → K_{3,3} minor
    have hk33_aux : ∀ {i₀ i₁ i₂ i₃ : Fin k},
        i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
        ∀ {p q : V}, G.Adj p q → (p = x ∧ q = y ∨ p = y ∧ q = x) →
        G.Adj p (v i₀).1 → G.Adj q (v i₁).1 → G.Adj p (v i₂).1 → G.Adj q (v i₃).1 →
        False := by
      intro i₀ i₁ i₂ i₃ h01 h12 h23 p q hpq hpq_xy hp0 hq1 hp2 hq3
      apply hplan.not_isMinor_completeBipartiteGraph_fin3
      have h03 : i₀ < i₃ := lt_trans (lt_trans h01 h12) h23
      have hp_not : ∀ a b, p ∉ Arc a b := fun a b ↦ by
        rcases hpq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hArc_not_x a b
        · exact hArc_not_y a b
      have hq_not : ∀ a b, q ∉ Arc a b := fun a b ↦ by
        rcases hpq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hArc_not_y a b
        · exact hArc_not_x a b
      let B : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl ⟨0, _⟩ => {p}
        | Sum.inl ⟨1, _⟩ => Arc i₁ i₂
        | Sum.inl ⟨2, _⟩ => Arc i₃ i₀
        | Sum.inr ⟨0, _⟩ => {q}
        | Sum.inr ⟨1, _⟩ => Arc i₀ i₁
        | Sum.inr ⟨2, _⟩ => Arc i₂ i₃
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · rintro (a | a) <;> fin_cases a <;> first
          | exact ⟨p, rfl⟩ | exact ⟨q, rfl⟩
          | exact ⟨(v i₁).1, hArc_va h12.ne⟩ | exact ⟨(v i₃).1, hArc_va h03.ne'⟩
          | exact ⟨(v i₀).1, hArc_va h01.ne⟩ | exact ⟨(v i₂).1, hArc_va h23.ne⟩
      · rintro (a | a) <;> fin_cases a <;> first
          | exact hsingle_conn p | exact hsingle_conn q
          | exact hArc_conn h12.ne | exact hArc_conn h03.ne'
          | exact hArc_conn h01.ne | exact hArc_conn h23.ne
      · intro u w huw
        rcases u with a | a <;> rcases w with b | b <;> fin_cases a <;> fin_cases b <;>
          try exact (huw rfl).elim
        · exact Set.disjoint_singleton_left.mpr (hp_not i₁ i₂)
        · exact Set.disjoint_singleton_left.mpr (hp_not i₃ i₀)
        · exact Set.disjoint_singleton_right.mpr (hp_not i₁ i₂)
        · exact hArc_disj (hint_disj_wrap h01.le h12 h23.le)
        · exact Set.disjoint_singleton_right.mpr (hp_not i₃ i₀)
        · exact (hArc_disj (hint_disj_wrap h01.le h12 h23.le)).symm
        · exact Set.disjoint_singleton.mpr hpq.ne
        · exact Set.disjoint_singleton_left.mpr (hp_not i₀ i₁)
        · exact Set.disjoint_singleton_left.mpr (hp_not i₂ i₃)
        · exact Set.disjoint_singleton_right.mpr (hq_not i₁ i₂)
        · exact (hArc_disj (hint_disj ⟨h01, le_rfl, h12⟩)).symm
        · exact hArc_disj (hint_disj ⟨h12, le_rfl, h23⟩)
        · exact Set.disjoint_singleton_right.mpr (hq_not i₃ i₀)
        · exact (hArc_disj (hint_disj_wrap le_rfl h01 (le_trans h12.le h23.le))).symm
        · exact (hArc_disj (hint_disj_wrap (le_trans h01.le h12.le) h23 le_rfl)).symm
        · exact Set.disjoint_singleton.mpr hpq.ne.symm
        · exact Set.disjoint_singleton_left.mpr (hq_not i₁ i₂)
        · exact Set.disjoint_singleton_left.mpr (hq_not i₃ i₀)
        · exact Set.disjoint_singleton_right.mpr (hp_not i₀ i₁)
        · exact hArc_disj (hint_disj ⟨h01, le_rfl, h12⟩)
        · exact hArc_disj (hint_disj_wrap le_rfl h01 (le_trans h12.le h23.le))
        · exact Set.disjoint_singleton_right.mpr (hp_not i₂ i₃)
        · exact (hArc_disj (hint_disj ⟨h12, le_rfl, h23⟩)).symm
        · exact hArc_disj (hint_disj_wrap (le_trans h01.le h12.le) h23 le_rfl)
        · exact Set.disjoint_singleton_left.mpr (hq_not i₀ i₁)
        · exact Set.disjoint_singleton_left.mpr (hq_not i₂ i₃)
        · exact Set.disjoint_singleton_right.mpr (hq_not i₀ i₁)
        · exact hArc_disj (hint_disj ⟨h01, h12.le, h23⟩)
        · exact Set.disjoint_singleton_right.mpr (hq_not i₂ i₃)
        · exact (hArc_disj (hint_disj ⟨h01, h12.le, h23⟩)).symm
      · intro u w huw
        obtain ⟨w01, hw01, hadj01⟩ := hArc_adj_vb h01.ne
        obtain ⟨w12, hw12, hadj12⟩ := hArc_adj_vb h12.ne
        obtain ⟨w23, hw23, hadj23⟩ := hArc_adj_vb h23.ne
        obtain ⟨w30, hw30, hadj30⟩ := hArc_adj_vb h03.ne'
        rcases u with a | a <;> rcases w with b | b
        · simp [completeBipartiteGraph_adj] at huw
        · fin_cases a <;> fin_cases b
          · exact ⟨p, rfl, q, rfl, hpq⟩
          · exact ⟨p, rfl, (v i₀).1, hArc_va h01.ne, hp0⟩
          · exact ⟨p, rfl, (v i₂).1, hArc_va h23.ne, hp2⟩
          · exact ⟨(v i₁).1, hArc_va h12.ne, q, rfl, hq1.symm⟩
          · exact ⟨(v i₁).1, hArc_va h12.ne, w01, hw01, hadj01.symm⟩
          · exact ⟨w12, hw12, (v i₂).1, hArc_va h23.ne, hadj12⟩
          · exact ⟨(v i₃).1, hArc_va h03.ne', q, rfl, hq3.symm⟩
          · exact ⟨w30, hw30, (v i₀).1, hArc_va h01.ne, hadj30⟩
          · exact ⟨(v i₃).1, hArc_va h03.ne', w23, hw23, hadj23.symm⟩
        · fin_cases a <;> fin_cases b
          · exact ⟨q, rfl, p, rfl, hpq.symm⟩
          · exact ⟨q, rfl, (v i₁).1, hArc_va h12.ne, hq1⟩
          · exact ⟨q, rfl, (v i₃).1, hArc_va h03.ne', hq3⟩
          · exact ⟨(v i₀).1, hArc_va h01.ne, p, rfl, hp0.symm⟩
          · exact ⟨w01, hw01, (v i₁).1, hArc_va h12.ne, hadj01⟩
          · exact ⟨(v i₀).1, hArc_va h01.ne, w30, hw30, hadj30.symm⟩
          · exact ⟨(v i₂).1, hArc_va h23.ne, p, rfl, hp2.symm⟩
          · exact ⟨(v i₂).1, hArc_va h23.ne, w12, hw12, hadj12.symm⟩
          · exact ⟨w23, hw23, (v i₃).1, hArc_va h03.ne', hadj23⟩
        · simp [completeBipartiteGraph_adj] at huw
    rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact hk33_aux h01 h12 h23 hxy (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 h4
    · exact hk33_aux h01 h12 h23 hxy.symm (Or.inr ⟨rfl, rfl⟩) h1 h2 h3 h4

end RimPathsAndMinors

/-! ### Section 5: Thomassen Induction -/

section ThomassenInduction

/-- **Whitney–Thomassen Planar Embedding Theorem.** Every finite $3$-vertex-connected
Wagner-planar simple graph admits a spherical combinatorial rotation map. -/
theorem exists_spherical_rotationMap_of_threeConnected_isWagnerPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ M : RotationMap G, M.IsSpherical := by
  -- Strong induction on n = Nat.card V
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W = n → H.IsVertexConnected 3 → H.IsWagnerPlanar →
      ∃ M : RotationMap H, M.IsSpherical from
    hmain (Nat.card V) rfl h3 hplan
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard h3H hplanH
    have h4 : 4 ≤ n := hcard ▸ h3H.four_le_natCard_of_three
    by_cases hn4 : n = 4
    · exact exists_spherical_rotationMap_of_card_four h3H (hcard.trans hn4)
    have h5 : 5 ≤ Nat.card W := by omega
    -- Step 1: Tutte's Contractible Edge Theorem gives an edge (x, y) with 3-connected contraction
    obtain ⟨x, y, hxy, h3'⟩ := exists_contractible_edge_of_threeConnected h3H h5
    let H' := contractEdgeSubtype H x y
    have hcard' : Nat.card {v : W // v ≠ y} = n - 1 := by
      have h1 := natCard_subtype_ne_add_one (V := W) y
      omega
    have hplan' : H'.IsWagnerPlanar := hplanH.contractVertex hxy
    -- Step 2: IH gives spherical rotation map M₁ on H'
    obtain ⟨M₁, hM₁⟩ := ih (n - 1) (by omega) hcard' h3' hplan'
    classical
    let _ : Finite H'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    let z : {v : W // v ≠ y} := ⟨x, hxy.ne⟩
    have hconn' : H'.Connected := h3'.connected (by decide)
    -- Step 3: Enumerate the cyclic order of neighbors of z around M₁.rot
    cases nonempty_fintype {v : W // v ≠ y}
    have hdeg_z : 3 ≤ H'.degree z := h3'.three_le_degree_of_three z
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (show 0 < (H'.neighborFinset z).card by
      rw [card_neighborFinset_eq_degree]; omega)
    let d₀ : H'.Dart := ⟨(z, w₀), (mem_neighborFinset H' z w₀).mp hw₀⟩
    have hd₀ : d₀.fst = z := rfl
    let k := Function.minimalPeriod (M₁.rot : H'.Dart → H'.Dart) d₀
    have hkpos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts
      (M₁.rot.injective.mem_periodicPts d₀)
    let d : Fin k → H'.Dart := fun i ↦ (M₁.rot^[i.1]) d₀
    let v : Fin k → {v : W // v ≠ y} := fun i ↦ (d i).snd
    have hd_fst : ∀ i, (d i).fst = z := fun i ↦ by
      have hsc : M₁.rot.SameCycle d₀ (d i) := ⟨(i.1 : ℤ), rfl⟩
      exact (M₁.sameCycle_rot_iff.mp hsc).symm.trans hd₀
    have hk2 : 2 ≤ k := by
      have hcard_le : (H'.neighborFinset z).card ≤ k := by
        let f : {w // w ∈ H'.neighborFinset z} → Fin k := fun w ↦ by
          let dw : H'.Dart := ⟨(z, w.1), (mem_neighborFinset H' z w.1).mp w.2⟩
          have hsc : M₁.rot.SameCycle d₀ dw := M₁.sameCycle_rot hd₀
          exact ⟨permCycleDist M₁.rot d₀ dw hsc, permCycleDist_lt_minimalPeriod M₁.rot hsc⟩
        have hfinj : Function.Injective f := by
          intro w₁ w₂ heq
          have hv : (f w₁).1 = (f w₂).1 := congrArg Fin.val heq
          let d1 : H'.Dart := ⟨(z, w₁.1), (mem_neighborFinset H' z w₁.1).mp w₁.2⟩
          let d2 : H'.Dart := ⟨(z, w₂.1), (mem_neighborFinset H' z w₂.1).mp w₂.2⟩
          have h1 :=
            iterate_permCycleDist M₁.rot (M₁.sameCycle_rot (d₁ := d₀) (d₂ := d1) hd₀)
          have h2 :=
            iterate_permCycleDist M₁.rot (M₁.sameCycle_rot (d₁ := d₀) (d₂ := d2) hd₀)
          have hd_eq : d1 = d2 := by
            rw [← h1, ← h2]; exact congrArg (fun n ↦ (M₁.rot^[n]) d₀) hv
          exact Subtype.ext (congrArg (fun e : H'.Dart ↦ e.snd) hd_eq)
        have hle := Fintype.card_le_of_injective f hfinj
        rwa [Fintype.card_coe, Fintype.card_fin] at hle
      rw [card_neighborFinset_eq_degree] at hcard_le
      exact le_trans (by omega : 2 ≤ H'.degree z) hcard_le
    have hd_inj : Function.Injective d := by
      intro i j hij
      have h1 := permCycleDist_iterate_eq M₁.rot d₀ ⟨0, hkpos⟩ i
      have h2 := permCycleDist_iterate_eq M₁.rot d₀ ⟨0, hkpos⟩ j
      have hdi : permCycleDist M₁.rot d₀ (d i)
          (M₁.sameCycle_rot (hd₀.trans (hd_fst i).symm)) = i.1 := by
        simpa only [d, k, cyclicDist_zero_left hkpos, Function.iterate_zero_apply] using h1
      have hdj : permCycleDist M₁.rot d₀ (d j)
          (M₁.sameCycle_rot (hd₀.trans (hd_fst j).symm)) = j.1 := by
        simpa only [d, k, cyclicDist_zero_left hkpos, Function.iterate_zero_apply] using h2
      apply Fin.ext
      rw [← hdi, ← hdj]; congr 1
    have hv_surj : ∀ u : {v : W // v ≠ y}, H'.Adj z u → ∃ i : Fin k, v i = u := by
      intro u hu
      let du : H'.Dart := ⟨(z, u), hu⟩
      have hsc : M₁.rot.SameCycle d₀ du := M₁.sameCycle_rot hd₀
      refine ⟨⟨permCycleDist M₁.rot d₀ du hsc,
        permCycleDist_lt_minimalPeriod M₁.rot hsc⟩, ?_⟩
      exact congrArg (fun e : H'.Dart ↦ e.snd) (iterate_permCycleDist M₁.rot hsc)
    -- Step 4: Rim-cycle minor obstructions + Cyclic Arc Split
    obtain ⟨hno3, hno4⟩ :=
      rim_no_three_common_and_no_alternating hplanH hxy rfl h3' hM₁ d₀ hd₀
    have hcov : ∀ i : Fin k, H.Adj x (v i).1 ∨ H.Adj y (v i).1 := by
      intro i
      have hadj : H'.Adj z (v i) := (hd_fst i) ▸ (d i).adj
      rcases hadj.2 with h | ⟨_, h⟩ | ⟨hv_x, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hadj.1 (Subtype.ext hv_x).symm).elim
    cases nonempty_fintype W
    have hexA : ∃ i : Fin k, H.Adj x (v i).1 := by
      have hdx := h3H.three_le_degree_of_three x
      have hgt : 1 < (H.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne hgt y
      have hxw := (mem_neighborFinset H x w).mp hw
      obtain ⟨i, hi⟩ := hv_surj ⟨w, hwy⟩
        ⟨fun h ↦ hxw.ne (congrArg Subtype.val h), Or.inl hxw⟩
      exact ⟨i, by rw [hi]; exact hxw⟩
    have hexB : ∃ i : Fin k, H.Adj y (v i).1 := by
      have hdy := h3H.three_le_degree_of_three y
      have hgt : 1 < (H.neighborFinset y).card := by rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_ne hgt x
      have hyw := (mem_neighborFinset H y w).mp hw
      obtain ⟨i, hi⟩ := hv_surj ⟨w, hyw.ne.symm⟩
        ⟨fun h ↦ hwx (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hyw⟩)⟩
      exact ⟨i, by rw [hi]; exact hyw⟩
    obtain ⟨a, b, hab, hA_arc, hB_arc, hAB_end⟩ :=
      exists_cyclic_arc_split hk2 (fun i ↦ H.Adj x (v i).1) (fun i ↦ H.Adj y (v i).1)
        hcov hexA hexB hno3 hno4
    -- Step 5: Expand z along u_x = d a, u_y = d b
    let u_x := d a
    let u_y := d b
    have hux : u_x.fst = z := hd_fst a
    have huy : u_y.fst = z := hd_fst b
    have hne_u : u_x ≠ u_y := hd_inj.ne hab
    let S_x := expandArcSet M₁ hxy.ne u_x u_y hux huy
    let G₀ := expandGraph H' hxy.ne S_x
    let M₂ := expandVertexMap M₁ hxy.ne u_x u_y hux huy hne_u
    have hM₂ : M₂.IsSpherical := hM₁.expandVertex hconn' hxy.ne u_x u_y hux huy hne_u
    have hmem_Sx : ∀ i : Fin k, v i ∈ S_x ↔ cyclicDist k a i < cyclicDist k a b := by
      intro i
      rw [show v i = (d i).snd from rfl,
        mem_expandArcSet_iff M₁ hxy.ne u_x u_y hux huy (d i) (hd_fst i)]
      have h1 := permCycleDist_iterate_eq M₁.rot d₀ a i
      have h2 := permCycleDist_iterate_eq M₁.rot d₀ a b
      simpa [u_x, u_y, d] using Iff.intro
        (fun h ↦ by linarith) (fun h ↦ by linarith)
    -- Exact relation between G₀ and H: G₀ ≤ H, H \ G₀ ⊆ {s(x, (v b).1), s(y, (v a).1)}
    have hG₀_le : ∀ p q : W, G₀.Adj p q → H.Adj p q := by
      intro p q hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hadj, h1, h2⟩ |
        ⟨rfl, hq, hadj, hnot⟩ | ⟨rfl, hp, hadj, hnot⟩
      · exact hxy
      · exact hxy.symm
      · by_cases hpx : p = x
        · subst p
          obtain ⟨i, hi⟩ := hv_surj ⟨q, hq⟩ hadj
          have hi' : (v i).1 = q := congrArg Subtype.val hi
          exact hi' ▸ hA_arc i ((hmem_Sx i).mp (hi.symm ▸ h1 rfl))
        · by_cases hqx : q = x
          · subst q
            obtain ⟨i, hi⟩ := hv_surj ⟨p, hp⟩ hadj.symm
            have hi' : (v i).1 = p := congrArg Subtype.val hi
            exact (hi' ▸ hA_arc i ((hmem_Sx i).mp (hi.symm ▸ h2 rfl))).symm
          · rcases hadj.2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact (hpx h).elim
            · exact (hqx h).elim
      · obtain ⟨i, hi⟩ := hv_surj ⟨q, hq⟩ hadj
        have hnot' : ¬ (cyclicDist k a i < cyclicDist k a b) := fun h ↦
          hnot (hi ▸ (hmem_Sx i).mpr h)
        have hi' : (v i).1 = q := congrArg Subtype.val hi
        exact hi' ▸ hB_arc i (le_of_not_gt hnot')
      · obtain ⟨i, hi⟩ := hv_surj ⟨p, hp⟩ hadj
        have hnot' : ¬ (cyclicDist k a i < cyclicDist k a b) := fun h ↦
          hnot (hi ▸ (hmem_Sx i).mpr h)
        have hi' : (v i).1 = p := congrArg Subtype.val hi
        exact (hi' ▸ hB_arc i (le_of_not_gt hnot')).symm
    have hH_diff : ∀ p q : W, H.Adj p q → ¬ G₀.Adj p q →
        (p = x ∧ q = (v b).1) ∨ (p = (v b).1 ∧ q = x) ∨
        (p = y ∧ q = (v a).1) ∨ (p = (v a).1 ∧ q = y) := by
      intro p q hpq hnot
      by_cases hpx : p = x
      · subst p
        by_cases hqy : q = y
        · exact (hnot (Or.inl ⟨rfl, hqy⟩)).elim
        · have hadj' : H'.Adj z ⟨q, hqy⟩ :=
            ⟨fun h ↦ hpq.ne (congrArg Subtype.val h), Or.inl hpq⟩
          obtain ⟨i, hi⟩ := hv_surj ⟨q, hqy⟩ hadj'
          have hni : v i ∉ S_x := fun hmem ↦
            hnot (Or.inr (Or.inr (Or.inl ⟨hxy.ne, hqy, hadj',
              fun _ ↦ hi ▸ hmem, fun hqx ↦ (hpq.ne hqx.symm).elim⟩)))
          have hBi : H.Adj y (v i).1 :=
            hB_arc i (le_of_not_gt (fun h ↦ hni ((hmem_Sx i).mpr h)))
          have hAi : H.Adj x (v i).1 := by rw [hi]; exact hpq
          rcases hAB_end i ⟨hAi, hBi⟩ with hia | hib
          · rw [hia] at hni
            exact (hni ((hmem_Sx a).mpr (by
              rw [cyclicDist_self]
              by_contra h0; exact hab ((cyclicDist_eq_zero_iff a b).mp (by omega)).symm))).elim
          · rw [hib] at hi
            exact Or.inl ⟨rfl, (congrArg Subtype.val hi).symm⟩
      · by_cases hqx : q = x
        · subst q
          by_cases hpy : p = y
          · exact (hnot (Or.inr (Or.inl ⟨hpy, rfl⟩))).elim
          · have hadj' : H'.Adj z ⟨p, hpy⟩ :=
              ⟨fun h ↦ hpq.ne.symm (congrArg Subtype.val h), Or.inl hpq.symm⟩
            obtain ⟨i, hi⟩ := hv_surj ⟨p, hpy⟩ hadj'
            have hni : v i ∉ S_x := fun hmem ↦
              hnot (Or.inr (Or.inr (Or.inl ⟨hpy, hxy.ne, hadj'.symm,
                fun hpx' ↦ (hpx hpx').elim, fun _ ↦ hi ▸ hmem⟩)))
            have hBi : H.Adj y (v i).1 :=
              hB_arc i (le_of_not_gt (fun h ↦ hni ((hmem_Sx i).mpr h)))
            have hAi : H.Adj x (v i).1 := by rw [hi]; exact hpq.symm
            rcases hAB_end i ⟨hAi, hBi⟩ with hia | hib
            · rw [hia] at hni
              exact (hni ((hmem_Sx a).mpr (by
                rw [cyclicDist_self]
                by_contra h0; exact hab ((cyclicDist_eq_zero_iff a b).mp (by omega)).symm))).elim
            · rw [hib] at hi
              exact Or.inr (Or.inl ⟨(congrArg Subtype.val hi).symm, rfl⟩)
        · by_cases hpy : p = y
          · subst p
            have hqy : q ≠ y := hpq.ne.symm
            have hadj' : H'.Adj z ⟨q, hqy⟩ :=
              ⟨fun h ↦ hqx (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hpq⟩)⟩
            obtain ⟨i, hi⟩ := hv_surj ⟨q, hqy⟩ hadj'
            have hmem : v i ∈ S_x := by
              by_contra hni
              exact hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hqy, hadj', hi ▸ hni⟩))))
            have hAi : H.Adj x (v i).1 := hA_arc i ((hmem_Sx i).mp hmem)
            have hBi : H.Adj y (v i).1 := by rw [hi]; exact hpq
            rcases hAB_end i ⟨hAi, hBi⟩ with hia | hib
            · rw [hia] at hi
              exact Or.inr (Or.inr (Or.inl ⟨rfl, (congrArg Subtype.val hi).symm⟩))
            · rw [hib] at hmem
              exact (lt_irrefl (cyclicDist k a b) ((hmem_Sx b).mp hmem)).elim
          · by_cases hqy : q = y
            · subst q
              have hadj' : H'.Adj z ⟨p, hpy⟩ :=
                ⟨fun h ↦ hpx (congrArg Subtype.val h).symm,
                  Or.inr (Or.inl ⟨rfl, hpq.symm⟩)⟩
              obtain ⟨i, hi⟩ := hv_surj ⟨p, hpy⟩ hadj'
              have hmem : v i ∈ S_x := by
                by_contra hni
                exact hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hpy, hadj', hi ▸ hni⟩))))
              have hAi : H.Adj x (v i).1 := hA_arc i ((hmem_Sx i).mp hmem)
              have hBi : H.Adj y (v i).1 := by rw [hi]; exact hpq.symm
              rcases hAB_end i ⟨hAi, hBi⟩ with hia | hib
              · rw [hia] at hi
                exact Or.inr (Or.inr (Or.inr ⟨(congrArg Subtype.val hi).symm, rfl⟩))
              · rw [hib] at hmem
                exact (lt_irrefl (cyclicDist k a b) ((hmem_Sx b).mp hmem)).elim
            · exact (hnot (Or.inr (Or.inr (Or.inl ⟨hpy, hqy,
                ⟨fun h ↦ hpq.ne (congrArg Subtype.val h), Or.inl hpq⟩,
                fun h ↦ (hpx h).elim, fun h ↦ (hqx h).elim⟩)))).elim
    -- Step 6: Face data for the at most 2 missing edges s(x, (v b).1) and s(y, (v a).1)
    let ι := expandDartIncl (H' := H') hxy.ne S_x
    let d_xy : G₀.Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
    let d_yx : G₀.Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hspec := expandVertexMap_faces_spec M₁ hxy.ne u_x u_y hux huy hne_u
    have hf_dxy : M₂.facePerm d_xy = ι u_y := hspec.1
    have hf_dyx : M₂.facePerm d_yx = ι u_x := hspec.2.1
    have hnot_sc_M₁ : ¬ M₁.facePerm.SameCycle u_x u_y := fun hsc ↦
      hne_u (hM₁.not_sameCycle_facePerm_of_twoConnected (isVertexConnected_two_of_three h3')
        (hux.trans huy.symm) hsc)
    have hnot_sc_d : ¬ M₂.facePerm.SameCycle d_xy d_yx := hspec.2.2 hnot_sc_M₁
    have hva_mem : v a ∈ S_x := (hmem_Sx a).mpr (by
      rw [cyclicDist_self]
      by_contra h0; exact hab ((cyclicDist_eq_zero_iff a b).mp (by omega)).symm)
    have hvb_not : v b ∉ S_x := fun h ↦ lt_irrefl _ ((hmem_Sx b).mp h)
    have hvb_ne_x : x ≠ (v b).1 := fun h ↦
      H'.ne_of_adj u_y.adj (huy.trans (Subtype.ext h.symm).symm)
    have hva_ne_y : y ≠ (v a).1 := (v a).2.symm
    have hvb_nadj : ¬ G₀.Adj x (v b).1 := by
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (v b).2 h
      · exact hxy.ne h
      · exact hvb_not (h1 rfl)
      · exact hxy.ne h
      · exact (v b).2 h
    have hva_nadj : ¬ G₀.Adj y (v a).1 := by
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, hnot⟩ | ⟨h, _⟩)
      · exact hxy.ne h.symm
      · exact H'.ne_of_adj u_x.adj (hux.trans (Subtype.ext h.symm))
      · exact h rfl
      · exact hnot hva_mem
      · exact (v a).2 h
    have hι_uy_snd : (ι u_y).snd = (v b).1 :=
      congrArg Prod.snd (expandDartIncl_toProd_of_fst hxy.ne S_x huy hvb_not)
    have hι_ux_snd : (ι u_x).snd = (v a).1 :=
      congrArg Prod.snd (expandDartIncl_toProd_of_other hxy.ne S_x
        (fun hc ↦ hc.2 hva_mem)
        (fun hc ↦ H'.ne_of_adj u_x.adj (hux.trans hc.1.symm)))
    let w_b : G₀.Dart := M₂.facePerm (ι u_y)
    let w_a : G₀.Dart := M₂.facePerm (ι u_x)
    have hwb_fst : w_b.fst = (v b).1 := (M₂.fst_facePerm (ι u_y)).trans hι_uy_snd
    have hwa_fst : w_a.fst = (v a).1 := (M₂.fst_facePerm (ι u_x)).trans hι_ux_snd
    have hsc_xb : M₂.facePerm.SameCycle d_xy w_b :=
      Equiv.Perm.SameCycle.trans ⟨1, by simpa using hf_dxy⟩ ⟨1, rfl⟩
    have hsc_ya : M₂.facePerm.SameCycle d_yx w_a :=
      Equiv.Perm.SameCycle.trans ⟨1, by simpa using hf_dyx⟩ ⟨1, rfl⟩
    have hconn0 : G₀.Connected := by
      have hxy_r : G₀.Reachable x y := Adj.reachable (Or.inl ⟨rfl, rfl⟩)
      have hstep : ∀ p q : {v : W // v ≠ y}, H'.Adj p q → G₀.Reachable p.1 q.1 := by
        intro p q hpq
        by_cases hp : p.1 = x
        · by_cases hq_mem : q ∈ S_x
          · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨p.2, q.2, hpq, fun _ ↦ hq_mem,
              fun hqx ↦ (H'.ne_of_adj hpq (Subtype.ext (hp.trans hqx.symm))).elim⟩)))
          · have hpz : p = z := Subtype.ext hp
            rw [hp]
            exact hxy_r.trans (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨rfl, q.2, by change H'.Adj z q; exact hpz ▸ hpq, hq_mem⟩)))))
        · by_cases hq : q.1 = x
          · by_cases hp_mem : p ∈ S_x
            · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨p.2, q.2, hpq,
                fun hpx ↦ (hp hpx).elim, fun _ ↦ hp_mem⟩)))
            · have hqz : q = z := Subtype.ext hq
              rw [hq]
              exact (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨rfl, p.2, by change H'.Adj z p; exact (hqz ▸ hpq).symm, hp_mem⟩))))).trans
                hxy_r.symm
          · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨p.2, q.2, hpq,
              fun hpx ↦ (hp hpx).elim, fun hqx ↦ (hq hqx).elim⟩)))
      have hreach_sub : ∀ p q : {v : W // v ≠ y}, G₀.Reachable p.1 q.1 := fun p q ↦ by
        obtain ⟨walk⟩ := hconn' p q
        induction walk with
        | nil => exact Reachable.refl _
        | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
      refine { preconnected := fun p q ↦ ?_, nonempty := ⟨x⟩ }
      by_cases hp : p = y <;> by_cases hq : q = y
      · subst p q; exact Reachable.refl _
      · subst p; exact hxy_r.symm.trans (hreach_sub z ⟨q, hq⟩)
      · subst q; exact (hreach_sub ⟨p, hp⟩ z).trans hxy_r
      · exact hreach_sub ⟨p, hp⟩ ⟨q, hq⟩
    -- Step 7: Add 0, 1, or 2 edges across distinct faces to recover H exactly!
    by_cases hE1 : H.Adj x (v b).1 <;> by_cases hE2 : H.Adj y (v a).1
    · -- Both edges exist: add s(x, (v b).1) then s(y, (v a).1)
      let G₁ := paAddEdge G₀ x (v b).1
      let M₃ := addFaceEdgeMap M₂ hvb_ne_x hvb_nadj d_xy w_b rfl hwb_fst
      have hM₃ : M₃.IsSpherical :=
        hM₂.addFaceEdge hconn0 hvb_ne_x hvb_nadj d_xy w_b rfl hwb_fst hsc_xb
      have hconn1 : G₁.Connected := Connected.mono (fun _ _ h ↦ Or.inl h) hconn0
      have hva_nadj1 : ¬ G₁.Adj y (v a).1 := by
        rw [paAddEdge_adj_iff hvb_ne_x]
        rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact hva_nadj h
        · exact hxy.ne h.symm
        · exact (v b).2 h.symm
      have hsc_ya1 : M₃.facePerm.SameCycle (addEdgeDartIncl x (v b).1 d_yx)
          (addEdgeDartIncl x (v b).1 w_a) :=
        addFaceEdgeMap_sameCycle_of_not_sameCycle M₂ hvb_ne_x hvb_nadj d_xy w_b rfl hwb_fst
          hsc_xb (fun h ↦ hnot_sc_d h.symm) hsc_ya
      let G₂ := paAddEdge G₁ y (v a).1
      let M₄ := addFaceEdgeMap M₃ hva_ne_y hva_nadj1
        (addEdgeDartIncl x (v b).1 d_yx) (addEdgeDartIncl x (v b).1 w_a) rfl hwa_fst
      have hM₄ : M₄.IsSpherical :=
        hM₃.addFaceEdge hconn1 hva_ne_y hva_nadj1 _ _ rfl hwa_fst hsc_ya1
      have hG₂_eq : G₂ = H := by
        ext p q
        simp only [G₂, G₁, paAddEdge_adj_iff hva_ne_y, paAddEdge_adj_iff hvb_ne_x]
        constructor
        · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hG₀_le _ _ h
          · exact hE1
          · exact hE1.symm
          · exact hE2
          · exact hE2.symm
        · intro hpq
          by_cases h0 : G₀.Adj p q
          · exact Or.inl (Or.inl h0)
          · rcases hH_diff p q hpq h0 with h | h | h | h
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
      have hres : ∃ M : RotationMap G₂, M.IsSpherical := ⟨M₄, hM₄⟩
      rwa [hG₂_eq] at hres
    · -- Only edge s(x, (v b).1) exists
      let G₁ := paAddEdge G₀ x (v b).1
      let M₃ := addFaceEdgeMap M₂ hvb_ne_x hvb_nadj d_xy w_b rfl hwb_fst
      have hM₃ : M₃.IsSpherical :=
        hM₂.addFaceEdge hconn0 hvb_ne_x hvb_nadj d_xy w_b rfl hwb_fst hsc_xb
      have hG₁_eq : G₁ = H := by
        ext p q
        simp only [G₁, paAddEdge_adj_iff hvb_ne_x]
        constructor
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hG₀_le _ _ h
          · exact hE1
          · exact hE1.symm
        · intro hpq
          by_cases h0 : G₀.Adj p q
          · exact Or.inl h0
          · rcases hH_diff p q hpq h0 with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact (hE2 hpq).elim
            · exact (hE2 hpq.symm).elim
      have hres : ∃ M : RotationMap G₁, M.IsSpherical := ⟨M₃, hM₃⟩
      rwa [hG₁_eq] at hres
    · -- Only edge s(y, (v a).1) exists
      let G₁ := paAddEdge G₀ y (v a).1
      let M₃ := addFaceEdgeMap M₂ hva_ne_y hva_nadj d_yx w_a rfl hwa_fst
      have hM₃ : M₃.IsSpherical :=
        hM₂.addFaceEdge hconn0 hva_ne_y hva_nadj d_yx w_a rfl hwa_fst hsc_ya
      have hG₁_eq : G₁ = H := by
        ext p q
        simp only [G₁, paAddEdge_adj_iff hva_ne_y]
        constructor
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hG₀_le _ _ h
          · exact hE2
          · exact hE2.symm
        · intro hpq
          by_cases h0 : G₀.Adj p q
          · exact Or.inl h0
          · rcases hH_diff p q hpq h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
            · exact (hE1 hpq).elim
            · exact (hE1 hpq.symm).elim
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
      have hres : ∃ M : RotationMap G₁, M.IsSpherical := ⟨M₃, hM₃⟩
      rwa [hG₁_eq] at hres
    · -- Neither extra edge exists: G₀ = H directly
      have hG₀_eq : G₀ = H := by
        ext p q
        constructor
        · exact hG₀_le p q
        · intro hpq
          by_contra h0
          rcases hH_diff p q hpq h0 with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hE1 hpq
          · exact hE1 hpq.symm
          · exact hE2 hpq
          · exact hE2 hpq.symm
      have hres : ∃ M : RotationMap G₀, M.IsSpherical := ⟨M₂, hM₂⟩
      rwa [hG₀_eq] at hres

end ThomassenInduction

end SimpleGraph
