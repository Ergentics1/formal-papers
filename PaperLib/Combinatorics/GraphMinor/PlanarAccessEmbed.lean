/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessCover
public import PaperLib.Combinatorics.GraphMinor.PlanarAccessCut
public import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Canonical Planar Rotation Map and Dual Graph for Infinite 3-Connected Planar Graphs

This module constructs the canonical combinatorial embedding `M : RotationMap G` of any infinite,
locally finite, 3-vertex-connected Wagner-planar graph `G` as the projective limit of the unique
spherical rotation maps on finite `IsSubdivThreeConn` exhaustions from `PlanarAccessCover`.

Main results:
1. `RotationMap.IsSpherical.exists_submap_of_subgraphExtends`: restricting a spherical map along
   `SubgraphExtends H₁ H₂` while preserving rotations at vertices with intact incident stars.
2. `IsSubdivThreeConn.edge_eq_of_faceOf_eq`: in any finite spherical `IsSubdivThreeConn` map, two
   edges whose four endpoints all have degree at least `3` cannot share the same two incident faces.
3. `exists_canonical_rotationMap`: existence of a canonical `RotationMap G` with local finite
   spherical agreement, automorphism invariance (`M.mapIso f = M ∨ M.mapIso f = M.reverse`),
   distinct opposite faces, no parallel dual edges, and infinite $\mathbb{F}_2$ Dual Cycle
   Separation via `Ultrafilter.of Filter.atTop`.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section SubmapAndFaces

variable {V : Type u}

/-- Subgraphs inherit Wagner-planarity. -/
theorem IsWagnerPlanar.of_le {G H : SimpleGraph V} (hplan : G.IsWagnerPlanar) (hle : H ≤ G) :
    H.IsWagnerPlanar :=
  hplan.of_isMinor (IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hle h)

/-- Finite subgraphs of a Wagner-planar graph are Wagner-planar. -/
theorem IsWagnerPlanar.of_le_induce {G : SimpleGraph V} {W : Finset V} {H : SimpleGraph W}
    (hplan : G.IsWagnerPlanar) (hG : H ≤ G.induce (W : Set V)) : H.IsWagnerPlanar :=
  (hplan.induce (W : Set V)).of_le hG

/-- Sphericity transfers across any bijection of dart types intertwining `rot` and `symm`. -/
lemma RotationMap.IsSpherical.of_dartEquiv {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {M₁ : RotationMap H₁} {M₂ : RotationMap H₂}
    (hM₂ : M₂.IsSpherical) (e : H₁.Dart ≃ H₂.Dart)
    (hrot : ∀ d : H₁.Dart, e (M₁.rot d) = M₂.rot (e d))
    (hsymm : ∀ d : H₁.Dart, e d.symm = (e d).symm) : M₁.IsSpherical := by
  have hrot_conj : e.permCongr M₁.rot = M₂.rot := by
    ext d : 1
    simp only [Equiv.permCongr_apply]
    rw [hrot, e.apply_symm_apply]
  have hsymm_conj : e.permCongr (paDartSymm H₁) = paDartSymm H₂ := by
    ext d : 1
    simp only [Equiv.permCongr_apply, paDartSymm_apply]
    rw [hsymm, e.apply_symm_apply]
  have hface_conj : e.permCongr M₁.facePerm = M₂.facePerm := by
    change e.permCongr (M₁.rot * paDartSymm H₁) = M₂.rot * paDartSymm H₂
    rw [Equiv.permCongr_mul, hrot_conj, hsymm_conj]
  have hc_rot : orbitCount M₁.rot = orbitCount M₂.rot := by
    rw [← hrot_conj, e.orbitCount_permCongr]
  have hc_symm : orbitCount (paDartSymm H₁) = orbitCount (paDartSymm H₂) := by
    rw [← hsymm_conj, e.orbitCount_permCongr]
  have hc_face : orbitCount M₁.facePerm = orbitCount M₂.facePerm := by
    rw [← hface_conj, e.orbitCount_permCongr]
  have hc_dart : Nat.card H₁.Dart = Nat.card H₂.Dart := Nat.card_congr e
  let K₁ := Subgroup.closure ({M₁.rot, paDartSymm H₁} : Set (Equiv.Perm H₁.Dart))
  let K₂ := Subgroup.closure ({M₂.rot, paDartSymm H₂} : Set (Equiv.Perm H₂.Dart))
  have hmap : ∀ g : Equiv.Perm H₁.Dart, g ∈ K₁ → e.permCongr g ∈ K₂ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [hrot_conj]; exact Subgroup.subset_closure (by simp)
      · rw [hsymm_conj]; exact Subgroup.subset_closure (by simp)
    | one =>
      have : e.permCongr 1 = 1 := map_one e.permCongrHom
      rw [this]; exact one_mem K₂
    | mul x y _ _ ihx ihy =>
      have : e.permCongr (x * y) = e.permCongr x * e.permCongr y := map_mul e.permCongrHom x y
      rw [this]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      have : e.permCongr x⁻¹ = (e.permCongr x)⁻¹ := map_inv e.permCongrHom x
      rw [this]; exact inv_mem ihx
  have hcancel : ∀ σ : Equiv.Perm H₁.Dart, e.symm.permCongr (e.permCongr σ) = σ := by
    intro σ; ext d : 1; simp
  have hinv : ∀ g : Equiv.Perm H₂.Dart, g ∈ K₂ → e.symm.permCongr g ∈ K₁ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [← hrot_conj, hcancel]; exact Subgroup.subset_closure (by simp)
      · rw [← hsymm_conj, hcancel]; exact Subgroup.subset_closure (by simp)
    | one =>
      have : e.symm.permCongr 1 = 1 := map_one e.symm.permCongrHom
      rw [this]; exact one_mem K₁
    | mul x y _ _ ihx ihy =>
      have : e.symm.permCongr (x * y) = e.symm.permCongr x * e.symm.permCongr y :=
        map_mul e.symm.permCongrHom x y
      rw [this]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      have : e.symm.permCongr x⁻¹ = (e.symm.permCongr x)⁻¹ := map_inv e.symm.permCongrHom x
      rw [this]; exact inv_mem ihx
  have hq : MulAction.orbitRel.Quotient K₁ H₁.Dart ≃ MulAction.orbitRel.Quotient K₂ H₂.Dart := by
    refine Equiv.ofBijective
      (Quotient.map e fun a b ⟨⟨g, hg⟩, hab⟩ ↦ ⟨⟨e.permCongr g, hmap g hg⟩, ?_⟩) ⟨?_, ?_⟩
    · change (e.permCongr g) (e b) = e a
      simp only [Equiv.permCongr_apply, e.symm_apply_apply]
      exact congrArg e hab
    · intro x y hxy
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      obtain ⟨⟨g, hg⟩, hab⟩ := Quotient.exact hxy
      refine Quotient.sound ⟨⟨e.symm.permCongr g, hinv g hg⟩, ?_⟩
      change (e.symm.permCongr g) b = a
      simp only [Equiv.permCongr_apply, Equiv.symm_symm]
      exact e.injective (by rw [e.apply_symm_apply]; exact hab)
    · intro y
      induction y using Quotient.inductionOn with | _ b =>
      exact ⟨Quotient.mk _ (e.symm b), by simp⟩
  change orbitCount M₁.rot + orbitCount (paDartSymm H₁) + orbitCount M₁.facePerm =
      Nat.card H₁.Dart + 2 * Nat.card (MulAction.orbitRel.Quotient K₁ H₁.Dart)
  rw [hc_rot, hc_symm, hc_face, hc_dart, Nat.card_congr hq]
  exact hM₂

/-- Restricting a spherical rotation map along `SubgraphExtends H₁ H₂` produces a spherical
rotation map on `H₁` agreeing with `M₂` at every vertex whose full `H₂`-star lies in `H₁`. -/
theorem RotationMap.IsSpherical.exists_submap_of_subgraphExtends {W₁ W₂ : Finset V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hext : SubgraphExtends H₁ H₂)
    {M₂ : RotationMap H₂} (hM₂ : M₂.IsSpherical) :
    ∃ M₁ : RotationMap H₁, M₁.IsSpherical ∧
      ∀ (d : H₁.Dart),
        (∀ w : W₂, H₂.Adj ⟨d.fst.1, hext.1 d.fst.2⟩ w →
          ∃ hw : w.1 ∈ W₁, H₁.Adj d.fst ⟨w.1, hw⟩) →
        (M₁.rot d).snd.1 =
          (M₂.rot ⟨(⟨d.fst.1, hext.1 d.fst.2⟩, ⟨d.snd.1, hext.1 d.snd.2⟩),
            hext.2 _ _ d.adj⟩).snd.1 := by
  let H₁_pad : SimpleGraph W₂ :=
    { Adj x y := ∃ (hx : x.1 ∈ W₁) (hy : y.1 ∈ W₁), H₁.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }
  have hle : H₁_pad ≤ H₂ := fun x y ⟨hx, hy, h⟩ ↦ hext.2 ⟨x.1, hx⟩ ⟨y.1, hy⟩ h
  obtain ⟨M_pad, hM_pad, hagree⟩ := hM₂.exists_submap_of_le hle
  let eDart : H₁.Dart ≃ H₁_pad.Dart :=
    { toFun d := ⟨(⟨d.fst.1, hext.1 d.fst.2⟩, ⟨d.snd.1, hext.1 d.snd.2⟩),
        ⟨d.fst.2, d.snd.2, d.adj⟩⟩
      invFun d := ⟨(⟨d.fst.1, d.adj.1⟩, ⟨d.snd.1, d.adj.2.1⟩), d.adj.2.2⟩
      left_inv d := by cases d; rfl
      right_inv d := by cases d; rfl }
  let M₁ : RotationMap H₁ :=
    { rot := eDart.symm.permCongr M_pad.rot
      fst_rot := fun d ↦ by
        apply Subtype.ext
        change (M_pad.rot (eDart d)).fst.1 = d.fst.1
        rw [M_pad.fst_rot]; rfl
      sameCycle_rot := fun {d₁ d₂} h ↦ by
        have hfst : (eDart d₁).fst = (eDart d₂).fst :=
          Subtype.ext (congrArg (Subtype.val : W₁ → V) h)
        obtain ⟨k, hk⟩ := M_pad.sameCycle_rot hfst
        refine ⟨k, ?_⟩
        have hzk : ((eDart.symm.permCongr M_pad.rot) ^ k) d₁ =
            eDart.symm ((M_pad.rot ^ k) (eDart d₁)) := by
          have hm : (eDart.symm.permCongr M_pad.rot) ^ k = eDart.symm.permCongr (M_pad.rot ^ k) :=
            (map_zpow eDart.symm.permCongrHom M_pad.rot k).symm
          rw [hm]; simp
        rw [hzk, hk, eDart.symm_apply_apply] }
  have hrot_e : ∀ d : H₁.Dart, eDart (M₁.rot d) = M_pad.rot (eDart d) := fun d ↦ by
    change eDart (eDart.symm (M_pad.rot (eDart d))) = M_pad.rot (eDart d)
    exact eDart.apply_symm_apply _
  have hsymm_e : ∀ d : H₁.Dart, eDart d.symm = (eDart d).symm := fun _ ↦ rfl
  refine ⟨M₁, hM_pad.of_dartEquiv eDart hrot_e hsymm_e, fun d hstar ↦ ?_⟩
  have hpad_star : ∀ w : W₂, H₂.Adj (eDart d).fst w → H₁_pad.Adj (eDart d).fst w := by
    intro w hw
    obtain ⟨hw1, h1⟩ := hstar w hw
    exact ⟨d.fst.2, hw1, h1⟩
  have h1 := hagree (eDart d) hpad_star
  change (eDart.symm (M_pad.rot (eDart d))).snd.1 = _
  change (M_pad.rot (eDart d)).snd.1 = _
  exact congrArg Subtype.val h1

/-- If a vertex has three distinct neighbors, then `M.rot` and `M.reverse.rot` disagree at every
dart outgoing from that vertex. -/
lemma RotationMap.rot_ne_reverse_rot_of_three_neighbors {G : SimpleGraph V}
    (M : RotationMap G) {d : G.Dart} {w₁ w₂ w₃ : V}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : G.Adj d.fst w₁) (ha₂ : G.Adj d.fst w₂) (ha₃ : G.Adj d.fst w₃) :
    M.rot d ≠ M.reverse.rot d := by
  intro heq
  have hsq : M.rot (M.rot d) = d := by
    have := congrArg M.rot heq
    simpa [RotationMap.reverse_rot] using this
  have hpow : ∀ k : ℤ, (M.rot ^ k) d = d ∨ (M.rot ^ k) d = M.rot d := by
    intro k
    induction k using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [show (↑n + 1 : ℤ) = 1 + ↑n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg M.rot h)
      · exact Or.inl (by rw [h, hsq])
    | pred n ih =>
      rw [show -(↑n : ℤ) - 1 = -1 + -(↑n : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h]; exact heq.symm)
      · exact Or.inl (by rw [h]; simp)
  have hmem : ∀ w : V, G.Adj d.fst w → w = d.snd ∨ w = (M.rot d).snd := by
    intro w hw
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    obtain ⟨k, hk⟩ := M.sameCycle_rot (d₁ := d) (d₂ := dw) rfl
    rcases hpow k with h | h
    · exact Or.inl (congrArg (fun x : G.Dart ↦ x.snd) (hk.symm.trans h))
    · exact Or.inr (congrArg (fun x : G.Dart ↦ x.snd) (hk.symm.trans h))
  rcases hmem w₁ ha₁ with h1 | h1 <;>
    rcases hmem w₂ ha₂ with h2 | h2 <;>
    rcases hmem w₃ ha₃ with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

/-- Every vertex in an infinite locally finite 3-vertex-connected graph has three distinct
neighbors. -/
lemma exists_three_neighbors_of_isVertexConnected_three [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) (v : V) :
    ∃ w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃ := by
  classical
  have hcard : 3 ≤ (G.neighborFinset v).card := by
    by_contra hlt
    push Not at hlt
    let S : Set V := (G.neighborFinset v : Set V)
    have hScard : S.encard < 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert v (G.neighborFinset v))
    have huv : u ≠ v := fun h ↦ hu (by simp [h])
    have huS : u ∉ S := fun h ↦ hu (Finset.mem_insert_of_mem h)
    have hvS : v ∉ S := fun h ↦ (G.mem_neighborFinset v v).mp h |>.ne rfl
    obtain ⟨p⟩ := isVertexReachable_def.mp (h3.isVertexReachable v u) hScard hvS huS
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hvw _ =>
      exact w.2 ((G.mem_neighborFinset v w.1).mpr hvw)
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem : ∀ w ∈ s, G.Adj v w := fun w hw ↦ (G.mem_neighborFinset v w).mp (hs_sub hw)
  exact ⟨w₁, w₂, w₃, h12, h13, h23,
    hmem w₁ (by simp [hs_eq]), hmem w₂ (by simp [hs_eq]), hmem w₃ (by simp [hs_eq])⟩

/-- Face-cycle transport under degree-2 vertex suppression: if `ψ x` and `ψ y` lie on the same
face of `M`, then `x` and `y` lie on the same face of `suppressVertexMap M`. -/
lemma suppressVertexMap_faceOf_eq_of_faceOf_eq {W : Type u} {H : SimpleGraph W}
    (M : RotationMap H) {w u v : W}
    (hu : H.Adj w u) (hv : H.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ H.Adj u v)
    (hdeg : ∀ z, H.Adj w z → z = u ∨ z = v)
    {x y : (H.contractEdgeSubtype v w).Dart}
    (heq : M.faceOf (suppressDartIncl hu hv hdeg x) = M.faceOf (suppressDartIncl hu hv hdeg y)) :
    (suppressVertexMap M hu hv huv_ne huv_nadj hdeg).faceOf x =
      (suppressVertexMap M hu hv huv_ne huv_nadj hdeg).faceOf y := by
  classical
  let H' := H.contractEdgeSubtype v w
  let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
  let ψ : H'.Dart → H.Dart := suppressDartIncl hu hv hdeg
  have hψ : Function.Injective ψ := suppressDartIncl_injective hu hv huv_ne hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  let d_wu : H.Dart := ⟨(w, u), hu⟩
  let d_wv : H.Dart := ⟨(w, v), hv⟩
  let d_uw : H.Dart := ⟨(u, w), hu.symm⟩
  let d_vw : H.Dart := ⟨(v, w), hv.symm⟩
  have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
  let d_uv : H'.Dart :=
    ⟨(⟨u, hu.ne.symm⟩, ⟨v, hv.ne.symm⟩),
      ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
  let d_vu : H'.Dart := d_uv.symm
  have hψ_duv : ψ d_uv = d_uw :=
    Dart.ext _ _ (suppressDartIncl_toProd_uv hu hv hdeg rfl rfl)
  have hψ_dvu : ψ d_vu = d_vw :=
    Dart.ext _ _ (suppressDartIncl_toProd_vu hu hv huv_ne hdeg rfl rfl)
  have hrot_wu : M.rot d_wu = d_wv := by
    have hfst : (M.rot d_wu).fst = w := M.fst_rot d_wu
    rcases hdeg (M.rot d_wu).snd (hfst ▸ (M.rot d_wu).adj) with h1 | h2
    · exfalso
      have he : M.rot d_wu = d_wu := Dart.ext _ _ (Prod.ext hfst h1)
      exact not_sameCycle_of_apply_eq he hdw_ne.symm
        (M.sameCycle_rot (d₁ := d_wv) (d₂ := d_wu) rfl)
    · exact Dart.ext _ _ (Prod.ext hfst h2)
  have hrot_wv : M.rot d_wv = d_wu := by
    have hfst : (M.rot d_wv).fst = w := M.fst_rot d_wv
    rcases hdeg (M.rot d_wv).snd (hfst ▸ (M.rot d_wv).adj) with h1 | h2
    · exact Dart.ext _ _ (Prod.ext hfst h1)
    · exfalso
      have he : M.rot d_wv = d_wv := Dart.ext _ _ (Prod.ext hfst h2)
      exact hdw_ne (M.rot.injective (hrot_wu.trans he.symm))
  have hM'_rot : ∀ z : H'.Dart, ψ (M'.rot z) = M.rot (ψ z) :=
    suppressVertexMap_rot_spec M hu hv huv_ne huv_nadj hdeg
  have hdwu_not : d_wu ∉ Set.range ψ := by
    have : d_wu ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wu]
    exact this
  have hdwv_not : d_wv ∉ Set.range ψ := by
    have : d_wv ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wv]
    exact this
  let π : H.Dart → M'.Face := fun d ↦
    if hd : d ∈ Set.range ψ then M'.faceOf hd.choose
    else if d = d_wv then M'.faceOf d_uv else M'.faceOf d_vu
  have hπ_img : ∀ z : H'.Dart, π (ψ z) = M'.faceOf z := by
    intro z
    have hmem : ψ z ∈ Set.range ψ := ⟨z, rfl⟩
    simp only [π, hmem, ↓reduceDIte]
    rw [hψ hmem.choose_spec]
  have hπ_dwv : π d_wv = M'.faceOf d_uv := by simp only [π, hdwv_not, ↓reduceDIte, ↓reduceIte]
  have hπ_dwu : π d_wu = M'.faceOf d_vu := by
    simp only [π, hdwu_not, ↓reduceDIte, hdw_ne, ↓reduceIte]
  have hπ_step : ∀ d : H.Dart, π (M.facePerm d) = π d := by
    intro d
    by_cases h1 : d = d_uw
    · subst h1
      have hfp : M.facePerm d_uw = d_wv := hrot_wu
      rw [hfp, ← hψ_duv, hπ_img, hπ_dwv]
    by_cases h2 : d = d_wv
    · subst h2
      have hfp : M.facePerm d_wv = ψ (M'.facePerm d_uv) := by
        change M.rot d_vw = ψ (M'.rot d_vu)
        rw [hM'_rot, hψ_dvu]
      rw [hfp, hπ_img, M'.faceOf_facePerm, hπ_dwv]
    by_cases h3 : d = d_vw
    · subst h3
      have hfp : M.facePerm d_vw = d_wu := hrot_wv
      rw [hfp, ← hψ_dvu, hπ_img, hπ_dwu]
    by_cases h4 : d = d_wu
    · subst h4
      have hfp : M.facePerm d_wu = ψ (M'.facePerm d_vu) := by
        change M.rot d_uw = ψ (M'.rot d_uv)
        rw [hM'_rot, hψ_duv]
      rw [hfp, hπ_img, M'.faceOf_facePerm, hπ_dwu]
    · have hd_range : d ∈ Set.range ψ := by
        by_contra hnot
        have hmem : d ∈ (Set.range ψ)ᶜ := hnot
        rw [hcompl] at hmem
        rcases hmem with rfl | rfl
        · exact h4 rfl
        · exact h2 rfl
      obtain ⟨z, rfl⟩ := hd_range
      have hz1 : z ≠ d_uv := fun h ↦ h1 (by rw [h, hψ_duv])
      have hz2 : z ≠ d_vu := fun h ↦ h3 (by rw [h, hψ_dvu])
      have hxs : (ψ z).symm = ψ z.symm := by
        have hx1 : ¬ (z.fst.1 = u ∧ z.snd.1 = v) := by
          rintro ⟨hf, hs⟩
          exact hz1 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
        have hx2 : ¬ (z.fst.1 = v ∧ z.snd.1 = u) := by
          rintro ⟨hf, hs⟩
          exact hz2 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
        apply Dart.ext
        change ((suppressDartIncl hu hv hdeg z).toProd.2,
          (suppressDartIncl hu hv hdeg z).toProd.1) =
          (suppressDartIncl hu hv hdeg z.symm).toProd
        rw [suppressDartIncl_toProd_other hu hv hdeg hx1 hx2,
          suppressDartIncl_toProd_other hu hv hdeg (d := z.symm)
            (fun hc ↦ hx2 ⟨hc.2, hc.1⟩) (fun hc ↦ hx1 ⟨hc.2, hc.1⟩)]
        rfl
      have hfp : M.facePerm (ψ z) = ψ (M'.facePerm z) := by
        change M.rot (ψ z).symm = ψ (M'.rot z.symm)
        rw [hxs, hM'_rot]
      rw [hfp, hπ_img, hπ_img, M'.faceOf_facePerm]
  have hπ_zpow : ∀ (k : ℤ) (d : H.Dart), π ((M.facePerm ^ k) d) = π d := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hπ_step, ih]
    | pred n ih =>
      intro d
      have h1 := hπ_step ((M.facePerm ^ (-(n : ℤ) - 1)) d)
      have h2 : M.facePerm ((M.facePerm ^ (-(n : ℤ) - 1)) d) = (M.facePerm ^ (-(n : ℤ))) d := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
          show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
      rw [h2, ih] at h1
      exact h1.symm
  obtain ⟨k, hk⟩ := M.faceOf_eq_iff.mp heq
  change M'.faceOf x = M'.faceOf y
  rw [← hπ_img x, ← hπ_img y]
  have hky : (M.facePerm ^ k) (ψ x) = ψ y := hk
  rw [← hky, hπ_zpow]

/-- In any finite spherical `IsSubdivThreeConn` map, two edges whose endpoints all have degree at
least 3 cannot share the same two incident faces. -/
theorem IsSubdivThreeConn.edge_eq_of_faceOf_eq {W : Type u} {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) {M : RotationMap H} (hM : M.IsSpherical)
    {d₁ d₂ : H.Dart}
    (hnd1a : ¬ H.HasDegTwo d₁.fst) (hnd1b : ¬ H.HasDegTwo d₁.snd)
    (hnd2a : ¬ H.HasDegTwo d₂.fst) (hnd2b : ¬ H.HasDegTwo d₂.snd)
    (hf1 : M.faceOf d₁ = M.faceOf d₂) (hf2 : M.faceOf d₁.symm = M.faceOf d₂.symm) :
    d₁.edge = d₂.edge := by
  revert hfin
  induction h with
  | @base W H h3 =>
    intro hfin
    classical
    have h2 : H.IsVertexConnected 2 := isVertexConnected_two_of_three h3
    have hcard : 3 ≤ Nat.card W := by
      let _ : Fintype W := Fintype.ofFinite W
      have h4 := (IsSubdivThreeConn.base h3).four_le_card_branch
      have hle : (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v).card ≤ Fintype.card W :=
        Finset.card_le_univ _
      rw [Nat.card_eq_fintype_card]; omega
    have hfne : M.faceOf d₁ ≠ M.faceOf d₁.symm := fun heq ↦
      hM.not_sameCycle_facePerm_symm_of_twoConnected h2 hcard d₁ (M.faceOf_eq_iff.mp heq)
    have hv1_f1 : M.inFace (M.faceOf d₁) d₁.fst := ⟨d₁, rfl, rfl⟩
    have hv1_f2 : M.inFace (M.faceOf d₁.symm) d₁.fst := by
      have := M.inFace_of_snd (d := d₁.symm); simpa using this
    have hv2_f1 : M.inFace (M.faceOf d₁) d₁.snd := M.inFace_of_snd
    have hv2_f2 : M.inFace (M.faceOf d₁.symm) d₁.snd := ⟨d₁.symm, rfl, rfl⟩
    have h_inter := (hM.faces_inter_of_threeConnected h3 hfne d₁.adj.ne
      hv1_f1 hv1_f2 hv2_f1 hv2_f2).2.2
    have hd2a : d₂.fst = d₁.fst ∨ d₂.fst = d₁.snd :=
      h_inter d₂.fst ⟨d₂, hf1.symm, rfl⟩ (by
        have := M.inFace_of_snd (d := d₂.symm)
        rw [← hf2] at this; simpa using this)
    have hd2b : d₂.snd = d₁.fst ∨ d₂.snd = d₁.snd :=
      h_inter d₂.snd (hf1 ▸ M.inFace_of_snd) ⟨d₂.symm, hf2.symm, rfl⟩
    rcases hd2a with ha | ha <;> rcases hd2b with hb | hb
    · exact (d₂.adj.ne (ha.trans hb.symm)).elim
    · change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd); rw [ha, hb]
    · change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd); rw [ha, hb, Sym2.eq_swap]
    · exact (d₂.adj.ne (ha.trans hb.symm)).elim
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg hprev ih =>
    intro hfin
    have hw_deg : H.HasDegTwo w := ⟨u, v, hu, hv, huv_ne, hdeg⟩
    have h1a_ne : d₁.fst ≠ w := fun h' ↦ hnd1a (h' ▸ hw_deg)
    have h1b_ne : d₁.snd ≠ w := fun h' ↦ hnd1b (h' ▸ hw_deg)
    have h2a_ne : d₂.fst ≠ w := fun h' ↦ hnd2a (h' ▸ hw_deg)
    have h2b_ne : d₂.snd ≠ w := fun h' ↦ hnd2b (h' ▸ hw_deg)
    let H' := H.contractEdgeSubtype v w
    let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
    have hconn := (IsSubdivThreeConn.subdiv hu hv huv_ne huv_nadj hdeg hprev).connected
    have hM' : M'.IsSpherical := hM.suppressVertex hconn hu hv huv_ne huv_nadj hdeg
    have hmk : ∀ d : H.Dart, d.fst ≠ w → d.snd ≠ w →
        ∃ d' : H'.Dart, suppressDartIncl hu hv hdeg d' = d ∧
          suppressDartIncl hu hv hdeg d'.symm = d.symm ∧
          d'.fst.1 = d.fst ∧ d'.snd.1 = d.snd := by
      intro d hfa hfb
      have hadj' : H'.Adj ⟨d.fst, hfa⟩ ⟨d.snd, hfb⟩ :=
        ⟨fun h' ↦ d.adj.ne (congrArg Subtype.val h'), Or.inl d.adj⟩
      let d' : H'.Dart := ⟨(⟨d.fst, hfa⟩, ⟨d.snd, hfb⟩), hadj'⟩
      have hnuv : ¬ (d'.fst.1 = u ∧ d'.snd.1 = v) := fun ⟨h1, h2⟩ ↦ huv_nadj (h1 ▸ h2 ▸ d.adj)
      have hnvu : ¬ (d'.fst.1 = v ∧ d'.snd.1 = u) :=
        fun ⟨h1, h2⟩ ↦ huv_nadj (h1 ▸ h2 ▸ d.adj.symm)
      refine ⟨d', ?_, ?_, rfl, rfl⟩
      · exact Dart.ext _ _ (suppressDartIncl_toProd_other hu hv hdeg hnuv hnvu)
      · exact Dart.ext _ _ (suppressDartIncl_toProd_other hu hv hdeg (d := d'.symm)
          (fun ⟨h1, h2⟩ ↦ hnvu ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ hnuv ⟨h2, h1⟩))
    obtain ⟨d₁', hd1', hd1s', hf1a, hf1b⟩ := hmk d₁ h1a_ne h1b_ne
    obtain ⟨d₂', hd2', hd2s', hf2a, hf2b⟩ := hmk d₂ h2a_ne h2b_ne
    have hnd' : ∀ z : {x : W // x ≠ w}, ¬ H.HasDegTwo z.1 → ¬ H'.HasDegTwo z := by
      intro z hz
      rwa [hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg z]
    have hfe1 : M'.faceOf d₁' = M'.faceOf d₂' :=
      suppressVertexMap_faceOf_eq_of_faceOf_eq M hu hv huv_ne huv_nadj hdeg
        (by rw [hd1', hd2']; exact hf1)
    have hfe2 : M'.faceOf d₁'.symm = M'.faceOf d₂'.symm :=
      suppressVertexMap_faceOf_eq_of_faceOf_eq M hu hv huv_ne huv_nadj hdeg
        (by rw [hd1s', hd2s']; exact hf2)
    have hedge' := ih hM' (hnd' _ (hf1a.symm ▸ hnd1a)) (hnd' _ (hf1b.symm ▸ hnd1b))
      (hnd' _ (hf2a.symm ▸ hnd2a)) (hnd' _ (hf2b.symm ▸ hnd2b)) hfe1 hfe2
    have hpair : s(d₁'.fst.1, d₁'.snd.1) = s(d₂'.fst.1, d₂'.snd.1) := by
      rcases Sym2.eq_iff.mp hedge' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
      · rw [congrArg Subtype.val h1, congrArg Subtype.val h2, Sym2.eq_swap]
    change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)
    rwa [hf1a, hf1b, hf2a, hf2b] at hpair

end SubmapAndFaces

section CanonicalLimitMap

variable {V : Type u}

/-- Predicate stating that a finite spherical `IsSubdivThreeConn` subgraph `(W, H, M_H)` extends a
base cover `(W₀, H₀, M₀)`, covers `S` and all incident `G`-edges, and matches `M₀` at a pinned
base dart `d₀`. -/
def IsOrientedCover (G : SimpleGraph V) {W₀ : Finset V} {H₀ : SimpleGraph W₀}
    (M₀ : RotationMap H₀) (d₀ : H₀.Dart) (S : Finset V)
    (W : Finset V) (H : SimpleGraph W) (M_H : RotationMap H) : Prop :=
  ∃ hext : SubgraphExtends H₀ H,
    IsSubdivThreeConn H ∧ H ≤ G.induce (W : Set V) ∧ S ⊆ W ∧
    (∀ (u : W) (v : V), u.1 ∈ S → G.Adj u.1 v → ∃ hv : v ∈ W, H.Adj u ⟨v, hv⟩) ∧
    M_H.IsSpherical ∧
    (M_H.rot ⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩),
      hext.2 _ _ d₀.adj⟩).snd.1 = (M₀.rot d₀).snd.1

/-- Existence of a canonical rotation map `M : RotationMap G` for any infinite locally finite
3-vertex-connected Wagner-planar graph `G`, together with local finite spherical agreement,
automorphism invariance, distinct opposite faces, no parallel dual edges, and $\mathbb{F}_2$
Dual Cycle Separation. -/
theorem exists_canonical_rotationMap [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ M : RotationMap G,
      (∀ f : G ≃g G, M.mapIso f = M ∨ M.mapIso f = M.reverse) ∧
      (∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm) ∧
      (∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ → M.faceOf d₁.symm = M.faceOf d₂.symm →
        d₁.edge = d₂.edge) ∧
      (∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
        walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U)) := by
  classical
  -- Step 1: Build base cover (W₀, H₀, M₀) covering all G-neighbors of a pinned vertex v₀.
  let v₀ : V := Nonempty.some inferInstance
  obtain ⟨W_init, H_init, hH_init, hG_init⟩ := exists_base_subdivThreeConn h3
  obtain ⟨W₀, H₀, _, hH₀, hG₀, hv₀W₀_sub, hstar₀⟩ :=
    exists_subdivThreeConn_extend h3 hH_init hG_init {v₀}
  have hv₀W₀ : v₀ ∈ W₀ := hv₀W₀_sub (Finset.mem_singleton_self v₀)
  obtain ⟨M₀, hM₀⟩ := hH₀.exists_spherical_rotationMap (hplan.of_le_induce hG₀)
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, ha₁, ha₂, ha₃⟩ :=
    exists_three_neighbors_of_isVertexConnected_three h3 v₀
  obtain ⟨hw1W₀, hH₀_1⟩ := hstar₀ ⟨v₀, hv₀W₀⟩ w₁ (Finset.mem_singleton_self v₀) ha₁
  obtain ⟨hw2W₀, hH₀_2⟩ := hstar₀ ⟨v₀, hv₀W₀⟩ w₂ (Finset.mem_singleton_self v₀) ha₂
  obtain ⟨hw3W₀, hH₀_3⟩ := hstar₀ ⟨v₀, hv₀W₀⟩ w₃ (Finset.mem_singleton_self v₀) ha₃
  let d₀ : H₀.Dart := ⟨(⟨v₀, hv₀W₀⟩, ⟨w₁, hw1W₀⟩), hH₀_1⟩
  have hrot₀_ne : (M₀.rot d₀).snd.1 ≠ (M₀.reverse.rot d₀).snd.1 := by
    have hne := M₀.rot_ne_reverse_rot_of_three_neighbors (d := d₀)
      (fun h' ↦ hw12 (congrArg Subtype.val h'))
      (fun h' ↦ hw13 (congrArg Subtype.val h'))
      (fun h' ↦ hw23 (congrArg Subtype.val h')) hH₀_1 hH₀_2 hH₀_3
    intro heq
    apply hne
    apply Dart.ext
    apply Prod.ext
    · rw [M₀.fst_rot, M₀.reverse.fst_rot]
    · exact Subtype.ext heq
  -- Helper: any spherical map on H extending H₀ agrees with M₀ or M₀.reverse at d₀.
  have hrestrict_base : ∀ {W : Finset V} {H : SimpleGraph W} (hext : SubgraphExtends H₀ H)
      (hG : H ≤ G.induce (W : Set V)) {M_H : RotationMap H}, M_H.IsSpherical →
      let d₀' : H.Dart := ⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩),
        hext.2 _ _ d₀.adj⟩
      (M_H.rot d₀').snd.1 = (M₀.rot d₀).snd.1 ∨
        (M_H.rot d₀').snd.1 = (M₀.reverse.rot d₀).snd.1 := by
    intro W H hext hG M_H hM_H
    obtain ⟨M₀', hM₀', hagree⟩ := hM_H.exists_submap_of_subgraphExtends hext
    have hstar_d0 : ∀ w : W, H.Adj ⟨d₀.fst.1, hext.1 d₀.fst.2⟩ w →
        ∃ hw : w.1 ∈ W₀, H₀.Adj d₀.fst ⟨w.1, hw⟩ := by
      intro w hw
      exact hstar₀ ⟨v₀, hv₀W₀⟩ w.1 (Finset.mem_singleton_self v₀) (hG hw)
    have hEq := hagree d₀ hstar_d0
    rcases hH₀.eq_or_eq_reverse hM₀' hM₀ with rfl | rfl
    · exact Or.inl hEq.symm
    · exact Or.inr hEq.symm
  -- Helper: uniqueness of spherical orientation on H matching M₀ at d₀.
  have hunique_orient : ∀ {W : Finset V} {H : SimpleGraph W} (hext : SubgraphExtends H₀ H)
      (hH : IsSubdivThreeConn H) {M₁ M₂ : RotationMap H},
      M₁.IsSpherical → M₂.IsSpherical →
      let d₀' : H.Dart := ⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩),
        hext.2 _ _ d₀.adj⟩
      (M₁.rot d₀').snd.1 = (M₀.rot d₀).snd.1 →
      (M₂.rot d₀').snd.1 = (M₀.rot d₀).snd.1 → M₁ = M₂ := by
    intro W H hext hH M₁ M₂ hM₁ hM₂ d₀' h1 h2
    rcases hH.eq_or_eq_reverse hM₁ hM₂ with rfl | hrev
    · rfl
    · exfalso
      -- M₁ = M₂.reverse, so at d₀' both M₁.rot and M₁.rot⁻¹ equal M₀.rot d₀!
      have hsq : M₁.rot d₀' = M₁.reverse.rot d₀' := by
        apply Dart.ext; apply Prod.ext
        · rw [M₁.fst_rot, M₁.reverse.fst_rot]
        · apply Subtype.ext
          rw [h1]
          have h2' : (M₂.rot d₀').snd.1 = (M₁.reverse.rot d₀').snd.1 := by
            rw [hrev, RotationMap.reverse_reverse]
          exact h2.symm.trans h2'
      exact M₁.rot_ne_reverse_rot_of_three_neighbors (d := d₀')
        (fun h' ↦ hw12 (congrArg Subtype.val h'))
        (fun h' ↦ hw13 (congrArg Subtype.val h'))
        (fun h' ↦ hw23 (congrArg Subtype.val h'))
        (hext.2 _ _ hH₀_1) (hext.2 _ _ hH₀_2) (hext.2 _ _ hH₀_3) hsq
  -- Step 2: Every finite S has an oriented cover.
  have hex_cover : ∀ S : Finset V, ∃ (W : Finset V) (H : SimpleGraph W) (M_H : RotationMap H),
      IsOrientedCover G M₀ d₀ S W H M_H := by
    intro S
    obtain ⟨W, H, hext, hH, hG, hSW, hstar⟩ := exists_subdivThreeConn_extend h3 hH₀ hG₀ S
    obtain ⟨M_H, hM_H⟩ := hH.exists_spherical_rotationMap (hplan.of_le_induce hG)
    rcases hrestrict_base hext hG hM_H with hpos | hneg
    · exact ⟨W, H, M_H, hext, hH, hG, hSW, hstar, hM_H, hpos⟩
    · refine ⟨W, H, M_H.reverse, hext, hH, hG, hSW, hstar, hM_H.reverse, ?_⟩
      -- If M_H agrees with M₀.reverse at d₀, then M_H.reverse agrees with M₀ at d₀!
      obtain ⟨M₀', hM₀', hagree⟩ := hM_H.reverse.exists_submap_of_subgraphExtends hext
      have hstar_d0 : ∀ w : W, H.Adj ⟨d₀.fst.1, hext.1 d₀.fst.2⟩ w →
          ∃ hw : w.1 ∈ W₀, H₀.Adj d₀.fst ⟨w.1, hw⟩ := fun w hw ↦
        hstar₀ ⟨v₀, hv₀W₀⟩ w.1 (Finset.mem_singleton_self v₀) (hG hw)
      have hEq := hagree d₀ hstar_d0
      rcases hH₀.eq_or_eq_reverse hM₀' hM₀ with rfl | rfl
      · exact hEq.symm
      · exfalso
        -- Then BOTH M_H.rot and M_H.reverse.rot map d₀' to M₀.reverse.rot d₀
        have hsame : M_H.rot ⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩),
            hext.2 _ _ d₀.adj⟩ =
            M_H.reverse.rot ⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩),
              hext.2 _ _ d₀.adj⟩ := by
          apply Dart.ext; apply Prod.ext
          · rw [M_H.fst_rot, M_H.reverse.fst_rot]
          · exact Subtype.ext (hneg.trans hEq)
        exact M_H.rot_ne_reverse_rot_of_three_neighbors
          (fun h' ↦ hw12 (congrArg Subtype.val h'))
          (fun h' ↦ hw13 (congrArg Subtype.val h'))
          (fun h' ↦ hw23 (congrArg Subtype.val h'))
          (hext.2 _ _ hH₀_1) (hext.2 _ _ hH₀_2) (hext.2 _ _ hH₀_3) hsame
  -- Step 3: Consistency across any two oriented covers at any dart based in both covered sets.
  have hconsistent : ∀ {S₁ S₂ W₁ W₂ : Finset V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
      {M₁ : RotationMap H₁} {M₂ : RotationMap H₂},
      IsOrientedCover G M₀ d₀ S₁ W₁ H₁ M₁ → IsOrientedCover G M₀ d₀ S₂ W₂ H₂ M₂ →
      ∀ (d : G.Dart) (h1a : d.fst ∈ W₁) (h1b : d.snd ∈ W₁)
        (hadj1 : H₁.Adj ⟨d.fst, h1a⟩ ⟨d.snd, h1b⟩)
        (h2a : d.fst ∈ W₂) (h2b : d.snd ∈ W₂)
        (hadj2 : H₂.Adj ⟨d.fst, h2a⟩ ⟨d.snd, h2b⟩),
        d.fst ∈ S₁ → d.fst ∈ S₂ →
        (M₁.rot ⟨(⟨d.fst, h1a⟩, ⟨d.snd, h1b⟩), hadj1⟩).snd.1 =
          (M₂.rot ⟨(⟨d.fst, h2a⟩, ⟨d.snd, h2b⟩), hadj2⟩).snd.1 := by
    intro S₁ S₂ W₁ W₂ H₁ H₂ M₁ M₂ hc1 hc2 d h1a h1b hadj1 h2a h2b hadj2 hd1 hd2
    obtain ⟨hext1, hH₁, hG₁, hS1, hstar1, hM₁, hor1⟩ := hc1
    obtain ⟨hext2, hH₂, hG₂, hS2, hstar2, hM₂, hor2⟩ := hc2
    obtain ⟨W₃, H₃, M₃, hext3, hH₃, hG₃, hS3, hstar3, hM₃, hor3⟩ := hex_cover (W₁ ∪ W₂)
    have h13 : SubgraphExtends H₁ H₃ := by
      refine ⟨Finset.subset_union_left.trans hS3, fun u v huv ↦ ?_⟩
      obtain ⟨hv3, hadj3⟩ := hstar3 ⟨u.1, (Finset.subset_union_left.trans hS3) u.2⟩ v.1
        (Finset.mem_union_left W₂ u.2) (hG₁ huv)
      exact hadj3
    have h23 : SubgraphExtends H₂ H₃ := by
      refine ⟨Finset.subset_union_right.trans hS3, fun u v huv ↦ ?_⟩
      obtain ⟨hv3, hadj3⟩ := hstar3 ⟨u.1, (Finset.subset_union_right.trans hS3) u.2⟩ v.1
        (Finset.mem_union_right W₁ u.2) (hG₂ huv)
      exact hadj3
    obtain ⟨M₁', hM₁', hagree1⟩ := hM₃.exists_submap_of_subgraphExtends h13
    obtain ⟨M₂', hM₂', hagree2⟩ := hM₃.exists_submap_of_subgraphExtends h23
    have hor1' : (M₁'.rot ⟨(⟨d₀.fst.1, hext1.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext1.1 d₀.snd.2⟩),
        hext1.2 _ _ d₀.adj⟩).snd.1 = (M₀.rot d₀).snd.1 := by
      rw [hagree1 _ (fun w hw ↦ by
        obtain ⟨hw0, h0⟩ := hstar₀ ⟨v₀, hv₀W₀⟩ w.1 (Finset.mem_singleton_self v₀) (hG₃ hw)
        exact ⟨hext1.1 hw0, hext1.2 _ _ h0⟩)]
      exact hor3
    have hor2' : (M₂'.rot ⟨(⟨d₀.fst.1, hext2.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext2.1 d₀.snd.2⟩),
        hext2.2 _ _ d₀.adj⟩).snd.1 = (M₀.rot d₀).snd.1 := by
      rw [hagree2 _ (fun w hw ↦ by
        obtain ⟨hw0, h0⟩ := hstar₀ ⟨v₀, hv₀W₀⟩ w.1 (Finset.mem_singleton_self v₀) (hG₃ hw)
        exact ⟨hext2.1 hw0, hext2.2 _ _ h0⟩)]
      exact hor3
    have hM1_eq : M₁' = M₁ := hunique_orient hext1 hH₁ hM₁' hM₁ hor1' hor1
    have hM2_eq : M₂' = M₂ := hunique_orient hext2 hH₂ hM₂' hM₂ hor2' hor2
    have ha1 := hagree1 ⟨(⟨d.fst, h1a⟩, ⟨d.snd, h1b⟩), hadj1⟩ (fun w hw ↦
      hstar1 ⟨d.fst, h1a⟩ w.1 hd1 (hG₃ hw))
    have ha2 := hagree2 ⟨(⟨d.fst, h2a⟩, ⟨d.snd, h2b⟩), hadj2⟩ (fun w hw ↦
      hstar2 ⟨d.fst, h2a⟩ w.1 hd2 (hG₃ hw))
    rw [← hM1_eq, ← hM2_eq, ha1, ha2]
  -- Step 4: Construct the canonical limit RotationMap G.
  let coverW : Finset V → Finset V := fun S ↦ (hex_cover S).choose
  let coverH : ∀ S : Finset V, SimpleGraph (coverW S) := fun S ↦ (hex_cover S).choose_spec.choose
  let coverM : ∀ S : Finset V, RotationMap (coverH S) :=
    fun S ↦ (hex_cover S).choose_spec.choose_spec.choose
  have hcover : ∀ S : Finset V, IsOrientedCover G M₀ d₀ S (coverW S) (coverH S) (coverM S) :=
    fun S ↦ (hex_cover S).choose_spec.choose_spec.choose_spec
  let rotVal : G.Dart → G.Dart := fun d ↦
    let S : Finset V := {d.fst}
    let hc := hcover S
    let h1 : d.fst ∈ coverW S := hc.2.2.2.1 (Finset.mem_singleton_self d.fst)
    let hst := hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd (Finset.mem_singleton_self d.fst) d.adj
    let dH : (coverH S).Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, hst.choose⟩), hst.choose_spec⟩
    let dH' := (coverM S).rot dH
    have hadj' : (coverH S).Adj dH.fst dH'.snd := (coverM S).fst_rot dH ▸ dH'.adj
    ⟨(d.fst, dH'.snd.1), hc.2.2.1 hadj'⟩
  have hrotVal_eq : ∀ {S W : Finset V} {H : SimpleGraph W} {M_H : RotationMap H},
      IsOrientedCover G M₀ d₀ S W H M_H →
      ∀ (d : G.Dart) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W) (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
        d.fst ∈ S →
        (rotVal d).snd = (M_H.rot ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩).snd.1 := by
    intro S W H M_H hc d h1 h2 hadj hdS
    exact hconsistent (hcover {d.fst}) hc d _ _ _ h1 h2 hadj (Finset.mem_singleton_self d.fst) hdS
  have hrotVal_fst : ∀ d : G.Dart, (rotVal d).fst = d.fst := fun _ ↦ rfl
  let rotInvVal : G.Dart → G.Dart := fun d ↦
    let S : Finset V := {d.fst}
    let hc := hcover S
    let h1 : d.fst ∈ coverW S := hc.2.2.2.1 (Finset.mem_singleton_self d.fst)
    let hst := hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd (Finset.mem_singleton_self d.fst) d.adj
    let dH : (coverH S).Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, hst.choose⟩), hst.choose_spec⟩
    let dH' := (coverM S).rot⁻¹ dH
    have hadj' : (coverH S).Adj dH.fst dH'.snd := (coverM S).fst_rot_inv dH ▸ dH'.adj
    ⟨(d.fst, dH'.snd.1), hc.2.2.1 hadj'⟩
  have hrot_left : Function.LeftInverse rotInvVal rotVal := by
    intro d
    let S : Finset V := {d.fst}
    let hc := hcover S
    have h1 : d.fst ∈ coverW S := hc.2.2.2.1 (Finset.mem_singleton_self d.fst)
    have h2 : d.snd ∈ coverW S := (hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd
      (Finset.mem_singleton_self d.fst) d.adj).choose
    have hadj : (coverH S).Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩ := (hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd
      (Finset.mem_singleton_self d.fst) d.adj).choose_spec
    let dH : (coverH S).Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
    apply Dart.ext; apply Prod.ext
    · rfl
    · have hlift_eq : ∀ (h1' : (rotVal d).fst ∈ coverW {(rotVal d).fst})
          (h2' : (rotVal d).snd ∈ coverW {(rotVal d).fst})
          (hadj' : (coverH {(rotVal d).fst}).Adj ⟨(rotVal d).fst, h1'⟩ ⟨(rotVal d).snd, h2'⟩),
          (⟨(⟨(rotVal d).fst, h1'⟩, ⟨(rotVal d).snd, h2'⟩), hadj'⟩ : (coverH S).Dart) =
            (coverM S).rot dH := by
        intro h1' h2' hadj'
        apply Dart.ext; apply Prod.ext
        · exact Subtype.ext (congrArg Subtype.val ((coverM S).fst_rot dH).symm)
        · exact Subtype.ext rfl
      change ((coverM S).rot⁻¹ _).snd.1 = d.snd
      rw [hlift_eq]
      exact congrArg (fun x : (coverH S).Dart ↦ x.snd.1) ((coverM S).rot.symm_apply_apply dH)
  have hrot_right : Function.RightInverse rotInvVal rotVal := by
    intro d
    let S : Finset V := {d.fst}
    let hc := hcover S
    have h1 : d.fst ∈ coverW S := hc.2.2.2.1 (Finset.mem_singleton_self d.fst)
    have h2 : d.snd ∈ coverW S := (hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd
      (Finset.mem_singleton_self d.fst) d.adj).choose
    have hadj : (coverH S).Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩ := (hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd
      (Finset.mem_singleton_self d.fst) d.adj).choose_spec
    let dH : (coverH S).Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
    apply Dart.ext; apply Prod.ext
    · rfl
    · have hlift_eq : ∀ (h1' : (rotInvVal d).fst ∈ coverW {(rotInvVal d).fst})
          (h2' : (rotInvVal d).snd ∈ coverW {(rotInvVal d).fst})
          (hadj' : (coverH {(rotInvVal d).fst}).Adj
            ⟨(rotInvVal d).fst, h1'⟩ ⟨(rotInvVal d).snd, h2'⟩),
          (⟨(⟨(rotInvVal d).fst, h1'⟩, ⟨(rotInvVal d).snd, h2'⟩), hadj'⟩ : (coverH S).Dart) =
            (coverM S).rot⁻¹ dH := by
        intro h1' h2' hadj'
        apply Dart.ext; apply Prod.ext
        · exact Subtype.ext (congrArg Subtype.val ((coverM S).fst_rot_inv dH).symm)
        · exact Subtype.ext rfl
      change ((coverM S).rot _).snd.1 = d.snd
      rw [hlift_eq]
      exact congrArg (fun x : (coverH S).Dart ↦ x.snd.1) ((coverM S).rot.apply_symm_apply dH)
  let M : RotationMap G :=
    { rot := ⟨rotVal, rotInvVal, hrot_left, hrot_right⟩
      fst_rot := hrotVal_fst
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        let S : Finset V := {d₁.fst}
        let hc := hcover S
        have h1 : d₁.fst ∈ coverW S := hc.2.2.2.1 (Finset.mem_singleton_self d₁.fst)
        have h2a : d₂.fst ∈ coverW S := hfst ▸ h1
        obtain ⟨h1b, hadj1⟩ := hc.2.2.2.2.1 ⟨d₁.fst, h1⟩ d₁.snd
          (Finset.mem_singleton_self d₁.fst) d₁.adj
        obtain ⟨h2b, hadj2⟩ := hc.2.2.2.2.1 ⟨d₂.fst, h2a⟩ d₂.snd
          (by simp [S, hfst]) d₂.adj
        let d₁H : (coverH S).Dart := ⟨(⟨d₁.fst, h1⟩, ⟨d₁.snd, h1b⟩), hadj1⟩
        let d₂H : (coverH S).Dart := ⟨(⟨d₂.fst, h2a⟩, ⟨d₂.snd, h2b⟩), hadj2⟩
        obtain ⟨k, hk⟩ := (coverM S).sameCycle_rot (d₁ := d₁H) (d₂ := d₂H) (Subtype.ext hfst)
        refine ⟨k, ?_⟩
        -- Prove by induction on k : ℤ that M.rot^k agrees with (coverM S).rot^k on darts at d₁.fst
        have hstep : ∀ (x : G.Dart) (hx : x.fst = d₁.fst) (xH : (coverH S).Dart),
            xH.fst.1 = x.fst → xH.snd.1 = x.snd →
            ((coverM S).rot xH).snd.1 = (rotVal x).snd := by
          intro x hx xH hf hs
          have hfx : xH.fst = ⟨x.fst, hx.symm ▸ h1⟩ := Subtype.ext hf
          have hsx : xH.snd = ⟨x.snd, hs ▸ xH.snd.2⟩ := Subtype.ext hs
          have hEq : xH = ⟨(⟨x.fst, hx.symm ▸ h1⟩, ⟨x.snd, hs ▸ xH.snd.2⟩),
              by rw [← hfx, ← hsx]; exact xH.adj⟩ := Dart.ext _ _ (Prod.ext hfx hsx)
          rw [hEq, ← hrotVal_eq hc x (hx.symm ▸ h1) (hs ▸ xH.snd.2) _ (by simp [S, hx])]
        have hpow : ∀ (m : ℤ),
            (((⟨rotVal, rotInvVal, hrot_left, hrot_right⟩ : Equiv.Perm G.Dart) ^ m) d₁).fst =
              d₁.fst ∧
            (((⟨rotVal, rotInvVal, hrot_left, hrot_right⟩ : Equiv.Perm G.Dart) ^ m) d₁).snd =
              (((coverM S).rot ^ m) d₁H).snd.1 := by
          intro m
          let ρ : Equiv.Perm G.Dart := ⟨rotVal, rotInvVal, hrot_left, hrot_right⟩
          induction m using Int.induction_on with
          | zero => exact ⟨rfl, rfl⟩
          | succ n ih =>
            obtain ⟨ihf, ihs⟩ := ih
            have hf' : (ρ ^ ((n : ℤ) + 1)) d₁ = rotVal ((ρ ^ (n : ℤ)) d₁) := by
              rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rfl
            rw [hf']
            refine ⟨ihf, ?_⟩
            rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            have hfst_n : (((coverM S).rot ^ (n : ℤ)) d₁H).fst.1 = ((ρ ^ (n : ℤ)) d₁).fst := by
              rw [(coverM S).fst_rot_zpow, ihf]
            exact (hstep _ ihf _ hfst_n ihs.symm).symm
          | pred n ih =>
            obtain ⟨ihf, ihs⟩ := ih
            have hprev_eq : rotVal ((ρ ^ (-(n : ℤ) - 1)) d₁) = (ρ ^ (-(n : ℤ))) d₁ := by
              change ρ ((ρ ^ (-(n : ℤ) - 1)) d₁) = (ρ ^ (-(n : ℤ))) d₁
              rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
                show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
            have hf' : ((ρ ^ (-(n : ℤ) - 1)) d₁).fst = d₁.fst := by
              rw [← hrotVal_fst ((ρ ^ (-(n : ℤ) - 1)) d₁), hprev_eq, ihf]
            refine ⟨hf', ?_⟩
            -- Apply M_S.rot to both sides; they map to the same dart in H_S!
            have h1_prev : ((ρ ^ (-(n : ℤ) - 1)) d₁).fst ∈ coverW S := hf'.symm ▸ h1
            obtain ⟨h2_prev, hadj_prev⟩ := hc.2.2.2.2.1 ⟨_, h1_prev⟩
              ((ρ ^ (-(n : ℤ) - 1)) d₁).snd (by simp [S, hf']) ((ρ ^ (-(n : ℤ) - 1)) d₁).adj
            let dp : (coverH S).Dart := ⟨(⟨_, h1_prev⟩, ⟨_, h2_prev⟩), hadj_prev⟩
            have hdp_rot : (coverM S).rot dp = ((coverM S).rot ^ (-(n : ℤ))) d₁H := by
              apply Dart.ext; apply Prod.ext
              · apply Subtype.ext
                rw [(coverM S).fst_rot, (coverM S).fst_rot_zpow]
                exact hf'
              · apply Subtype.ext
                rw [hstep _ hf' dp rfl rfl, hprev_eq, ihs]
            have hdp_eq : dp = ((coverM S).rot ^ (-(n : ℤ) - 1)) d₁H := by
              apply (coverM S).rot.injective
              rw [hdp_rot, ← Equiv.Perm.mul_apply, ← zpow_one_add,
                show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
            exact congrArg (fun z : (coverH S).Dart ↦ z.snd.1) hdp_eq
        obtain ⟨hf_k, hs_k⟩ := hpow k
        apply Dart.ext; apply Prod.ext
        · exact hf_k.trans hfst
        · rw [hs_k, hk] }
  -- Local agreement lemma for M
  have hM_agree : ∀ {S W : Finset V} {H : SimpleGraph W} {M_H : RotationMap H},
      IsOrientedCover G M₀ d₀ S W H M_H →
      ∀ (d : G.Dart) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W) (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
        d.fst ∈ S →
        (M.rot d).snd = (M_H.rot ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩).snd.1 :=
    fun hc d h1 h2 hadj hdS ↦ hrotVal_eq hc d h1 h2 hadj hdS
  -- Local facePerm agreement: if d.snd ∈ S, then M.facePerm d agrees with M_H.facePerm
  have hM_facePerm_agree : ∀ {S W : Finset V} {H : SimpleGraph W} {M_H : RotationMap H},
      IsOrientedCover G M₀ d₀ S W H M_H →
      ∀ (d : G.Dart) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W) (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
        d.snd ∈ S →
        (M.facePerm d).fst = (M_H.facePerm ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩).fst.1 ∧
        (M.facePerm d).snd = (M_H.facePerm ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩).snd.1 := by
    intro S W H M_H hc d h1 h2 hadj hd2
    refine ⟨?_, ?_⟩
    · rw [M.fst_facePerm, M_H.fst_facePerm]
    · exact hM_agree hc d.symm h2 h1 hadj.symm hd2
  -- Helper: lifting iterates of M.facePerm into any oriented cover of all visited vertices.
  have hM_facePerm_iter : ∀ (d : G.Dart) (k : ℕ) {S W : Finset V} {H : SimpleGraph W}
      {M_H : RotationMap H} (hc : IsOrientedCover G M₀ d₀ S W H M_H),
      (∀ i ≤ k, ((M.facePerm^[i]) d).fst ∈ S ∧ ((M.facePerm^[i]) d).snd ∈ S) →
      ∀ (i : ℕ) (hi : i ≤ k) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W)
        (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
        let dH : H.Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
        ((M_H.facePerm^[i]) dH).fst.1 = ((M.facePerm^[i]) d).fst ∧
        ((M_H.facePerm^[i]) dH).snd.1 = ((M.facePerm^[i]) d).snd := by
    intro d k S W H M_H hc hS i hi h1 h2 hadj
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hi)
      dsimp only
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let xm := (M.facePerm^[m]) d
      let xmH := (M_H.facePerm^[m]) ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
      have hxm1 : xm.fst ∈ W := ih1 ▸ xmH.fst.2
      have hxm2 : xm.snd ∈ W := ih2 ▸ xmH.snd.2
      have hxmadj : H.Adj ⟨xm.fst, hxm1⟩ ⟨xm.snd, hxm2⟩ := by
        have hfx : xmH.fst = ⟨xm.fst, hxm1⟩ := Subtype.ext ih1
        have hsx : xmH.snd = ⟨xm.snd, hxm2⟩ := Subtype.ext ih2
        rw [← hfx, ← hsx]; exact xmH.adj
      have hxm_eq : xmH = ⟨(⟨xm.fst, hxm1⟩, ⟨xm.snd, hxm2⟩), hxmadj⟩ :=
        Dart.ext _ _ (Prod.ext (Subtype.ext ih1) (Subtype.ext ih2))
      have hag := hM_facePerm_agree hc xm hxm1 hxm2 hxmadj (hS m (Nat.le_of_succ_le hi)).2
      change (M_H.facePerm xmH).fst.1 = (M.facePerm xm).fst ∧
        (M_H.facePerm xmH).snd.1 = (M.facePerm xm).snd
      rw [hxm_eq]
      exact ⟨hag.1.symm, hag.2.symm⟩
  -- Step 5: Prove all 4 properties of M!
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · -- Property 1: Automorphism invariance: M.mapIso f = M ∨ M.mapIso f = M.reverse
    intro f
    let d₀G : G.Dart := ⟨(v₀, w₁), ha₁⟩
    -- Check whether M.mapIso f agrees with M or M.reverse at isoDartEquiv f d₀G
    have hlocal_iso : ∀ d : G.Dart,
        ((M.mapIso f).rot (RotationMap.isoDartEquiv f d₀G) =
          M.rot (RotationMap.isoDartEquiv f d₀G) →
          (M.mapIso f).rot (RotationMap.isoDartEquiv f d) =
            M.rot (RotationMap.isoDartEquiv f d)) ∧
        ((M.mapIso f).rot (RotationMap.isoDartEquiv f d₀G) =
          M.reverse.rot (RotationMap.isoDartEquiv f d₀G) →
          (M.mapIso f).rot (RotationMap.isoDartEquiv f d) =
            M.reverse.rot (RotationMap.isoDartEquiv f d)) ∧
        ((M.mapIso f).rot (RotationMap.isoDartEquiv f d₀G) =
          M.rot (RotationMap.isoDartEquiv f d₀G) ∨
          (M.mapIso f).rot (RotationMap.isoDartEquiv f d₀G) =
            M.reverse.rot (RotationMap.isoDartEquiv f d₀G)) := by
      intro d
      obtain ⟨W₁, H₁, M₁, hext1, hH₁, hG₁, hS1, hstar1, hM₁, hor1⟩ := hex_cover {v₀, d.fst}
      let W₁f : Finset V := W₁.image f
      let eW : W₁ ≃ W₁f :=
        { toFun x := ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
          invFun y := ⟨f.symm y.1, by
            obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp y.2
            have : f.symm y.1 = x := by rw [← hfx]; simp
            rwa [this]⟩
          left_inv x := Subtype.ext (f.symm_apply_apply x.1)
          right_inv y := Subtype.ext (f.apply_symm_apply y.1) }
      let H₁f : SimpleGraph W₁f := SimpleGraph.comap eW.symm H₁
      let eIso : H₁ ≃g H₁f :=
        { toEquiv := eW
          map_rel_iff' := fun {a b} ↦ by
            change H₁.Adj (eW.symm (eW a)) (eW.symm (eW b)) ↔ H₁.Adj a b
            simp }
      have hG₁f : H₁f ≤ G.induce (W₁f : Set V) := by
        intro a b hab
        have h1 : G.Adj (eW.symm a).1 (eW.symm b).1 := hG₁ hab
        have hf1 : f (eW.symm a).1 = a.1 := f.apply_symm_apply a.1
        have hf2 : f (eW.symm b).1 = b.1 := f.apply_symm_apply b.1
        change G.Adj a.1 b.1
        rw [← hf1, ← hf2]
        exact f.map_rel_iff.mpr h1
      obtain ⟨W₂, H₂, M₂, hext2, hH₂, hG₂, hS2, hstar2, hM₂, hor2⟩ := hex_cover W₁f
      have h1f2 : SubgraphExtends H₁f H₂ := by
        refine ⟨hS2, fun a b hab ↦ ?_⟩
        obtain ⟨hb2, hadj2⟩ := hstar2 ⟨a.1, hS2 a.2⟩ b.1 a.2 (hG₁f hab)
        exact hadj2
      obtain ⟨M₁f, hM₁f, hagree_f⟩ := hM₂.exists_submap_of_subgraphExtends h1f2
      let M₁' : RotationMap H₁ := M₁f.mapIso eIso.symm
      have hM₁' : M₁'.IsSpherical := hM₁f.mapIso eIso.symm
      -- Show M₁' agrees with (M.mapIso f⁻¹) at every vertex x ∈ {v₀, d.fst}
      have hM₁'_at : ∀ (x : G.Dart) (hx : x.fst ∈ ({v₀, d.fst} : Finset V)),
          ∃ (h1 : x.fst ∈ W₁) (h2 : x.snd ∈ W₁) (hadj : H₁.Adj ⟨x.fst, h1⟩ ⟨x.snd, h2⟩),
            f (M₁'.rot ⟨(⟨x.fst, h1⟩, ⟨x.snd, h2⟩), hadj⟩).snd.1 =
              (M.rot (RotationMap.isoDartEquiv f x)).snd ∧
            (M₁.rot ⟨(⟨x.fst, h1⟩, ⟨x.snd, h2⟩), hadj⟩).snd.1 = (M.rot x).snd ∧
            (M₁.reverse.rot ⟨(⟨x.fst, h1⟩, ⟨x.snd, h2⟩), hadj⟩).snd.1 =
              (M.reverse.rot x).snd := by
        intro x hx
        have h1 : x.fst ∈ W₁ := hS1 hx
        obtain ⟨h2, hadj⟩ := hstar1 ⟨x.fst, h1⟩ x.snd hx x.adj
        refine ⟨h1, h2, hadj, ?_, ?_, ?_⟩
        · let dx : H₁.Dart := ⟨(⟨x.fst, h1⟩, ⟨x.snd, h2⟩), hadj⟩
          let dxf : H₁f.Dart := RotationMap.isoDartEquiv eIso dx
          have hstar_f : ∀ w : W₂, H₂.Adj ⟨dxf.fst.1, h1f2.1 dxf.fst.2⟩ w →
              ∃ hw : w.1 ∈ W₁f, H₁f.Adj dxf.fst ⟨w.1, hw⟩ := by
            intro w hw
            have hGw : G.Adj (f x.fst) w.1 := hG₂ hw
            have hGu : G.Adj x.fst (f.symm w.1) := by
              have := f.symm.map_rel_iff.mpr hGw
              simpa using this
            obtain ⟨hu1, hadju⟩ := hstar1 ⟨x.fst, h1⟩ (f.symm w.1) hx hGu
            refine ⟨Finset.mem_image.mpr ⟨f.symm w.1, hu1, f.apply_symm_apply w.1⟩, ?_⟩
            change H₁.Adj (eW.symm (eW ⟨x.fst, h1⟩)) (eW.symm ⟨w.1, _⟩)
            rw [eW.symm_apply_apply]
            exact hadju
          have hag1 := hagree_f dxf hstar_f
          have hag2 : (M.rot (RotationMap.isoDartEquiv f x)).snd =
              (M₂.rot ⟨(⟨dxf.fst.1, h1f2.1 dxf.fst.2⟩, ⟨dxf.snd.1, h1f2.1 dxf.snd.2⟩),
                h1f2.2 _ _ dxf.adj⟩).snd.1 :=
            hM_agree ⟨hext2, hH₂, hG₂, hS2, hstar2, hM₂, hor2⟩ (RotationMap.isoDartEquiv f x)
              (h1f2.1 dxf.fst.2) (h1f2.1 dxf.snd.2) (h1f2.2 _ _ dxf.adj) dxf.fst.2
          have hrot_eq : f (M₁'.rot dx).snd.1 = (M₁f.rot dxf).snd.1 := by
            change f (eIso.symm ((M₁f.rot (RotationMap.isoDartEquiv eIso dx)).snd)).1 = _
            exact f.apply_symm_apply _
          rw [hrot_eq, hag1, ← hag2]
        · exact (hM_agree ⟨hext1, hH₁, hG₁, hS1, hstar1, hM₁, hor1⟩ x h1 h2 hadj hx).symm
        · -- Agreement of M₁.reverse.rot and M.reverse.rot at x
          let dx : H₁.Dart := ⟨(⟨x.fst, h1⟩, ⟨x.snd, h2⟩), hadj⟩
          let y : G.Dart := M.reverse.rot x
          have hy_fst : y.fst = x.fst := M.reverse.fst_rot x
          have hy_adj : G.Adj x.fst y.snd := hy_fst ▸ y.adj
          obtain ⟨hy2, hadjy⟩ := hstar1 ⟨x.fst, h1⟩ y.snd hx hy_adj
          let dy : H₁.Dart := ⟨(⟨x.fst, h1⟩, ⟨y.snd, hy2⟩), hadjy⟩
          have hrot_y : M₁.rot dy = dx := by
            apply Dart.ext; apply Prod.ext
            · exact M₁.fst_rot dy
            · apply Subtype.ext
              have hEq := hM_agree ⟨hext1, hH₁, hG₁, hS1, hstar1, hM₁, hor1⟩ y
                (hy_fst.symm ▸ h1) hy2 (by
                  have h1' : (⟨y.fst, hy_fst.symm ▸ h1⟩ : W₁) = ⟨x.fst, h1⟩ := Subtype.ext hy_fst
                  rw [h1']; exact hadjy) (hy_fst.symm ▸ hx)
              have hrot_inv : M.rot y = x := M.rot.apply_symm_apply x
              rw [hrot_inv] at hEq
              have hdy_eq : (⟨(⟨y.fst, hy_fst.symm ▸ h1⟩, ⟨y.snd, hy2⟩),
                  by have h1' : (⟨y.fst, hy_fst.symm ▸ h1⟩ : W₁) = ⟨x.fst, h1⟩ :=
                      Subtype.ext hy_fst
                     rw [h1']; exact hadjy⟩ : H₁.Dart) = dy :=
                Dart.ext _ _ (Prod.ext (Subtype.ext hy_fst) rfl)
              rw [hdy_eq] at hEq
              exact hEq.symm
          have hrev_eq : M₁.reverse.rot dx = dy := by
            rw [← hrot_y]; exact M₁.rot.symm_apply_apply dy
          rw [hrev_eq]
      have hmap_snd : ∀ x : G.Dart, ((M.mapIso f).rot (RotationMap.isoDartEquiv f x)).snd =
          f (M.rot x).snd := fun x ↦ by
        change (RotationMap.isoDartEquiv f (M.rot ((RotationMap.isoDartEquiv f).symm
          (RotationMap.isoDartEquiv f x)))).snd = _
        rw [Equiv.symm_apply_apply]; rfl
      rcases hH₁.eq_or_eq_reverse hM₁' hM₁ with hEq | hRev
      · have hpos_at : ∀ x : G.Dart, x.fst ∈ ({v₀, d.fst} : Finset V) →
            (M.mapIso f).rot (RotationMap.isoDartEquiv f x) =
              M.rot (RotationMap.isoDartEquiv f x) := by
          intro x hx
          obtain ⟨h1, h2, hadj, hfx, hmx, _⟩ := hM₁'_at x hx
          apply Dart.ext; apply Prod.ext
          · rw [(M.mapIso f).fst_rot, M.fst_rot]
          · rw [hmap_snd, ← hmx, ← hEq, hfx]
        have hpos0 := hpos_at d₀G (by simp [d₀G])
        have hposd := hpos_at d (by simp)
        refine ⟨fun _ ↦ hposd, fun hcontra ↦ ?_, Or.inl hpos0⟩
        exfalso
        have hne := M.rot_ne_reverse_rot_of_three_neighbors
          (d := RotationMap.isoDartEquiv f d₀G)
          (f.injective.ne hw12) (f.injective.ne hw13) (f.injective.ne hw23)
          (f.map_rel_iff.mpr ha₁) (f.map_rel_iff.mpr ha₂) (f.map_rel_iff.mpr ha₃)
        exact hne (hpos0.symm.trans hcontra)
      · have hneg_at : ∀ x : G.Dart, x.fst ∈ ({v₀, d.fst} : Finset V) →
            (M.mapIso f).rot (RotationMap.isoDartEquiv f x) =
              M.reverse.rot (RotationMap.isoDartEquiv f x) := by
          intro x hx
          have hx' : (M.rot x).fst ∈ ({v₀, d.fst} : Finset V) := by
            rw [M.fst_rot]; exact hx
          obtain ⟨h1, h2, hadj, hfx, _, hmrx⟩ := hM₁'_at (M.rot x) hx'
          have hrot_fx : M.rot (RotationMap.isoDartEquiv f (M.rot x)) =
              RotationMap.isoDartEquiv f x := by
            apply Dart.ext; apply Prod.ext
            · rw [M.fst_rot]
              change f (M.rot x).fst = f x.fst
              rw [M.fst_rot]
            · rw [← hfx, hRev, hmrx]
              change f (M.rot⁻¹ (M.rot x)).snd = f x.snd
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          have hinv := congrArg (fun z ↦ M.rot⁻¹ z) hrot_fx
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hinv
          change RotationMap.isoDartEquiv f (M.rot ((RotationMap.isoDartEquiv f).symm
            (RotationMap.isoDartEquiv f x))) = M.rot⁻¹ (RotationMap.isoDartEquiv f x)
          rw [Equiv.symm_apply_apply]
          exact hinv
        have hneg0 := hneg_at d₀G (by simp [d₀G])
        have hnegd := hneg_at d (by simp)
        refine ⟨fun hcontra ↦ ?_, fun _ ↦ hnegd, Or.inr hneg0⟩
        exfalso
        have hne := M.rot_ne_reverse_rot_of_three_neighbors
          (d := RotationMap.isoDartEquiv f d₀G)
          (f.injective.ne hw12) (f.injective.ne hw13) (f.injective.ne hw23)
          (f.map_rel_iff.mpr ha₁) (f.map_rel_iff.mpr ha₂) (f.map_rel_iff.mpr ha₃)
        exact hne (hcontra.symm.trans hneg0)
    rcases (hlocal_iso d₀G).2.2 with hpos0 | hneg0
    · left
      refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
      have hd := (hlocal_iso ((RotationMap.isoDartEquiv f).symm d)).1 hpos0
      simpa using hd
    · right
      refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
      have hd := (hlocal_iso ((RotationMap.isoDartEquiv f).symm d)).2.1 hneg0
      simpa using hd
  · -- Property 2: Distinct opposite faces: ∀ d, M.faceOf d ≠ M.faceOf d.symm
    intro d heq
    obtain ⟨k, hk⟩ := M.faceOf_eq_iff.mp heq
    have hex_nat : ∃ (d' : G.Dart) (m : ℕ), (M.facePerm^[m]) d' = d'.symm := by
      rcases le_or_gt 0 k with hk0 | hk0
      · refine ⟨d, k.toNat, ?_⟩
        have h1 : (M.facePerm ^ (k.toNat : ℤ)) d = d.symm := by
          rwa [Int.toNat_of_nonneg hk0]
        rwa [zpow_natCast, Equiv.Perm.coe_pow] at h1
      · refine ⟨d.symm, (-k).toNat, ?_⟩
        have h1 : (M.facePerm ^ (-k)) d.symm = d := by
          rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have h2 : (M.facePerm ^ ((-k).toNat : ℤ)) d.symm = d.symm.symm := by
          rw [Int.toNat_of_nonneg (by omega), Dart.symm_symm]; exact h1
        rwa [zpow_natCast, Equiv.Perm.coe_pow] at h2
    obtain ⟨d', m, hm⟩ := hex_nat
    let S : Finset V := (Finset.range (m + 1)).biUnion
      (fun i ↦ {((M.facePerm^[i]) d').fst, ((M.facePerm^[i]) d').snd})
    obtain ⟨W, H, M_H, hext, hH, hG, hSW, hstar, hM_H, hor⟩ := hex_cover S
    have hS_vis : ∀ i ≤ m, ((M.facePerm^[i]) d').fst ∈ S ∧ ((M.facePerm^[i]) d').snd ∈ S := by
      intro i hi
      refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩⟩
    have h1 : d'.fst ∈ W := hSW (hS_vis 0 (Nat.zero_le m)).1
    obtain ⟨h2, hadj⟩ := hstar ⟨d'.fst, h1⟩ d'.snd (hS_vis 0 (Nat.zero_le m)).1 d'.adj
    let dH : H.Dart := ⟨(⟨d'.fst, h1⟩, ⟨d'.snd, h2⟩), hadj⟩
    have hit := hM_facePerm_iter d' m ⟨hext, hH, hG, hSW, hstar, hM_H, hor⟩ hS_vis m le_rfl
      h1 h2 hadj
    have hEqH : (M_H.facePerm^[m]) dH = dH.symm := by
      apply Dart.ext; apply Prod.ext
      · exact Subtype.ext (hit.1.trans (congrArg (fun z : G.Dart ↦ z.fst) hm))
      · exact Subtype.ext (hit.2.trans (congrArg (fun z : G.Dart ↦ z.snd) hm))
    have hsc : M_H.facePerm.SameCycle dH dH.symm :=
      ⟨m, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hEqH⟩
    have hcard : 3 ≤ Nat.card W := by
      have h4 := hH.four_le_card_branch
      have hle : (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v).card ≤ Fintype.card W :=
        Finset.card_le_univ _
      rw [Nat.card_eq_fintype_card]; omega
    exact hM_H.not_sameCycle_facePerm_symm_of_twoConnected hH.isVertexConnected_two hcard dH hsc
  · -- Property 3: No parallel dual edges
    intro d₁ d₂ hf1 hf2
    have hfin_seg : ∀ a b : G.Dart, M.faceOf a = M.faceOf b →
        ∃ (S : Finset V), ∀ {W : Finset V} {H : SimpleGraph W} {M_H : RotationMap H},
          IsOrientedCover G M₀ d₀ S W H M_H →
          ∀ (ha1 : a.fst ∈ W) (ha2 : a.snd ∈ W) (ha : H.Adj ⟨a.fst, ha1⟩ ⟨a.snd, ha2⟩)
            (hb1 : b.fst ∈ W) (hb2 : b.snd ∈ W) (hb : H.Adj ⟨b.fst, hb1⟩ ⟨b.snd, hb2⟩),
            M_H.faceOf ⟨(⟨a.fst, ha1⟩, ⟨a.snd, ha2⟩), ha⟩ =
              M_H.faceOf ⟨(⟨b.fst, hb1⟩, ⟨b.snd, hb2⟩), hb⟩ := by
      intro a b hab
      obtain ⟨k, hk⟩ := M.faceOf_eq_iff.mp hab
      rcases le_or_gt 0 k with hk0 | hk0
      · let m := k.toNat
        have hm : (M.facePerm^[m]) a = b := by
          have h1 : (M.facePerm ^ (m : ℤ)) a = b := by rwa [Int.toNat_of_nonneg hk0]
          rwa [zpow_natCast, Equiv.Perm.coe_pow] at h1
        refine ⟨(Finset.range (m + 1)).biUnion
          (fun i ↦ {((M.facePerm^[i]) a).fst, ((M.facePerm^[i]) a).snd}), ?_⟩
        intro W H M_H hc ha1 ha2 ha hb1 hb2 hb
        have hS_vis : ∀ i ≤ m,
            ((M.facePerm^[i]) a).fst ∈ (Finset.range (m + 1)).biUnion
              (fun j ↦ {((M.facePerm^[j]) a).fst, ((M.facePerm^[j]) a).snd}) ∧
            ((M.facePerm^[i]) a).snd ∈ (Finset.range (m + 1)).biUnion
              (fun j ↦ {((M.facePerm^[j]) a).fst, ((M.facePerm^[j]) a).snd}) := by
          intro i hi
          exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩⟩
        have hit := hM_facePerm_iter a m hc hS_vis m le_rfl ha1 ha2 ha
        have hEqH : (M_H.facePerm^[m]) ⟨(⟨a.fst, ha1⟩, ⟨a.snd, ha2⟩), ha⟩ =
            ⟨(⟨b.fst, hb1⟩, ⟨b.snd, hb2⟩), hb⟩ := by
          apply Dart.ext; apply Prod.ext
          · exact Subtype.ext (hit.1.trans (congrArg (fun z : G.Dart ↦ z.fst) hm))
          · exact Subtype.ext (hit.2.trans (congrArg (fun z : G.Dart ↦ z.snd) hm))
        rw [← hEqH, M_H.faceOf_facePerm_iterate]
      · let m := (-k).toNat
        have hm : (M.facePerm^[m]) b = a := by
          have h1 : (M.facePerm ^ (-k)) b = a := by
            rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
          have h2 : (M.facePerm ^ (m : ℤ)) b = a := by rwa [Int.toNat_of_nonneg (by omega)]
          rwa [zpow_natCast, Equiv.Perm.coe_pow] at h2
        refine ⟨(Finset.range (m + 1)).biUnion
          (fun i ↦ {((M.facePerm^[i]) b).fst, ((M.facePerm^[i]) b).snd}), ?_⟩
        intro W H M_H hc ha1 ha2 ha hb1 hb2 hb
        have hS_vis : ∀ i ≤ m,
            ((M.facePerm^[i]) b).fst ∈ (Finset.range (m + 1)).biUnion
              (fun j ↦ {((M.facePerm^[j]) b).fst, ((M.facePerm^[j]) b).snd}) ∧
            ((M.facePerm^[i]) b).snd ∈ (Finset.range (m + 1)).biUnion
              (fun j ↦ {((M.facePerm^[j]) b).fst, ((M.facePerm^[j]) b).snd}) := by
          intro i hi
          exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩⟩
        have hit := hM_facePerm_iter b m hc hS_vis m le_rfl hb1 hb2 hb
        have hEqH : (M_H.facePerm^[m]) ⟨(⟨b.fst, hb1⟩, ⟨b.snd, hb2⟩), hb⟩ =
            ⟨(⟨a.fst, ha1⟩, ⟨a.snd, ha2⟩), ha⟩ := by
          apply Dart.ext; apply Prod.ext
          · exact Subtype.ext (hit.1.trans (congrArg (fun z : G.Dart ↦ z.fst) hm))
          · exact Subtype.ext (hit.2.trans (congrArg (fun z : G.Dart ↦ z.snd) hm))
        rw [← hEqH, M_H.faceOf_facePerm_iterate]
    obtain ⟨S₁, hS₁⟩ := hfin_seg d₁ d₂ hf1
    obtain ⟨S₂, hS₂⟩ := hfin_seg d₁.symm d₂.symm hf2
    let S : Finset V := S₁ ∪ S₂ ∪ {d₁.fst, d₁.snd, d₂.fst, d₂.snd}
    obtain ⟨W, H, M_H, hext, hH, hG, hSW, hstar, hM_H, hor⟩ := hex_cover S
    have hcov_sub : ∀ {T : Finset V}, T ⊆ S → IsOrientedCover G M₀ d₀ T W H M_H := fun hTS ↦
      ⟨hext, hH, hG, hTS.trans hSW, fun u v huT huv ↦ hstar u v (hTS huT) huv, hM_H, hor⟩
    have h1a : d₁.fst ∈ W := hSW (by simp [S])
    have h1b : d₁.snd ∈ W := hSW (by simp [S])
    have h2a : d₂.fst ∈ W := hSW (by simp [S])
    have h2b : d₂.snd ∈ W := hSW (by simp [S])
    obtain ⟨_, hadj1⟩ := hstar ⟨d₁.fst, h1a⟩ d₁.snd (by simp [S]) d₁.adj
    obtain ⟨_, hadj2⟩ := hstar ⟨d₂.fst, h2a⟩ d₂.snd (by simp [S]) d₂.adj
    have hnd : ∀ (x : W), x.1 ∈ S → ¬ H.HasDegTwo x := by
      intro x hxS hdeg
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, ha₁, ha₂, ha₃⟩ :=
        exists_three_neighbors_of_isVertexConnected_three h3 x.1
      obtain ⟨hy1, hH1⟩ := hstar x y₁ hxS ha₁
      obtain ⟨hy2, hH2⟩ := hstar x y₂ hxS ha₂
      obtain ⟨hy3, hH3⟩ := hstar x y₃ hxS ha₃
      obtain ⟨u, v, _, _, _, hdeg_uv⟩ := hdeg
      rcases hdeg_uv ⟨y₁, hy1⟩ hH1 with r1 | r1 <;>
        rcases hdeg_uv ⟨y₂, hy2⟩ hH2 with r2 | r2 <;>
        rcases hdeg_uv ⟨y₃, hy3⟩ hH3 with r3 | r3
      · exact h12 (congrArg Subtype.val (r1.trans r2.symm))
      · exact h12 (congrArg Subtype.val (r1.trans r2.symm))
      · exact h13 (congrArg Subtype.val (r1.trans r3.symm))
      · exact h23 (congrArg Subtype.val (r2.trans r3.symm))
      · exact h23 (congrArg Subtype.val (r2.trans r3.symm))
      · exact h13 (congrArg Subtype.val (r1.trans r3.symm))
      · exact h12 (congrArg Subtype.val (r1.trans r2.symm))
      · exact h12 (congrArg Subtype.val (r1.trans r2.symm))
    have hfe1 := hS₁ (hcov_sub (by intro z hz; simp [S, hz])) h1a h1b hadj1 h2a h2b hadj2
    have hfe2 := hS₂ (hcov_sub (by intro z hz; simp [S, hz])) h1b h1a hadj1.symm h2b h2a hadj2.symm
    have hedgeH := hH.edge_eq_of_faceOf_eq hM_H
      (hnd _ (by simp [S])) (hnd _ (by simp [S]))
      (hnd _ (by simp [S])) (hnd _ (by simp [S])) hfe1 hfe2
    rcases Sym2.eq_iff.mp hedgeH with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : d₁.fst = d₂.fst := congrArg Subtype.val h1
      have hb : d₁.snd = d₂.snd := congrArg Subtype.val h2
      change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)
      rw [ha, hb]
    · have ha : d₁.fst = d₂.snd := congrArg Subtype.val h1
      have hb : d₁.snd = d₂.fst := congrArg Subtype.val h2
      change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)
      rw [ha, hb, Sym2.eq_swap]
  · -- Property 4: Infinite Dual Cycle Separation via Ultrafilter.of Filter.atTop
    intro u c
    let S₀ : Finset V := c.support.toFinset
    let 𝓕 : Ultrafilter (Finset V) := Ultrafilter.of Filter.atTop
    -- For each finite S, lift c into the oriented cover of S ∪ S₀ and pick a finite face set U_S
    have hU_fin : ∀ S : Finset V,
        let T := S ∪ S₀
        let W := coverW T
        let H := coverH T
        let M_H := coverM T
        ∃ U : Set M_H.Face, ∀ (d : G.Dart) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W)
            (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
          walkEdgeParity c d.edge = 1 ↔
            (M_H.faceOf ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ ∈ U ↔
              M_H.faceOf (⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ : H.Dart).symm ∉ U) := by
      intro S
      let T := S ∪ S₀
      let W := coverW T
      let H := coverH T
      let M_H := coverM T
      have hc := hcover T
      obtain ⟨hext, hH, hG, hTW, hstar, hM_H, _⟩ := hc
      -- Lift walk c into H
      have hlift_walk : ∀ {a b : V} (p : G.Walk a b),
          (∀ z ∈ p.support, z ∈ S₀) →
          ∃ (ha : a ∈ W) (hb : b ∈ W) (pH : H.Walk ⟨a, ha⟩ ⟨b, hb⟩),
            pH.edges.map (Sym2.map Subtype.val) = p.edges := by
        intro a b p
        induction p with
        | @nil a =>
          intro hsub
          have ha : a ∈ W := hTW (Finset.mem_union_right S (hsub a List.mem_cons_self))
          exact ⟨ha, ha, Walk.nil, rfl⟩
        | @cons a x b hax q ih =>
          intro hsub
          have haS : a ∈ T := Finset.mem_union_right S (hsub a List.mem_cons_self)
          have ha : a ∈ W := hTW haS
          obtain ⟨hx, hH_ax⟩ := hstar ⟨a, ha⟩ x haS hax
          obtain ⟨hx', hb, qH, hqH⟩ := ih (fun z hz ↦ hsub z (List.mem_cons_of_mem a hz))
          exact ⟨ha, hb, Walk.cons hH_ax qH, by
            simp only [Walk.edges_cons, List.map_cons, hqH]; rfl⟩
      obtain ⟨hu1, hu2, cH, hcH_edges⟩ := hlift_walk c (fun z hz ↦ List.mem_toFinset.mpr hz)
      have hpar_eq : ∀ (d : G.Dart) (h1 : d.fst ∈ W) (h2 : d.snd ∈ W)
          (hadj : H.Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
          walkEdgeParity cH (⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ : H.Dart).edge =
            walkEdgeParity c d.edge := by
        intro d h1 h2 hadj
        let listPar : ∀ {α : Type u}, List (Sym2 α) → Sym2 α → ZMod 2 := fun l e ↦
          l.foldr (fun x acc ↦ @ite _ (e = x) (Classical.propDecidable _) (1 : ZMod 2) 0 + acc) 0
        have hpar_fold : ∀ {α : Type u} {G' : SimpleGraph α} {a b : α} (p : G'.Walk a b)
            (e : Sym2 α), walkEdgeParity p e = listPar p.edges e := by
          intro α G' a b p e
          induction p with
          | nil => rfl
          | @cons x y z hxy q ih =>
            rw [walkEdgeParity_cons, Walk.edges_cons]
            exact congrArg (_ + ·) ih
        have hmap_par : ∀ (l : List (Sym2 W)) (e : Sym2 W),
            listPar l e = listPar (l.map (Sym2.map Subtype.val)) (Sym2.map Subtype.val e) := by
          intro l e
          have hinj : Function.Injective (Sym2.map (Subtype.val : W → V)) :=
            Sym2.map.injective Subtype.val_injective
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [listPar, List.map_cons, List.foldr_cons] at ih ⊢
            rw [ih]
            congr 1
            by_cases h : e = hd
            · subst h; simp
            · have h' : Sym2.map Subtype.val e ≠ Sym2.map Subtype.val hd := fun hc ↦ h (hinj hc)
              simp [h, h']
        rw [hpar_fold cH, hpar_fold c]
        have hce := hmap_par cH.edges s(⟨d.fst, h1⟩, ⟨d.snd, h2⟩)
        rw [hcH_edges] at hce
        exact hce
      have hne_dart : Nonempty H.Dart :=
        ⟨⟨(⟨d₀.fst.1, hext.1 d₀.fst.2⟩, ⟨d₀.snd.1, hext.1 d₀.snd.2⟩), hext.2 _ _ d₀.adj⟩⟩
      let _ : Nonempty H.Dart := hne_dart
      obtain ⟨U, hU⟩ := hM_H.exists_faceSet_boundary_eq hH.connected
        (vertexBoundaryMap_walkEdgeParity cH)
      refine ⟨U, fun d h1 h2 hadj ↦ ?_⟩
      have h1' := hU ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
      rw [hpar_eq d h1 h2 hadj] at h1'
      exact h1'
    let χ : Finset V → G.Dart → Prop := fun S d ↦
      let T := S ∪ S₀
      ∃ (h1 : d.fst ∈ coverW T) (h2 : d.snd ∈ coverW T)
        (hadj : (coverH T).Adj ⟨d.fst, h1⟩ ⟨d.snd, h2⟩),
        (coverM T).faceOf ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ ∈ (hU_fin S).choose
    let χ_lim : G.Dart → Prop := fun d ↦ {S : Finset V | χ S d} ∈ 𝓕
    have hatTop_mem : ∀ A : Finset V, {S : Finset V | A ⊆ S} ∈ 𝓕 := fun A ↦
      Ultrafilter.of_le Filter.atTop (Filter.mem_atTop A)
    have hχ_step : ∀ d : G.Dart, χ_lim (M.facePerm d) ↔ χ_lim d := by
      intro d
      let A : Finset V := {d.fst, d.snd}
      have hagree_ev : ∀ S : Finset V, A ⊆ S → (χ S (M.facePerm d) ↔ χ S d) := by
        intro S hAS
        let T := S ∪ S₀
        have hc := hcover T
        have hd1T : d.fst ∈ T := Finset.mem_union_left S₀ (hAS (by simp [A]))
        have hd2T : d.snd ∈ T := Finset.mem_union_left S₀ (hAS (by simp [A]))
        have h1 : d.fst ∈ coverW T := hc.2.2.2.1 hd1T
        obtain ⟨h2, hadj⟩ := hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd hd1T d.adj
        let dH : (coverH T).Dart := ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩
        have hfp := hM_facePerm_agree hc d h1 h2 hadj hd2T
        let dH' := (coverM T).facePerm dH
        have hf1 : (M.facePerm d).fst ∈ coverW T := hfp.1.symm ▸ dH'.fst.2
        have hf2 : (M.facePerm d).snd ∈ coverW T := hfp.2.symm ▸ dH'.snd.2
        have hfadj : (coverH T).Adj ⟨(M.facePerm d).fst, hf1⟩ ⟨(M.facePerm d).snd, hf2⟩ := by
          have e1 : dH'.fst = ⟨(M.facePerm d).fst, hf1⟩ := Subtype.ext hfp.1.symm
          have e2 : dH'.snd = ⟨(M.facePerm d).snd, hf2⟩ := Subtype.ext hfp.2.symm
          rw [← e1, ← e2]; exact dH'.adj
        have hdH'_eq : (⟨(⟨(M.facePerm d).fst, hf1⟩, ⟨(M.facePerm d).snd, hf2⟩),
            hfadj⟩ : (coverH T).Dart) = dH' :=
          Dart.ext _ _ (Prod.ext (Subtype.ext hfp.1) (Subtype.ext hfp.2))
        constructor
        · rintro ⟨h1', h2', hadj', hmem⟩
          refine ⟨h1, h2, hadj, ?_⟩
          have heqD : (⟨(⟨(M.facePerm d).fst, h1'⟩, ⟨(M.facePerm d).snd, h2'⟩),
              hadj'⟩ : (coverH T).Dart) = dH' :=
            (Dart.ext _ _ (Prod.ext rfl rfl)).trans hdH'_eq
          rw [heqD, (coverM T).faceOf_facePerm dH] at hmem
          exact hmem
        · rintro ⟨h1', h2', hadj', hmem⟩
          refine ⟨hf1, hf2, hfadj, ?_⟩
          have heqD : (⟨(⟨d.fst, h1'⟩, ⟨d.snd, h2'⟩), hadj'⟩ : (coverH T).Dart) = dH :=
            Dart.ext _ _ (Prod.ext rfl rfl)
          rw [hdH'_eq, (coverM T).faceOf_facePerm dH, ← heqD]
          exact hmem
      have hsub1 : {S : Finset V | A ⊆ S} ∩ {S | χ S (M.facePerm d)} ⊆ {S | χ S d} :=
        fun S ⟨hAS, h⟩ ↦ (hagree_ev S hAS).mp h
      have hsub2 : {S : Finset V | A ⊆ S} ∩ {S | χ S d} ⊆ {S | χ S (M.facePerm d)} :=
        fun S ⟨hAS, h⟩ ↦ (hagree_ev S hAS).mpr h
      exact ⟨fun h ↦ 𝓕.sets_of_superset (𝓕.inter_sets (hatTop_mem A) h) hsub1,
        fun h ↦ 𝓕.sets_of_superset (𝓕.inter_sets (hatTop_mem A) h) hsub2⟩
    have hχ_zpow : ∀ (k : ℤ) (d : G.Dart), χ_lim ((M.facePerm ^ k) d) ↔ χ_lim d := by
      intro k
      induction k using Int.induction_on with
      | zero => intro _; exact Iff.rfl
      | succ n ih =>
        intro d
        rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          hχ_step, ih]
      | pred n ih =>
        intro d
        have h1 := hχ_step ((M.facePerm ^ (-(n : ℤ) - 1)) d)
        have h2 : M.facePerm ((M.facePerm ^ (-(n : ℤ) - 1)) d) =
            (M.facePerm ^ (-(n : ℤ))) d := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
            show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
        rw [h2, ih] at h1
        exact h1.symm
    let U : Set M.Face := {f | Quotient.lift χ_lim (fun a b hab ↦ by
      obtain ⟨k, hk⟩ := hab
      exact propext (by rw [← hk, hχ_zpow])) f}
    refine ⟨U, fun d ↦ ?_⟩
    change walkEdgeParity c d.edge = 1 ↔ (χ_lim d ↔ ¬ χ_lim d.symm)
    let A : Finset V := {d.fst, d.snd}
    have hsym_ev : ∀ S : Finset V, A ⊆ S →
        (walkEdgeParity c d.edge = 1 ↔ (χ S d ↔ ¬ χ S d.symm)) := by
      intro S hAS
      let T := S ∪ S₀
      have hc := hcover T
      have hd1T : d.fst ∈ T := Finset.mem_union_left S₀ (hAS (by simp [A]))
      have h1 : d.fst ∈ coverW T := hc.2.2.2.1 hd1T
      obtain ⟨h2, hadj⟩ := hc.2.2.2.2.1 ⟨d.fst, h1⟩ d.snd hd1T d.adj
      have hspec := (hU_fin S).choose_spec d h1 h2 hadj
      have hχd : χ S d ↔
          (coverM T).faceOf ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ ∈ (hU_fin S).choose := by
        constructor
        · rintro ⟨h1', h2', hadj', hm⟩
          have heqD : (⟨(⟨d.fst, h1'⟩, ⟨d.snd, h2'⟩), hadj'⟩ : (coverH T).Dart) =
              ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ := Dart.ext _ _ (Prod.ext rfl rfl)
          rwa [heqD] at hm
        · intro hm; exact ⟨h1, h2, hadj, hm⟩
      have hχds : χ S d.symm ↔
          (coverM T).faceOf (⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ : (coverH T).Dart).symm ∈
            (hU_fin S).choose := by
        constructor
        · rintro ⟨h1', h2', hadj', hm⟩
          have heqD : (⟨(⟨d.symm.fst, h1'⟩, ⟨d.symm.snd, h2'⟩), hadj'⟩ : (coverH T).Dart) =
              (⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), hadj⟩ : (coverH T).Dart).symm :=
            Dart.ext _ _ (Prod.ext rfl rfl)
          rwa [heqD] at hm
        · intro hm; exact ⟨h2, h1, hadj.symm, hm⟩
      rw [hχd, hχds]
      exact hspec
    by_cases hp : walkEdgeParity c d.edge = 1
    · simp only [hp, true_iff]
      have hneg_ev : ∀ S, A ⊆ S → (χ S d ↔ ¬ χ S d.symm) := fun S hAS ↦ (hsym_ev S hAS).mp hp
      constructor
      · intro hd hds
        have hemp : ({S | A ⊆ S} ∩ ({S | χ S d} ∩ {S | χ S d.symm})) ⊆ ∅ :=
          fun S ⟨hAS, h1, h2⟩ ↦ (hneg_ev S hAS).mp h1 h2
        exact 𝓕.empty_notMem (𝓕.sets_of_superset
          (𝓕.inter_sets (hatTop_mem A) (𝓕.inter_sets hd hds)) hemp)
      · intro hnds
        have hcomp : {S | ¬ χ S d.symm} ∈ 𝓕 :=
          Ultrafilter.compl_mem_iff_notMem.mpr hnds
        exact 𝓕.sets_of_superset (𝓕.inter_sets (hatTop_mem A) hcomp)
          (fun S ⟨hAS, hnot⟩ ↦ (hneg_ev S hAS).mpr hnot)
    · simp only [hp, false_iff]
      have heq_ev : ∀ S, A ⊆ S → (χ S d ↔ χ S d.symm) := by
        intro S hAS
        have hiff := hsym_ev S hAS
        exact ⟨fun h1 ↦ by_contra fun h2 ↦ hp (hiff.mpr ⟨fun _ ↦ h2, fun _ ↦ h1⟩),
          fun h2 ↦ by_contra fun h1 ↦ hp (hiff.mpr ⟨fun hc ↦ (h1 hc).elim, fun hc ↦ (hc h2).elim⟩)⟩
      intro hiff
      have h1 : χ_lim d ↔ χ_lim d.symm :=
        ⟨fun h ↦ 𝓕.sets_of_superset (𝓕.inter_sets (hatTop_mem A) h)
            (fun S ⟨hAS, h'⟩ ↦ (heq_ev S hAS).mp h'),
         fun h ↦ 𝓕.sets_of_superset (𝓕.inter_sets (hatTop_mem A) h)
            (fun S ⟨hAS, h'⟩ ↦ (heq_ev S hAS).mpr h')⟩
      by_cases hd : χ_lim d
      · exact (hiff.mp hd) (h1.mp hd)
      · exact hd (hiff.mpr fun h ↦ hd (h1.mpr h))

end CanonicalLimitMap

end SimpleGraph
