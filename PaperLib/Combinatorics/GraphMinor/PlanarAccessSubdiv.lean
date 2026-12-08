/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessWhitney

/-!
# Spherical Maps and Whitney Uniqueness for Subdivisions of 3-Connected Graphs

This module develops spherical rotation maps and structural operations for finite subdivisions of
simple 3-vertex-connected graphs (`IsSubdivThreeConn`):

1. **Degree-2 unsuppression** (`unsuppressVertexMap`, `isSpherical_suppressVertexMap_iff`,
   `RotationMap.IsSpherical.unsuppressVertex`, `suppressVertexMap_injective`,
   `suppressVertexMap_reverse`): inverting degree-2 suppression preserves sphericity and uniquely
   recovers the rotation map.
2. **Subdivisions of 3-connected graphs** (`HasDegTwo`, `IsSubdivThreeConn`,
   `IsSubdivThreeConn.exists_spherical_rotationMap`, `IsSubdivThreeConn.eq_or_eq_reverse`,
   `IsSubdivThreeConn.isVertexConnected_two`, `IsSubdivThreeConn.contractVertex_any`): existence
   and Whitney uniqueness up to reversal for all finite Wagner-planar 3-connected subdivisions.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section UnsuppressVertex

variable {V : Type u}

/-- Adjacency characterization for `contractEdgeSubtype`. -/
lemma contractVertex_adj_iff {G : SimpleGraph V} {x y : V} {a b : {v : V // v ≠ y}} :
    (contractEdgeSubtype G x y).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj y b.1) ∨ (b.1 = x ∧ G.Adj a.1 y)) :=
  Iff.rfl

/-- Unsuppressing (subdividing) a degree-2 vertex `w` with non-adjacent neighbors `u ≠ v` lifts a
rotation map on `contractEdgeSubtype G v w` to a rotation map on `G`. -/
noncomputable def unsuppressVertexMap {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    (M' : RotationMap (contractEdgeSubtype G v w)) : RotationMap G := by
  classical
  let ψ := suppressDartIncl hu hv hdeg
  have hψ := suppressDartIncl_injective hu hv huv_ne hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  let d_wu : G.Dart := ⟨(w, u), hu⟩
  let d_wv : G.Dart := ⟨(w, v), hv⟩
  have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
  have hdwu_not : d_wu ∉ Set.range ψ := by
    have : d_wu ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wu]
    exact this
  have hdwv_not : d_wv ∉ Set.range ψ := by
    have : d_wv ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wv]
    exact this
  let ρ : Equiv.Perm G.Dart := Equiv.swap d_wu d_wv * extendPerm ψ hψ M'.rot
  have hρ_ψ : ∀ x, ρ (ψ x) = ψ (M'.rot x) := by
    intro x
    change Equiv.swap d_wu d_wv (extendPerm ψ hψ M'.rot (ψ x)) = ψ (M'.rot x)
    rw [extendPerm_apply_image]
    have h1 : ψ (M'.rot x) ≠ d_wu := fun h ↦ hdwu_not ⟨M'.rot x, h⟩
    have h2 : ψ (M'.rot x) ≠ d_wv := fun h ↦ hdwv_not ⟨M'.rot x, h⟩
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hρ_wu : ρ d_wu = d_wv := by
    change Equiv.swap d_wu d_wv (extendPerm ψ hψ M'.rot d_wu) = d_wv
    rw [extendPerm_apply_not_mem _ _ _ hdwu_not, Equiv.swap_apply_left]
  have hρ_wv : ρ d_wv = d_wu := by
    change Equiv.swap d_wu d_wv (extendPerm ψ hψ M'.rot d_wv) = d_wu
    rw [extendPerm_apply_not_mem _ _ _ hdwv_not, Equiv.swap_apply_right]
  have hρ_zpow : ∀ (k : ℤ) x, (ρ ^ k) (ψ x) = ψ ((M'.rot ^ k) x) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hρ_ψ,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred n ih =>
      intro x
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      apply ρ.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hρ_ψ,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply, ih]
  refine
    { rot := ρ
      fst_rot := fun d ↦ by
        by_cases hd : d ∈ Set.range ψ
        · obtain ⟨x, rfl⟩ := hd
          rw [hρ_ψ, suppressDartIncl_fst, suppressDartIncl_fst, M'.fst_rot]
        · have hd' : d ∈ (Set.range ψ)ᶜ := hd
          rw [hcompl] at hd'
          rcases hd' with rfl | rfl
          · rw [hρ_wu]
          · rw [hρ_wv]
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        by_cases h1 : d₁ ∈ Set.range ψ
        · obtain ⟨x₁, rfl⟩ := h1
          have h2 : d₂ ∈ Set.range ψ := by
            by_contra hn
            have hn' : d₂ ∈ (Set.range ψ)ᶜ := hn
            rw [hcompl] at hn'
            have hfw : d₂.fst = w := by rcases hn' with rfl | rfl <;> rfl
            exact x₁.fst.2 ((suppressDartIncl_fst hu hv hdeg x₁).symm.trans (hfst.trans hfw))
          obtain ⟨x₂, rfl⟩ := h2
          have hfx : x₁.fst = x₂.fst := Subtype.ext <| by
            rw [← suppressDartIncl_fst hu hv hdeg x₁, ← suppressDartIncl_fst hu hv hdeg x₂, hfst]
          obtain ⟨k, hk⟩ := M'.sameCycle_rot hfx
          exact ⟨k, (hρ_zpow k x₁).trans (congrArg ψ hk)⟩
        · have h1' : d₁ ∈ (Set.range ψ)ᶜ := h1
          rw [hcompl] at h1'
          have hfw : d₁.fst = w := by rcases h1' with rfl | rfl <;> rfl
          have h2 : d₂ ∉ Set.range ψ := by
            rintro ⟨x₂, rfl⟩
            exact x₂.fst.2 ((suppressDartIncl_fst hu hv hdeg x₂).symm.trans (hfst.symm.trans hfw))
          have h2' : d₂ ∈ (Set.range ψ)ᶜ := h2
          rw [hcompl] at h2'
          rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, by simpa using hρ_wu⟩
          · exact ⟨1, by simpa using hρ_wv⟩
          · exact ⟨0, rfl⟩ }

@[simp]
lemma unsuppressVertexMap_rot_apply {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    (M' : RotationMap (contractEdgeSubtype G v w)) (d : (contractEdgeSubtype G v w).Dart) :
    (unsuppressVertexMap hu hv huv_ne huv_nadj hdeg M').rot (suppressDartIncl hu hv hdeg d) =
      suppressDartIncl hu hv hdeg (M'.rot d) := by
  classical
  dsimp only [unsuppressVertexMap]
  simp only [Equiv.Perm.mul_apply]
  rw [extendPerm_apply_image]
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  have h1 : suppressDartIncl hu hv hdeg (M'.rot d) ≠ ⟨(w, u), hu⟩ := by
    intro h
    have : (⟨(w, u), hu⟩ : G.Dart) ∈ (Set.range (suppressDartIncl hu hv hdeg))ᶜ := by
      rw [hcompl]; simp
    exact this ⟨M'.rot d, h⟩
  have h2 : suppressDartIncl hu hv hdeg (M'.rot d) ≠ ⟨(w, v), hv⟩ := by
    intro h
    have : (⟨(w, v), hv⟩ : G.Dart) ∈ (Set.range (suppressDartIncl hu hv hdeg))ᶜ := by
      rw [hcompl]; simp
    exact this ⟨M'.rot d, h⟩
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

lemma suppressVertexMap_unsuppressVertexMap {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    (M' : RotationMap (contractEdgeSubtype G v w)) :
    suppressVertexMap (unsuppressVertexMap hu hv huv_ne huv_nadj hdeg M')
      hu hv huv_ne huv_nadj hdeg = M' := by
  apply RotationMap.ext
  apply Equiv.Perm.ext
  intro d
  apply suppressDartIncl_injective hu hv huv_ne hdeg
  rw [suppressVertexMap_rot_spec, unsuppressVertexMap_rot_apply]

lemma rot_eq_of_deg_two {G : SimpleGraph V} (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    M.rot ⟨(w, u), hu⟩ = ⟨(w, v), hv⟩ ∧ M.rot ⟨(w, v), hv⟩ = ⟨(w, u), hu⟩ := by
  let d_wu : G.Dart := ⟨(w, u), hu⟩
  let d_wv : G.Dart := ⟨(w, v), hv⟩
  have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
  have h1 : M.rot d_wu = d_wv := by
    have hfst : (M.rot d_wu).fst = w := M.fst_rot d_wu
    rcases hdeg (M.rot d_wu).snd (hfst ▸ (M.rot d_wu).adj) with h | h
    · exfalso
      have heq : M.rot d_wu = d_wu := Dart.ext _ _ (Prod.ext hfst h)
      exact not_sameCycle_of_apply_eq heq hdw_ne.symm
        (M.sameCycle_rot (d₁ := d_wv) (d₂ := d_wu) rfl)
    · exact Dart.ext _ _ (Prod.ext hfst h)
  have h2 : M.rot d_wv = d_wu := by
    have hfst : (M.rot d_wv).fst = w := M.fst_rot d_wv
    rcases hdeg (M.rot d_wv).snd (hfst ▸ (M.rot d_wv).adj) with h | h
    · exact Dart.ext _ _ (Prod.ext hfst h)
    · exfalso
      have heq : M.rot d_wv = d_wv := Dart.ext _ _ (Prod.ext hfst h)
      exact hdw_ne (M.rot.injective (h1.trans heq.symm))
  exact ⟨h1, h2⟩

lemma suppressVertexMap_injective {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {M₁ M₂ : RotationMap G}
    (heq : suppressVertexMap M₁ hu hv huv_ne huv_nadj hdeg =
      suppressVertexMap M₂ hu hv huv_ne huv_nadj hdeg) : M₁ = M₂ := by
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  have hrot1 := rot_eq_of_deg_two M₁ hu hv huv_ne hdeg
  have hrot2 := rot_eq_of_deg_two M₂ hu hv huv_ne hdeg
  apply RotationMap.ext
  apply Equiv.Perm.ext
  intro d
  by_cases hd : d ∈ Set.range (suppressDartIncl hu hv hdeg)
  · obtain ⟨x, rfl⟩ := hd
    rw [← suppressVertexMap_rot_spec M₁ hu hv huv_ne huv_nadj hdeg x,
      ← suppressVertexMap_rot_spec M₂ hu hv huv_ne huv_nadj hdeg x, heq]
  · have hd' : d ∈ (Set.range (suppressDartIncl hu hv hdeg))ᶜ := hd
    rw [hcompl] at hd'
    rcases hd' with rfl | rfl
    · exact hrot1.1.trans hrot2.1.symm
    · exact hrot1.2.trans hrot2.2.symm

lemma suppressVertexMap_reverse {G : SimpleGraph V} (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    suppressVertexMap M.reverse hu hv huv_ne huv_nadj hdeg =
      (suppressVertexMap M hu hv huv_ne huv_nadj hdeg).reverse := by
  apply RotationMap.ext
  apply Equiv.Perm.ext
  intro d
  apply suppressDartIncl_injective hu hv huv_ne hdeg
  apply M.rot.injective
  rw [suppressVertexMap_rot_spec M.reverse hu hv huv_ne huv_nadj hdeg]
  change M.rot (M.rot⁻¹ (suppressDartIncl hu hv hdeg d)) =
    M.rot (suppressDartIncl hu hv hdeg ((suppressVertexMap M hu hv huv_ne huv_nadj hdeg).rot⁻¹ d))
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply,
    ← suppressVertexMap_rot_spec M hu hv huv_ne huv_nadj hdeg,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- **Sphericity equivalence under degree-2 suppression**: a rotation map on a connected finite
graph `G` is spherical iff its degree-2 suppression on `contractEdgeSubtype G v w` is spherical. -/
theorem isSpherical_suppressVertexMap_iff {G : SimpleGraph V} [Finite V]
    (M : RotationMap G) (hconn : G.Connected)
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    M.IsSpherical ↔ (suppressVertexMap M hu hv huv_ne huv_nadj hdeg).IsSpherical := by
  classical
  constructor
  · intro hM
    exact hM.suppressVertex hconn hu hv huv_ne huv_nadj hdeg
  · intro hM'
    let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    let G' := contractEdgeSubtype G v w
    let _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
    let ψ := suppressDartIncl hu hv hdeg
    have hψ := suppressDartIncl_injective hu hv huv_ne hdeg
    have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
    let d_wu : G.Dart := ⟨(w, u), hu⟩
    let d_wv : G.Dart := ⟨(w, v), hv⟩
    let d_uw : G.Dart := ⟨(u, w), hu.symm⟩
    let d_vw : G.Dart := ⟨(v, w), hv.symm⟩
    have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
    have hdwu_not : d_wu ∉ Set.range ψ := by
      have : d_wu ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wu]
      exact this
    have hdwv_not : d_wv ∉ Set.range ψ := by
      have : d_wv ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wv]
      exact this
    have hconn' : G'.Connected := by
      have hc : (G.contractEdge s(v, w)).Connected := (hv.symm.connected_contractEdge_iff).mpr hconn
      exact (contractVertexIso hv.symm).connected_iff.mpr hc
    let d_uv : G'.Dart :=
      ⟨(⟨u, hu.ne.symm⟩, ⟨v, hv.ne.symm⟩),
        ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
    let d_vu : G'.Dart := d_uv.symm
    let _ : Nonempty G.Dart := ⟨d_wu⟩
    let _ : Nonempty G'.Dart := ⟨d_uv⟩
    rw [RotationMap.isSpherical_iff_of_connected _ hconn]
    rw [RotationMap.isSpherical_iff_of_connected _ hconn'] at hM'
    have hcard := natCard_eq_add_two_of_compl_pair hψ hdw_ne hcompl
    have hM'_rot : ∀ x : G'.Dart, ψ (M'.rot x) = M.rot (ψ x) :=
      suppressVertexMap_rot_spec M hu hv huv_ne huv_nadj hdeg
    obtain ⟨hrot_wu, hrot_wv⟩ := rot_eq_of_deg_two M hu hv huv_ne hdeg
    have hrot_eq : M.rot = Equiv.swap d_wu d_wv * extendPerm ψ hψ M'.rot := by
      apply Equiv.Perm.ext
      intro d
      simp only [Equiv.Perm.mul_apply]
      by_cases hd : d ∈ Set.range ψ
      · obtain ⟨x, rfl⟩ := hd
        rw [extendPerm_apply_image, hM'_rot]
        have h1 : M.rot (ψ x) ≠ d_wu := fun h ↦ by
          have := congrArg (fun d ↦ d.fst) h
          rw [M.fst_rot, suppressDartIncl_fst] at this; exact x.fst.2 this
        have h2 : M.rot (ψ x) ≠ d_wv := fun h ↦ by
          have := congrArg (fun d ↦ d.fst) h
          rw [M.fst_rot, suppressDartIncl_fst] at this; exact x.fst.2 this
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [extendPerm_apply_not_mem _ _ _ hd]
        have hd' : d ∈ (Set.range ψ)ᶜ := hd
        rw [hcompl] at hd'
        rcases hd' with rfl | rfl
        · rw [Equiv.swap_apply_left]; exact hrot_wu
        · rw [Equiv.swap_apply_right]; exact hrot_wv
    have hrot_ext := orbitCount_extendPerm_compl_pair hψ hdw_ne hcompl M'.rot
    have hrot_not : ¬ (extendPerm ψ hψ M'.rot).SameCycle d_wu d_wv := by
      rw [sameCycle_extendPerm_not_mem_iff hψ hdwu_not]; exact hdw_ne
    have hrot_c : orbitCount M.rot + 1 = orbitCount (extendPerm ψ hψ M'.rot) := by
      rw [hrot_eq]; exact orbitCount_swap_mul_add_one_of_not_sameCycle hrot_not
    have heG := RotationMap.two_mul_card_edgeSet_eq_card_dart G
    have heG' := RotationMap.two_mul_card_edgeSet_eq_card_dart G'
    rw [← RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet] at heG heG'
    have hψ_duv : ψ d_uv = d_uw :=
      Dart.ext _ _ (suppressDartIncl_toProd_uv hu hv hdeg rfl rfl)
    have hψ_dvu : ψ d_vu = d_vw :=
      Dart.ext _ _ (suppressDartIncl_toProd_vu hu hv huv_ne hdeg rfl rfl)
    have hψ_symm : ∀ x : G'.Dart, x ≠ d_uv → x ≠ d_vu → (ψ x).symm = ψ x.symm := by
      intro x h1 h2
      have hx1 : ¬ (x.fst.1 = u ∧ x.snd.1 = v) := by
        rintro ⟨hf, hs⟩
        exact h1 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
      have hx2 : ¬ (x.fst.1 = v ∧ x.snd.1 = u) := by
        rintro ⟨hf, hs⟩
        exact h2 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
      apply Dart.ext
      change ((suppressDartIncl hu hv hdeg x).toProd.2,
        (suppressDartIncl hu hv hdeg x).toProd.1) = (suppressDartIncl hu hv hdeg x.symm).toProd
      rw [suppressDartIncl_toProd_other hu hv hdeg hx1 hx2,
        suppressDartIncl_toProd_other hu hv hdeg (d := x.symm)
          (fun hc ↦ hx2 ⟨hc.2, hc.1⟩) (fun hc ↦ hx1 ⟨hc.2, hc.1⟩)]
      rfl
    let φ' := extendPerm ψ hψ M'.facePerm
    have hne_uw_vw : d_uw ≠ d_vw := fun h ↦ huv_ne (congrArg (fun d ↦ d.fst) h)
    have hne_uw_wu : d_uw ≠ d_wu := fun h ↦ hu.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_uw_wv : d_uw ≠ d_wv := fun h ↦ hu.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_vw_wu : d_vw ≠ d_wu := fun h ↦ hv.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_vw_wv : d_vw ≠ d_wv := fun h ↦ hv.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hface_eq : M.facePerm = φ' * Equiv.swap d_uw d_wv * Equiv.swap d_vw d_wu := by
      apply Equiv.Perm.ext
      intro d
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : d = d_uw
      · subst h1
        rw [Equiv.swap_apply_of_ne_of_ne hne_uw_vw hne_uw_wu, Equiv.swap_apply_left,
          extendPerm_apply_not_mem _ _ _ hdwv_not]
        exact hrot_wu
      by_cases h2 : d = d_wv
      · subst h2
        rw [Equiv.swap_apply_of_ne_of_ne hne_vw_wv.symm hdw_ne.symm, Equiv.swap_apply_right,
          ← hψ_duv, extendPerm_apply_image]
        change M.rot d_vw = ψ (M'.rot d_vu)
        rw [hM'_rot, hψ_dvu]
      by_cases h3 : d = d_vw
      · subst h3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_uw_wu.symm hdw_ne,
          extendPerm_apply_not_mem _ _ _ hdwu_not]
        exact hrot_wv
      by_cases h4 : d = d_wu
      · subst h4
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_uw_vw.symm hne_vw_wv,
          ← hψ_dvu, extendPerm_apply_image]
        change M.rot d_uw = ψ (M'.rot d_uv)
        rw [hM'_rot, hψ_duv]
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hd_mem : d ∈ Set.range ψ := by
        by_contra hnot
        have hd' : d ∈ (Set.range ψ)ᶜ := hnot
        rw [hcompl] at hd'
        rcases hd' with rfl | rfl
        · exact h4 rfl
        · exact h2 rfl
      obtain ⟨x, rfl⟩ := hd_mem
      have hx1 : x ≠ d_uv := fun h ↦ h1 (by rw [h, hψ_duv])
      have hx2 : x ≠ d_vu := fun h ↦ h3 (by rw [h, hψ_dvu])
      rw [extendPerm_apply_image]
      change M.rot (ψ x).symm = ψ (M'.rot x.symm)
      rw [hM'_rot, hψ_symm x hx1 hx2]
    have hφ'_c := orbitCount_extendPerm_compl_pair hψ hdw_ne hcompl M'.facePerm
    have hstep1 : orbitCount (φ' * Equiv.swap d_uw d_wv) + 1 = orbitCount φ' :=
      orbitCount_mul_swap_add_one (extendPerm_apply_not_mem ψ hψ M'.facePerm hdwv_not) hne_uw_wv
    have hfix_wu : (φ' * Equiv.swap d_uw d_wv) d_wu = d_wu := by
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu.ne (congrArg (fun d ↦ d.fst) h)) hdw_ne,
        extendPerm_apply_not_mem _ _ _ hdwu_not]
    have hstep2 : orbitCount M.facePerm + 1 = orbitCount (φ' * Equiv.swap d_uw d_wv) := by
      rw [hface_eq]
      exact orbitCount_mul_swap_add_one hfix_wu hne_vw_wu
    dsimp only [M', ψ, φ', G'] at hM' hcard hrot_ext hrot_c heG heG' hφ'_c hstep1 hstep2 ⊢
    omega

/-- **Sphericity is preserved under unsuppressing a degree-2 vertex** in a connected map. -/
theorem RotationMap.IsSpherical.unsuppressVertex {G : SimpleGraph V} [Finite V]
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {M' : RotationMap (contractEdgeSubtype G v w)}
    (hconn' : (contractEdgeSubtype G v w).Connected) (hM' : M'.IsSpherical) :
    (unsuppressVertexMap hu hv huv_ne huv_nadj hdeg M').IsSpherical := by
  have hconn : G.Connected :=
    (hv.symm.connected_contractEdge_iff).mp ((contractVertexIso hv.symm).connected_iff.mp hconn')
  rw [isSpherical_suppressVertexMap_iff _ hconn hu hv huv_ne huv_nadj hdeg,
    suppressVertexMap_unsuppressVertexMap]
  exact hM'

end UnsuppressVertex

section IsSubdivThreeConn

variable {V W : Type u}

/-- A vertex `z` has exact degree 2 in `G`: it has two distinct neighbors `u, v` and no others. -/
def HasDegTwo (G : SimpleGraph V) (z : V) : Prop :=
  ∃ u v : V, G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ∀ x, G.Adj z x → x = u ∨ x = v

lemma hasDegTwo_iff_degree_eq_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {z : V} :
    G.HasDegTwo z ↔ G.degree z = 2 := by
  classical
  constructor
  · rintro ⟨u, v, hu, hv, huv, hdeg⟩
    have hset : G.neighborFinset z = {u, v} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg x, by rintro (rfl | rfl); exacts [hu, hv]⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair huv]
  · intro hdeg
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
    obtain ⟨u, v, huv, hset⟩ := hdeg
    have hu : G.Adj z u := (mem_neighborFinset G z u).mp (by rw [hset]; simp)
    have hv : G.Adj z v := (mem_neighborFinset G z v).mp (by rw [hset]; simp)
    refine ⟨u, v, hu, hv, huv, fun x hx ↦ ?_⟩
    have hx' : x ∈ ({u, v} : Finset V) := by rw [← hset]; exact (mem_neighborFinset G z x).mpr hx
    simpa using hx'

lemma Iso.hasDegTwo_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (z : V) :
    H.HasDegTwo (e z) ↔ G.HasDegTwo z := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, hdeg⟩
    refine ⟨e.symm u, e.symm v, ?_, ?_, fun h ↦ huv (e.symm.injective h), fun x hx ↦ ?_⟩
    · exact e.map_rel_iff.mp (by simpa using hu)
    · exact e.map_rel_iff.mp (by simpa using hv)
    · rcases hdeg (e x) (e.map_rel_iff.mpr hx) with h | h
      · left; exact e.injective (by simpa using h)
      · right; exact e.injective (by simpa using h)
  · rintro ⟨u, v, hu, hv, huv, hdeg⟩
    refine ⟨e u, e v, e.map_rel_iff.mpr hu, e.map_rel_iff.mpr hv, e.injective.ne huv, fun x hx ↦ ?_⟩
    rcases hdeg (e.symm x) (e.map_rel_iff.mp (by simpa using hx)) with h | h
    · left; exact e.symm.injective (by simpa using h)
    · right; exact e.symm.injective (by simpa using h)

/-- Suppressing a degree-2 vertex `w` with non-adjacent neighbors `u ≠ v` preserves the degree of
every remaining vertex `x ≠ w`. -/
lemma contractVertex_degree_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    [DecidableRel (contractEdgeSubtype G v w).Adj] (x : {t : V // t ≠ w}) :
    (contractEdgeSubtype G v w).degree x = G.degree x.1 := by
  classical
  let G' := contractEdgeSubtype G v w
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have himg_eq : (G'.neighborFinset x).image Subtype.val =
      if x.1 = u then insert v ((G.neighborFinset u).erase w)
      else if x.1 = v then insert u ((G.neighborFinset v).erase w)
      else G.neighborFinset x.1 := by
    ext y
    simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists]
    split_ifs with hxu hxv
    · rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨z, hzw, hadj, rfl⟩
        rw [contractVertex_adj_iff] at hadj
        rcases hadj.2 with h | ⟨hx1, _⟩ | ⟨hzv, _⟩
        · exact Or.inr ⟨hzw, hxu ▸ h⟩
        · exact (huv_ne (hxu.symm.trans hx1)).elim
        · exact Or.inl hzv
      · rintro (hy | ⟨hyw, huy⟩)
        · refine ⟨v, hv.ne.symm, ?_, hy.symm⟩
          rw [contractVertex_adj_iff]
          exact ⟨fun h ↦ huv_ne (hxu.symm.trans (congrArg Subtype.val h)),
            Or.inr (Or.inr ⟨rfl, hxu.symm ▸ hu.symm⟩)⟩
        · refine ⟨y, hyw, ?_, rfl⟩
          rw [contractVertex_adj_iff]
          exact ⟨fun h ↦ G.ne_of_adj huy (hxu ▸ congrArg Subtype.val h), Or.inl (hxu.symm ▸ huy)⟩
    · rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨z, hzw, hadj, rfl⟩
        rw [contractVertex_adj_iff] at hadj
        rcases hadj.2 with h | ⟨_, hwy⟩ | ⟨hzv, _⟩
        · exact Or.inr ⟨hzw, hxv ▸ h⟩
        · rcases hdeg z hwy with rfl | rfl
          · exact Or.inl rfl
          · exact (hadj.1 (Subtype.ext hxv)).elim
        · exact (hadj.1 (Subtype.ext (hxv.trans hzv.symm))).elim
      · rintro (hy | ⟨hyw, hvy⟩)
        · refine ⟨u, hu.ne.symm, ?_, hy.symm⟩
          rw [contractVertex_adj_iff]
          exact ⟨fun h ↦ huv_ne.symm (hxv.symm.trans (congrArg Subtype.val h)),
            Or.inr (Or.inl ⟨hxv, hu⟩)⟩
        · refine ⟨y, hyw, ?_, rfl⟩
          rw [contractVertex_adj_iff]
          exact ⟨fun h ↦ G.ne_of_adj hvy (hxv ▸ congrArg Subtype.val h), Or.inl (hxv.symm ▸ hvy)⟩
    · rw [mem_neighborFinset]
      constructor
      · rintro ⟨z, _, hadj, rfl⟩
        rw [contractVertex_adj_iff] at hadj
        rcases hadj.2 with h | ⟨hx1, _⟩ | ⟨_, hxw⟩
        · exact h
        · exact (hxv hx1).elim
        · rcases hdeg x.1 hxw.symm with h | h
          · exact (hxu h).elim
          · exact (hxv h).elim
      · intro hxy
        have hyw : y ≠ w := by
          rintro rfl
          rcases hdeg x.1 hxy.symm with h | h
          · exact hxu h
          · exact hxv h
        refine ⟨y, hyw, ?_, rfl⟩
        rw [contractVertex_adj_iff]
        exact ⟨fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h), Or.inl hxy⟩
  have hcard : (G'.neighborFinset x).card =
      ((G'.neighborFinset x).image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [hcard, himg_eq]
  split_ifs with hxu hxv
  · rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
    · have hpos : 0 < (G.neighborFinset u).card :=
        Finset.card_pos.mpr ⟨w, (mem_neighborFinset G u w).mpr hu.symm⟩
      rw [hxu]; omega
    · exact (mem_neighborFinset G u w).mpr hu.symm
    · intro hmem
      exact huv_nadj ((mem_neighborFinset G u v).mp (Finset.mem_of_mem_erase hmem))
  · rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
    · have hpos : 0 < (G.neighborFinset v).card :=
        Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hv.symm⟩
      rw [hxv]; omega
    · exact (mem_neighborFinset G v w).mpr hv.symm
    · intro hmem
      exact huv_nadj ((mem_neighborFinset G v u).mp (Finset.mem_of_mem_erase hmem)).symm
  · rfl

lemma hasDegTwo_contractVertex_iff {G : SimpleGraph V} [Finite V]
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) (x : {t : V // t ≠ w}) :
    (contractEdgeSubtype G v w).HasDegTwo x ↔ G.HasDegTwo x.1 := by
  classical
  cases nonempty_fintype V
  rw [hasDegTwo_iff_degree_eq_two, hasDegTwo_iff_degree_eq_two,
    contractVertex_degree_eq hu hv huv_ne huv_nadj hdeg x]

/-- Inductive characterization of a finite subdivision of a simple 3-vertex-connected graph:
either `H` is 3-vertex-connected, or `H` contains a degree-2 vertex `w` with non-adjacent
neighbors `u ≠ v` whose suppression `contractEdgeSubtype H v w` is again `IsSubdivThreeConn`. -/
inductive IsSubdivThreeConn : ∀ {W : Type u}, SimpleGraph W → Prop
  | base {W : Type u} {H : SimpleGraph W} (h3 : H.IsVertexConnected 3) : IsSubdivThreeConn H
  | subdiv {W : Type u} {H : SimpleGraph W} {w u v : W}
      (hu : H.Adj w u) (hv : H.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ H.Adj u v)
      (hdeg : ∀ x, H.Adj w x → x = u ∨ x = v)
      (hprev : IsSubdivThreeConn (H.contractEdgeSubtype v w)) : IsSubdivThreeConn H

/-- Graph isomorphism induced on `contractEdgeSubtype` by an isomorphism `G ≃g H`. -/
def contractVertexIsoOfIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x y : V) :
    contractEdgeSubtype G x y ≃g contractEdgeSubtype H (e x) (e y) where
  toEquiv := Equiv.subtypeEquiv e.toEquiv (fun v ↦ by
    change v ≠ y ↔ e v ≠ e y
    exact e.injective.ne_iff.symm)
  map_rel_iff' := by
    intro a b
    rw [contractVertex_adj_iff, contractVertex_adj_iff]
    constructor
    · rintro ⟨hne, h | ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (congrArg e (congrArg Subtype.val h'))),
          Or.inl (e.map_rel_iff.mp h)⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (congrArg e (congrArg Subtype.val h'))),
          Or.inr (Or.inl ⟨e.injective ha, e.map_rel_iff.mp hb⟩)⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (congrArg e (congrArg Subtype.val h'))),
          Or.inr (Or.inr ⟨e.injective hb, e.map_rel_iff.mp ha⟩)⟩
    · rintro ⟨hne, h | ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (e.injective (congrArg Subtype.val h'))),
          Or.inl (e.map_rel_iff.mpr h)⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (e.injective (congrArg Subtype.val h'))),
          Or.inr (Or.inl ⟨congrArg e ha, e.map_rel_iff.mpr hb⟩)⟩
      · refine ⟨fun h' ↦ hne (Subtype.ext (e.injective (congrArg Subtype.val h'))),
          Or.inr (Or.inr ⟨congrArg e hb, e.map_rel_iff.mpr ha⟩)⟩

lemma IsSubdivThreeConn.iso {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn G) (e : G ≃g H) : IsSubdivThreeConn H := by
  induction h generalizing W with
  | base h3 =>
    exact .base (e.isVertexConnected_iff.mpr h3)
  | subdiv hu hv huv_ne huv_nadj hdeg _ ih =>
    refine .subdiv (e.map_rel_iff.mpr hu) (e.map_rel_iff.mpr hv) (e.injective.ne huv_ne)
      (fun h' ↦ huv_nadj (e.map_rel_iff.mp h')) (fun x hx ↦ ?_)
      (ih (contractVertexIsoOfIso e _ _))
    rcases hdeg (e.symm x) (e.map_rel_iff.mp (by simpa using hx)) with h' | h'
    · left; exact e.symm.injective (by simpa using h')
    · right; exact e.symm.injective (by simpa using h')

lemma IsSubdivThreeConn.connected {H : SimpleGraph W} (h : IsSubdivThreeConn H) :
    H.Connected := by
  induction h with
  | base h3 => exact h3.connected (by decide)
  | subdiv _ hv _ _ _ _ ih =>
    exact (hv.symm.connected_contractEdge_iff).mp ((contractVertexIso hv.symm).connected_iff.mp ih)

lemma IsSubdivThreeConn.two_le_degree {H : SimpleGraph W} [hft : Fintype W]
    [hdec : DecidableRel H.Adj] (h : IsSubdivThreeConn H) (x : W) : 2 ≤ H.degree x := by
  revert hft hdec x
  induction h with
  | @base W H h3 =>
    intro hft hdec x
    have := h3.three_le_degree_of_three x
    omega
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg _ ih =>
    intro hft hdec x
    classical
    by_cases hxw : x = w
    · subst hxw
      have hd : H.HasDegTwo x := ⟨u, v, hu, hv, huv_ne, hdeg⟩
      rw [hasDegTwo_iff_degree_eq_two.mp hd]
    · have h1 := ih ⟨x, hxw⟩
      rwa [contractVertex_degree_eq hu hv huv_ne huv_nadj hdeg ⟨x, hxw⟩] at h1

lemma IsSubdivThreeConn.four_le_card_branch {H : SimpleGraph W} [hft : Fintype W]
    [hdec : DecidableRel H.Adj] (h : IsSubdivThreeConn H) :
    4 ≤ (Finset.univ.filter fun x : W ↦ 3 ≤ H.degree x).card := by
  revert hft hdec
  induction h with
  | @base W H h3 =>
    intro hft hdec
    have hfilt : (Finset.univ.filter fun x : W ↦ 3 ≤ H.degree x) = Finset.univ := by
      ext x; simp [h3.three_le_degree_of_three x]
    rw [hfilt, Finset.card_univ]
    have := h3.add_one_le_natCard (n := 3)
    simpa [Nat.card_eq_fintype_card] using this
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg _ ih =>
    intro hft hdec
    classical
    let S' := Finset.univ.filter fun x : {t : W // t ≠ w} ↦
      3 ≤ (contractEdgeSubtype H v w).degree x
    let S := Finset.univ.filter fun x : W ↦ 3 ≤ H.degree x
    have hsub : S'.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [contractVertex_degree_eq hu hv huv_ne huv_nadj hdeg y] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
    exact le_trans ih hcard

lemma IsSubdivThreeConn.isVertexConnected_three_of_forall_not_hasDegTwo {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) (hno : ∀ x : W, ¬ H.HasDegTwo x) : H.IsVertexConnected 3 := by
  cases h with
  | base h3 => exact h3
  | subdiv hu hv huv_ne _ hdeg _ =>
    exact (hno _ ⟨_, _, hu, hv, huv_ne, hdeg⟩).elim

lemma IsSubdivThreeConn.not_adj_of_deg_two {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) {w u v : W}
    (hu : H.Adj w u) (hv : H.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, H.Adj w x → x = u ∨ x = v) : ¬ H.Adj u v := by
  revert hfin w u v
  induction h with
  | @base W H h3 =>
    intro hfin w u v hu hv huv_ne hdeg
    classical
    cases nonempty_fintype W
    have h3d := h3.three_le_degree_of_three w
    have h2d := hasDegTwo_iff_degree_eq_two.mp ⟨u, v, hu, hv, huv_ne, hdeg⟩
    omega
  | @subdiv W H w₀ u₀ v₀ hu₀ hv₀ huv₀_ne huv₀_nadj hdeg₀ hprev ih =>
    intro hfin w u v hu hv huv_ne hdeg huv_adj
    by_cases hww : w = w₀
    · subst hww
      rcases hdeg₀ u hu with rfl | rfl <;> rcases hdeg₀ v hv with rfl | rfl
      · exact huv_ne rfl
      · exact huv₀_nadj huv_adj
      · exact huv₀_nadj huv_adj.symm
      · exact huv_ne rfl
    · have huw₀ : u ≠ w₀ := by
        rintro rfl
        rcases hdeg₀ w hu.symm with h1 | h1 <;> rcases hdeg₀ v huv_adj with h2 | h2
        · exact hv.ne (h1.trans h2.symm)
        · exact huv₀_nadj (h1 ▸ h2 ▸ hv)
        · exact huv₀_nadj (h2 ▸ h1 ▸ hv.symm)
        · exact hv.ne (h1.trans h2.symm)
      have hvw₀ : v ≠ w₀ := by
        rintro rfl
        rcases hdeg₀ w hv.symm with h1 | h1 <;> rcases hdeg₀ u huv_adj.symm with h2 | h2
        · exact hu.ne (h1.trans h2.symm)
        · exact huv₀_nadj (h1 ▸ h2 ▸ hu)
        · exact huv₀_nadj (h2 ▸ h1 ▸ hu.symm)
        · exact hu.ne (h1.trans h2.symm)
      let H' := H.contractEdgeSubtype v₀ w₀
      have hu' : H'.Adj ⟨w, hww⟩ ⟨u, huw₀⟩ :=
        ⟨fun h ↦ hu.ne (congrArg Subtype.val h), Or.inl hu⟩
      have hv' : H'.Adj ⟨w, hww⟩ ⟨v, hvw₀⟩ :=
        ⟨fun h ↦ hv.ne (congrArg Subtype.val h), Or.inl hv⟩
      have huv'_ne : (⟨u, huw₀⟩ : {t // t ≠ w₀}) ≠ ⟨v, hvw₀⟩ :=
        fun h ↦ huv_ne (congrArg Subtype.val h)
      have hdeg' : ∀ x : {t // t ≠ w₀}, H'.Adj ⟨w, hww⟩ x →
          x = ⟨u, huw₀⟩ ∨ x = ⟨v, hvw₀⟩ := by
        intro x hx
        rw [contractVertex_adj_iff] at hx
        rcases hx.2 with h1 | ⟨hwv₀, hw₀x⟩ | ⟨hxv₀, hww₀⟩
        · rcases hdeg x.1 h1 with h2 | h2
          · left; exact Subtype.ext h2
          · right; exact Subtype.ext h2
        · exfalso
          have hwv₀' : w = v₀ := hwv₀
          rcases hdeg w₀ (hwv₀'.symm ▸ hv₀.symm) with h1 | h1
          · exact huw₀ h1.symm
          · exact hvw₀ h1.symm
        · exfalso
          rcases hdeg w₀ hww₀ with h1 | h1
          · exact huw₀ h1.symm
          · exact hvw₀ h1.symm
      have huv'_adj : H'.Adj ⟨u, huw₀⟩ ⟨v, hvw₀⟩ :=
        ⟨huv'_ne, Or.inl huv_adj⟩
      exact ih hu' hv' huv'_ne hdeg' huv'_adj

lemma contractVertex_swap_eq {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    contractEdgeSubtype G u w = contractEdgeSubtype G v w := by
  ext a b
  rw [contractVertex_adj_iff, contractVertex_adj_iff]
  refine and_congr_right fun hne ↦ ?_
  constructor
  · rintro (h | ⟨ha, hwb⟩ | ⟨hb, haw⟩)
    · exact Or.inl h
    · rcases hdeg b.1 hwb with hbu | hbv
      · exact (hne (Subtype.ext (ha.trans hbu.symm))).elim
      · exact Or.inr (Or.inr ⟨hbv, ha.symm ▸ hu.symm⟩)
    · rcases hdeg a.1 haw.symm with hau | hav
      · exact (hne (Subtype.ext (hau.trans hb.symm))).elim
      · exact Or.inr (Or.inl ⟨hav, hb.symm ▸ hu⟩)
  · rintro (h | ⟨ha, hwb⟩ | ⟨hb, haw⟩)
    · exact Or.inl h
    · rcases hdeg b.1 hwb with hbu | hbv
      · exact Or.inr (Or.inr ⟨hbu, ha.symm ▸ hv.symm⟩)
      · exact (hne (Subtype.ext (ha.trans hbv.symm))).elim
    · rcases hdeg a.1 haw.symm with hau | hav
      · exact Or.inr (Or.inl ⟨hau, hb.symm ▸ hv⟩)
      · exact (hne (Subtype.ext (hav.trans hb.symm))).elim

/-- Suppressing any degree-2 vertex of an `IsSubdivThreeConn` graph preserves
`IsSubdivThreeConn`. -/
theorem IsSubdivThreeConn.contractVertex_any {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) {w u v : W}
    (hu : H.Adj w u) (hv : H.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, H.Adj w x → x = u ∨ x = v) :
    IsSubdivThreeConn (H.contractEdgeSubtype v w) := by
  revert hfin w u v
  induction h with
  | @base W H h3 =>
    intro hfin w u v hu hv huv_ne hdeg
    classical
    cases nonempty_fintype W
    have h3d := h3.three_le_degree_of_three w
    have h2d := hasDegTwo_iff_degree_eq_two.mp ⟨u, v, hu, hv, huv_ne, hdeg⟩
    omega
  | @subdiv W H w₀ u₀ v₀ hu₀ hv₀ huv₀_ne huv₀_nadj hdeg₀ hprev ih =>
    intro hfin w u v hu hv huv_ne hdeg
    by_cases hww : w = w₀
    · subst hww
      rcases hdeg₀ v hv with rfl | rfl
      · rw [contractVertex_swap_eq hu₀ hv₀ hdeg₀]; exact hprev
      · exact hprev
    · have huv_nadj : ¬ H.Adj u v :=
        (IsSubdivThreeConn.subdiv hu₀ hv₀ huv₀_ne huv₀_nadj hdeg₀ hprev).not_adj_of_deg_two
          hu hv huv_ne hdeg
      let H₀ := H.contractEdgeSubtype v₀ w₀
      let Hw := H.contractEdgeSubtype v w
      -- Two cases: whether w and w₀ are adjacent
      by_cases hadj_ww₀ : H.Adj w w₀
      · -- w ~ w₀: let a be w's other neighbor (≠ w₀) and b be w₀'s other neighbor (≠ w)
        obtain ⟨a, ha_adj, haw₀, hdeg_w⟩ :
            ∃ a, H.Adj w a ∧ a ≠ w₀ ∧ ∀ x, H.Adj w x → x = a ∨ x = w₀ := by
          rcases hdeg w₀ hadj_ww₀ with rfl | rfl
          · exact ⟨v, hv, huv_ne.symm, fun x hx ↦ (hdeg x hx).symm⟩
          · exact ⟨u, hu, huv_ne, hdeg⟩
        obtain ⟨b, hb_adj, hbw, hdeg_w₀⟩ :
            ∃ b, H.Adj w₀ b ∧ b ≠ w ∧ ∀ x, H.Adj w₀ x → x = b ∨ x = w := by
          rcases hdeg₀ w hadj_ww₀.symm with rfl | rfl
          · exact ⟨v₀, hv₀, huv₀_ne.symm, fun x hx ↦ (hdeg₀ x hx).symm⟩
          · exact ⟨u₀, hu₀, huv₀_ne, hdeg₀⟩
        have hab_ne : a ≠ b := by
          rintro rfl
          -- Then w, w₀ share the same other neighbor a; in H₀, w has only neighbor a (deg 1 < 2)!
          have hH₀_eq : H₀ = H.contractEdgeSubtype a w₀ := by
            rcases hdeg₀ a hb_adj with rfl | rfl
            · exact (contractVertex_swap_eq hu₀ hv₀ hdeg₀).symm
            · rfl
          classical
          cases nonempty_fintype W
          have h2 : 2 ≤ H₀.degree ⟨w, hww⟩ := hprev.two_le_degree ⟨w, hww⟩
          have hdeg_le : H₀.degree ⟨w, hww⟩ ≤ 1 := by
            rw [← card_neighborFinset_eq_degree]
            have hsub : H₀.neighborFinset ⟨w, hww⟩ ⊆ {⟨a, haw₀⟩} := by
              intro x hx
              rw [mem_neighborFinset, hH₀_eq, contractVertex_adj_iff] at hx
              simp only [Finset.mem_singleton]
              rcases hx.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · rcases hdeg_w x.1 h1 with rfl | h2
                · rfl
                · exact (x.2 h2).elim
              · exact (ha_adj.ne h1).elim
              · exact Subtype.ext h1
            exact le_trans (Finset.card_le_card hsub) (by simp)
          omega
        have hH₀_eq : H₀ = H.contractEdgeSubtype b w₀ := by
          rcases hdeg₀ b hb_adj with rfl | rfl
          · exact (contractVertex_swap_eq hu₀ hv₀ hdeg₀).symm
          · rfl
        have hHw_eq : Hw = H.contractEdgeSubtype a w := by
          rcases hdeg a ha_adj with rfl | rfl
          · exact (contractVertex_swap_eq hu hv hdeg).symm
          · rfl
        have hH₀_prev : IsSubdivThreeConn (H.contractEdgeSubtype b w₀) := hH₀_eq ▸ hprev
        -- In H.contractEdgeSubtype b w₀, w has degree 2 with neighbors a and b
        have hwa' : (H.contractEdgeSubtype b w₀).Adj ⟨w, hww⟩ ⟨a, haw₀⟩ :=
          ⟨fun h ↦ ha_adj.ne (congrArg Subtype.val h), Or.inl ha_adj⟩
        have hwb' : (H.contractEdgeSubtype b w₀).Adj ⟨w, hww⟩ ⟨b, hb_adj.ne.symm⟩ :=
          ⟨fun h ↦ hbw.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hadj_ww₀⟩)⟩
        have hab'_ne : (⟨a, haw₀⟩ : {t // t ≠ w₀}) ≠ ⟨b, hb_adj.ne.symm⟩ :=
          fun h ↦ hab_ne (congrArg Subtype.val h)
        have hdeg'_w : ∀ x : {t // t ≠ w₀}, (H.contractEdgeSubtype b w₀).Adj ⟨w, hww⟩ x →
            x = ⟨a, haw₀⟩ ∨ x = ⟨b, hb_adj.ne.symm⟩ := by
          intro x hx
          rw [contractVertex_adj_iff] at hx
          rcases hx.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · rcases hdeg_w x.1 h1 with rfl | h2
            · exact Or.inl rfl
            · exact (x.2 h2).elim
          · exact (hbw h1.symm).elim
          · exact Or.inr (Subtype.ext h1)
        have hab_nadj' : ¬ (H.contractEdgeSubtype b w₀).Adj ⟨a, haw₀⟩ ⟨b, hb_adj.ne.symm⟩ :=
          hH₀_prev.not_adj_of_deg_two hwa' hwb' hab'_ne hdeg'_w
        have hab_nadj : ¬ H.Adj a b := fun h ↦ hab_nadj' ⟨hab'_ne, Or.inl h⟩
        have hstep1 : IsSubdivThreeConn ((H.contractEdgeSubtype b w₀).contractEdgeSubtype
            ⟨b, hb_adj.ne.symm⟩ ⟨w, hww⟩) := by
          have ih' : H₀.Adj ⟨w, hww⟩ ⟨a, haw₀⟩ → H₀.Adj ⟨w, hww⟩ ⟨b, hb_adj.ne.symm⟩ →
              (⟨a, haw₀⟩ : {t // t ≠ w₀}) ≠ ⟨b, hb_adj.ne.symm⟩ →
              (∀ x, H₀.Adj ⟨w, hww⟩ x → x = ⟨a, haw₀⟩ ∨ x = ⟨b, hb_adj.ne.symm⟩) →
              IsSubdivThreeConn (H₀.contractEdgeSubtype ⟨b, hb_adj.ne.symm⟩ ⟨w, hww⟩) :=
            fun h1 h2 h3 h4 ↦ ih h1 h2 h3 h4
          rw [hH₀_eq] at ih'
          exact ih' hwa' hwb' hab'_ne hdeg'_w
        -- Now in Hw = H.contractEdgeSubtype a w, w₀ has degree 2 with non-adjacent neighbors a, b
        have hw₀a : (H.contractEdgeSubtype a w).Adj ⟨w₀, Ne.symm hww⟩ ⟨a, ha_adj.ne.symm⟩ :=
          ⟨fun h ↦ haw₀.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hadj_ww₀.symm⟩)⟩
        have hw₀b : (H.contractEdgeSubtype a w).Adj ⟨w₀, Ne.symm hww⟩ ⟨b, hbw⟩ :=
          ⟨fun h ↦ hb_adj.ne (congrArg Subtype.val h), Or.inl hb_adj⟩
        have hab''_ne : (⟨a, ha_adj.ne.symm⟩ : {t // t ≠ w}) ≠ ⟨b, hbw⟩ :=
          fun h ↦ hab_ne (congrArg Subtype.val h)
        have hab''_nadj : ¬ (H.contractEdgeSubtype a w).Adj ⟨a, ha_adj.ne.symm⟩ ⟨b, hbw⟩ := by
          intro h
          rw [contractVertex_adj_iff] at h
          rcases h.2 with h1 | ⟨_, hwb⟩ | ⟨hba, _⟩
          · exact hab_nadj h1
          · rcases hdeg_w b hwb with h1 | h1
            · exact hab_ne h1.symm
            · exact hb_adj.ne h1.symm
          · exact hab_ne hba.symm
        have hdeg_w₀' : ∀ x : {t // t ≠ w}, (H.contractEdgeSubtype a w).Adj ⟨w₀, Ne.symm hww⟩ x →
            x = ⟨a, ha_adj.ne.symm⟩ ∨ x = ⟨b, hbw⟩ := by
          intro x hx
          rw [contractVertex_adj_iff] at hx
          rcases hx.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · rcases hdeg_w₀ x.1 h1 with rfl | h2
            · exact Or.inr rfl
            · exact (x.2 h2).elim
          · exact (haw₀ h1.symm).elim
          · exact Or.inl (Subtype.ext h1)
        -- Commutativity iso between the two double contractions!
        let e : ((H.contractEdgeSubtype b w₀).contractEdgeSubtype ⟨b, hb_adj.ne.symm⟩ ⟨w, hww⟩) ≃g
            ((H.contractEdgeSubtype a w).contractEdgeSubtype ⟨b, hbw⟩ ⟨w₀, Ne.symm hww⟩) :=
          { toEquiv :=
              { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                  fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
                invFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                  fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := by
              intro x y
              have hne_iff : (⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                    fun h ↦ x.1.2 (congrArg Subtype.val h)⟩ :
                    {t : {s // s ≠ w} // t ≠ ⟨w₀, Ne.symm hww⟩}) ≠
                  ⟨⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩,
                    fun h ↦ y.1.2 (congrArg Subtype.val h)⟩ ↔ x ≠ y := by
                constructor
                · intro h hxy; exact h (by subst hxy; rfl)
                · intro h hxy; exact h (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hxy)))
              change ((H.contractEdgeSubtype a w).contractEdgeSubtype
                  ⟨b, hbw⟩ ⟨w₀, Ne.symm hww⟩).Adj ⟨⟨x.1.1, _⟩, _⟩ ⟨⟨y.1.1, _⟩, _⟩ ↔
                ((H.contractEdgeSubtype b w₀).contractEdgeSubtype
                  ⟨b, hb_adj.ne.symm⟩ ⟨w, hww⟩).Adj x y
              rw [contractVertex_adj_iff, contractVertex_adj_iff, hne_iff]
              refine and_congr_right fun hne ↦ ?_
              have hne_val : x.1.1 ≠ y.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
              have hxw : x.1.1 ≠ w := fun h ↦ x.2 (Subtype.ext h)
              have hyw : y.1.1 ≠ w := fun h ↦ y.2 (Subtype.ext h)
              have hxw₀ : x.1.1 ≠ w₀ := x.1.2
              have hyw₀ : y.1.1 ≠ w₀ := y.1.2
              have hL : ∀ (p q : W) (hpw : p ≠ w) (hqw : q ≠ w),
                  p ≠ w₀ → q ≠ w₀ → p ≠ q →
                  (((H.contractEdgeSubtype a w).Adj ⟨p, hpw⟩ ⟨q, hqw⟩ ∨
                    (p = b ∧ (H.contractEdgeSubtype a w).Adj ⟨w₀, Ne.symm hww⟩ ⟨q, hqw⟩) ∨
                    (q = b ∧ (H.contractEdgeSubtype a w).Adj ⟨p, hpw⟩ ⟨w₀, Ne.symm hww⟩)) ↔
                  (H.Adj p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a))) := by
                intro p q hpw hqw hpw₀ hqw₀ hpq
                rw [contractVertex_adj_iff, contractVertex_adj_iff, contractVertex_adj_iff]
                constructor
                · rintro (⟨_, h | ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨rfl, _, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
                    ⟨rfl, _, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                  · exact Or.inl h
                  · rcases hdeg_w q h1 with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hqw₀ rfl).elim
                  · rcases hdeg_w p h1.symm with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hpw₀ rfl).elim
                  · rcases hdeg_w₀ q h with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hqw rfl).elim
                  · exact (haw₀ h1.symm).elim
                  · exact Or.inr (Or.inr ⟨rfl, h1⟩)
                  · rcases hdeg_w₀ p h.symm with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hpw rfl).elim
                  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
                  · exact (haw₀ h1.symm).elim
                · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'), Or.inl h⟩
                  · exact Or.inr (Or.inr ⟨rfl, fun h' ↦ hpw₀ (congrArg Subtype.val h'),
                      Or.inr (Or.inl ⟨rfl, hadj_ww₀⟩)⟩)
                  · exact Or.inr (Or.inl ⟨rfl, fun h' ↦ hqw₀ (congrArg Subtype.val h').symm,
                      Or.inr (Or.inr ⟨rfl, hadj_ww₀.symm⟩)⟩)
              have hR : ∀ (p q : W), p ≠ w → q ≠ w →
                  ∀ (hpw₀ : p ≠ w₀) (hqw₀ : q ≠ w₀), p ≠ q →
                  (((H.contractEdgeSubtype b w₀).Adj ⟨p, hpw₀⟩ ⟨q, hqw₀⟩ ∨
                    (p = b ∧ (H.contractEdgeSubtype b w₀).Adj ⟨w, hww⟩ ⟨q, hqw₀⟩) ∨
                    (q = b ∧ (H.contractEdgeSubtype b w₀).Adj ⟨p, hpw₀⟩ ⟨w, hww⟩)) ↔
                  (H.Adj p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a))) := by
                intro p q hpw hqw hpw₀ hqw₀ hpq
                rw [contractVertex_adj_iff, contractVertex_adj_iff, contractVertex_adj_iff]
                constructor
                · rintro (⟨_, h | ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨rfl, _, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
                    ⟨rfl, _, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                  · exact Or.inl h
                  · rcases hdeg_w₀ q h1 with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hqw rfl).elim
                  · rcases hdeg_w₀ p h1.symm with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact (hpw rfl).elim
                  · rcases hdeg_w q h with rfl | rfl
                    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                    · exact (hqw₀ rfl).elim
                  · exact (hbw h1.symm).elim
                  · exact (hpq h1.symm).elim
                  · rcases hdeg_w p h.symm with rfl | rfl
                    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                    · exact (hpw₀ rfl).elim
                  · exact (hpq h1).elim
                  · exact (hbw h1.symm).elim
                · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'), Or.inl h⟩
                  · exact Or.inr (Or.inr ⟨rfl, fun h' ↦ hpw (congrArg Subtype.val h'),
                      Or.inl ha_adj.symm⟩)
                  · exact Or.inr (Or.inl ⟨rfl, fun h' ↦ hqw (congrArg Subtype.val h').symm,
                      Or.inl ha_adj⟩)
              have h1 := hL x.1.1 y.1.1 hxw hyw hxw₀ hyw₀ hne_val
              have h2 := hR x.1.1 y.1.1 hxw hyw hxw₀ hyw₀ hne_val
              simpa [Subtype.ext_iff, contractVertex_adj_iff] using h1.trans h2.symm }
        change IsSubdivThreeConn Hw
        rw [hHw_eq]
        exact .subdiv hw₀a hw₀b hab''_ne hab''_nadj hdeg_w₀' (hstep1.iso e)
      · -- w and w₀ are NOT adjacent!
        have huw₀ : u ≠ w₀ := fun h ↦ hadj_ww₀ (h ▸ hu)
        have hvw₀ : v ≠ w₀ := fun h ↦ hadj_ww₀ (h ▸ hv)
        have hu₀w : u₀ ≠ w := fun h ↦ hadj_ww₀ (h ▸ hu₀).symm
        have hv₀w : v₀ ≠ w := fun h ↦ hadj_ww₀ (h ▸ hv₀).symm
        have hu' : H₀.Adj ⟨w, hww⟩ ⟨u, huw₀⟩ :=
          ⟨fun h ↦ hu.ne (congrArg Subtype.val h), Or.inl hu⟩
        have hv' : H₀.Adj ⟨w, hww⟩ ⟨v, hvw₀⟩ :=
          ⟨fun h ↦ hv.ne (congrArg Subtype.val h), Or.inl hv⟩
        have huv'_ne : (⟨u, huw₀⟩ : {t // t ≠ w₀}) ≠ ⟨v, hvw₀⟩ :=
          fun h ↦ huv_ne (congrArg Subtype.val h)
        have hdeg' : ∀ x : {t // t ≠ w₀}, H₀.Adj ⟨w, hww⟩ x →
            x = ⟨u, huw₀⟩ ∨ x = ⟨v, hvw₀⟩ := by
          intro x hx
          rw [contractVertex_adj_iff] at hx
          rcases hx.2 with h1 | ⟨hwv₀, _⟩ | ⟨_, hww₀⟩
          · rcases hdeg x.1 h1 with h2 | h2
            · exact Or.inl (Subtype.ext h2)
            · exact Or.inr (Subtype.ext h2)
          · exact (hv₀w hwv₀.symm).elim
          · exact (hadj_ww₀ hww₀).elim
        have huv'_nadj : ¬ H₀.Adj ⟨u, huw₀⟩ ⟨v, hvw₀⟩ :=
          hprev.not_adj_of_deg_two hu' hv' huv'_ne hdeg'
        have hpair_ne : ¬ ((u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact huv'_nadj ⟨huv'_ne, Or.inr (Or.inr ⟨rfl, hu₀.symm⟩)⟩
          · exact huv'_nadj ⟨huv'_ne, Or.inr (Or.inl ⟨rfl, hu₀⟩)⟩
        have hstep1 : IsSubdivThreeConn (H₀.contractEdgeSubtype ⟨v, hvw₀⟩ ⟨w, hww⟩) :=
          ih hu' hv' huv'_ne hdeg'
        have hu₀' : Hw.Adj ⟨w₀, Ne.symm hww⟩ ⟨u₀, hu₀w⟩ :=
          ⟨fun h ↦ hu₀.ne (congrArg Subtype.val h), Or.inl hu₀⟩
        have hv₀' : Hw.Adj ⟨w₀, Ne.symm hww⟩ ⟨v₀, hv₀w⟩ :=
          ⟨fun h ↦ hv₀.ne (congrArg Subtype.val h), Or.inl hv₀⟩
        have huv₀'_ne : (⟨u₀, hu₀w⟩ : {t // t ≠ w}) ≠ ⟨v₀, hv₀w⟩ :=
          fun h ↦ huv₀_ne (congrArg Subtype.val h)
        have huv₀'_nadj : ¬ Hw.Adj ⟨u₀, hu₀w⟩ ⟨v₀, hv₀w⟩ := by
          intro h
          rw [contractVertex_adj_iff] at h
          rcases h.2 with h1 | ⟨hu₀v, hwv₀⟩ | ⟨hv₀v, hu₀w'⟩
          · exact huv₀_nadj h1
          · rcases hdeg v₀ hwv₀ with h2 | h2
            · exact hpair_ne (Or.inr ⟨h2.symm, hu₀v.symm⟩)
            · exact huv₀_ne (hu₀v.trans h2.symm)
          · rcases hdeg u₀ hu₀w'.symm with h2 | h2
            · exact hpair_ne (Or.inl ⟨h2.symm, hv₀v.symm⟩)
            · exact huv₀_ne (h2.trans hv₀v.symm)
        have hdeg₀' : ∀ x : {t // t ≠ w}, Hw.Adj ⟨w₀, Ne.symm hww⟩ x →
            x = ⟨u₀, hu₀w⟩ ∨ x = ⟨v₀, hv₀w⟩ := by
          intro x hx
          rw [contractVertex_adj_iff] at hx
          rcases hx.2 with h1 | ⟨hw₀v, _⟩ | ⟨_, hw₀w⟩
          · rcases hdeg₀ x.1 h1 with h2 | h2
            · exact Or.inl (Subtype.ext h2)
            · exact Or.inr (Subtype.ext h2)
          · exact (hvw₀ hw₀v.symm).elim
          · exact (hadj_ww₀ hw₀w.symm).elim
        let e : (H₀.contractEdgeSubtype ⟨v, hvw₀⟩ ⟨w, hww⟩) ≃g
            (Hw.contractEdgeSubtype ⟨v₀, hv₀w⟩ ⟨w₀, Ne.symm hww⟩) :=
          { toEquiv :=
              { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                  fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
                invFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                  fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := by
              intro x y
              have hne_iff : (⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
                    fun h ↦ x.1.2 (congrArg Subtype.val h)⟩ :
                    {t : {s // s ≠ w} // t ≠ ⟨w₀, Ne.symm hww⟩}) ≠
                  ⟨⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩,
                    fun h ↦ y.1.2 (congrArg Subtype.val h)⟩ ↔ x ≠ y := by
                constructor
                · intro h hxy; exact h (by subst hxy; rfl)
                · intro h hxy; exact h (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hxy)))
              change (Hw.contractEdgeSubtype ⟨v₀, hv₀w⟩ ⟨w₀, Ne.symm hww⟩).Adj
                ⟨⟨x.1.1, _⟩, _⟩ ⟨⟨y.1.1, _⟩, _⟩ ↔
                (H₀.contractEdgeSubtype ⟨v, hvw₀⟩ ⟨w, hww⟩).Adj x y
              rw [contractVertex_adj_iff, contractVertex_adj_iff, hne_iff]
              refine and_congr_right fun hne ↦ ?_
              have hne_val : x.1.1 ≠ y.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
              have hxw : x.1.1 ≠ w := fun h ↦ x.2 (Subtype.ext h)
              have hyw : y.1.1 ≠ w := fun h ↦ y.2 (Subtype.ext h)
              have hxw₀ : x.1.1 ≠ w₀ := x.1.2
              have hyw₀ : y.1.1 ≠ w₀ := y.1.2
              have hchar : ∀ (p q : W) (hpw : p ≠ w) (hqw : q ≠ w),
                  p ≠ w₀ → q ≠ w₀ → p ≠ q →
                  ((Hw.Adj ⟨p, hpw⟩ ⟨q, hqw⟩ ∨
                    (p = v₀ ∧ Hw.Adj ⟨w₀, Ne.symm hww⟩ ⟨q, hqw⟩) ∨
                    (q = v₀ ∧ Hw.Adj ⟨p, hpw⟩ ⟨w₀, Ne.symm hww⟩)) ↔
                  (H.Adj p q ∨ (p = u ∧ q = v) ∨ (p = v ∧ q = u) ∨
                    (p = u₀ ∧ q = v₀) ∨ (p = v₀ ∧ q = u₀))) := by
                intro p q hpw hqw hpw₀ hqw₀ hpq
                rw [contractVertex_adj_iff, contractVertex_adj_iff, contractVertex_adj_iff]
                constructor
                · rintro (⟨_, h | ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨rfl, _, h | ⟨h1, _⟩ | ⟨_, h1⟩⟩ |
                    ⟨rfl, _, h | ⟨_, h1⟩ | ⟨h1, _⟩⟩)
                  · exact Or.inl h
                  · rcases hdeg q h1 with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                    · exact (hpq rfl).elim
                  · rcases hdeg p h1.symm with rfl | rfl
                    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                    · exact (hpq rfl).elim
                  · rcases hdeg₀ q h with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
                    · exact (hpq rfl).elim
                  · exact (hvw₀ h1.symm).elim
                  · exact (hadj_ww₀ h1.symm).elim
                  · rcases hdeg₀ p h.symm with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                    · exact (hpq rfl).elim
                  · exact (hadj_ww₀ h1).elim
                  · exact (hvw₀ h1.symm).elim
                · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'), Or.inl h⟩
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'),
                      Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'),
                      Or.inr (Or.inl ⟨rfl, hu⟩)⟩
                  · exact Or.inr (Or.inr ⟨rfl, fun h' ↦ hpw₀ (congrArg Subtype.val h'),
                      Or.inl hu₀.symm⟩)
                  · exact Or.inr (Or.inl ⟨rfl, fun h' ↦ hqw₀ (congrArg Subtype.val h').symm,
                      Or.inl hu₀⟩)
              have hchar' : ∀ (p q : W), p ≠ w → q ≠ w →
                  ∀ (hpw₀ : p ≠ w₀) (hqw₀ : q ≠ w₀), p ≠ q →
                  ((H₀.Adj ⟨p, hpw₀⟩ ⟨q, hqw₀⟩ ∨
                    (p = v ∧ H₀.Adj ⟨w, hww⟩ ⟨q, hqw₀⟩) ∨
                    (q = v ∧ H₀.Adj ⟨p, hpw₀⟩ ⟨w, hww⟩)) ↔
                  (H.Adj p q ∨ (p = u ∧ q = v) ∨ (p = v ∧ q = u) ∨
                    (p = u₀ ∧ q = v₀) ∨ (p = v₀ ∧ q = u₀))) := by
                intro p q hpw hqw hpw₀ hqw₀ hpq
                rw [contractVertex_adj_iff, contractVertex_adj_iff, contractVertex_adj_iff]
                constructor
                · rintro (⟨_, h | ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨rfl, _, h | ⟨h1, _⟩ | ⟨_, h1⟩⟩ |
                    ⟨rfl, _, h | ⟨_, h1⟩ | ⟨h1, _⟩⟩)
                  · exact Or.inl h
                  · rcases hdeg₀ q h1 with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
                    · exact (hpq rfl).elim
                  · rcases hdeg₀ p h1.symm with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                    · exact (hpq rfl).elim
                  · rcases hdeg q h with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                    · exact (hpq rfl).elim
                  · exact (hv₀w h1.symm).elim
                  · exact (hadj_ww₀ h1).elim
                  · rcases hdeg p h.symm with rfl | rfl
                    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                    · exact (hpq rfl).elim
                  · exact (hadj_ww₀ h1.symm).elim
                  · exact (hv₀w h1.symm).elim
                · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'), Or.inl h⟩
                  · exact Or.inr (Or.inr ⟨rfl, fun h' ↦ hpw (congrArg Subtype.val h'),
                      Or.inl hu.symm⟩)
                  · exact Or.inr (Or.inl ⟨rfl, fun h' ↦ hqw (congrArg Subtype.val h').symm,
                      Or.inl hu⟩)
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'),
                      Or.inr (Or.inr ⟨rfl, hu₀.symm⟩)⟩
                  · exact Or.inl ⟨fun h' ↦ hpq (congrArg Subtype.val h'),
                      Or.inr (Or.inl ⟨rfl, hu₀⟩)⟩
              simpa [Hw, Subtype.ext_iff, contractVertex_adj_iff] using
                (hchar x.1.1 y.1.1 hxw hyw hxw₀ hyw₀ hne_val).trans
                  (hchar' x.1.1 y.1.1 hxw hyw hxw₀ hyw₀ hne_val).symm }
        exact .subdiv hu₀' hv₀' huv₀'_ne huv₀'_nadj hdeg₀' (hstep1.iso e)

/-- Deleting a single edge from a finite 2-vertex-connected graph leaves it connected. -/
lemma connected_deleteEdge_of_isVertexConnected_two {G : SimpleGraph V} [Finite V]
    (h2 : G.IsVertexConnected 2) (u v : V) :
    (G.deleteEdges {s(u, v)}).Connected := by
  classical
  cases nonempty_fintype V
  have hconn : G.Connected := h2.connected (by decide)
  have hreach_uv : (G.deleteEdges {s(u, v)}).Reachable u v := by
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · -- u has a neighbor w ≠ v (since deg u ≥ 2 in a 2-connected graph)
      have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
      have hdeg2 : 2 ≤ G.degree u := by
        by_contra hlt
        have hlt1 : G.degree u ≤ 1 := by omega
        -- At most 1 neighbor; remove that neighbor (or any x ≠ u) to disconnect u from some z!
        have hex : ∃ z : V, z ≠ u ∧ ¬ G.Adj u z := by
          have hlt' : (insert u (G.neighborFinset u)).card < Fintype.card V := by
            have := Finset.card_insert_le u (G.neighborFinset u)
            rw [card_neighborFinset_eq_degree] at this
            rw [Nat.card_eq_fintype_card] at hcard3
            omega
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
          simp only [Finset.mem_insert, mem_neighborFinset, not_or] at hz
          exact ⟨z, hz.1, hz.2⟩
        obtain ⟨z, hzu, hnz⟩ := hex
        obtain ⟨w, hw⟩ : ∃ w : V, w ≠ u ∧ w ≠ z ∧ ∀ t, G.Adj u t → t = w := by
          by_cases hemp : (G.neighborFinset u).Nonempty
          · obtain ⟨w, hw⟩ := hemp
            have hcard1 : (G.neighborFinset u).card = 1 := by
              have hpos := Finset.card_pos.mpr ⟨w, hw⟩
              rw [card_neighborFinset_eq_degree] at hpos ⊢
              omega
            obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hcard1
            have hww' : w = w' := by
              have : w ∈ ({w'} : Finset V) := hw' ▸ hw
              simpa using this
            subst hww'
            have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
            refine ⟨w, huw.ne.symm, fun h ↦ hnz (h ▸ huw), fun t ht ↦ ?_⟩
            have ht' : t ∈ ({w} : Finset V) := hw' ▸ (mem_neighborFinset G u t).mpr ht
            simpa using ht'
          · rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hlt' : ({u, z} : Finset V).card < Fintype.card V := by
              rw [Finset.card_pair hzu.symm, ← Nat.card_eq_fintype_card]; omega
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            refine ⟨w, hw.1, hw.2, fun t ht ↦ ?_⟩
            have ht' : t ∈ (∅ : Finset V) := hemp ▸ (mem_neighborFinset G u t).mpr ht
            exact (Finset.notMem_empty t ht').elim
        have hconn_w := connected_induce_compl_singleton_of_twoConnected h2 w
        obtain ⟨p⟩ := hconn_w ⟨u, hw.1.symm⟩ ⟨z, hw.2.1.symm⟩
        cases p with
        | nil => exact hzu rfl
        | @cons _ y _ hadj _ =>
          exact y.2 (hw.2.2 y.1 hadj)
      have hex_w : ∃ w : V, G.Adj u w ∧ w ≠ v := by
        have hsub : ¬ (G.neighborFinset u ⊆ {v}) := by
          intro h
          have := Finset.card_le_card h
          rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this
          omega
        obtain ⟨w, hwu, hwv⟩ := Finset.not_subset.mp hsub
        exact ⟨w, (mem_neighborFinset G u w).mp hwu, by simpa using hwv⟩
      obtain ⟨w, huw, hwv⟩ := hex_w
      have hconn_u := connected_induce_compl_singleton_of_twoConnected h2 u
      obtain ⟨p⟩ := hconn_u ⟨w, huw.ne.symm⟩ ⟨v, Ne.symm huv⟩
      have hp_del : ∀ {x y : ({u}ᶜ : Set V)}, (G.induce ({u}ᶜ : Set V)).Walk x y →
          (G.deleteEdges {s(u, v)}).Reachable x.1 y.1 := by
        intro x y q
        induction q with
        | nil => exact Reachable.refl _
        | @cons a b c hadj _ ih =>
          refine (Adj.reachable ?_).trans ih
          rw [deleteEdges_adj]
          refine ⟨hadj, fun hmem ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact a.2 ha
          · exact b.2 hb
      have huw_del : (G.deleteEdges {s(u, v)}).Adj u w := by
        rw [deleteEdges_adj]
        refine ⟨huw, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact hwv h2'
        · exact huw.ne h2'.symm
      exact (Adj.reachable huw_del).trans (hp_del p)
  refine { preconnected := fun x y ↦ ?_, nonempty := hconn.nonempty }
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_uv.trans ih
      · exact hreach_uv.symm.trans ih
    · exact (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, he⟩)).trans ih

/-- Every `IsSubdivThreeConn` finite graph is 2-vertex-connected. -/
theorem IsSubdivThreeConn.isVertexConnected_two {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) : H.IsVertexConnected 2 := by
  revert hfin
  induction h with
  | base h3 =>
    intro hfin
    exact isVertexConnected_two_of_three h3
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg hprev ih =>
    intro hfin
    rw [isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have h3 : 3 ≤ Nat.card {t : W // t ≠ w} := ih.add_one_le_natCard (n := 2)
      have hcard := natCard_subtype_ne_add_one w
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast (show 2 + 1 ≤ Nat.card W by omega)
    · by_cases hse : s = ∅
      · subst hse
        intro a b
        obtain ⟨p⟩ := (IsSubdivThreeConn.subdiv hu hv huv_ne huv_nadj hdeg hprev).connected a.1 b.1
        exact ⟨p.induce (∅ᶜ : Set W) (fun _ _ ↦ Set.notMem_empty _)⟩
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hse
        have hs_eq : s = {x} := by
          ext y
          constructor
          · intro hy
            by_contra hyx
            have h2 : (2 : ℕ∞) ≤ s.encard := by
              have hsub : ({x, y} : Set W) ⊆ s := by
                intro t ht; rcases ht with rfl | rfl <;> assumption
              calc (2 : ℕ∞) = ({x, y} : Set W).encard := (Set.encard_pair (Ne.symm hyx)).symm
                _ ≤ s.encard := Set.encard_le_encard hsub
            exact not_lt_of_ge h2 hs
          · rintro rfl; exact hx
        subst hs_eq
        by_cases hxw : x = w
        · subst hxw
          -- H.induce {w}ᶜ is isomorphic to (contractEdgeSubtype H v w).deleteEdges {s(u', v')}
          let H' := H.contractEdgeSubtype v x
          let u' : {t : W // t ≠ x} := ⟨u, hu.ne.symm⟩
          let v' : {t : W // t ≠ x} := ⟨v, hv.ne.symm⟩
          have hdel := connected_deleteEdge_of_isVertexConnected_two ih u' v'
          have hdel_lift : ∀ {p q : {t : W // t ≠ x}},
              (H'.deleteEdges {s(u', v')}).Walk p q →
              (H.induce ({x}ᶜ : Set W)).Reachable ⟨p.1, p.2⟩ ⟨q.1, q.2⟩ := by
            intro p q r
            induction r with
            | nil => exact Reachable.refl _
            | @cons p₁ p₂ p₃ hadj _ ihp =>
              rw [deleteEdges_adj] at hadj
              have hp_adj : H.Adj p₁.1 p₂.1 := by
                have h1 := hadj.1
                rw [contractVertex_adj_iff] at h1
                rcases h1.2 with hG | ⟨hp1v, hxp2⟩ | ⟨hp2v, hp1x⟩
                · exact hG
                · rcases hdeg p₂.1 hxp2 with hp2u | hp2v'
                  · exfalso; apply hadj.2
                    rw [Set.mem_singleton_iff, Sym2.eq_iff]
                    exact Or.inr ⟨Subtype.ext hp1v, Subtype.ext hp2u⟩
                  · exact (h1.1 (Subtype.ext (hp1v.trans hp2v'.symm))).elim
                · rcases hdeg p₁.1 hp1x.symm with hp1u | hp1v'
                  · exfalso; apply hadj.2
                    rw [Set.mem_singleton_iff, Sym2.eq_iff]
                    exact Or.inl ⟨Subtype.ext hp1u, Subtype.ext hp2v⟩
                  · exact (h1.1 (Subtype.ext (hp1v'.trans hp2v.symm))).elim
              exact (Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                (u := ⟨p₁.1, p₁.2⟩) (v := ⟨p₂.1, p₂.2⟩) hp_adj).trans ihp
          intro a b
          obtain ⟨p⟩ := hdel ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
          exact hdel_lift p
        · -- x ≠ w: H'.induce {⟨x, hxw⟩}ᶜ is connected, lift walks via u - w - v
          let H' := H.contractEdgeSubtype v w
          have hconn' := connected_induce_compl_singleton_of_twoConnected ih ⟨x, hxw⟩
          have hw_not : w ∈ ({x}ᶜ : Set W) := fun h ↦ hxw h.symm
          have hstep_lift : ∀ (p q : {t : W // t ≠ w}) (hpx : p.1 ≠ x) (hqx : q.1 ≠ x),
              H'.Adj p q → (H.induce ({x}ᶜ : Set W)).Reachable ⟨p.1, hpx⟩ ⟨q.1, hqx⟩ := by
            intro p q hpx hqx hpq
            rw [contractVertex_adj_iff] at hpq
            rcases hpq.2 with hG | ⟨hpv, hwq⟩ | ⟨hqv, hpw⟩
            · exact Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                (u := ⟨p.1, hpx⟩) (v := ⟨q.1, hqx⟩) hG
            · exact (Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                (u := ⟨p.1, hpx⟩) (v := ⟨w, hw_not⟩) (hpv.symm ▸ hv.symm)).trans
                (Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                  (u := ⟨w, hw_not⟩) (v := ⟨q.1, hqx⟩) hwq)
            · exact (Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                (u := ⟨p.1, hpx⟩) (v := ⟨w, hw_not⟩) hpw).trans
                (Adj.reachable (G := H.induce ({x}ᶜ : Set W))
                  (u := ⟨w, hw_not⟩) (v := ⟨q.1, hqx⟩) (hqv.symm ▸ hv))
          have hwalk_lift : ∀ {p q : ({⟨x, hxw⟩}ᶜ : Set {t : W // t ≠ w})},
              (H'.induce ({⟨x, hxw⟩}ᶜ : Set {t : W // t ≠ w})).Walk p q →
              (H.induce ({x}ᶜ : Set W)).Reachable
                ⟨p.1.1, fun h ↦ p.2 (Set.mem_singleton_iff.mpr
                  (Subtype.ext (Set.mem_singleton_iff.mp h)))⟩
                ⟨q.1.1, fun h ↦ q.2 (Set.mem_singleton_iff.mpr
                  (Subtype.ext (Set.mem_singleton_iff.mp h)))⟩ := by
            intro p q r
            induction r with
            | nil => exact Reachable.refl _
            | @cons p₁ p₂ p₃ hadj _ ihp =>
              exact (hstep_lift p₁.1 p₂.1
                (fun h ↦ p₁.2 (Set.mem_singleton_iff.mpr (Subtype.ext h)))
                (fun h ↦ p₂.2 (Set.mem_singleton_iff.mpr (Subtype.ext h))) hadj).trans ihp
          have hlift : ∀ (a b : ({x}ᶜ : Set W)), a.1 ≠ w → b.1 ≠ w →
              (H.induce ({x}ᶜ : Set W)).Reachable a b := by
            intro a b haw hbw
            obtain ⟨p⟩ := hconn' ⟨⟨a.1, haw⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
              ⟨⟨b.1, hbw⟩, fun h ↦ b.2 (congrArg Subtype.val h)⟩
            exact hwalk_lift p
          -- w has a neighbor in {u, v} \ {x}
          obtain ⟨z, hzw, hzx, hwz⟩ : ∃ z : W, z ≠ w ∧ z ≠ x ∧ H.Adj w z := by
            by_cases hux : u = x
            · exact ⟨v, hv.ne.symm, fun h ↦ huv_ne (hux.trans h.symm), hv⟩
            · exact ⟨u, hu.ne.symm, hux, hu⟩
          have hreach_w : (H.induce ({x}ᶜ : Set W)).Reachable ⟨w, hw_not⟩ ⟨z, hzx⟩ :=
            Adj.reachable (G := H.induce ({x}ᶜ : Set W)) (u := ⟨w, hw_not⟩) (v := ⟨z, hzx⟩) hwz
          intro a b
          by_cases haw : a.1 = w <;> by_cases hbw : b.1 = w
          · have hab : a = b := Subtype.ext (haw.trans hbw.symm)
            rw [hab]
          · have ha : a = ⟨w, hw_not⟩ := Subtype.ext haw
            rw [ha]; exact hreach_w.trans (hlift ⟨z, hzx⟩ b hzw hbw)
          · have hb : b = ⟨w, hw_not⟩ := Subtype.ext hbw
            rw [hb]; exact (hlift a ⟨z, hzx⟩ haw hzw).trans hreach_w.symm
          · exact hlift a b haw hbw

/-- **Existence of a spherical rotation map** for every finite Wagner-planar subdivision of a
3-connected graph. -/
theorem IsSubdivThreeConn.exists_spherical_rotationMap {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) (hplan : H.IsWagnerPlanar) :
    ∃ M : RotationMap H, M.IsSpherical := by
  revert hfin
  induction h with
  | base h3 =>
    intro hfin
    exact exists_spherical_rotationMap_of_threeConnected_isWagnerPlanar h3 hplan
  | subdiv hu hv huv_ne huv_nadj hdeg hprev ih =>
    intro hfin
    obtain ⟨M', hM'⟩ := ih (hplan.contractVertex hv.symm)
    exact ⟨unsuppressVertexMap hu hv huv_ne huv_nadj hdeg M',
      hM'.unsuppressVertex hu hv huv_ne huv_nadj hdeg hprev.connected⟩

/-- **Whitney uniqueness up to reversal** for every finite subdivision of a 3-connected graph. -/
theorem IsSubdivThreeConn.eq_or_eq_reverse {H : SimpleGraph W} [hfin : Finite W]
    (h : IsSubdivThreeConn H) {M₁ M₂ : RotationMap H}
    (hM₁ : M₁.IsSpherical) (hM₂ : M₂.IsSpherical) :
    M₁ = M₂ ∨ M₁ = M₂.reverse := by
  revert hfin
  induction h with
  | base h3 =>
    intro hfin
    exact hM₂.eq_or_eq_reverse_of_threeConnected h3 hM₁
  | subdiv hu hv huv_ne huv_nadj hdeg hprev ih =>
    intro hfin
    have hconn := (IsSubdivThreeConn.subdiv hu hv huv_ne huv_nadj hdeg hprev).connected
    have hM₁' := hM₁.suppressVertex hconn hu hv huv_ne huv_nadj hdeg
    have hM₂' := hM₂.suppressVertex hconn hu hv huv_ne huv_nadj hdeg
    rcases ih hM₁' hM₂' with heq | hrev
    · exact Or.inl (suppressVertexMap_injective hu hv huv_ne huv_nadj hdeg heq)
    · rw [← suppressVertexMap_reverse M₂ hu hv huv_ne huv_nadj hdeg] at hrev
      exact Or.inr (suppressVertexMap_injective hu hv huv_ne huv_nadj hdeg hrev)

end IsSubdivThreeConn

end SimpleGraph
