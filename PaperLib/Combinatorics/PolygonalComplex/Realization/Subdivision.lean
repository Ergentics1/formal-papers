module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.EdgeMergeMaps

/-!
# Edge-Merging Homeomorphism Theorem for Polygonal Realizations

This module establishes the topological invariance of `C.Realization` under merging two distinct
faces `f₁` and `f₂` across a strictly interior shared edge (`mergeFaces_realizationHomeomorph`).

## Main declarations

- `TauCeti.PolygonalComplex.mergeFaces_realizationHomeomorph`: homeomorphism
  `(C.mergeFacePair h).Realization ≃ₜ C.Realization`.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap Real

namespace TauCeti.PolygonalComplex

/-! ### 1. Backward Map and `mergeFaces_realizationHomeomorph` -/

section MergeFaces

private lemma mergeFacesBwd_compat (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : C.Face) :
    TopCat.diskBoundaryInclusion.{0} 2 ≫ mergeFacesBwdFace C h f =
      C.faceAttachingMap f ≫ TopCat.ofHom (mergeFacesBwdSkel C h) := by
  classical
  let m : ℕ := C.sides f₁ - 1
  let k : ℕ := C.sides f₂ - 1
  let N : ℕ := m + k
  let e₀ : C.graph.E := C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩
  let e₀Geom : C.graph.GeomEdge := C.graph.toGeomEdge e₀
  have hm_pos : 0 < m := by have := h.two_le_sides₁; omega
  have hk_pos : 0 < k := by have := h.two_le_sides₂; omega
  have hN_pos : 0 < N := by omega
  let u : ℝ := (m : ℝ) / (N : ℝ)
  have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hN_pos)
  have hu1 : u < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (by omega : m < N))
  let splitC : Circle ≃ₜ Circle := mergeFacesSplitC C h
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph splitC
  let arc₁ : Circle ≃ₜ Circle := mergeArc₁ (C.sides f₁) h.two_le_sides₁
  let arc₂ : Circle ≃ₜ Circle := mergeArc₂ (C.sides f₂) h.two_le_sides₂
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph arc₁
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph arc₂
  let inclSkel := mergeFacesInclSkel C h
  have hincl_dart : ∀ (d : (C.mergeFacePair h).graph.E) (t : I),
      inclSkel ((C.mergeFacePair h).dartPathTop d t) = C.dartPathTop d.1 t :=
    mergeFacesInclSkel_dartPathTop C h
  let noneFace : (C.mergeFacePair h).Face := none
  let mergedFace (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) : (C.mergeFacePair h).Face := some g
  let chordPath := mergeFacesChordPath C h
  have hchordPath (t : I) :
      ((C.mergeFacePair h).realizationFace noneFace)
        (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
          ⟨((-Real.cos (Real.pi * t.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
            exact Real.abs_cos_le_one (Real.pi * t.1))⟩)) = chordPath t :=
    mergeFacesChordPath_apply C h t
  let bwdSkel := mergeFacesBwdSkel C h
  let bwdFace := mergeFacesBwdFace C h
  have bwdSkelCast (d : C.graph.E) (hd : C.graph.toGeomEdge d ≠ e₀Geom) (t : I) :
      bwdSkel (C.dartPathTop d t) =
        (C.mergeFacePair h).realizationIncl ((C.mergeFacePair h).dartPathTop ⟨d, hd⟩ t) :=
    mergeFacesBwdSkel_dartPathTop_ne C h d hd t
  have bwdSkelEdge0 (t : I) : bwdSkel (C.dartPathTop e₀ t) = chordPath t :=
    mergeFacesBwdSkel_dartPathTop_eq C h t
  ext s
  by_cases hf₁ : f = f₁
  · change bwdFace f (TopCat.diskBoundaryInclusion.{0} 2 s) =
      bwdSkel (C.faceAttachingMap f s)
    rw [hf₁, mergeFacesBwdFace_f₁, C.faceAttachingMap_apply]
    obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
    rw [← ht, Path.toCircle_unitToCircle]
    dsimp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, Function.comp_apply, disk₁]
    rw [radialHomeomorph_symm_boundary, ← ht]
    by_cases ht_ge : 1 / (C.sides f₁ : ℝ) ≤ t.1
    · let t' : I := ⟨((C.sides f₁ : ℝ) * t.1 - 1) / (2 * ((C.sides f₁ : ℝ) - 1)), by
        have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (C.sides f₁ : ℝ))).mp ht_ge
        exact div_nonneg (by linarith) (by linarith),
        (div_le_one (by have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
                        linarith)).mpr (by
          have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
          nlinarith [t.2.2])⟩
      have ht'le : t'.1 ≤ 1 / 2 := by
        dsimp only [t']
        have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [t.2.2]
      have harc : arc₁ (TauCeti.unitToCircle t') = TauCeti.unitToCircle t := by
        dsimp only [arc₁]
        rw [mergeArc₁_apply_le (C.sides f₁) h.two_le_sides₁ t' ht'le]
        congr 1; apply Subtype.ext
        dsimp only [t']
        have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₁ : ℝ)),
          ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₁ : ℝ) - 1)]
        ring
      have harc_symm : arc₁.symm (TauCeti.unitToCircle t) = TauCeti.unitToCircle t' :=
        arc₁.symm_apply_eq.mpr harc.symm
      have hbd_t' : diskTwoHomeomorphComplexClosedBall
          (TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
            (TauCeti.unitToCircle t'))) =
          ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
        apply Subtype.ext
        rw [diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
      have huf := upperFold_mem_sphere_of_im_nonneg t' ht'le
      rw [harc_symm, hbd_t', huf]
      have hsymm : diskTwoHomeomorphComplexClosedBall.symm
          ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
            (TauCeti.unitToCircle t')) := by
        apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
        rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
          Homeomorph.apply_symm_apply]
      rw [hsymm]
      dsimp only [splitD]
      rw [radialHomeomorph_symm_boundary, Homeomorph.apply_symm_apply]
      rw [mergeFacesSplitC_symm_unitToCircle]
      let tN : I := plIntervalFun (1 / 2) u t'
      have htN_eq : tN.1 = t'.1 * u / (1 / 2) :=
        plIntervalFun_le (by norm_num) hu0.le hu1.le ht'le
      have htN_le : tN.1 ≤ (m : ℝ) / (N : ℝ) := by
        rw [htN_eq]; change t'.1 * u / (1 / 2) ≤ u
        rw [div_le_iff₀ (by norm_num)]; nlinarith [ht'le]
      rw [(C.mergeFacePair h).realizationFace_boundary noneFace
          (diskBoundaryTwoHomeomorphCircle.symm (TauCeti.unitToCircle tN)),
        Homeomorph.apply_symm_apply, Path.toCircle_unitToCircle]
      have hm_eq : (1 + (N : ℝ) * tN.1) / (C.sides f₁ : ℝ) = t.1 := by
        rw [htN_eq]; dsimp only [u, t']
        have hm_cast : (C.sides f₁ : ℝ) - 1 = (m : ℝ) := by
          have := h.two_le_sides₁
          rw [show m = C.sides f₁ - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
        rw [hm_cast]
        have hn : (2 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast h.two_le_sides₁
        field_simp [Nat.cast_ne_zero.mpr hm_pos.ne', Nat.cast_ne_zero.mpr hN_pos.ne',
          ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₁ : ℝ))]
        ring
      let j : ℕ := min (Nat.floor (tN.1 * (N : ℝ))) (m - 1)
      have hj_lt : j < m := by omega
      have hloN : j = 0 ∨ (j : ℝ) ≤ tN.1 * (N : ℝ) := by
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        · right; exact le_trans (Nat.cast_le.mpr (min_le_left _ _))
            (Nat.floor_le (mul_nonneg tN.2.1 (by positivity)))
      have hhiN : tN.1 * (N : ℝ) ≤ (j : ℝ) + 1 := by
        by_cases hmin : Nat.floor (tN.1 * (N : ℝ)) ≤ m - 1
        · rw [show j = Nat.floor (tN.1 * (N : ℝ)) from min_eq_left hmin]
          exact (Nat.lt_floor_add_one _).le
        · rw [show j = m - 1 from min_eq_right (le_of_not_ge hmin),
            show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))).mp htN_le; linarith
      have hL := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq none j
        (by rw [mergeFaces_sides_none]; omega) tN hloN hhiN
      have ht1_mul : t.1 * (C.sides f₁ : ℝ) = 1 + (N : ℝ) * tN.1 := by
        rw [← hm_eq]; exact div_mul_cancel₀ _ (by have := h.two_le_sides₁; positivity)
      have hR := C.faceBoundaryPath_subinterval_eq f₁ (j + 1)
        (by have := h.two_le_sides₁; omega) t (by
          right; rw [ht1_mul]; push_cast
          rcases hloN with hj0 | hle
          · rw [hj0]; simp only [CharP.cast_eq_zero, zero_add, le_add_iff_nonneg_right]
            exact mul_nonneg (by positivity) tN.2.1
          · linarith [mul_comm tN.1 (N : ℝ)]) (by
            rw [ht1_mul]; push_cast; linarith [mul_comm tN.1 (N : ℝ)])
      have hside_j : (C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩ =
          ⟨C.side f₁ ⟨j + 1, by have := h.two_le_sides₁; omega⟩,
            merge_side_ne₁ h (j + 1) (by omega) (by have := h.two_le_sides₁; omega)⟩ :=
        dite_eq_left hj_lt
      have hparam_j : tN.1 * ((C.mergeFacePair h).sides none : ℝ) - (j : ℝ) =
          t.1 * (C.sides f₁ : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        change tN.1 * (N : ℝ) - (j : ℝ) = t.1 * (C.sides f₁ : ℝ) - ((j + 1 : ℕ) : ℝ)
        rw [ht1_mul]; push_cast; ring
      rw [hL, hR, hside_j, hparam_j, bwdSkelCast]
    · have ht_lt : t.1 ≤ 1 / (C.sides f₁ : ℝ) := (not_le.mp ht_ge).le
      let s' : I := ⟨(C.sides f₁ : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg _) t.2.1, by
        have := (le_div_iff₀ (by have := h.two_le_sides₁; positivity :
          (0 : ℝ) < (C.sides f₁ : ℝ))).mp ht_lt
        linarith⟩
      let t' : I := ⟨(1 + s'.1) / 2, by linarith [s'.2.1], by linarith [s'.2.2]⟩
      have ht'ge : 1 / 2 ≤ t'.1 := by dsimp only [t']; linarith [s'.2.1]
      have harc : arc₁ (TauCeti.unitToCircle t') = TauCeti.unitToCircle t := by
        dsimp only [arc₁]
        rw [mergeArc₁_apply_ge (C.sides f₁) h.two_le_sides₁ t' ht'ge]
        congr 1; apply Subtype.ext
        dsimp only [t', s']
        rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := h.two_le_sides₁; omega))]
      have harc_symm : arc₁.symm (TauCeti.unitToCircle t) = TauCeti.unitToCircle t' :=
        arc₁.symm_apply_eq.mpr harc.symm
      have hbd_t' : diskTwoHomeomorphComplexClosedBall
          (TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
            (TauCeti.unitToCircle t'))) =
          ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
        apply Subtype.ext
        rw [diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
      have huf := upperFold_diameter s'
      have huf_eq : upperFold ⟨(TauCeti.unitToCircle t' : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
          ⟨((-Real.cos (Real.pi * s'.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
            exact Real.abs_cos_le_one (Real.pi * s'.1))⟩ :=
        Subtype.ext huf
      rw [harc_symm, hbd_t', huf_eq]
      have hfb1 := C.faceBoundaryPath_subinterval_eq f₁ 0 (C.sides_pos f₁) t (Or.inl rfl) (by
        have := (le_div_iff₀ (by have := h.two_le_sides₁; positivity :
          (0 : ℝ) < (C.sides f₁ : ℝ))).mp ht_lt
        linarith)
      have hproj : Set.projIcc 0 1 zero_le_one (t.1 * (C.sides f₁ : ℝ) - (0 : ℕ)) = s' :=
        Subtype.ext <| by
          dsimp only [s']
          rw [Nat.cast_zero, sub_zero, mul_comm]
          exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
            ⟨mul_nonneg (by positivity) t.2.1,
             by have := (le_div_iff₀ (by have := h.two_le_sides₁; positivity :
               (0 : ℝ) < (C.sides f₁ : ℝ))).mp ht_lt; linarith⟩)
      rw [hfb1, hproj, show C.side f₁ ⟨0, C.sides_pos f₁⟩ = e₀ from rfl, bwdSkelEdge0]
      exact hchordPath s'
  · by_cases hf₂ : f = f₂
    · change bwdFace f (TopCat.diskBoundaryInclusion.{0} 2 s) =
        bwdSkel (C.faceAttachingMap f s)
      rw [hf₂]
      rw [mergeFacesBwdFace_f₂]
      rw [C.faceAttachingMap_apply]
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
      rw [← ht, Path.toCircle_unitToCircle]
      dsimp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, Function.comp_apply, disk₂]
      rw [radialHomeomorph_symm_boundary, ← ht]
      by_cases ht_ge : 1 / (C.sides f₂ : ℝ) ≤ t.1
      · let t' : I := ⟨1 / 2 + ((C.sides f₂ : ℝ) * t.1 - 1) / (2 * ((C.sides f₂ : ℝ) - 1)), by
          have hn : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (C.sides f₂ : ℝ))).mp ht_ge
          have : 0 ≤ ((C.sides f₂ : ℝ) * t.1 - 1) / (2 * ((C.sides f₂ : ℝ) - 1)) :=
            div_nonneg (by linarith) (by linarith)
          linarith,
          by
            have hn : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
            have : ((C.sides f₂ : ℝ) * t.1 - 1) / (2 * ((C.sides f₂ : ℝ) - 1)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              nlinarith [t.2.2]
            linarith⟩
        have ht'ge : 1 / 2 ≤ t'.1 := by
          dsimp only [t']
          have hn : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (C.sides f₂ : ℝ))).mp ht_ge
          have : 0 ≤ ((C.sides f₂ : ℝ) * t.1 - 1) / (2 * ((C.sides f₂ : ℝ) - 1)) :=
            div_nonneg (by linarith) (by linarith)
          linarith
        have harc : arc₂ (TauCeti.unitToCircle t') = TauCeti.unitToCircle t := by
          dsimp only [arc₂]
          rw [mergeArc₂_apply_ge (C.sides f₂) h.two_le_sides₂ t' ht'ge]
          congr 1; apply Subtype.ext
          dsimp only [t']
          have hn : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₂ : ℝ)),
            ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₂ : ℝ) - 1)]
          ring
        have harc_symm : arc₂.symm (TauCeti.unitToCircle t) = TauCeti.unitToCircle t' :=
          arc₂.symm_apply_eq.mpr harc.symm
        have hbd_t' : diskTwoHomeomorphComplexClosedBall
            (TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
              (TauCeti.unitToCircle t'))) =
            ⟨(TauCeti.unitToCircle t' : ℂ),
              mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
          apply Subtype.ext
          rw [diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
        have hlf := lowerFold_mem_sphere_of_im_nonpos t' ht'ge
        rw [harc_symm, hbd_t', hlf]
        have hsymm : diskTwoHomeomorphComplexClosedBall.symm
            ⟨(TauCeti.unitToCircle t' : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
            TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
              (TauCeti.unitToCircle t')) := by
          apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
          rw [Homeomorph.apply_symm_apply, diskTwoHomeomorphComplexClosedBall_boundary,
            Homeomorph.apply_symm_apply]
        rw [hsymm]
        dsimp only [splitD]
        rw [radialHomeomorph_symm_boundary, Homeomorph.apply_symm_apply]
        rw [mergeFacesSplitC_symm_unitToCircle]
        let tN : I := plIntervalFun (1 / 2) u t'
        have htN_eq : tN.1 = u + (t'.1 - 1 / 2) * (1 - u) / (1 - 1 / 2) :=
          plIntervalFun_ge (by norm_num) (by norm_num) hu0.le hu1.le ht'ge
        have htN_ge : (m : ℝ) / (N : ℝ) ≤ tN.1 := by
          rw [htN_eq]; change u + (t'.1 - 1 / 2) * (1 - u) / (1 - 1 / 2) ≥ u
          have : 0 ≤ (t'.1 - 1 / 2) * (1 - u) / (1 - 1 / 2) :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr ht'ge) (sub_nonneg.mpr hu1.le)) (by norm_num)
          linarith
        rw [(C.mergeFacePair h).realizationFace_boundary noneFace
            (diskBoundaryTwoHomeomorphCircle.symm (TauCeti.unitToCircle tN)),
          Homeomorph.apply_symm_apply, Path.toCircle_unitToCircle]
        have hm_eq : (1 + (N : ℝ) * tN.1 - (m : ℝ)) / (C.sides f₂ : ℝ) = t.1 := by
          rw [htN_eq]; dsimp only [u, t']
          have hk_cast : (C.sides f₂ : ℝ) - 1 = (k : ℝ) := by
            have := h.two_le_sides₂
            rw [show k = C.sides f₂ - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
          have hN_cast : (N : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast rfl
          rw [hk_cast, hN_cast]
          have hn : (2 : ℝ) ≤ (C.sides f₂ : ℝ) := by exact_mod_cast h.two_le_sides₂
          field_simp [Nat.cast_ne_zero.mpr hk_pos.ne', Nat.cast_ne_zero.mpr hN_pos.ne',
            ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₂ : ℝ)),
            ne_of_gt (by linarith : (0 : ℝ) < (C.sides f₂ : ℝ) - 1)]
          ring
        have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have ht_mul : (m : ℝ) ≤ tN.1 * (N : ℝ) := (div_le_iff₀ hN_real).mp htN_ge
        let r : ℕ := min (Nat.floor (tN.1 * (N : ℝ) - (m : ℝ))) (k - 1)
        have hr_lt : r < k := by omega
        let j : ℕ := m + r
        have hj_lt : j < N := by omega
        have hlo_r : (r : ℝ) ≤ tN.1 * (N : ℝ) - (m : ℝ) :=
          le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (sub_nonneg.mpr ht_mul))
        have hhi_r : tN.1 * (N : ℝ) - (m : ℝ) ≤ (r : ℝ) + 1 := by
          by_cases hmin : Nat.floor (tN.1 * (N : ℝ) - (m : ℝ)) ≤ k - 1
          · rw [show r = Nat.floor (tN.1 * (N : ℝ) - (m : ℝ)) from min_eq_left hmin]
            exact (Nat.lt_floor_add_one _).le
          · rw [show r = k - 1 from min_eq_right (le_of_not_ge hmin),
              show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)]
            have hmk : (m : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast rfl
            nlinarith [tN.2.2]
        have hL := (C.mergeFacePair h).faceBoundaryPath_subinterval_eq none j
          (by rw [mergeFaces_sides_none]; omega) tN
          (Or.inr (by
            rw [mergeFaces_sides_none, show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]
            change (m : ℝ) + (r : ℝ) ≤ tN.1 * (N : ℝ); linarith))
          (by
            rw [mergeFaces_sides_none, show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]
            change tN.1 * (N : ℝ) ≤ (m : ℝ) + (r : ℝ) + 1; linarith)
        have ht2_mul : t.1 * (C.sides f₂ : ℝ) = 1 + (N : ℝ) * tN.1 - (m : ℝ) := by
          rw [← hm_eq]; exact div_mul_cancel₀ _ (by have := h.two_le_sides₂; positivity)
        have hR := C.faceBoundaryPath_subinterval_eq f₂ (r + 1)
          (by have := h.two_le_sides₂; omega) t
          (Or.inr (by rw [ht2_mul]; push_cast; linarith))
          (by rw [ht2_mul]; push_cast; linarith)
        have hside_j : (C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩ =
            ⟨C.side f₂ ⟨r + 1, by have := h.two_le_sides₂; omega⟩,
              merge_side_ne₂ h (r + 1) (by omega) (by have := h.two_le_sides₂; omega)⟩ := by
          have hj_lt_f₂ : j - m + 1 < C.sides f₂ := by
            have := h.two_le_sides₂; dsimp only [j, r, k] at *; omega
          rw [show (C.mergeFacePair h).side none ⟨j, by rw [mergeFaces_sides_none]; omega⟩ =
            ⟨C.side f₂ ⟨j - m + 1, hj_lt_f₂⟩,
              merge_side_ne₂ h (j - m + 1) (by omega) hj_lt_f₂⟩ from
            dite_eq_right (by dsimp only [j]; omega)]
          congr 1; exact congrArg (C.side f₂) (Fin.ext (by dsimp only [j]; omega))
        have hparam_j : tN.1 * ((C.mergeFacePair h).sides none : ℝ) - (j : ℝ) =
            t.1 * (C.sides f₂ : ℝ) - ((r + 1 : ℕ) : ℝ) := by
          change tN.1 * (N : ℝ) - (j : ℝ) = t.1 * (C.sides f₂ : ℝ) - ((r + 1 : ℕ) : ℝ)
          rw [ht2_mul, show (j : ℝ) = (m : ℝ) + (r : ℝ) by exact_mod_cast rfl]
          push_cast; ring
        rw [hL, hR, hside_j, hparam_j, bwdSkelCast]
      · have ht_lt : t.1 ≤ 1 / (C.sides f₂ : ℝ) := (not_le.mp ht_ge).le
        let s_raw : I := ⟨(C.sides f₂ : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg _) t.2.1, by
          have := (le_div_iff₀ (by have := h.two_le_sides₂; positivity :
            (0 : ℝ) < (C.sides f₂ : ℝ))).mp ht_lt
          linarith⟩
        let s' : I := unitInterval.symm s_raw
        let t' : I := ⟨(1 - s'.1) / 2, by linarith [s'.2.2], by linarith [s'.2.1]⟩
        have ht'le : t'.1 ≤ 1 / 2 := by dsimp only [t']; linarith [s'.2.1]
        have harc : arc₂ (TauCeti.unitToCircle t') = TauCeti.unitToCircle t := by
          dsimp only [arc₂]
          rw [mergeArc₂_apply_le (C.sides f₂) h.two_le_sides₂ t' ht'le]
          congr 1; apply Subtype.ext
          dsimp only [t', s', s_raw, unitInterval.coe_symm_eq]
          rw [sub_sub_cancel, mul_div_cancel₀ _ two_ne_zero,
            mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := h.two_le_sides₂; omega))]
        have harc_symm : arc₂.symm (TauCeti.unitToCircle t) = TauCeti.unitToCircle t' :=
          arc₂.symm_apply_eq.mpr harc.symm
        have hbd_t' : diskTwoHomeomorphComplexClosedBall
            (TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
              (TauCeti.unitToCircle t'))) =
            ⟨(TauCeti.unitToCircle t' : ℂ),
              mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ := by
          apply Subtype.ext
          rw [diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
        have hlf := lowerFold_diameter s'
        have hlf_eq : lowerFold ⟨(TauCeti.unitToCircle t' : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ =
            ⟨((-Real.cos (Real.pi * s'.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
              exact Real.abs_cos_le_one (Real.pi * s'.1))⟩ :=
          Subtype.ext hlf
        rw [harc_symm, hbd_t', hlf_eq]
        have hfb2 := C.faceBoundaryPath_subinterval_eq f₂ 0 (C.sides_pos f₂) t (Or.inl rfl) (by
          have := (le_div_iff₀ (by have := h.two_le_sides₂; positivity :
            (0 : ℝ) < (C.sides f₂ : ℝ))).mp ht_lt
          linarith)
        have hproj : Set.projIcc 0 1 zero_le_one (t.1 * (C.sides f₂ : ℝ) - (0 : ℕ)) = s_raw :=
          Subtype.ext <| by
            dsimp only [s_raw]
            rw [Nat.cast_zero, sub_zero, mul_comm]
            exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
              ⟨mul_nonneg (by positivity) t.2.1,
               by have := (le_div_iff₀ (by have := h.two_le_sides₂; positivity :
                 (0 : ℝ) < (C.sides f₂ : ℝ))).mp ht_lt; linarith⟩)
        rw [hfb2, hproj]
        change _ = bwdSkel (C.dartPathTop (C.side f₂ ⟨0, C.sides_pos f₂⟩) s_raw)
        have hside2 : C.side f₂ ⟨0, C.sides_pos f₂⟩ = C.graph.rev e₀ := h.side_zero_rev
        rw [hside2]
        have hrev := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev e₀)) s_raw
        simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hrev
        rw [hrev, bwdSkelEdge0]
        exact hchordPath (unitInterval.symm s_raw)
    · change bwdFace f (TopCat.diskBoundaryInclusion.{0} 2 s) =
        bwdSkel (C.faceAttachingMap f s)
      rw [mergeFacesBwdFace_other C h f hf₁ hf₂]
      rw [(C.mergeFacePair h).realizationFace_boundary (mergedFace ⟨f, hf₁, hf₂⟩) s]
      rw [C.faceAttachingMap_apply]
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
      rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle]
      let n := C.sides f
      have hn_pos : 0 < n := C.sides_pos f
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let j : ℕ := min (Nat.floor (t.1 * (n : ℝ))) (n - 1)
      have hj_lt : j < n := by omega
      have hlo : j = 0 ∨ (j : ℝ) ≤ t.1 * (n : ℝ) := by
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        · right; exact le_trans (Nat.cast_le.mpr (min_le_left _ _))
            (Nat.floor_le (mul_nonneg t.2.1 hn_real.le))
      have hhi : t.1 * (n : ℝ) ≤ (j : ℝ) + 1 := by
        by_cases hmin : Nat.floor (t.1 * (n : ℝ)) ≤ n - 1
        · rw [show j = Nat.floor (t.1 * (n : ℝ)) from min_eq_left hmin]
          exact (Nat.lt_floor_add_one _).le
        · rw [show j = n - 1 from min_eq_right (le_of_not_ge hmin),
            show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (by omega : n - 1 + 1 = n)]
          nlinarith [t.2.2]
      rw [(C.mergeFacePair h).faceBoundaryPath_subinterval_eq
          (some ⟨f, hf₁, hf₂⟩) j hj_lt t hlo hhi,
        C.faceBoundaryPath_subinterval_eq f j hj_lt t hlo hhi]
      have hside : (C.mergeFacePair h).side (some ⟨f, hf₁, hf₂⟩) ⟨j, hj_lt⟩ =
          ⟨C.side f ⟨j, hj_lt⟩, merge_side_ne_other h hf₁ hf₂ ⟨j, hj_lt⟩⟩ := rfl
      rw [hside, bwdSkelCast]; rfl

private def mergeFacesBwd (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : C(C.Realization, (C.mergeFacePair h).Realization) :=
  C.realizationLift (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) (mergeFacesBwd_compat C h)

private lemma mergeFaces_left_inv (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (x : (C.mergeFacePair h).Realization) :
    mergeFacesBwd C h (mergeFacesFwd C h x) = x := by
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph (mergeFacesSplitC C h)
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
  let noneFace : (C.mergeFacePair h).Face := none
  let mergedFace (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) : (C.mergeFacePair h).Face := some g
  have hcomp : (mergeFacesBwd C h).comp (mergeFacesFwd C h) =
      ContinuousMap.id (C.mergeFacePair h).Realization := by
    apply (C.mergeFacePair h).realization_hom_ext
    · intro x
      change mergeFacesBwd C h (mergeFacesFwd C h ((C.mergeFacePair h).realizationIncl x)) = _
      have h1 : mergeFacesFwd C h ((C.mergeFacePair h).realizationIncl x) =
          C.realizationIncl (mergeFacesInclSkel C h x) :=
        mergeFacesFwd_realizationIncl C h x
      rw [h1]
      have h2 : mergeFacesBwd C h (C.realizationIncl (mergeFacesInclSkel C h x)) =
          mergeFacesBwdSkel C h (mergeFacesInclSkel C h x) :=
        congrFun (congrArg DFunLike.coe
          (C.realizationLift_comp_incl
            (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _)) (mergeFacesInclSkel C h x)
      rw [h2]
      have h3 : (mergeFacesBwdSkel C h).comp (mergeFacesInclSkel C h) =
          (C.mergeFacePair h).realizationIncl := by
        apply (C.mergeFacePair h).oneSkeleton_hom_ext
        · intro v
          change mergeFacesBwdSkel C h
            (mergeFacesInclSkel C h ((C.mergeFacePair h).oneSkeletonVert v)) = _
          exact (congrArg (mergeFacesBwdSkel C h)
            (mergeFacesInclSkel_oneSkeletonVert C h v)).trans
            (mergeFacesBwdSkel_oneSkeletonVert C h v)
        · intro d t
          change mergeFacesBwdSkel C h
            (mergeFacesInclSkel C h ((C.mergeFacePair h).dartPathTop d t)) = _
          exact (congrArg (mergeFacesBwdSkel C h)
            (mergeFacesInclSkel_dartPathTop C h d t)).trans
            (mergeFacesBwdSkel_dartPathTop_ne C h d.1 d.2 t)
      exact congrFun (congrArg DFunLike.coe h3) x
    · intro f z
      change mergeFacesBwd C h (mergeFacesFwd C h ((C.mergeFacePair h).realizationFace f z)) = _
      have hf_eq : mergeFacesFwd C h ((C.mergeFacePair h).realizationFace f z) =
          (mergeFacesFwdFace C h f) z :=
        mergeFacesFwd_realizationFace C h f z
      rw [hf_eq]
      cases f with
      | some g =>
        rw [mergeFacesFwdFace_some]
        have hb_eq : mergeFacesBwd C h (C.realizationFace g.1 z) =
            (mergeFacesBwdFace C h g.1) z :=
          (C.realizationLift_face (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _ g.1) z
        rw [hb_eq]
        exact mergeFacesBwdFace_other C h g.1 g.2.1 g.2.2 z
      | none =>
        rw [mergeFacesFwdFace_none]
        set w : Metric.closedBall (0 : ℂ) 1 := diskTwoHomeomorphComplexClosedBall (splitD z)
        have hz_eq : z = splitD.symm (diskTwoHomeomorphComplexClosedBall.symm w) := by
          dsimp only [w]; simp
        by_cases hw : 0 ≤ (w : ℂ).im
        · change mergeFacesBwd C h (mergeFacesFoldMap C h w) = _
          rw [mergeFacesFoldMap_im_ge C h w hw]
          have hb_eq : mergeFacesBwd C h
              (C.realizationFace f₁
                (disk₁ (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w)))) =
              (mergeFacesBwdFace C h f₁)
                (disk₁ (diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w))) :=
            (C.realizationLift_face (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _ f₁) _
          rw [hb_eq]
          rw [mergeFacesBwdFace_f₁]
          exact congrArg ((C.mergeFacePair h).realizationFace noneFace)
            (by rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply,
              upperFold_upperUnfold hw, ← hz_eq])
        · have hw' : (w : ℂ).im ≤ 0 := (not_le.mp hw).le
          change mergeFacesBwd C h (mergeFacesFoldMap C h w) = _
          rw [mergeFacesFoldMap_im_le C h w hw']
          have hb_eq : mergeFacesBwd C h
              (C.realizationFace f₂
                (disk₂ (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w)))) =
              (mergeFacesBwdFace C h f₂)
                (disk₂ (diskTwoHomeomorphComplexClosedBall.symm (lowerUnfold w))) :=
            (C.realizationLift_face (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _ f₂) _
          rw [hb_eq]
          rw [mergeFacesBwdFace_f₂]
          exact congrArg ((C.mergeFacePair h).realizationFace noneFace)
            (by rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply,
              lowerFold_lowerUnfold hw', ← hz_eq])
  exact congrFun (congrArg DFunLike.coe hcomp) x

private lemma mergeFaces_right_inv (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (y : C.Realization) :
    mergeFacesFwd C h (mergeFacesBwd C h y) = y := by
  let e₀ : C.graph.E := C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩
  let e₀Geom : C.graph.GeomEdge := C.graph.toGeomEdge e₀
  let splitD : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 := radialHomeomorph (mergeFacesSplitC C h)
  let disk₁ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₁ (C.sides f₁) h.two_le_sides₁)
  let disk₂ : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
    radialHomeomorph (mergeArc₂ (C.sides f₂) h.two_le_sides₂)
  let noneFace : (C.mergeFacePair h).Face := none
  let mergedFace (g : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) : (C.mergeFacePair h).Face := some g
  have hcomp : (mergeFacesFwd C h).comp (mergeFacesBwd C h) = ContinuousMap.id C.Realization := by
    apply C.realization_hom_ext
    · intro x
      change mergeFacesFwd C h (mergeFacesBwd C h (C.realizationIncl x)) = _
      have h1 : mergeFacesBwd C h (C.realizationIncl x) = mergeFacesBwdSkel C h x :=
        congrFun (congrArg DFunLike.coe
          (C.realizationLift_comp_incl (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _)) x
      rw [h1]
      have h3 : (mergeFacesFwd C h).comp (mergeFacesBwdSkel C h) = C.realizationIncl := by
        apply C.oneSkeleton_hom_ext
        · intro v
          change mergeFacesFwd C h (mergeFacesBwdSkel C h (C.oneSkeletonVert v)) = _
          rw [mergeFacesBwdSkel_oneSkeletonVert, mergeFacesFwd_realizationIncl]
          exact congrArg C.realizationIncl (mergeFacesInclSkel_oneSkeletonVert C h v)
        · intro d t
          by_cases hd : C.graph.toGeomEdge d = e₀Geom
          · rw [ContinuousMap.comp_apply]
            rcases (C.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd) with rfl | hrev
            · have hdart : mergeFacesBwdSkel C h (C.dartPathTop e₀ t) =
                  mergeFacesChordPath C h t :=
                mergeFacesBwdSkel_dartPathTop_eq C h t
              have hch := mergeFacesChordPath_apply C h t
              rw [hdart, ← hch]
              have hff := mergeFacesFwd_realizationFace C h noneFace
                (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
                  ⟨((-Real.cos (Real.pi * t.1) : ℝ) : ℂ),
                    mem_closedBall_zero_iff.mpr (by
                      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
                      exact Real.abs_cos_le_one (Real.pi * t.1))⟩))
              rw [hff, mergeFacesFwdFace_none]
              change mergeFacesFoldMap C h
                (diskTwoHomeomorphComplexClosedBall (splitD (splitD.symm _))) = _
              simp only [Homeomorph.apply_symm_apply]
              let w_t : Metric.closedBall (0 : ℂ) 1 :=
                ⟨((-Real.cos (Real.pi * t.1) : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
                  exact Real.abs_cos_le_one (Real.pi * t.1))⟩
              change mergeFacesFoldMap C h w_t = _
              rw [mergeFacesFoldMap_im_ge C h w_t (by dsimp only [w_t]; rw [Complex.ofReal_im])]
              have hx_mem : -1 ≤ -Real.cos (Real.pi * t.1) ∧ -Real.cos (Real.pi * t.1) ≤ 1 :=
                ⟨by linarith [Real.cos_le_one (Real.pi * t.1)],
                 by linarith [Real.neg_one_le_cos (Real.pi * t.1)]⟩
              have hup := upperUnfold_on_diameter hx_mem t rfl
              have hsymm_up : diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w_t) =
                  TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
                    (TauCeti.unitToCircle ⟨(1 + t.1) / 2,
                      by linarith [t.2.1], by linarith [t.2.2]⟩)) := by
                apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
                rw [Homeomorph.apply_symm_apply, hup, diskTwoHomeomorphComplexClosedBall_boundary,
                  Homeomorph.apply_symm_apply]
              rw [hsymm_up, radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
                C.realizationFace_boundary, Homeomorph.apply_symm_apply,
                mergeArc₁_apply_ge (C.sides f₁) h.two_le_sides₁ _ (by linarith [t.2.1]),
                Path.toCircle_unitToCircle]
              have ht1 : (2 * ((1 + t.1) / 2) - 1) / (C.sides f₁ : ℝ) =
                  t.1 / (C.sides f₁ : ℝ) := by ring
              let p : I := ⟨(2 * ((1 + t.1) / 2) - 1) / (C.sides f₁ : ℝ),
                by rw [ht1]; exact div_nonneg t.2.1 (Nat.cast_nonneg _),
                by
                  rw [ht1, div_le_one (Nat.cast_pos.mpr (C.sides_pos f₁))]
                  have hs1 : (1 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast C.sides_pos f₁
                  linarith [t.2.2]⟩
              have hfb := C.faceBoundaryPath_subinterval_eq f₁ 0 (C.sides_pos f₁)
                p (Or.inl rfl) (by
                  dsimp only [p]
                  rw [ht1, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne')]
                  linarith [t.2.2])
              rw [hfb]
              have hproj : Set.projIcc 0 1 zero_le_one
                  ((2 * ((1 + t.1) / 2) - 1) / (C.sides f₁ : ℝ) *
                    (C.sides f₁ : ℝ) - (0 : ℕ)) = t := Subtype.ext <| by
                rw [ht1, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne'),
                  Nat.cast_zero, sub_zero]
                exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t.2)
              rw [hproj]
            · have hdne : d ≠ e₀ := fun heq ↦ C.graph.rev_ne d (hrev.symm.trans heq.symm)
              have hdart : mergeFacesBwdSkel C h (C.dartPathTop d t) =
                  mergeFacesChordPath C h (unitInterval.symm t) :=
                mergeFacesBwdSkel_dartPathTop_rev C h d hd hdne t
              have hch := mergeFacesChordPath_apply C h (unitInterval.symm t)
              rw [hdart, ← hch]
              have hff := mergeFacesFwd_realizationFace C h noneFace
                (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
                  ⟨((-Real.cos (Real.pi * (unitInterval.symm t).1) : ℝ) : ℂ),
                    mem_closedBall_zero_iff.mpr (by
                      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
                      exact Real.abs_cos_le_one (Real.pi * (unitInterval.symm t).1))⟩))
              rw [hff, mergeFacesFwdFace_none]
              change mergeFacesFoldMap C h
                (diskTwoHomeomorphComplexClosedBall (splitD (splitD.symm _))) = _
              simp only [Homeomorph.apply_symm_apply]
              let w_st : Metric.closedBall (0 : ℂ) 1 :=
                ⟨((-Real.cos (Real.pi * (unitInterval.symm t).1) : ℝ) : ℂ),
                  mem_closedBall_zero_iff.mpr (by
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
                    exact Real.abs_cos_le_one (Real.pi * (unitInterval.symm t).1))⟩
              change mergeFacesFoldMap C h w_st = _
              rw [mergeFacesFoldMap_im_ge C h w_st (by dsimp only [w_st]; rw [Complex.ofReal_im])]
              have hx_mem : -1 ≤ -Real.cos (Real.pi * (unitInterval.symm t).1) ∧
                  -Real.cos (Real.pi * (unitInterval.symm t).1) ≤ 1 :=
                ⟨by linarith [Real.cos_le_one (Real.pi * (unitInterval.symm t).1)],
                 by linarith [Real.neg_one_le_cos (Real.pi * (unitInterval.symm t).1)]⟩
              have hup := upperUnfold_on_diameter hx_mem (unitInterval.symm t) rfl
              have hsymm_up : diskTwoHomeomorphComplexClosedBall.symm (upperUnfold w_st) =
                  TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm
                    (TauCeti.unitToCircle ⟨(1 + (unitInterval.symm t).1) / 2,
                      by linarith [(unitInterval.symm t).2.1],
                      by linarith [(unitInterval.symm t).2.2]⟩)) := by
                apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
                rw [Homeomorph.apply_symm_apply, hup, diskTwoHomeomorphComplexClosedBall_boundary,
                  Homeomorph.apply_symm_apply]
              rw [hsymm_up, radialHomeomorph_boundary, Homeomorph.apply_symm_apply,
                C.realizationFace_boundary, Homeomorph.apply_symm_apply,
                mergeArc₁_apply_ge (C.sides f₁) h.two_le_sides₁ _
                  (by linarith [(unitInterval.symm t).2.1]),
                Path.toCircle_unitToCircle]
              have ht1 : (2 * ((1 + (unitInterval.symm t).1) / 2) - 1) / (C.sides f₁ : ℝ) =
                  (unitInterval.symm t).1 / (C.sides f₁ : ℝ) := by ring
              let p : I := ⟨(2 * ((1 + (unitInterval.symm t).1) / 2) - 1) / (C.sides f₁ : ℝ),
                by rw [ht1]; exact div_nonneg (unitInterval.symm t).2.1 (Nat.cast_nonneg _),
                by
                  rw [ht1, div_le_one (Nat.cast_pos.mpr (C.sides_pos f₁))]
                  have hs1 : (1 : ℝ) ≤ (C.sides f₁ : ℝ) := by exact_mod_cast C.sides_pos f₁
                  linarith [(unitInterval.symm t).2.2]⟩
              have hfb := C.faceBoundaryPath_subinterval_eq f₁ 0 (C.sides_pos f₁)
                p (Or.inl rfl) (by
                  dsimp only [p]
                  rw [ht1, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne')]
                  linarith [(unitInterval.symm t).2.2])
              rw [hfb]
              have hproj : Set.projIcc 0 1 zero_le_one
                  ((2 * ((1 + (unitInterval.symm t).1) / 2) - 1) / (C.sides f₁ : ℝ) *
                    (C.sides f₁ : ℝ) - (0 : ℕ)) = unitInterval.symm t := Subtype.ext <| by
                rw [ht1, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (C.sides_pos f₁).ne'),
                  Nat.cast_zero, sub_zero]
                exact congrArg Subtype.val
                  (Set.projIcc_of_mem zero_le_one (unitInterval.symm t).2)
              rw [hproj, show C.side f₁ ⟨0, C.sides_pos f₁⟩ = e₀ from rfl, hrev]
              have hrev_t := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev d))
                (unitInterval.symm t)
              simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply,
                unitInterval.symm_symm] at hrev_t
              rw [hrev_t]
          · rw [ContinuousMap.comp_apply, mergeFacesBwdSkel_dartPathTop_ne C h d hd t,
              mergeFacesFwd_realizationIncl]
            exact congrArg C.realizationIncl
              (mergeFacesInclSkel_dartPathTop C h ⟨d, hd⟩ t)
      exact congrFun (congrArg DFunLike.coe h3) x
    · intro f z
      change mergeFacesFwd C h (mergeFacesBwd C h (C.realizationFace f z)) = _
      have hb_eq : mergeFacesBwd C h (C.realizationFace f z) =
          (mergeFacesBwdFace C h f) z :=
        (C.realizationLift_face (mergeFacesBwdSkel C h) (mergeFacesBwdFace C h) _ f) z
      rw [hb_eq]
      rcases eq_or_ne f f₁ with rfl | hf₁
      · rw [mergeFacesBwdFace_f₁]
        have hff := mergeFacesFwd_realizationFace C h noneFace
          (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
            (upperFold (diskTwoHomeomorphComplexClosedBall (disk₁.symm z)))))
        rw [hff, mergeFacesFwdFace_none]
        dsimp only [splitD, disk₁]
        simp only [Homeomorph.apply_symm_apply]
        rw [mergeFacesFoldMap_im_ge C h _ (upperFold_im_nonneg _), upperUnfold_upperFold,
          Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]; rfl
      · rcases eq_or_ne f f₂ with rfl | hf₂
        · rw [mergeFacesBwdFace_f₂]
          have hff := mergeFacesFwd_realizationFace C h noneFace
            (splitD.symm (diskTwoHomeomorphComplexClosedBall.symm
              (lowerFold (diskTwoHomeomorphComplexClosedBall (disk₂.symm z)))))
          rw [hff, mergeFacesFwdFace_none]
          dsimp only [splitD, disk₂]
          simp only [Homeomorph.apply_symm_apply]
          rw [mergeFacesFoldMap_im_le C h _ (lowerFold_im_nonpos _), lowerUnfold_lowerFold,
            Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]; rfl
        · rw [mergeFacesBwdFace_other C h f hf₁ hf₂]
          have hff := mergeFacesFwd_realizationFace C h (mergedFace ⟨f, hf₁, hf₂⟩) z
          rw [hff, mergeFacesFwdFace_some]; rfl
  exact congrFun (congrArg DFunLike.coe hcomp) y

/-- **Edge-Merging Homeomorphism Theorem**: merging two distinct faces `f₁` and `f₂` of `C`
across a strictly interior shared edge `side f₁ 0` yields a homeomorphic CW realization
`(C.mergeFacePair h).Realization ≃ₜ C.Realization`. -/
def mergeFacesRealizationHomeomorph (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    (C.mergeFacePair h).Realization ≃ₜ C.Realization where
  toFun := mergeFacesFwd C h
  invFun := mergeFacesBwd C h
  left_inv := mergeFaces_left_inv C h
  right_inv := mergeFaces_right_inv C h
  continuous_toFun := (mergeFacesFwd C h).continuous
  continuous_invFun := (mergeFacesBwd C h).continuous

end MergeFaces

end TauCeti.PolygonalComplex
