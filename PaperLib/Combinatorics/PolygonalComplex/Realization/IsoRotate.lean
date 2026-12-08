module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.HalfDisk

/-!
# Isomorphisms and Face Rotations for Polygonal Realizations

This module establishes the invariance of `C.Realization` under strict combinatorial isomorphisms
(`StrictIso.toRealizationHomeomorph`) and cyclic rotation of a face boundary
(`rotateFaceRealizationHomeomorph`).

## Main declarations

- `TauCeti.PolygonalComplex.StrictIso`, `StrictIso.refl`, `StrictIso.symm`, `StrictIso.trans`,
  `StrictIso.toOneSkeletonHomeomorph`, `StrictIso.toRealizationHomeomorph`.
- `TauCeti.PolygonalComplex.rotateFace`,
  `TauCeti.PolygonalComplex.rotateFaceRealizationHomeomorph`.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap Real

namespace TauCeti.PolygonalComplex

/-! ### 1. Strict Combinatorial Isomorphisms of Polygonal Complexes -/

section IsoSection

private lemma side_congr {C : PolygonalComplex.{0, 0, 0}} {f₁ f₂ : C.Face} (hf : f₁ = f₂)
    (k₁ : Fin (C.sides f₁)) (k₂ : Fin (C.sides f₂)) (hk : k₁.1 = k₂.1) :
    C.side f₁ k₁ = C.side f₂ k₂ := by
  subst hf; exact congrArg (C.side f₁) (Fin.ext hk)

/-- A strict combinatorial isomorphism `e : StrictIso C₁ C₂` between two polygonal complexes
consists of bijections on vertices, darts, and faces preserving dart incidences, reversals, face
lengths, and exact (starting-point-preserving) face boundary sequences. -/
structure StrictIso (C₁ C₂ : PolygonalComplex.{0, 0, 0}) where
  /-- Bijection on vertices. -/
  mapV : C₁.graph.V ≃ C₂.graph.V
  /-- Bijection on darts. -/
  mapE : C₁.graph.E ≃ C₂.graph.E
  /-- Bijection on faces. -/
  mapF : C₁.Face ≃ C₂.Face
  /-- Compatibility with dart sources. -/
  mapE_src : ∀ d, C₂.graph.src (mapE d) = mapV (C₁.graph.src d)
  /-- Compatibility with dart reversals. -/
  mapE_rev : ∀ d, mapE (C₁.graph.rev d) = C₂.graph.rev (mapE d)
  /-- Preservation of face side counts. -/
  sides_mapF : ∀ f, C₂.sides (mapF f) = C₁.sides f
  /-- Compatibility with face boundaries. -/
  side_mapF : ∀ (f : C₁.Face) (k : Fin (C₁.sides f)),
    mapE (C₁.side f k) = C₂.side (mapF f) ⟨k.1, (sides_mapF f).symm ▸ k.2⟩

namespace StrictIso

/-- Identity strict isomorphism on a polygonal complex `C`. -/
def refl (C : PolygonalComplex.{0, 0, 0}) : StrictIso C C where
  mapV := Equiv.refl _
  mapE := Equiv.refl _
  mapF := Equiv.refl _
  mapE_src _ := rfl
  mapE_rev _ := rfl
  sides_mapF _ := rfl
  side_mapF _ _ := rfl

/-- Inverse strict isomorphism `e.symm : StrictIso C₂ C₁`. -/
def symm {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) : StrictIso C₂ C₁ where
  mapV := e.mapV.symm
  mapE := e.mapE.symm
  mapF := e.mapF.symm
  mapE_src d := by
    apply e.mapV.injective
    rw [e.mapV.apply_symm_apply, ← e.mapE_src, e.mapE.apply_symm_apply]
  mapE_rev d := by
    apply e.mapE.injective
    rw [e.mapE.apply_symm_apply, e.mapE_rev, e.mapE.apply_symm_apply]
  sides_mapF f :=
    (e.sides_mapF (e.mapF.symm f)).symm.trans (congrArg C₂.sides (e.mapF.apply_symm_apply f))
  side_mapF f k := by
    apply e.mapE.injective
    rw [e.mapE.apply_symm_apply]
    have hside := e.side_mapF (e.mapF.symm f)
      ⟨k.1, ((e.sides_mapF (e.mapF.symm f)).symm.trans
        (congrArg C₂.sides (e.mapF.apply_symm_apply f))).symm ▸ k.2⟩
    refine (side_congr (e.mapF.apply_symm_apply f).symm k _ rfl).trans hside.symm

/-- Composition of strict isomorphisms `e₁ : StrictIso C₁ C₂` and `e₂ : StrictIso C₂ C₃`. -/
def trans {C₁ C₂ C₃ : PolygonalComplex.{0, 0, 0}} (e₁ : StrictIso C₁ C₂)
    (e₂ : StrictIso C₂ C₃) : StrictIso C₁ C₃ where
  mapV := e₁.mapV.trans e₂.mapV
  mapE := e₁.mapE.trans e₂.mapE
  mapF := e₁.mapF.trans e₂.mapF
  mapE_src d := by simp [e₁.mapE_src, e₂.mapE_src]
  mapE_rev d := by simp [e₁.mapE_rev, e₂.mapE_rev]
  sides_mapF f := (e₂.sides_mapF (e₁.mapF f)).trans (e₁.sides_mapF f)
  side_mapF f k := by
    dsimp only [Equiv.trans_apply]
    rw [e₁.side_mapF, e₂.side_mapF]

private theorem mapE_tgt {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (d : C₁.graph.E) :
    C₂.graph.tgt (e.mapE d) = e.mapV (C₁.graph.tgt d) := by
  rw [SerreGraph.tgt_def, ← e.mapE_rev, e.mapE_src, SerreGraph.tgt_def]

/-- Continuous map `C₁.OneSkeleton → C₂.OneSkeleton` induced by `e : StrictIso C₁ C₂`. -/
def toOneSkeleton {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) :
    C(C₁.OneSkeleton, C₂.OneSkeleton) :=
  C₁.oneSkeletonLift
    (fun v ↦ C₂.oneSkeletonVert (e.mapV v))
    (fun d ↦ (C₂.dartPathTop (e.mapE d)).cast
      (congrArg C₂.oneSkeletonVert (e.mapE_src d).symm)
      (congrArg C₂.oneSkeletonVert (mapE_tgt e d).symm))
    (fun d t ↦ by
      have hr := congrFun (congrArg DFunLike.coe (C₂.dartPathTop_rev (e.mapE d))) t
      simp only [Path.cast_coe, Path.symm_apply] at hr ⊢
      rw [e.mapE_rev]
      exact hr)

@[simp]
theorem toOneSkeleton_vert {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (v : C₁.graph.V) :
    e.toOneSkeleton (C₁.oneSkeletonVert v) = C₂.oneSkeletonVert (e.mapV v) :=
  C₁.oneSkeletonLift_vert _ _ _ v

@[simp]
theorem toOneSkeleton_dartPathTop {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (d : C₁.graph.E) (t : I) :
    e.toOneSkeleton (C₁.dartPathTop d t) = C₂.dartPathTop (e.mapE d) t :=
  C₁.oneSkeletonLift_dartPathTop _ _ _ d t

theorem toOneSkeleton_faceBoundaryPath {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (f : C₁.Face) (t : I) :
    e.toOneSkeleton (C₁.faceBoundaryPath f t) = C₂.faceBoundaryPath (e.mapF f) t :=
  map_faceBoundaryPath_eq e.toOneSkeleton f (e.mapF f) (e.sides_mapF f)
    (fun k s ↦ by rw [e.toOneSkeleton_dartPathTop, e.side_mapF]) t

/-- Homeomorphism `C₁.OneSkeleton ≃ₜ C₂.OneSkeleton` induced by `e : StrictIso C₁ C₂`. -/
def toOneSkeletonHomeomorph {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) :
    C₁.OneSkeleton ≃ₜ C₂.OneSkeleton where
  toFun := e.toOneSkeleton
  invFun := e.symm.toOneSkeleton
  left_inv := by
    have h : e.symm.toOneSkeleton.comp e.toOneSkeleton = ContinuousMap.id C₁.OneSkeleton := by
      apply C₁.oneSkeleton_hom_ext
      · intro v; simp [StrictIso.symm]
      · intro d t
        simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, toOneSkeleton_dartPathTop]
        change (C₁.dartPathTop (e.mapE.symm (e.mapE d))) t = _
        rw [e.mapE.symm_apply_apply]
    exact fun x ↦ congrFun (congrArg DFunLike.coe h) x
  right_inv := by
    have h : e.toOneSkeleton.comp e.symm.toOneSkeleton = ContinuousMap.id C₂.OneSkeleton := by
      apply C₂.oneSkeleton_hom_ext
      · intro v; simp [StrictIso.symm]
      · intro d t
        simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, toOneSkeleton_dartPathTop]
        change (C₂.dartPathTop (e.mapE (e.mapE.symm d))) t = _
        rw [e.mapE.apply_symm_apply]
    exact fun y ↦ congrFun (congrArg DFunLike.coe h) y
  continuous_toFun := e.toOneSkeleton.continuous
  continuous_invFun := e.symm.toOneSkeleton.continuous

/-- Continuous map `C₁.Realization → C₂.Realization` induced by `e : StrictIso C₁ C₂`. -/
def toRealization {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) :
    C(C₁.Realization, C₂.Realization) :=
  C₁.realizationLift (C₂.realizationIncl.comp e.toOneSkeleton)
    (fun f ↦ TopCat.ofHom (C₂.realizationFace (e.mapF f)))
    (fun f ↦ by
      ext s
      change C₂.realizationFace (e.mapF f) (TopCat.diskBoundaryInclusion.{0} 2 s) =
        C₂.realizationIncl (e.toOneSkeleton (C₁.faceAttachingMap f s))
      rw [C₂.realizationFace_boundary, C₁.faceAttachingMap_apply]
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
      rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle,
        e.toOneSkeleton_faceBoundaryPath])

@[simp]
theorem toRealization_comp_incl {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) :
    e.toRealization.comp C₁.realizationIncl = C₂.realizationIncl.comp e.toOneSkeleton :=
  C₁.realizationLift_comp_incl _ _ _

@[simp]
theorem toRealization_vert {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (v : C₁.graph.V) :
    e.toRealization (C₁.realizationVert v) = C₂.realizationVert (e.mapV v) := by
  change (e.toRealization.comp C₁.realizationIncl) (C₁.oneSkeletonVert v) = _
  rw [e.toRealization_comp_incl]; simp

@[simp]
theorem toRealization_face {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂)
    (f : C₁.Face) (z : TopCat.disk.{0} 2) :
    e.toRealization (C₁.realizationFace f z) = C₂.realizationFace (e.mapF f) z :=
  C₁.realizationLift_face _ _ _ f z

/-- Homeomorphism `C₁.Realization ≃ₜ C₂.Realization` induced by `e : StrictIso C₁ C₂`. -/
def toRealizationHomeomorph {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (e : StrictIso C₁ C₂) :
    C₁.Realization ≃ₜ C₂.Realization where
  toFun := e.toRealization
  invFun := e.symm.toRealization
  left_inv := by
    have h : e.symm.toRealization.comp e.toRealization = ContinuousMap.id C₁.Realization := by
      apply C₁.realization_hom_ext
      · intro x
        change e.symm.toRealization (e.toRealization (C₁.realizationIncl x)) = C₁.realizationIncl x
        have h1 := congrFun (congrArg DFunLike.coe e.toRealization_comp_incl) x
        have h2 := congrFun (congrArg DFunLike.coe e.symm.toRealization_comp_incl)
          (e.toOneSkeleton x)
        dsimp only [ContinuousMap.comp_apply] at h1 h2
        rw [h1, h2, show e.symm.toOneSkeleton (e.toOneSkeleton x) = x from
          e.toOneSkeletonHomeomorph.left_inv x]
      · intro f z
        simp [StrictIso.symm]
    exact fun x ↦ congrFun (congrArg DFunLike.coe h) x
  right_inv := by
    have h : e.toRealization.comp e.symm.toRealization = ContinuousMap.id C₂.Realization := by
      apply C₂.realization_hom_ext
      · intro x
        change e.toRealization (e.symm.toRealization (C₂.realizationIncl x)) = C₂.realizationIncl x
        have h1 := congrFun (congrArg DFunLike.coe e.symm.toRealization_comp_incl) x
        have h2 := congrFun (congrArg DFunLike.coe e.toRealization_comp_incl)
          (e.symm.toOneSkeleton x)
        dsimp only [ContinuousMap.comp_apply] at h1 h2
        rw [h1, h2, show e.toOneSkeleton (e.symm.toOneSkeleton x) = x from
          e.toOneSkeletonHomeomorph.right_inv x]
      · intro f z
        simp [StrictIso.symm]
    exact fun y ↦ congrFun (congrArg DFunLike.coe h) y
  continuous_toFun := e.toRealization.continuous
  continuous_invFun := e.symm.toRealization.continuous

end StrictIso

end IsoSection

/-! ### 2. Cyclic Rotation of a Face Boundary -/

section RotateFace

/-- Cyclically rotate the attaching boundary of face `f₀` by `r` steps: side `i` of `f₀` becomes
`C.side f₀ ⟨(i + r) % C.sides f₀, _⟩`, while all vertices, darts, and other faces remain unchanged.
-/
@[expose] def rotateFace (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) :
    PolygonalComplex.{0, 0, 0} where
  graph := C.graph
  Face := C.Face
  sides := C.sides
  sides_pos := C.sides_pos
  side f i :=
    if f = f₀ then
      C.side f ⟨(i.1 + r) % C.sides f, Nat.mod_lt _ (C.sides_pos f)⟩
    else
      C.side f i
  tgt_side f i := by
    split_ifs with hf
    · subst hf
      have hn : 0 < C.sides f := C.sides_pos f
      let j : Fin (C.sides f) := ⟨(i.1 + r) % C.sides f, Nat.mod_lt _ hn⟩
      have hadj := C.tgt_side f j
      have hrot : finRotate (C.sides f) j =
          ⟨((finRotate (C.sides f) i).1 + r) % C.sides f, Nat.mod_lt _ hn⟩ := by
        apply Fin.ext
        have hval : ∀ {n : ℕ} (k : Fin n), (finRotate n k).1 = (k.1 + 1) % n := by
          intro n k
          rcases n with _ | m
          · exact k.elim0
          · have hk : k.1 < m + 1 := k.2
            by_cases h1 : k.1 + 1 < m + 1
            · rw [finRotate_of_lt (by omega), Nat.mod_eq_of_lt h1]
            · have hkm : k = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
              subst hkm; simp
        rw [hval, hval]
        dsimp only [j]
        rw [Nat.add_mod ((i.1 + r) % C.sides f), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.1 + 1) % C.sides f), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_right_comm]
      rw [hrot] at hadj
      exact hadj
    · exact C.tgt_side f i

@[simp]
theorem rotateFace_graph (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) :
    (C.rotateFace f₀ r).graph = C.graph := rfl

@[simp]
theorem rotateFace_face (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) :
    (C.rotateFace f₀ r).Face = C.Face := rfl

@[simp]
theorem rotateFace_sides (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) (f : C.Face) :
    (C.rotateFace f₀ r).sides f = C.sides f := rfl

theorem rotateFace_side_eq (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) (i : Fin (C.sides f₀)) :
    (C.rotateFace f₀ r).side f₀ i =
      C.side f₀ ⟨(i.1 + r) % C.sides f₀, Nat.mod_lt _ (C.sides_pos f₀)⟩ :=
  ite_eq_left rfl

theorem rotateFace_side_ne (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] {f₀ f : C.Face}
    (hf : f ≠ f₀) (r : ℕ) (i : Fin (C.sides f)) :
    (C.rotateFace f₀ r).side f i = C.side f i :=
  ite_eq_right hf

noncomputable section RotateFaceRealization

private def rotateFaceToSkel (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) :
    C((C.rotateFace f₀ r).OneSkeleton, C.OneSkeleton) :=
  (C.rotateFace f₀ r).oneSkeletonLift
    (fun v ↦ C.oneSkeletonVert v)
    (fun d ↦ C.dartPathTop d)
    (fun d t ↦ congrFun (congrArg DFunLike.coe (C.dartPathTop_rev d)) t)

private def rotateFaceFromSkel (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face] (f₀ : C.Face)
    (r : ℕ) :
    C(C.OneSkeleton, (C.rotateFace f₀ r).OneSkeleton) :=
  C.oneSkeletonLift
    (fun v ↦ (C.rotateFace f₀ r).oneSkeletonVert v)
    (fun d ↦ (C.rotateFace f₀ r).dartPathTop d)
    (fun d t ↦ congrFun (congrArg DFunLike.coe ((C.rotateFace f₀ r).dartPathTop_rev d)) t)

private theorem rotateFaceToSkel_vert (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (v : (C.rotateFace f₀ r).graph.V) :
    rotateFaceToSkel C f₀ r ((C.rotateFace f₀ r).oneSkeletonVert v) = C.oneSkeletonVert v :=
  (C.rotateFace f₀ r).oneSkeletonLift_vert _ _ _ v

private theorem rotateFaceToSkel_dartPathTop (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (d : (C.rotateFace f₀ r).graph.E) (t : I) :
    rotateFaceToSkel C f₀ r ((C.rotateFace f₀ r).dartPathTop d t) = C.dartPathTop d t :=
  (C.rotateFace f₀ r).oneSkeletonLift_dartPathTop _ _ _ d t

private theorem rotateFaceFromSkel_vert (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (v : C.graph.V) :
    rotateFaceFromSkel C f₀ r (C.oneSkeletonVert v) = (C.rotateFace f₀ r).oneSkeletonVert v :=
  C.oneSkeletonLift_vert _ _ _ v

private theorem rotateFaceFromSkel_dartPathTop (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (d : C.graph.E) (t : I) :
    rotateFaceFromSkel C f₀ r (C.dartPathTop d t) = (C.rotateFace f₀ r).dartPathTop d t :=
  C.oneSkeletonLift_dartPathTop _ _ _ d t

private lemma rotateFaceFromSkel_toSkel (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (x : (C.rotateFace f₀ r).OneSkeleton) :
    rotateFaceFromSkel C f₀ r (rotateFaceToSkel C f₀ r x) = x := by
  have h : (rotateFaceFromSkel C f₀ r).comp (rotateFaceToSkel C f₀ r) =
      ContinuousMap.id (C.rotateFace f₀ r).OneSkeleton := by
    apply (C.rotateFace f₀ r).oneSkeleton_hom_ext
    · intro v
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      rw [rotateFaceToSkel_vert]
      exact rotateFaceFromSkel_vert C f₀ r v
    · intro d t
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      rw [rotateFaceToSkel_dartPathTop]
      exact rotateFaceFromSkel_dartPathTop C f₀ r d t
  exact congrFun (congrArg DFunLike.coe h) x

private lemma rotateFaceToSkel_fromSkel (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) (x : C.OneSkeleton) :
    rotateFaceToSkel C f₀ r (rotateFaceFromSkel C f₀ r x) = x := by
  have h : (rotateFaceToSkel C f₀ r).comp (rotateFaceFromSkel C f₀ r) =
      ContinuousMap.id C.OneSkeleton := by
    apply C.oneSkeleton_hom_ext
    · intro v
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      rw [rotateFaceFromSkel_vert]
      exact rotateFaceToSkel_vert C f₀ r v
    · intro d t
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      rw [rotateFaceFromSkel_dartPathTop]
      exact rotateFaceToSkel_dartPathTop C f₀ r d t
  exact congrFun (congrArg DFunLike.coe h) x

private lemma rotateFaceToSkel_faceBoundaryPath_ne (C : PolygonalComplex.{0, 0, 0})
    [DecidableEq C.Face] {f₀ f : C.Face} (hf : f ≠ f₀) (r : ℕ) (t : I) :
    rotateFaceToSkel C f₀ r ((C.rotateFace f₀ r).faceBoundaryPath f t) =
      C.faceBoundaryPath f t :=
  map_faceBoundaryPath_eq (rotateFaceToSkel C f₀ r) f f rfl
    (fun k s ↦ by
      rw [rotateFaceToSkel_dartPathTop, C.rotateFace_side_ne hf r k]; rfl) t

private lemma rotateFaceToSkel_faceBoundaryPath_eq (C : PolygonalComplex.{0, 0, 0})
    [DecidableEq C.Face] (f₀ : C.Face) (r : ℕ) (s : TopCat.diskBoundary.{0} 2) :
    rotateFaceToSkel C f₀ r
        (((C.rotateFace f₀ r).faceBoundaryPath f₀).toCircle (diskBoundaryTwoHomeomorphCircle s)) =
      (C.faceBoundaryPath f₀).toCircle
        (Circle.exp (2 * Real.pi * (r : ℝ) / (C.sides f₀ : ℝ)) *
          diskBoundaryTwoHomeomorphCircle s) := by
  obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
  rw [← ht, Path.toCircle_unitToCircle]
  set n := C.sides f₀
  have hn_pos : 0 < n := C.sides_pos f₀
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let k : ℕ := min (Nat.floor ((t : ℝ) * (n : ℝ))) (n - 1)
  have hk_lt : k < n := by omega
  have hlo : k = 0 ∨ (k : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      exact le_trans (Nat.cast_le.mpr (min_le_left _ _))
        (Nat.floor_le (mul_nonneg t.2.1 hn_real.le))
  have hhi : (t : ℝ) * (n : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases hmin : Nat.floor ((t : ℝ) * (n : ℝ)) ≤ n - 1
    · have hk_eq : k = Nat.floor ((t : ℝ) * (n : ℝ)) := min_eq_left hmin
      rw [hk_eq]
      exact (Nat.lt_floor_add_one ((t : ℝ) * (n : ℝ))).le
    · have hk_eq : k = n - 1 := min_eq_right (le_of_not_ge hmin)
      rw [hk_eq, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (by omega : n - 1 + 1 = n)]
      nlinarith [t.2.2]
  have hL := (C.rotateFace f₀ r).faceBoundaryPath_subinterval_eq f₀ k hk_lt t hlo hhi
  let j : ℕ := (k + r) % n
  let q : ℕ := (k + r) / n
  have hj_lt : j < n := Nat.mod_lt _ hn_pos
  have hdiv_mod : q * n + j = k + r := by
    rw [mul_comm]; exact Nat.div_add_mod (k + r) n
  let u : ℝ := (t : ℝ) * (n : ℝ) - (k : ℝ)
  have hu0 : 0 ≤ u := by
    rcases hlo with hk0 | hk_le
    · dsimp only [u]; rw [hk0, Nat.cast_zero, sub_zero]; exact mul_nonneg t.2.1 hn_real.le
    · linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  let t' : I := ⟨((j : ℝ) + u) / (n : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg j) hu0) hn_real.le,
    (div_le_one hn_real).mpr (by
      have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_lt
      linarith)⟩
  have ht'_mul : (t' : ℝ) * (n : ℝ) = (j : ℝ) + u := by
    dsimp only [t']; exact div_mul_cancel₀ _ hn_real.ne'
  have hlo' : j = 0 ∨ (j : ℝ) ≤ (t' : ℝ) * (n : ℝ) := Or.inr (by linarith)
  have hhi' : (t' : ℝ) * (n : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hR := C.faceBoundaryPath_subinterval_eq f₀ j hj_lt t' hlo' hhi'
  have hcirc : TauCeti.unitToCircle t' =
      Circle.exp (2 * Real.pi * (r : ℝ) / (n : ℝ)) * TauCeti.unitToCircle t := by
    rw [TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply, ← Circle.exp_add]
    have hq_exp : Circle.exp (2 * Real.pi * (q : ℤ)) = 1 := Circle.exp_two_pi_mul_int q
    have hmul : Circle.exp (2 * Real.pi * (t' : ℝ)) =
        Circle.exp (2 * Real.pi * (q : ℤ)) * Circle.exp (2 * Real.pi * (t' : ℝ)) := by
      rw [hq_exp, one_mul]
    rw [hmul, ← Circle.exp_add]
    congr 1
    have hqn : (q : ℝ) * (n : ℝ) + (j : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_mod
    dsimp only [t', u]
    field_simp [hn_real.ne']
    push_cast
    linarith [hqn]
  have hside : (C.rotateFace f₀ r).side f₀ ⟨k, hk_lt⟩ = C.side f₀ ⟨j, hj_lt⟩ :=
    C.rotateFace_side_eq f₀ r ⟨k, hk_lt⟩
  rw [← hcirc, Path.toCircle_unitToCircle, hL, rotateFaceToSkel_dartPathTop, hside, hR]
  have hparam : (t : ℝ) * ((C.rotateFace f₀ r).sides f₀ : ℝ) - (k : ℝ) =
      (t' : ℝ) * (C.sides f₀ : ℝ) - (j : ℝ) := by
    change (t : ℝ) * (n : ℝ) - (k : ℝ) = (t' : ℝ) * (n : ℝ) - (j : ℝ)
    rw [ht'_mul]; ring
  rw [hparam]

/-- **Face-Rotation Homeomorphism**: cyclically rotating the boundary attachment of a face `f₀`
yields a homeomorphic CW realization `(C.rotateFace f₀ r).Realization ≃ₜ C.Realization`. -/
def rotateFaceRealizationHomeomorph (C : PolygonalComplex.{0, 0, 0}) [DecidableEq C.Face]
    (f₀ : C.Face) (r : ℕ) :
    (C.rotateFace f₀ r).Realization ≃ₜ C.Realization := by
  let θ : ℝ := 2 * Real.pi * (r : ℝ) / (C.sides f₀ : ℝ)
  let fwdFace (f : (C.rotateFace f₀ r).Face) :
      TopCat.disk.{0} 2 ⟶ TopCat.of C.Realization :=
    let f' : C.Face := f
    if f' = f₀ then
      TopCat.ofHom ((C.realizationFace f₀).comp ⟨rotDisk θ, (rotDisk θ).continuous⟩)
    else
      TopCat.ofHom (C.realizationFace f')
  let fwd : C((C.rotateFace f₀ r).Realization, C.Realization) :=
    (C.rotateFace f₀ r).realizationLift (C.realizationIncl.comp (rotateFaceToSkel C f₀ r))
      fwdFace fun f ↦ by
      ext s
      let f' : C.Face := f
      by_cases hf : f' = f₀
      · have hfwd_eq : fwdFace f = TopCat.ofHom ((C.realizationFace f₀).comp
            ⟨rotDisk θ, (rotDisk θ).continuous⟩) := by
          dsimp only [fwdFace]; exact ite_eq_left hf
        change (ConcreteCategory.hom (TopCat.diskBoundaryInclusion.{0} 2 ≫ fwdFace f)) s = _
        rw [hfwd_eq, show f = (f₀ : (C.rotateFace f₀ r).Face) from hf]
        change C.realizationFace f₀ (rotDisk θ (TopCat.diskBoundaryInclusion.{0} 2 s)) =
          C.realizationIncl (rotateFaceToSkel C f₀ r ((C.rotateFace f₀ r).faceAttachingMap f₀ s))
        rw [rotDisk_boundary, C.realizationFace_boundary, Homeomorph.apply_symm_apply]
        exact congrArg C.realizationIncl
          ((congrArg (rotateFaceToSkel C f₀ r)
            ((C.rotateFace f₀ r).faceAttachingMap_apply f₀ s)).trans
            (rotateFaceToSkel_faceBoundaryPath_eq C f₀ r s)).symm
      · have hfwd_ne : fwdFace f = TopCat.ofHom (C.realizationFace f') := by
          dsimp only [fwdFace]; exact ite_eq_right hf
        change (ConcreteCategory.hom (TopCat.diskBoundaryInclusion.{0} 2 ≫ fwdFace f)) s = _
        rw [hfwd_ne]
        change C.realizationFace f' (TopCat.diskBoundaryInclusion.{0} 2 s) =
          C.realizationIncl (rotateFaceToSkel C f₀ r ((C.rotateFace f₀ r).faceAttachingMap f s))
        rw [C.realizationFace_boundary, (C.rotateFace f₀ r).faceAttachingMap_apply]
        obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
        rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle,
          rotateFaceToSkel_faceBoundaryPath_ne C hf r t]
  let bwdFace (f : C.Face) :
      TopCat.disk.{0} 2 ⟶ TopCat.of (C.rotateFace f₀ r).Realization :=
    if f = f₀ then
      TopCat.ofHom (((C.rotateFace f₀ r).realizationFace f₀).comp
        ⟨(rotDisk θ).symm, (rotDisk θ).symm.continuous⟩)
    else
      TopCat.ofHom ((C.rotateFace f₀ r).realizationFace f)
  let bwd : C(C.Realization, (C.rotateFace f₀ r).Realization) :=
    C.realizationLift ((C.rotateFace f₀ r).realizationIncl.comp (rotateFaceFromSkel C f₀ r))
      bwdFace fun f ↦ by
      ext s
      by_cases hf : f = f₀
      · subst hf
        have hbwd_eq : bwdFace f = TopCat.ofHom (((C.rotateFace f r).realizationFace f).comp
            ⟨(rotDisk θ).symm, (rotDisk θ).symm.continuous⟩) := by
          dsimp only [bwdFace]; exact ite_eq_left rfl
        change (ConcreteCategory.hom (TopCat.diskBoundaryInclusion.{0} 2 ≫ bwdFace f)) s = _
        rw [hbwd_eq]
        change (C.rotateFace f r).realizationFace f
            ((rotDisk θ).symm (TopCat.diskBoundaryInclusion.{0} 2 s)) =
          (C.rotateFace f r).realizationIncl (rotateFaceFromSkel C f r (C.faceAttachingMap f s))
        have hrot_inv : (rotDisk θ).symm (TopCat.diskBoundaryInclusion.{0} 2 s) =
            rotDisk (-θ) (TopCat.diskBoundaryInclusion.{0} 2 s) := by
          apply (rotDisk θ).injective
          rw [(rotDisk θ).apply_symm_apply, rotDisk_boundary, rotDisk_boundary,
            Homeomorph.apply_symm_apply, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
            Circle.exp_zero, one_mul, Homeomorph.symm_apply_apply]
        rw [hrot_inv, rotDisk_boundary]
        refine ((C.rotateFace f r).realizationFace_boundary f _).trans ?_
        rw [Homeomorph.apply_symm_apply, C.faceAttachingMap_apply]
        apply congrArg (C.rotateFace f r).realizationIncl
        apply (Equiv.ofBijective (rotateFaceToSkel C f r)
          ⟨fun a b h ↦ by rw [← rotateFaceFromSkel_toSkel C f r a, h, rotateFaceFromSkel_toSkel],
           fun y ↦ ⟨rotateFaceFromSkel C f r y, rotateFaceToSkel_fromSkel C f r y⟩⟩).injective
        change rotateFaceToSkel C f r _ = rotateFaceToSkel C f r (rotateFaceFromSkel C f r _)
        rw [rotateFaceToSkel_fromSkel]
        have hrot_eq := rotateFaceToSkel_faceBoundaryPath_eq C f r
          (diskBoundaryTwoHomeomorphCircle.symm
            (Circle.exp (-θ) * diskBoundaryTwoHomeomorphCircle s))
        rw [Homeomorph.apply_symm_apply] at hrot_eq
        refine hrot_eq.trans ?_
        congr 2
        rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      · have hbwd_ne : bwdFace f = TopCat.ofHom ((C.rotateFace f₀ r).realizationFace f) := by
          dsimp only [bwdFace]; exact ite_eq_right hf
        change (ConcreteCategory.hom (TopCat.diskBoundaryInclusion.{0} 2 ≫ bwdFace f)) s = _
        rw [hbwd_ne]
        change (C.rotateFace f₀ r).realizationFace f (TopCat.diskBoundaryInclusion.{0} 2 s) =
          (C.rotateFace f₀ r).realizationIncl (rotateFaceFromSkel C f₀ r (C.faceAttachingMap f s))
        refine ((C.rotateFace f₀ r).realizationFace_boundary f s).trans ?_
        rw [C.faceAttachingMap_apply]
        obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
        rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle]
        apply congrArg (C.rotateFace f₀ r).realizationIncl
        rw [← rotateFaceToSkel_faceBoundaryPath_ne C hf r t, rotateFaceFromSkel_toSkel]
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }
  · have h : bwd.comp fwd = ContinuousMap.id (C.rotateFace f₀ r).Realization := by
      apply (C.rotateFace f₀ r).realization_hom_ext
      · intro x
        change bwd (fwd ((C.rotateFace f₀ r).realizationIncl x)) = _
        have h1 : (fwd.comp (C.rotateFace f₀ r).realizationIncl) x =
            C.realizationIncl (rotateFaceToSkel C f₀ r x) :=
          congrFun (congrArg DFunLike.coe
            ((C.rotateFace f₀ r).realizationLift_comp_incl _ fwdFace _)) x
        have h2 : (bwd.comp C.realizationIncl) (rotateFaceToSkel C f₀ r x) =
            (C.rotateFace f₀ r).realizationIncl
              (rotateFaceFromSkel C f₀ r (rotateFaceToSkel C f₀ r x)) :=
          congrFun (congrArg DFunLike.coe
            (C.realizationLift_comp_incl _ bwdFace _)) (rotateFaceToSkel C f₀ r x)
        change bwd ((fwd.comp (C.rotateFace f₀ r).realizationIncl) x) = _
        rw [h1]; change (bwd.comp C.realizationIncl) (rotateFaceToSkel C f₀ r x) = _
        rw [h2, rotateFaceFromSkel_toSkel]; rfl
      · intro f z
        change bwd (fwd ((C.rotateFace f₀ r).realizationFace f z)) = _
        rw [(C.rotateFace f₀ r).realizationLift_face]
        let f' : C.Face := f
        by_cases hf : f' = f₀
        · have hfwd_eq : fwdFace f = TopCat.ofHom ((C.realizationFace f₀).comp
              ⟨rotDisk θ, (rotDisk θ).continuous⟩) := by
            dsimp only [fwdFace]; exact ite_eq_left hf
          have hbwd_eq : bwdFace f₀ = TopCat.ofHom (((C.rotateFace f₀ r).realizationFace f₀).comp
              ⟨(rotDisk θ).symm, (rotDisk θ).symm.continuous⟩) := by
            dsimp only [bwdFace]; exact ite_eq_left rfl
          change bwd ((fwdFace f) z) = _
          rw [hfwd_eq, show f = (f₀ : (C.rotateFace f₀ r).Face) from hf]
          change bwd (C.realizationFace f₀ (rotDisk θ z)) = _
          rw [C.realizationLift_face]
          change (bwdFace f₀) (rotDisk θ z) = _
          rw [hbwd_eq]
          change (C.rotateFace f₀ r).realizationFace f₀ ((rotDisk θ).symm (rotDisk θ z)) = _
          rw [(rotDisk θ).symm_apply_apply]; rfl
        · have hfwd_ne : fwdFace f = TopCat.ofHom (C.realizationFace f') := by
            dsimp only [fwdFace]; exact ite_eq_right hf
          have hbwd_ne : bwdFace f' = TopCat.ofHom ((C.rotateFace f₀ r).realizationFace f') := by
            dsimp only [bwdFace]; exact ite_eq_right hf
          change bwd ((fwdFace f) z) = _
          rw [hfwd_ne]
          change bwd (C.realizationFace f' z) = _
          rw [C.realizationLift_face]
          change (bwdFace f') z = _
          rw [hbwd_ne]; rfl
    exact fun x ↦ congrFun (congrArg DFunLike.coe h) x
  · have h : fwd.comp bwd = ContinuousMap.id C.Realization := by
      apply C.realization_hom_ext
      · intro x
        change fwd (bwd (C.realizationIncl x)) = _
        have h1 : (bwd.comp C.realizationIncl) x =
            (C.rotateFace f₀ r).realizationIncl (rotateFaceFromSkel C f₀ r x) :=
          congrFun (congrArg DFunLike.coe (C.realizationLift_comp_incl _ bwdFace _)) x
        have h2 : (fwd.comp (C.rotateFace f₀ r).realizationIncl) (rotateFaceFromSkel C f₀ r x) =
            C.realizationIncl (rotateFaceToSkel C f₀ r (rotateFaceFromSkel C f₀ r x)) :=
          congrFun (congrArg DFunLike.coe
            ((C.rotateFace f₀ r).realizationLift_comp_incl _ fwdFace _))
            (rotateFaceFromSkel C f₀ r x)
        change fwd ((bwd.comp C.realizationIncl) x) = _
        rw [h1]
        change (fwd.comp (C.rotateFace f₀ r).realizationIncl) (rotateFaceFromSkel C f₀ r x) = _
        rw [h2, rotateFaceToSkel_fromSkel]; rfl
      · intro f z
        change fwd (bwd (C.realizationFace f z)) = _
        rw [C.realizationLift_face]
        by_cases hf : f = f₀
        · subst hf
          have hbwd_eq : bwdFace f = TopCat.ofHom (((C.rotateFace f r).realizationFace f).comp
              ⟨(rotDisk θ).symm, (rotDisk θ).symm.continuous⟩) := by
            dsimp only [bwdFace]; exact ite_eq_left rfl
          have hfwd_eq : fwdFace f = TopCat.ofHom ((C.realizationFace f).comp
              ⟨rotDisk θ, (rotDisk θ).continuous⟩) := by
            dsimp only [fwdFace]; exact ite_eq_left rfl
          change fwd ((bwdFace f) z) = _
          rw [hbwd_eq]
          change fwd ((C.rotateFace f r).realizationFace f ((rotDisk θ).symm z)) = _
          refine ((C.rotateFace f r).realizationLift_face _ fwdFace _ f
            ((rotDisk θ).symm z)).trans ?_
          change (fwdFace f) ((rotDisk θ).symm z) = _
          rw [hfwd_eq]
          change C.realizationFace f (rotDisk θ ((rotDisk θ).symm z)) = _
          rw [(rotDisk θ).apply_symm_apply]; rfl
        · have hfwd_ne : fwdFace f = TopCat.ofHom (C.realizationFace f) := by
            dsimp only [fwdFace]; exact ite_eq_right hf
          have hbwd_ne : bwdFace f = TopCat.ofHom ((C.rotateFace f₀ r).realizationFace f) := by
            dsimp only [bwdFace]; exact ite_eq_right hf
          change fwd ((bwdFace f) z) = _
          rw [hbwd_ne]
          change fwd ((C.rotateFace f₀ r).realizationFace f z) = _
          refine ((C.rotateFace f₀ r).realizationLift_face _ fwdFace _ f z).trans ?_
          change (fwdFace f) z = _
          rw [hfwd_ne]; rfl
    exact fun y ↦ congrFun (congrArg DFunLike.coe h) y

end RotateFaceRealization

end RotateFace

end TauCeti.PolygonalComplex
