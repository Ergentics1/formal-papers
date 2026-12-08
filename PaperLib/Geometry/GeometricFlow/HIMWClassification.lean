/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlow.BowlSolitonExistence
public import PaperLib.Geometry.TranslatingSoliton.Defs
public import PaperLib.Geometry.TranslatingSoliton.Examples
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hoffman–Ilmanen–Martín–White Classification of Complete 2D Vertical Graphical Translators

This module formalizes the complete classification theorem of Hoffman, Ilmanen, Martín, and White
(2019, Theorem 1.1) for intrinsically complete smooth vertical graphical translating solitons in
`ℝ³`, together with standard-Lean-axioms convexity, Hessian positivity, slab-domain geometry,
base-case witnesses, and hypothesis-sharpness counterexamples.

## Main definitions

* `PaperLib.TranslatingSoliton.IsRigidRadialBowlGraph2D`: a vertical graph `u : ℝ² → ℝ` obtained
  from the canonical radial 2D bowl soliton `PaperLib.GeometricFlow.radialBowlGraph` by horizontal
  and vertical translation.
* `PaperLib.TranslatingSoliton.IsRigidTiltedGrimReaper2D`: a vertical graph `(Ω, u)` obtained from
  `TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ` (`θ ∈ (-π/2, π/2)`) by a horizontal rigid
  motion and vertical translation (covering the grim reaper cylinder at `θ = 0` and all tilted
  grim reapers of width `π / cos θ ≥ π`).
* `PaperLib.TranslatingSoliton.deltaWingSlab`: canonical open 2D slab `(-w / 2, w / 2) × ℝ` of
  width `w`.
* `PaperLib.TranslatingSoliton.IsStandardDeltaWing2D`: a canonical smooth upward vertical
  graphical translating soliton (`T = e₃`) on `deltaWingSlab w` (`w > π`) with closed graph in
  `ℝ³` (hence intrinsically complete), strictly positive definite Hessian matrix everywhere on the
  slab, normalized minimum `v 0 = 0`, and double reflection symmetry across `{x₀ = 0}` and
  `{x₁ = 0}`.
* `PaperLib.TranslatingSoliton.IsDeltaWingGraph2D`: a vertical graph `(Ω, u)` obtained by a
  horizontal rigid motion and vertical translation from the unique standard 2D Δ-wing of some slab
  width `w > π`.

## Main results

* `PaperLib.TranslatingSoliton.posSemidef_graphHessianMatrix_of_convexOn`: every `C²` convex
  function on an open set `Ω ⊆ ℝⁿ` has positive semidefinite coordinate Hessian at every `x ∈ Ω`
  (standard Lean axioms).
* `PaperLib.TranslatingSoliton.strictConvexOn_of_posDef_graphHessianMatrix`: every `C²` function
  on an open convex set `Ω ⊆ ℝⁿ` with strictly positive definite coordinate Hessian is strictly
  convex on `Ω` (standard Lean axioms).
* `PaperLib.TranslatingSoliton.convexOn_of_isRigidRadialBowlGraph2D`,
  `PaperLib.TranslatingSoliton.convexOn_tiltedGrimReaperFun`,
  `PaperLib.TranslatingSoliton.convexOn_of_isRigidTiltedGrimReaper2D`,
  `PaperLib.TranslatingSoliton.strictConvexOn_of_isStandardDeltaWing2D`,
  `PaperLib.TranslatingSoliton.pos_of_isStandardDeltaWing2D_ne_zero`,
  `PaperLib.TranslatingSoliton.strictConvexOn_of_isDeltaWingGraph2D`,
  `PaperLib.TranslatingSoliton.convexOn_of_isDeltaWingGraph2D`: convexity and strict convexity of
  all three canonical HIMW families (standard Lean axioms).
* `PaperLib.TranslatingSoliton.exists_slab_of_isRigidTiltedGrimReaper2D`,
  `PaperLib.TranslatingSoliton.exists_slab_width_gt_pi_of_isDeltaWingGraph2D`,
  `PaperLib.TranslatingSoliton.exists_slab_of_isDeltaWingGraph2D`: open slab domain geometry for
  tilted grim reapers and Δ-wings (standard Lean axioms).
* `PaperLib.TranslatingSoliton.isGraphicalTranslatorOn_of_isDeltaWingGraph2D`,
  `PaperLib.TranslatingSoliton.isClosed_image_of_isDeltaWingGraph2D`,
  `PaperLib.TranslatingSoliton.isIntrinsicCompleteGraphOn_of_isDeltaWingGraph2D`,
  `PaperLib.TranslatingSoliton.eq_rigid_of_isDeltaWingGraph2D_same_slab`: translator PDE,
  smoothness, extrinsic closedness, intrinsic completeness, and rigid-motion uniqueness of Δ-wings
  over a common slab (standard Lean axioms).
* `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`:
  **published megatheorem** — Hoffman–Ilmanen–Martín–White (2019), *Calc. Var. Partial Differential
  Equations* 58(4), Paper No. 117, Theorem 1.1.
* `PaperLib.TranslatingSoliton.isRigidRadialBowlGraph2D_radialBowlGraph`,
  `PaperLib.TranslatingSoliton.isRigidTiltedGrimReaper2D_grimReaperFun`,
  `PaperLib.TranslatingSoliton.not_isDeltaWingGraph2D_tiltedGrimReaperFun`,
  `PaperLib.TranslatingSoliton.not_isDeltaWingGraph2D_norm_sq`: unconditional base-case witnesses,
  family disjointness, and non-translator rejection (standard Lean axioms).
* `PaperLib.TranslatingSoliton.exists_incomplete_vertical_translator_not_himw`,
  `PaperLib.TranslatingSoliton.exists_nonVertical_entire_translator_not_himw`: unconditional
  hypothesis-sharpness counterexamples showing that neither intrinsic completeness nor vertical
  velocity can be omitted (standard Lean axioms).

## References

* D. Hoffman, T. Ilmanen, F. Martín, and B. White, *Graphical translators for mean curvature flow*,
  Calc. Var. Partial Differential Equations **58** (2019), no. 4, Paper No. 117, 29 pp.,
  Theorem 1.1. DOI: `10.1007/s00526-019-1560-x`, MR3985051, Zbl 1425.53081.

*:
  - `\label{sec:himw-classification}`: module overview.
  - `\label{def:himw-families}`: `PaperLib.TranslatingSoliton.IsRigidRadialBowlGraph2D`,
    `PaperLib.TranslatingSoliton.IsRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.deltaWingSlab`,
    `PaperLib.TranslatingSoliton.IsStandardDeltaWing2D`,
    `PaperLib.TranslatingSoliton.IsDeltaWingGraph2D`.
  - `\label{prop:himw-convexity-hessian}`:
    `PaperLib.TranslatingSoliton.posSemidef_graphHessianMatrix_of_convexOn`,
    `PaperLib.TranslatingSoliton.strictConvexOn_of_posDef_graphHessianMatrix`,
    `PaperLib.TranslatingSoliton.convexOn_of_isRigidRadialBowlGraph2D`,
    `PaperLib.TranslatingSoliton.convexOn_tiltedGrimReaperFun`,
    `PaperLib.TranslatingSoliton.convexOn_of_isRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.strictConvexOn_of_isStandardDeltaWing2D`,
    `PaperLib.TranslatingSoliton.pos_of_isStandardDeltaWing2D_ne_zero`,
    `PaperLib.TranslatingSoliton.strictConvexOn_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.convexOn_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.exists_slab_of_isRigidTiltedGrimReaper2D`,
    `PaperLib.TranslatingSoliton.exists_slab_width_gt_pi_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.exists_slab_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.isGraphicalTranslatorOn_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.isClosed_image_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.isIntrinsicCompleteGraphOn_of_isDeltaWingGraph2D`,
    `PaperLib.TranslatingSoliton.eq_rigid_of_isDeltaWingGraph2D_same_slab`.
  - `\label{thm:himw-complete-vertical-translator-2d}`:
    `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`.
  - `\label{rem:himw-sharpness}`:
    `PaperLib.TranslatingSoliton.isRigidRadialBowlGraph2D_radialBowlGraph`,
    `PaperLib.TranslatingSoliton.isRigidTiltedGrimReaper2D_grimReaperFun`,
    `PaperLib.TranslatingSoliton.not_isDeltaWingGraph2D_tiltedGrimReaperFun`,
    `PaperLib.TranslatingSoliton.not_isDeltaWingGraph2D_norm_sq`,
    `PaperLib.TranslatingSoliton.exists_incomplete_vertical_translator_not_himw`,
    `PaperLib.TranslatingSoliton.exists_nonVertical_entire_translator_not_himw`.
-/

public section

namespace PaperLib.TranslatingSoliton

open Filter InnerProductSpace Set TauCeti TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Canonical HIMW vertical graphical translator families in `ℝ³` -/

/-- A vertical graph `u : ℝ² → ℝ` is a **rigid radial 2D bowl graph** if it is obtained from the
canonical rotationally symmetric bowl soliton `PaperLib.GeometricFlow.radialBowlGraph` by a
horizontal translation `x₀ ∈ ℝ²` and a vertical shift `c ∈ ℝ`. -/
def IsRigidRadialBowlGraph2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin 2), u x = PaperLib.GeometricFlow.radialBowlGraph (x - x₀) + c

@[grind =]
theorem isRigidRadialBowlGraph2D_iff {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRigidRadialBowlGraph2D u ↔
      ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin 2),
          u x = PaperLib.GeometricFlow.radialBowlGraph (x - x₀) + c :=
  Iff.rfl

/-- A vertical graph `(Ω, u)` is a **rigid tilted grim reaper graph** if it is obtained from
`TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ` (`θ ∈ (-π/2, π/2)`) by a horizontal rigid
motion `x ↦ Q x + x₀` (`Q ∈ O(2)`) and a vertical shift `c ∈ ℝ`. At `θ = 0`, this recovers the
vertical grim reaper cylinder over a slab of width `π`. -/
def IsRigidTiltedGrimReaper2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (θ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Ω = (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ ∧
      ∀ x ∈ Ω,
        u x = _root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ (Q x + x₀) + c

@[grind =]
theorem isRigidTiltedGrimReaper2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRigidTiltedGrimReaper2D Ω u ↔
      ∃ (θ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
          Ω = (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ ∧
          ∀ x ∈ Ω,
            u x = _root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ (Q x + x₀) + c :=
  Iff.rfl

/-- The canonical open 2D slab `(-w / 2, w / 2) × ℝ` of width `w`. -/
def deltaWingSlab (w : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -w / 2 < x 0 ∧ x 0 < w / 2}

@[simp, grind =]
theorem mem_deltaWingSlab_iff {w : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ deltaWingSlab w ↔ -w / 2 < x 0 ∧ x 0 < w / 2 :=
  Iff.rfl

/-- The canonical slab `deltaWingSlab w` is open in `ℝ²`. -/
theorem isOpen_deltaWingSlab (w : ℝ) : IsOpen (deltaWingSlab w) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const)

/-- The canonical slab `deltaWingSlab w` is convex in `ℝ²`. -/
theorem convex_deltaWingSlab (w : ℝ) : Convex ℝ (deltaWingSlab w) := by
  intro x hx y hy a b ha hb hab
  rw [mem_deltaWingSlab_iff] at hx hy ⊢
  change -w / 2 < a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 < w / 2
  constructor
  · have h1 : a * (-w / 2) + b * (-w / 2) = -w / 2 := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · nlinarith
  · have h1 : a * (w / 2) + b * (w / 2) = w / 2 := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · nlinarith

/-- A function `v : ℝ² → ℝ` is a **standard 2D Δ-wing of width `w`** if `w > π`, `v` is a smooth
upward vertical graphical translating soliton (`T = e₃`) on `deltaWingSlab w = (-w / 2, w / 2) × ℝ`
whose graph is closed in `ℝ³` (hence intrinsically complete), has strictly positive definite
coordinate Hessian matrix everywhere on `deltaWingSlab w`, is normalized by `v 0 = 0`, and is
doubly reflection-symmetric across `{x₀ = 0}` and `{x₁ = 0}`. -/
def IsStandardDeltaWing2D (w : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Real.pi < w ∧
    _root_.TranslatingSoliton.IsGraphicalTranslatorOn (deltaWingSlab w)
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) v ∧
    IsClosed (graphImmersion v '' deltaWingSlab w) ∧
    (∀ x ∈ deltaWingSlab w, (graphHessianMatrix v x).PosDef) ∧
    v 0 = 0 ∧
    (∀ x ∈ deltaWingSlab w,
      v (WithLp.toLp 2 ![-x 0, x 1]) = v x ∧ v (WithLp.toLp 2 ![x 0, -x 1]) = v x)

@[grind =]
theorem isStandardDeltaWing2D_iff {w : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsStandardDeltaWing2D w v ↔
      Real.pi < w ∧
        _root_.TranslatingSoliton.IsGraphicalTranslatorOn (deltaWingSlab w)
          (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) v ∧
        IsClosed (graphImmersion v '' deltaWingSlab w) ∧
        (∀ x ∈ deltaWingSlab w, (graphHessianMatrix v x).PosDef) ∧
        v 0 = 0 ∧
        (∀ x ∈ deltaWingSlab w,
          v (WithLp.toLp 2 ![-x 0, x 1]) = v x ∧ v (WithLp.toLp 2 ![x 0, -x 1]) = v x) :=
  Iff.rfl

/-- A vertical graph `(Ω, u)` is a **Δ-wing graph** if it is obtained by a horizontal rigid motion
`x ↦ Q x + x₀` (`Q ∈ O(2)`) and a vertical shift `c ∈ ℝ` from the unique standard 2D Δ-wing `v` of
some slab width `w > π` on `deltaWingSlab w = (-w / 2, w / 2) × ℝ`. -/
def IsDeltaWingGraph2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (w : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    IsStandardDeltaWing2D w v ∧
      (∀ v', IsStandardDeltaWing2D w v' → Set.EqOn v' v (deltaWingSlab w)) ∧
      Ω = (fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w ∧
      ∀ x ∈ Ω, u x = v (Q x + x₀) + c

@[grind =]
theorem isDeltaWingGraph2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDeltaWingGraph2D Ω u ↔
      ∃ (w : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
        (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        IsStandardDeltaWing2D w v ∧
          (∀ v', IsStandardDeltaWing2D w v' → Set.EqOn v' v (deltaWingSlab w)) ∧
          Ω = (fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w ∧
          ∀ x ∈ Ω, u x = v (Q x + x₀) + c :=
  Iff.rfl

/-! ### 2. Convexity, Hessian positivity, and open slab geometry (standard Lean axioms) -/

private lemma deriv_deriv_nonneg_of_convexOn_Ioo {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (Set.Ioo (-δ) δ) g)
    (hg1 : ∀ t ∈ Set.Ioo (-δ) δ, DifferentiableAt ℝ g t)
    (hg2 : DifferentiableAt ℝ (deriv g) 0) :
    0 ≤ deriv (deriv g) 0 := by
  have hmono : ∀ t ∈ Set.Ioo (0 : ℝ) δ, deriv g 0 ≤ deriv g t := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    have hleft : deriv g 0 ≤ (g t - g 0) / t := by
      have hlim : Tendsto (fun s ↦ (g s - g 0) / s) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
        have h := (hg1 0 h0_mem).hasDerivAt.tendsto_slope_zero_right
        simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using h
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hcomb := hconv.2 h0_mem ht_mem (show 0 ≤ 1 - s / t by
        rw [sub_nonneg, div_le_one ht.1]; exact hs.2.le) (div_nonneg hs.1.le ht.1.le) (by ring)
      have harg : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
        simp [smul_eq_mul]; field_simp [ht.1.ne']
      rw [harg] at hcomb
      simp only [smul_eq_mul] at hcomb
      have hmul : (g s - g 0) * t ≤ (g t - g 0) * s := by
        have h1 := mul_le_mul_of_nonneg_right hcomb ht.1.le
        have h2 : ((1 - s / t) * g 0 + s / t * g t) * t = (t - s) * g 0 + s * g t := by
          field_simp [ht.1.ne']
        linarith
      rwa [div_le_div_iff₀ hs.1 ht.1]
    have hright : (g t - g 0) / t ≤ deriv g t := by
      have hlim : Tendsto (fun s ↦ (g t - g (t - s)) / s) (𝓝[>] 0) (𝓝 (deriv g t)) := by
        have h := (hg1 t ht_mem).hasDerivAt.tendsto_slope_zero_left
        have hcomp : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝[<] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun s hs ↦ neg_lt_zero.mpr hs)
        have h1 := h.comp hcomp
        refine h1.congr fun s ↦ ?_
        simp only [Function.comp_apply, smul_eq_mul, ← sub_eq_add_neg]
        by_cases hs0 : s = 0
        · simp [hs0]
        · field_simp [hs0]; ring
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hcomb := hconv.2 h0_mem ht_mem (div_nonneg hs.1.le ht.1.le)
        (show 0 ≤ 1 - s / t by rw [sub_nonneg, div_le_one ht.1]; exact hs.2.le) (by ring)
      have harg : (s / t) • (0 : ℝ) + (1 - s / t) • t = t - s := by
        simp [smul_eq_mul]; field_simp [ht.1.ne']
      rw [harg] at hcomb
      simp only [smul_eq_mul] at hcomb
      have hmul : (g t - g 0) * s ≤ (g t - g (t - s)) * t := by
        have h1 := mul_le_mul_of_nonneg_right hcomb ht.1.le
        have h2 : (s / t * g 0 + (1 - s / t) * g t) * t = s * g 0 + (t - s) * g t := by
          field_simp [ht.1.ne']
        linarith
      rwa [div_le_div_iff₀ ht.1 hs.1]
    exact hleft.trans hright
  have hlim2 : Tendsto (fun t ↦ (deriv g t - deriv g 0) / t) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) := by
    have h := hg2.hasDerivAt.tendsto_slope_zero_right
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using h
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact div_nonneg (sub_nonneg.mpr (hmono t ht)) ht.1.le

private lemma fderiv_fderiv_eq_quad_graphHessianMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ u) x v v =
      star v.ofLp ⬝ᵥ (graphHessianMatrix u x).mulVec v.ofLp := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have h1 : fderiv ℝ (fderiv ℝ u) x v v =
      ∑ i : Fin n, ∑ j : Fin n, v i * graphHessianMatrix u x i j * v j := by
    conv_lhs => arg 1; rw [hv, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; rw [hv]
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, graphHessianMatrix_apply]
    ring
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every `C²` convex function on an open set `Ω ⊆ ℝⁿ` has positive semidefinite coordinate Hessian
matrix `graphHessianMatrix u x` at every point `x ∈ Ω` (standard Lean axioms). -/
theorem posSemidef_graphHessianMatrix_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hconv : ConvexOn ℝ Ω u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (graphHessianMatrix u x).PosSemidef := by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ_open.mem_nhds hx)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [(graphHessianMatrix_isSymm hu_at).apply i j], fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • w
  let g : ℝ → ℝ := u ∘ γ
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_open : IsOpen (γ ⁻¹' Ω) := hΩ_open.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' Ω := by simpa [γ] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hγ_open 0 h0_mem
  have hIoo_sub : Set.Ioo (-δ) δ ⊆ γ ⁻¹' Ω := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  have hg_hasDeriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt g (fderiv ℝ u (γ t) w) t := fun t ht ↦ by
    have hmem : γ t ∈ Ω := hIoo_sub ht
    have hu_t : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds hmem)
    exact (hu_t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
  have hg_hasDeriv2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) x w w) 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) := by
      rw [hγ0]
      exact (hu_at.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ u (γ s) w) (fderiv ℝ (fderiv ℝ u) x w w) 0 := by
      have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
        (hfd_at.hasFDerivAt.comp_hasDerivAt 0 (hγ_hasDeriv 0))
      simpa [Function.comp_def, hγ0] using h
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with t ht
    exact (hg_hasDeriv t ht).deriv
  have hg_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) g := by
    refine ⟨convex_Ioo (-δ) δ, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have harg : γ (a • s + b • t) = a • γ s + b • γ t := by
      calc γ (a • s + b • t)
          = (a + b) • x + (a * s + b * t) • w := by simp [γ, hab, smul_eq_mul]
        _ = a • γ s + b • γ t := by simp only [γ, add_smul, smul_add, mul_smul]; abel
    simpa only [g, Function.comp_apply, harg] using
      hconv.2 (hIoo_sub hs) (hIoo_sub ht) ha hb hab
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ u) x w w := by
    rw [← hg_hasDeriv2.deriv]
    exact deriv_deriv_nonneg_of_convexOn_Ioo hδ hg_conv
      (fun t ht ↦ (hg_hasDeriv t ht).differentiableAt) hg_hasDeriv2.differentiableAt
  rw [fderiv_fderiv_eq_quad_graphHessianMatrix] at hnonneg
  simpa [w, star_trivial] using hnonneg

/-- Every `C²` function on an open convex set `Ω ⊆ ℝⁿ` whose coordinate Hessian matrix
`graphHessianMatrix u x` is strictly positive definite at every `x ∈ Ω` is strictly convex on `Ω`
(standard Lean axioms). -/
theorem strictConvexOn_of_posDef_graphHessianMatrix {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ x ∈ Ω, (graphHessianMatrix u x).PosDef) :
    StrictConvexOn ℝ Ω u := by
  refine ⟨hΩ_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hv_ofLp_ne : v.ofLp ≠ 0 := fun h0 ↦ hv_ne (by ext i; exact congrFun h0 i)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let g : ℝ → ℝ := u ∘ γ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := by
    intro t ht
    have hlin : γ t = (1 - t) • x + t • y := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]; abel
    rw [hlin]
    exact hΩ_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_open : IsOpen (γ ⁻¹' Ω) := hΩ_open.preimage hγ_cont
  have hg_hasDeriv : ∀ t ∈ γ ⁻¹' Ω, HasDerivAt g (fderiv ℝ u (γ t) v) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds ht)
    exact (hu_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
  have hg_deriv_eq : Set.EqOn (deriv g) (fun t ↦ fderiv ℝ u (γ t) v) (γ ⁻¹' Ω) :=
    fun t ht ↦ (hg_hasDeriv t ht).deriv
  have hg_hasDeriv2 : ∀ t ∈ γ ⁻¹' Ω,
      HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) (γ t) v v) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds ht)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) (γ t) :=
      (hu_at.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have hev : HasDerivAt (fun s ↦ fderiv ℝ u (γ s) v) (fderiv ℝ (fderiv ℝ u) (γ t) v v) t := by
      have h1 := hfd_at.hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h1
    exact hev.congr_of_eventuallyEq (hg_deriv_eq.eventuallyEq_of_mem (hγ_open.mem_nhds ht))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_hasDeriv t (hγ_mem t ht)).continuousAt.continuousWithinAt
  have hg_sconv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    have hmem : γ t ∈ Ω := hγ_mem t ht
    change 0 < deriv (deriv g) t
    rw [(hg_hasDeriv2 t hmem).deriv, fderiv_fderiv_eq_quad_graphHessianMatrix]
    exact (hH (γ t) hmem).dotProduct_mulVec_pos hv_ofLp_ne
  have hcomb := hg_sconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have harg : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have hpt : γ b = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [γ, v, smul_sub, sub_smul, one_smul]
    abel
  have hg0 : g 0 = u x := by simp [g, γ]
  have hg1 : g 1 = u y := by simp [g, γ, v]
  rw [harg, hg0, hg1] at hcomb
  simpa [g, hpt, smul_eq_mul] using hcomb

/-- Every rigid radial 2D bowl graph is convex on `ℝ²`. -/
theorem convexOn_of_isRigidRadialBowlGraph2D {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsRigidRadialBowlGraph2D u) : ConvexOn ℝ Set.univ u := by
  rcases hu with ⟨x₀, c, hEq⟩
  have hbowl : ConvexOn ℝ Set.univ PaperLib.GeometricFlow.radialBowlGraph :=
    PaperLib.GeometricFlow.strictConvexOn_radialBowlGraph.convexOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [hEq, hEq, hEq]
  have harg : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀
        = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by simp only [add_smul, smul_sub]; abel
  have hc := hbowl.2 (Set.mem_univ (x - x₀)) (Set.mem_univ (y - x₀)) ha hb hab
  rw [harg]
  simp only [smul_eq_mul] at hc ⊢
  have hc1 : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- For every `θ ∈ (-π/2, π/2)`, the 2D vertical tilted grim reaper function is convex on its open
slab domain `tiltedGrimReaperSlab 0 θ`. -/
theorem convexOn_tiltedGrimReaperFun {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ConvexOn ℝ (_root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ)
      (_root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ) := by
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  let R : ℝ := Real.pi / (2 * Real.cos θ)
  have hR_pos : 0 < R := div_pos Real.pi_pos (by positivity)
  have hslab_conv : Convex ℝ (_root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ) := by
    intro x hx y hy a b ha hb hab
    rw [_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff] at hx hy ⊢
    change |a * x 0 + b * y 0| < R
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * R + b * R := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · nlinarith
      _ = R := by nlinarith
  let φ : ℝ → ℝ := fun s ↦ -Real.log (Real.cos (s * Real.cos θ)) / (Real.cos θ) ^ 2
  have hφ_d1 : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt φ (Real.tan (s * Real.cos θ) / Real.cos θ) s := by
    intro s hs
    have habs : |s * Real.cos θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hcosθ]
      have h1 : |s| < R := abs_lt.mpr hs
      have h2 := mul_lt_mul_of_pos_right h1 hcosθ
      have h3 : R * Real.cos θ = Real.pi / 2 := by dsimp [R]; field_simp [hcosθ.ne']
      linarith
    have hcos_s : 0 < Real.cos (s * Real.cos θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
    have h1 : HasDerivAt (fun r ↦ r * Real.cos θ) (Real.cos θ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
    have hcos_d : HasDerivAt (fun r ↦ Real.cos (r * Real.cos θ))
        (-Real.sin (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (s * Real.cos θ)).comp s h1
    have h2 : HasDerivAt (fun r ↦ -Real.log (Real.cos (r * Real.cos θ)) / (Real.cos θ) ^ 2)
        (-(-(Real.sin (s * Real.cos θ)) * Real.cos θ / Real.cos (s * Real.cos θ)) /
          (Real.cos θ) ^ 2) s :=
      ((hcos_d.log hcos_s.ne').neg).div_const ((Real.cos θ) ^ 2)
    have hval : -(-(Real.sin (s * Real.cos θ)) * Real.cos θ / Real.cos (s * Real.cos θ)) /
        (Real.cos θ) ^ 2 = Real.tan (s * Real.cos θ) / Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcosθ.ne', hcos_s.ne']
    rw [hval] at h2
    exact h2
  have hφ_d2 : ∀ s ∈ Set.Ioo (-R) R,
      HasDerivAt (deriv φ) (1 / (Real.cos (s * Real.cos θ)) ^ 2) s := by
    intro s hs
    have habs : |s * Real.cos θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hcosθ]
      have h1 : |s| < R := abs_lt.mpr hs
      have h2 := mul_lt_mul_of_pos_right h1 hcosθ
      have h3 : R * Real.cos θ = Real.pi / 2 := by dsimp [R]; field_simp [hcosθ.ne']
      linarith
    have hcos_s : 0 < Real.cos (s * Real.cos θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
    have h1 : HasDerivAt (fun r ↦ r * Real.cos θ) (Real.cos θ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
    have hsin_d : HasDerivAt (fun r ↦ Real.sin (r * Real.cos θ))
        (Real.cos (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (s * Real.cos θ)).comp s h1
    have hcos_d : HasDerivAt (fun r ↦ Real.cos (r * Real.cos θ))
        (-Real.sin (s * Real.cos θ) * Real.cos θ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (s * Real.cos θ)).comp s h1
    have htan : HasDerivAt (fun r ↦ Real.tan (r * Real.cos θ))
        (Real.cos θ / (Real.cos (s * Real.cos θ)) ^ 2) s := by
      have heq : (fun r ↦ Real.tan (r * Real.cos θ)) =
          fun r ↦ Real.sin (r * Real.cos θ) / Real.cos (r * Real.cos θ) :=
        funext fun r ↦ Real.tan_eq_sin_div_cos _
      rw [heq]
      have hdiv := hsin_d.div hcos_d hcos_s.ne'
      have hval : (Real.cos (s * Real.cos θ) * Real.cos θ * Real.cos (s * Real.cos θ) -
          Real.sin (s * Real.cos θ) * (-Real.sin (s * Real.cos θ) * Real.cos θ)) /
          Real.cos (s * Real.cos θ) ^ 2 = Real.cos θ / Real.cos (s * Real.cos θ) ^ 2 := by
        have hsc : Real.sin (s * Real.cos θ) ^ 2 + Real.cos (s * Real.cos θ) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        congr 1; nlinarith
      rwa [hval] at hdiv
    have h2 : HasDerivAt (fun r ↦ Real.tan (r * Real.cos θ) / Real.cos θ)
        (1 / (Real.cos (s * Real.cos θ)) ^ 2) s := by
      have h := htan.div_const (Real.cos θ)
      convert h using 1
      field_simp [hcosθ.ne', hcos_s.ne']
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (hφ_d1 r hr).deriv
  have hφ_conv : ConvexOn ℝ (Set.Ioo (-R) R) φ := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo (-R) R)
      (fun s hs ↦ (hφ_d1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hφ_d2 s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    change 0 ≤ deriv (deriv φ) s
    rw [(hφ_d2 s hs).deriv]
    positivity
  refine ⟨hslab_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Ioo (-R) R :=
    abs_lt.mp (_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff.mp hx)
  have hy0 : y 0 ∈ Set.Ioo (-R) R :=
    abs_lt.mp (_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff.mp hy)
  have hcomb := hφ_conv.2 hx0 hy0 ha hb hab
  simp only [_root_.TranslatingSoliton.tiltedGrimReaperFun_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hcomb ⊢
  change φ (a * x 0 + b * y 0) - (a * x 1 + b * y 1) * Real.tan θ ≤
    a * (φ (x 0) - x 1 * Real.tan θ) + b * (φ (y 0) - y 1 * Real.tan θ)
  linarith

/-- Every rigid tilted grim reaper graph is convex on its domain. -/
theorem convexOn_of_isRigidTiltedGrimReaper2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRigidTiltedGrimReaper2D Ω u) :
    ConvexOn ℝ Ω u := by
  rcases hu with ⟨θ, Q, x₀, c, hθ, rfl, hEq⟩
  have hbase := convexOn_tiltedGrimReaperFun hθ
  have hconv_dom : Convex ℝ
      ((fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ) := by
    intro x hx y hy a b ha hb hab
    have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
      calc Q (a • x + b • y) + x₀
          = a • Q x + b • Q y + (a + b) • x₀ := by
            rw [map_add, map_smul, map_smul, hab, one_smul]
        _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
    rw [Set.mem_preimage, harg]
    exact hbase.1 hx hy ha hb hab
  refine ⟨hconv_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈
      (fun x ↦ Q x + x₀) ⁻¹' _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ :=
    hconv_dom hx hy ha hb hab
  rw [hEq _ hmem, hEq _ hx, hEq _ hy]
  have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
    calc Q (a • x + b • y) + x₀
        = a • Q x + b • Q y + (a + b) • x₀ := by
          rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
  have hc := hbase.2 hx hy ha hb hab
  rw [harg]
  simp only [smul_eq_mul] at hc ⊢
  have hc1 : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Every standard 2D Δ-wing is strictly convex on its canonical slab `deltaWingSlab w`
(proved from positive definiteness of its Hessian matrix under standard Lean axioms). -/
theorem strictConvexOn_of_isStandardDeltaWing2D {w : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : IsStandardDeltaWing2D w v) :
    StrictConvexOn ℝ (deltaWingSlab w) v :=
  strictConvexOn_of_posDef_graphHessianMatrix (isOpen_deltaWingSlab w) (convex_deltaWingSlab w)
    ((_root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mp hv.2.1).2.2.2.1.of_le (by simp))
    hv.2.2.2.1

/-- Every standard 2D Δ-wing attains its strict global minimum `0` uniquely at the origin
(proved from double reflection symmetry and strict convexity under standard Lean axioms). -/
theorem pos_of_isStandardDeltaWing2D_ne_zero {w : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : IsStandardDeltaWing2D w v) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ deltaWingSlab w) (hx0 : x ≠ 0) : 0 < v x := by
  have hsc := strictConvexOn_of_isStandardDeltaWing2D hv
  let rx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x 0, x 1]
  have hrx_mem : rx ∈ deltaWingSlab w := by
    rw [mem_deltaWingSlab_iff] at hx ⊢
    simp only [rx, Matrix.cons_val_zero]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg_eq : WithLp.toLp 2 ![rx 0, -rx 1] = -x := by
    ext i; fin_cases i <;> simp [rx]
  have hneg_mem : -x ∈ deltaWingSlab w := by
    rw [mem_deltaWingSlab_iff] at hx ⊢
    simp only [PiLp.neg_apply]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hv_neg : v (-x) = v x := by
    rw [← hneg_eq, (hv.2.2.2.2.2 rx hrx_mem).2, (hv.2.2.2.2.2 x hx).1]
  have hne : x ≠ -x := by
    intro h
    apply hx0
    have h2 : (2 : ℝ) • x = 0 := by
      calc (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = x + -x := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel x
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcomb := hsc.2 hx hneg_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hmid, hv.2.2.2.2.1, hv_neg] at hcomb
  simp only [smul_eq_mul] at hcomb
  linarith

/-- Every Δ-wing graph is strictly convex on its domain. -/
theorem strictConvexOn_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    StrictConvexOn ℝ Ω u := by
  rcases hu with ⟨w, v, Q, x₀, c, hv, _, rfl, hEq⟩
  have hbase := strictConvexOn_of_isStandardDeltaWing2D hv
  have hconv_dom : Convex ℝ ((fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w) := by
    intro x hx y hy a b ha hb hab
    have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
      calc Q (a • x + b • y) + x₀
          = a • Q x + b • Q y + (a + b) • x₀ := by
            rw [map_add, map_smul, map_smul, hab, one_smul]
        _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
    rw [Set.mem_preimage, harg]
    exact hbase.1 hx hy ha hb hab
  refine ⟨hconv_dom, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ (fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w :=
    hconv_dom hx hy ha.le hb.le hab
  rw [hEq _ hmem, hEq _ hx, hEq _ hy]
  have harg : Q (a • x + b • y) + x₀ = a • (Q x + x₀) + b • (Q y + x₀) := by
    calc Q (a • x + b • y) + x₀
        = a • Q x + b • Q y + (a + b) • x₀ := by
          rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (Q x + x₀) + b • (Q y + x₀) := by simp only [add_smul, smul_add]; abel
  have hne : Q x + x₀ ≠ Q y + x₀ := fun h ↦ hxy (Q.injective (add_right_cancel h))
  have hc := hbase.2 hx hy hne ha hb hab
  rw [harg]
  simp only [smul_eq_mul] at hc ⊢
  have hc1 : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Every Δ-wing graph is convex on its domain. -/
theorem convexOn_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    ConvexOn ℝ Ω u :=
  (strictConvexOn_of_isDeltaWingGraph2D hu).convexOn

/-- The domain of every rigid tilted grim reaper graph is an open 2D slab. -/
theorem exists_slab_of_isRigidTiltedGrimReaper2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRigidTiltedGrimReaper2D Ω u) :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rcases hu with ⟨θ, Q, x₀, _, hθ, rfl, _⟩
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  let R : ℝ := Real.pi / (2 * Real.cos θ)
  have hR_pos : 0 < R := div_pos Real.pi_pos (by positivity)
  let e : EuclideanSpace ℝ (Fin 2) := Q.symm (EuclideanSpace.single 0 (1 : ℝ))
  refine ⟨e, -R - x₀ 0, R - x₀ 0, ?_, by linarith, ?_⟩
  · simp [e]
  · ext x
    simp only [Set.mem_preimage, _root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff,
      Set.mem_ofPred_eq, PiLp.add_apply]
    have hinner : ⟪x, e⟫_ℝ = (Q x) 0 := by
      have h1 : ⟪x, e⟫_ℝ = ⟪Q x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
        simpa [e] using (Q.inner_map_map x e).symm
      rw [h1, EuclideanSpace.inner_single_right]
      simp
    rw [hinner, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The domain of every Δ-wing graph is an open 2D slab of width strictly greater than `π`. -/
theorem exists_slab_width_gt_pi_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ Real.pi < b - a ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rcases hu with ⟨w, v, Q, x₀, _, hv, _, rfl, _⟩
  let e : EuclideanSpace ℝ (Fin 2) := Q.symm (EuclideanSpace.single 0 (1 : ℝ))
  refine ⟨e, -w / 2 - x₀ 0, w / 2 - x₀ 0, ?_, by linarith [hv.1], ?_⟩
  · simp [e]
  · ext x
    simp only [Set.mem_preimage, mem_deltaWingSlab_iff, Set.mem_ofPred_eq, PiLp.add_apply]
    have hinner : ⟪x, e⟫_ℝ = (Q x) 0 := by
      have h1 : ⟪x, e⟫_ℝ = ⟪Q x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
        simpa [e] using (Q.inner_map_map x e).symm
      rw [h1, EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The domain of every Δ-wing graph is an open 2D slab. -/
theorem exists_slab_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rcases exists_slab_width_gt_pi_of_isDeltaWingGraph2D hu with ⟨e, a, b, he, hwidth, hΩ⟩
  exact ⟨e, a, b, he, by linarith [Real.pi_pos], hΩ⟩

private lemma graphMeanCurvature_eq_trace_sub_grad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    graphMeanCurvature f p = (graphAreaElement f p)⁻¹ *
      ((∑ i : Fin n,
          fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
        fderiv ℝ (fderiv ℝ f) p (∇ f p) (∇ f p) / (1 + ‖∇ f p‖ ^ 2)) := by
  rw [graphMeanCurvature_eq_sum hf]
  congr 1
  have hgrad_decomp : ∇ f p = ∑ i : Fin n, (∇ f p) i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hquad : fderiv ℝ (fderiv ℝ f) p (∇ f p) (∇ f p) =
      ∑ i : Fin n, ∑ j : Fin n, (∇ f p) i * (∇ f p) j *
        fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => arg 1; rw [hgrad_decomp, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; rw [hgrad_decomp]
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hquad, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  have hdiag : fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) *
        fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp [ite_mul]
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [invGraphMetricMatrix_apply]; ring

private lemma sum_bilin_linearIsometryEquiv {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, B (Q (EuclideanSpace.single i 1)) (Q (EuclideanSpace.single i 1))) =
      ∑ a : Fin n, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) := by
  have hQ_decomp (i : Fin n) :
      Q (EuclideanSpace.single i (1 : ℝ)) =
        ∑ a : Fin n, (Q (EuclideanSpace.single i 1)) a • EuclideanSpace.single a (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hstep1 :
      (∑ i : Fin n, B (Q (EuclideanSpace.single i 1)) (Q (EuclideanSpace.single i 1))) =
        ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (Q (EuclideanSpace.single i 1)) a * (Q (EuclideanSpace.single i 1)) b *
            B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 1; rw [hQ_decomp i, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; rw [hQ_decomp i]
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have horth (b : Fin n) :
      (∑ i : Fin n, (Q (EuclideanSpace.single i (1 : ℝ))) a *
          (Q (EuclideanSpace.single i (1 : ℝ))) b) =
        if a = b then (1 : ℝ) else 0 := by
    have hcoord (i c : Fin n) :
        (Q (EuclideanSpace.single i (1 : ℝ))) c = (Q.symm (EuclideanSpace.single c 1)) i := by
      have h1 : (Q (EuclideanSpace.single i (1 : ℝ))) c =
          ⟪Q (EuclideanSpace.single i 1), EuclideanSpace.single c 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : (Q.symm (EuclideanSpace.single c (1 : ℝ))) i =
          ⟪EuclideanSpace.single i 1, Q.symm (EuclideanSpace.single c 1)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_left]; simp
      rw [h1, h2]
      simpa using Q.inner_map_map (EuclideanSpace.single i 1)
        (Q.symm (EuclideanSpace.single c 1))
    have hsum : (∑ i : Fin n, (Q (EuclideanSpace.single i (1 : ℝ))) a *
        (Q (EuclideanSpace.single i (1 : ℝ))) b) =
        ⟪Q.symm (EuclideanSpace.single a 1), Q.symm (EuclideanSpace.single b 1)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord i a, hcoord i b]; simp [mul_comm]
    rw [hsum, Q.symm.inner_map_map, EuclideanSpace.inner_single_right]
    simp [eq_comm]
  have hinner :
      (∑ b : Fin n, ∑ i : Fin n,
          (Q (EuclideanSpace.single i 1)) a * (Q (EuclideanSpace.single i 1)) b *
            B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
        ∑ b : Fin n, (if a = b then (1 : ℝ) else 0) *
          B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, horth b]
  rw [hinner]
  simp [ite_mul]

/-- Every Δ-wing graph `(Ω, u)` is a smooth upward vertical graphical translating soliton (`T = e₃`)
on `Ω` (standard Lean axioms). -/
theorem isGraphicalTranslatorOn_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    _root_.TranslatingSoliton.IsGraphicalTranslatorOn Ω
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u := by
  rcases hu with ⟨w, v, Q, x₀, c, hv, _, rfl, hEq⟩
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ Q x + x₀
  let u' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ v (φ x) + c
  have hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ :=
    Q.toContinuousLinearEquiv.contDiff.add contDiff_const
  have hΩ_open : IsOpen (φ ⁻¹' deltaWingSlab w) :=
    (isOpen_deltaWingSlab w).preimage hφ_cd.continuous
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ deltaWingSlab w := by
    rw [mem_deltaWingSlab_iff, PiLp.zero_apply]
    exact ⟨by linarith [hv.1, Real.pi_pos], by linarith [hv.1, Real.pi_pos]⟩
  have hΩ_ne : (φ ⁻¹' deltaWingSlab w).Nonempty := by
    refine ⟨Q.symm (-x₀), ?_⟩
    simp [φ, h0_mem]
  have hv_tr := _root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mp hv.2.1
  have hv_cd : ContDiffOn ℝ (∞ : ℕ∞ω) v (deltaWingSlab w) := hv_tr.2.2.2.1
  have hu'_cd : ContDiffOn ℝ (∞ : ℕ∞ω) u' (φ ⁻¹' deltaWingSlab w) :=
    (hv_cd.comp hφ_cd.contDiffOn fun _ hx ↦ hx).add contDiffOn_const
  have hu_cd : ContDiffOn ℝ (∞ : ℕ∞ω) u (φ ⁻¹' deltaWingSlab w) :=
    hu'_cd.congr hEq
  refine _root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mpr
    ⟨hΩ_ne, hΩ_open, by simp, hu_cd, fun x hx ↦ ?_⟩
  have hev : u =ᶠ[𝓝 x] u' :=
    Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) hEq
  let QL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hφ_hasFD (z : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt φ QL z := by
    simpa [φ, QL] using QL.hasFDerivAt.add_const x₀
  have hu'_fderiv : ∀ z ∈ φ ⁻¹' deltaWingSlab w,
      fderiv ℝ u' z = (fderiv ℝ v (φ z)).comp QL := by
    intro z hz
    have hv_diff : DifferentiableAt ℝ v (φ z) :=
      (hv_cd.contDiffAt ((isOpen_deltaWingSlab w).mem_nhds hz)).differentiableAt (by simp)
    exact ((hv_diff.hasFDerivAt.comp z (hφ_hasFD z)).add_const c).fderiv
  have hfd_u : fderiv ℝ u x = (fderiv ℝ v (φ x)).comp QL := by
    rw [hev.fderiv_eq, hu'_fderiv x hx]
  have hgrad_u : ∇ u x = Q.symm (∇ v (φ x)) := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_gradient_left, hfd_u, ContinuousLinearMap.comp_apply]
    change fderiv ℝ v (φ x) (Q z) = ⟪Q.symm (∇ v (φ x)), z⟫_ℝ
    rw [← inner_gradient_left]
    simpa using Q.inner_map_map (Q.symm (∇ v (φ x))) z
  have hnorm_grad : ‖∇ u x‖ = ‖∇ v (φ x)‖ := by rw [hgrad_u, Q.symm.norm_map]
  have harea : graphAreaElement u x = graphAreaElement v (φ x) := by
    simp [graphAreaElement_apply, hnorm_grad]
  have hu_c2 : ContDiffAt ℝ 2 u x := (hu_cd.contDiffAt (hΩ_open.mem_nhds hx)).of_le (by simp)
  have hv_c2 : ContDiffAt ℝ 2 v (φ x) :=
    (hv_cd.contDiffAt ((isOpen_deltaWingSlab w).mem_nhds hx)).of_le (by simp)
  have hfd2_u : ∀ a b : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ v) (φ x) (Q a) (Q b) := by
    let Ψ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ).flip QL
    have hfd_ev : fderiv ℝ u =ᶠ[𝓝 x] fun z ↦ Ψ (fderiv ℝ v (φ z)) := by
      filter_upwards [hΩ_open.mem_nhds hx, hev.fderiv (𝕜 := ℝ)] with z hz hfz
      rw [hfz, hu'_fderiv z hz]
      rfl
    have hv_fd_diff : DifferentiableAt ℝ (fderiv ℝ v) (φ x) :=
      (hv_c2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have hcomp_fd : HasFDerivAt (fun z ↦ Ψ (fderiv ℝ v (φ z)))
        (Ψ.comp ((fderiv ℝ (fderiv ℝ v) (φ x)).comp QL)) x :=
      Ψ.hasFDerivAt.comp x (hv_fd_diff.hasFDerivAt.comp x (hφ_hasFD x))
    intro a b
    rw [hfd_ev.fderiv_eq, hcomp_fd.fderiv]
    rfl
  have hH_eq : graphMeanCurvature u x = graphMeanCurvature v (φ x) := by
    rw [graphMeanCurvature_eq_trace_sub_grad hu_c2, graphMeanCurvature_eq_trace_sub_grad hv_c2,
      harea, hnorm_grad]
    congr 1
    have htr : (∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        ∑ i : Fin 2, fderiv ℝ (fderiv ℝ v) (φ x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      simp_rw [hfd2_u]
      exact sum_bilin_linearIsometryEquiv (fderiv ℝ (fderiv ℝ v) (φ x)) Q
    have hqg : fderiv ℝ (fderiv ℝ u) x (∇ u x) (∇ u x) =
        fderiv ℝ (fderiv ℝ v) (φ x) (∇ v (φ x)) (∇ v (φ x)) := by
      rw [hfd2_u, hgrad_u, LinearIsometryEquiv.apply_symm_apply]
    rw [htr, hqg]
  have hN_eq : ⟪graphUpwardNormal u x, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ =
      ⟪graphUpwardNormal v (φ x), EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      one_mul, one_mul, graphUpwardNormal_last, graphUpwardNormal_last, harea]
  rw [hH_eq, hN_eq]
  exact hv_tr.2.2.2.2 (φ x) hx

/-- Every Δ-wing graph `(Ω, u)` has a closed graph `graphImmersion u '' Ω` in `ℝ³`
(standard Lean axioms). -/
theorem isClosed_image_of_isDeltaWingGraph2D {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDeltaWingGraph2D Ω u) :
    IsClosed (graphImmersion u '' Ω) := by
  rcases hu with ⟨w, v, Q, x₀, c, hv, _, rfl, hEq⟩
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (Q (_root_.TranslatingSoliton.horizontalProj p) + x₀).ofLp (p (Fin.last 2) - c))
  have hΦ_cont : Continuous Φ := by
    have hfun : Φ = fun p ↦
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
          (Fin.snoc (α := fun _ ↦ ℝ)
            (Q (_root_.TranslatingSoliton.horizontalProj p) + x₀).ofLp
            (p (Fin.last 2) - c)) := by
      ext p k; rfl
    rw [hfun]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
    refine continuous_pi fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hlast : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          Fin.snoc (α := fun _ ↦ ℝ)
            (Q (_root_.TranslatingSoliton.horizontalProj p) + x₀).ofLp
            (p (Fin.last 2) - c) (Fin.last 2)) =
          fun p ↦ p (Fin.last 2) - c :=
        funext fun p ↦ Fin.snoc_last (α := fun _ ↦ ℝ) _ _
      rw [hlast]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)).continuous.sub continuous_const
    · have hcs : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          Fin.snoc (α := fun _ ↦ ℝ)
            (Q (_root_.TranslatingSoliton.horizontalProj p) + x₀).ofLp
            (p (Fin.last 2) - c) i.castSucc) =
          fun p ↦ (Q (_root_.TranslatingSoliton.horizontalProj p) + x₀) i :=
        funext fun p ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i
      rw [hcs]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((Q.continuous.comp _root_.TranslatingSoliton.horizontalProj.continuous).add
          continuous_const)
  have himg : graphImmersion u '' ((fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w) =
      Φ ⁻¹' (graphImmersion v '' deltaWingSlab w) := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Q x + x₀, hx, ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · change (graphImmersion v (Q x + x₀)) (Fin.last 2) =
          Fin.snoc (α := fun _ ↦ ℝ)
            (Q (_root_.TranslatingSoliton.horizontalProj (graphImmersion u x)) + x₀).ofLp
            ((graphImmersion u x) (Fin.last 2) - c) (Fin.last 2)
        rw [Fin.snoc_last (α := fun _ ↦ ℝ), graphImmersion_last, graphImmersion_last, hEq x hx]
        ring
      · simp [Φ, Fin.snoc_castSucc]
    · rintro ⟨y, hy, hΦp⟩
      let x : EuclideanSpace ℝ (Fin 2) := Q.symm (y - x₀)
      have hQx : Q x + x₀ = y := by simp [x]
      have hx : x ∈ (fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w := by
        simpa [Set.mem_preimage, hQx] using hy
      refine ⟨x, hx, ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2)) hΦp
        simp only [Φ, graphImmersion_last, Fin.snoc_last] at hlast
        rw [graphImmersion_last, hEq x hx, hQx]
        linarith
      · have hhoriz : Q (_root_.TranslatingSoliton.horizontalProj p) + x₀ = y := by
          ext j
          have hj := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j.castSucc) hΦp
          simpa [Φ, graphImmersion_castSucc, Fin.snoc_castSucc] using hj.symm
        have hp_horiz : _root_.TranslatingSoliton.horizontalProj p = x :=
          Q.injective (add_right_cancel (hhoriz.trans hQx.symm))
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hp_horiz
        simpa [graphImmersion_castSucc] using hi.symm
  rw [himg]
  exact hv.2.2.1.preimage hΦ_cont

/-- Every Δ-wing graph `(Ω, u)` is intrinsically complete with respect to its induced Riemannian
metric (standard Lean axioms). -/
theorem isIntrinsicCompleteGraphOn_of_isDeltaWingGraph2D
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsDeltaWingGraph2D Ω.1 u) :
    _root_.TranslatingSoliton.IsIntrinsicCompleteGraphOn Ω u
      (_root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mp
        (isGraphicalTranslatorOn_of_isDeltaWingGraph2D hu)).2.2.2.1 :=
  _root_.TranslatingSoliton.isIntrinsicCompleteGraphOn_of_isClosed_image _
    (isClosed_image_of_isDeltaWingGraph2D hu)

private lemma slab_width_unique {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hab₁ : a₁ < b₁)
    (hEq : {x : EuclideanSpace ℝ (Fin 2) | a₁ < ⟪x, e₁⟫_ℝ ∧ ⟪x, e₁⟫_ℝ < b₁} =
      {x : EuclideanSpace ℝ (Fin 2) | a₂ < ⟪x, e₂⟫_ℝ ∧ ⟪x, e₂⟫_ℝ < b₂}) :
    b₁ - a₁ = b₂ - a₂ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e₁ 1, e₁ 0]
  have hv_orth : ⟪v, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let p₀ : EuclideanSpace ℝ (Fin 2) := ((a₁ + b₁) / 2) • e₁
  have hp₀ : p₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | a₁ < ⟪x, e₁⟫_ℝ ∧ ⟪x, e₁⟫_ℝ < b₁} := by
    change a₁ < ⟪((a₁ + b₁) / 2) • e₁, e₁⟫_ℝ ∧ ⟪((a₁ + b₁) / 2) • e₁, e₁⟫_ℝ < b₁
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
    exact ⟨by linarith, by linarith⟩
  have hve₂ : ⟪v, e₂⟫_ℝ = 0 := by
    by_contra hne
    let t : ℝ := (b₂ - ⟪p₀, e₂⟫_ℝ) / ⟪v, e₂⟫_ℝ
    have hmem₁ : p₀ + t • v ∈
        {x : EuclideanSpace ℝ (Fin 2) | a₁ < ⟪x, e₁⟫_ℝ ∧ ⟪x, e₁⟫_ℝ < b₁} := by
      change a₁ < ⟪p₀ + t • v, e₁⟫_ℝ ∧ ⟪p₀ + t • v, e₁⟫_ℝ < b₁
      rw [inner_add_left, real_inner_smul_left (x := v) (y := e₁) t, hv_orth, mul_zero, add_zero]
      exact hp₀
    rw [hEq] at hmem₁
    have hlt : ⟪p₀ + t • v, e₂⟫_ℝ < b₂ := hmem₁.2
    rw [inner_add_left, real_inner_smul_left (x := v) (y := e₂) t] at hlt
    have ht : t * ⟪v, e₂⟫_ℝ = b₂ - ⟪p₀, e₂⟫_ℝ := div_mul_cancel₀ _ hne
    linarith
  have hpar : |⟪e₁, e₂⟫_ℝ| = 1 := by
    have hve₂' : -e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hve₂
      simp only [v, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hve₂
      linarith
    have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) he₁
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      exact h
    have hsq2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) he₂
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      exact h
    have hinner : ⟪e₁, e₂⟫_ℝ = e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial]; ring
    have hsq_inner : ⟪e₁, e₂⟫_ℝ ^ 2 = 1 := by
      rw [hinner]
      nlinarith
    have habs_sq : |⟪e₁, e₂⟫_ℝ| ^ 2 = 1 := by rw [sq_abs, hsq_inner]
    nlinarith [abs_nonneg ⟪e₁, e₂⟫_ℝ]
  have hIoo_eq (s : ℝ) (hs : ⟪e₁, e₂⟫_ℝ = s) :
      Set.Ioo a₁ b₁ = {t : ℝ | a₂ < t * s ∧ t * s < b₂} := by
    ext t
    have hiff : (t • e₁) ∈ {x : EuclideanSpace ℝ (Fin 2) | a₁ < ⟪x, e₁⟫_ℝ ∧ ⟪x, e₁⟫_ℝ < b₁} ↔
        (t • e₁) ∈ {x : EuclideanSpace ℝ (Fin 2) | a₂ < ⟪x, e₂⟫_ℝ ∧ ⟪x, e₂⟫_ℝ < b₂} := by
      rw [hEq]
    simp only [Set.mem_Ioo, Set.mem_ofPred_eq] at hiff ⊢
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      real_inner_smul_left, hs] at hiff
    exact hiff
  have hIoo_endpoints : ∀ {c d : ℝ}, Set.Ioo a₁ b₁ = Set.Ioo c d → a₁ = c ∧ b₁ = d := by
    intro c d hI
    have hmid : (a₁ + b₁) / 2 ∈ Set.Ioo c d := by
      rw [← hI]; exact ⟨by linarith, by linarith⟩
    constructor
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc : c ∈ Set.Ioo a₁ b₁ := ⟨hlt, by linarith [hmid.1]⟩
        rw [hI] at hc; exact lt_irrefl c hc.1
      · have ha : a₁ ∈ Set.Ioo c d := ⟨hgt, by linarith [hmid.2]⟩
        rw [← hI] at ha; exact lt_irrefl a₁ ha.1
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hb : b₁ ∈ Set.Ioo c d := ⟨by linarith [hmid.1], hlt⟩
        rw [← hI] at hb; exact lt_irrefl b₁ hb.2
      · have hd : d ∈ Set.Ioo a₁ b₁ := ⟨by linarith [hmid.2], hgt⟩
        rw [hI] at hd; exact lt_irrefl d hd.2
  rcases abs_eq (zero_le_one' ℝ) |>.mp hpar with h1 | hm1
  · have hIoo : Set.Ioo a₁ b₁ = Set.Ioo a₂ b₂ := by
      rw [hIoo_eq 1 h1]
      ext t; simp [Set.mem_Ioo]
    have hpair := hIoo_endpoints hIoo
    linarith [hpair.1, hpair.2]
  · have hIoo : Set.Ioo a₁ b₁ = Set.Ioo (-b₂) (-a₂) := by
      rw [hIoo_eq (-1) hm1]
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, mul_neg_one]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hpair := hIoo_endpoints hIoo
    linarith [hpair.1, hpair.2]

/-- **Rigid-motion uniqueness of Δ-wings over a common slab** (standard Lean axioms): any two
Δ-wing graphs `(Ω, u₁)` and `(Ω, u₂)` over the same open slab `Ω` differ only by a horizontal rigid
motion preserving `Ω` and a vertical translation. -/
theorem eq_rigid_of_isDeltaWingGraph2D_same_slab {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsDeltaWingGraph2D Ω u₁) (hu₂ : IsDeltaWingGraph2D Ω u₂) :
    ∃ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
      (∀ x ∈ Ω, R x + y₀ ∈ Ω) ∧ ∀ x ∈ Ω, u₂ x = u₁ (R x + y₀) + d := by
  rcases hu₁ with ⟨w₁, v₁, Q₁, x₁, c₁, hv₁, huniq₁, hΩ₁, hEq₁⟩
  rcases hu₂ with ⟨w₂, v₂, Q₂, x₂, c₂, hv₂, _, hΩ₂, hEq₂⟩
  have hslab (w : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) :
      (fun x ↦ Q x + x₀) ⁻¹' deltaWingSlab w =
        {x | -w / 2 - x₀ 0 < ⟪x, Q.symm (EuclideanSpace.single 0 1)⟫_ℝ ∧
          ⟪x, Q.symm (EuclideanSpace.single 0 1)⟫_ℝ < w / 2 - x₀ 0} := by
    ext x
    simp only [Set.mem_preimage, mem_deltaWingSlab_iff, Set.mem_ofPred_eq, PiLp.add_apply]
    have hinner : ⟪x, Q.symm (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ = (Q x) 0 := by
      have h1 := (Q.inner_map_map x (Q.symm (EuclideanSpace.single 0 (1 : ℝ)))).symm
      rw [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_right] at h1
      simpa using h1
    rw [hinner]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hw_eq : w₁ = w₂ := by
    have hEq_slab := (hslab w₁ Q₁ x₁).symm.trans (hΩ₁.symm.trans (hΩ₂.trans (hslab w₂ Q₂ x₂)))
    have hw := slab_width_unique (by simp) (by simp)
      (by linarith [hv₁.1, Real.pi_pos]) hEq_slab
    linarith
  subst hw_eq
  have hv_eq : Set.EqOn v₂ v₁ (deltaWingSlab w₁) := huniq₁ v₂ hv₂
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Q₂.trans Q₁.symm
  let y₀ : EuclideanSpace ℝ (Fin 2) := Q₁.symm (x₂ - x₁)
  refine ⟨R, y₀, c₂ - c₁, ?_, ?_⟩
  · intro x hx
    have hQ : Q₁ (R x + y₀) + x₁ = Q₂ x + x₂ := by
      simp only [R, y₀, map_add, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      abel
    rw [hΩ₁, Set.mem_preimage, hQ]
    rw [hΩ₂, Set.mem_preimage] at hx
    exact hx
  · intro x hx
    have hQ : Q₁ (R x + y₀) + x₁ = Q₂ x + x₂ := by
      simp only [R, y₀, map_add, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      abel
    have hmem₂ : Q₂ x + x₂ ∈ deltaWingSlab w₁ := by
      rw [hΩ₂, Set.mem_preimage] at hx; exact hx
    have hmem₁ : R x + y₀ ∈ Ω := by
      rw [hΩ₁, Set.mem_preimage, hQ]; exact hmem₂
    rw [hEq₂ x hx, hEq₁ (R x + y₀) hmem₁, hQ, hv_eq hmem₂]
    ring

/-! ### 3. Published Classification Theorem (Hoffman–Ilmanen–Martín–White 2019, Theorem 1.1) -/

/-- **Complete Classification of Two-Dimensional Vertical Graphical Translating Solitons**
(Hoffman, Ilmanen, Martín, and White 2019, *Graphical translators for mean curvature flow*,
*Calc. Var. Partial Differential Equations* **58**(4), Paper No. 117, 29 pp., Theorem 1.1,
DOI: `10.1007/s00526-019-1560-x`, MR3985051, Zbl 1425.53081):
every intrinsically complete smooth vertical graphical translating soliton `u` over a nonempty open
connected domain `Ω ⊆ ℝ²` moving upward with velocity `e₃` belongs to one of three canonical
families:
1. the entire rotationally symmetric 2D bowl soliton (`Ω = ℝ²`, up to translation);
2. a tilted grim reaper cylinder (over an open slab of width `π / cos θ ≥ π`, up to horizontal
   rigid motion and vertical translation); or
3. a Δ-wing (obtained by horizontal rigid motion and vertical translation from the unique doubly
   reflection-symmetric, strictly convex, smooth, closed/complete vertical graphical translator on
   the canonical slab `(-w / 2, w / 2) × ℝ` of width `w > π`). -/
megatheorem hoffman_ilmanen_martin_white_complete_vertical_translator_2d
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.1.Nonempty) (hΩ_conn : IsConnected Ω.1)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : _root_.TranslatingSoliton.IsGraphicalTranslatorOn Ω.1
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u)
    (hcomp : _root_.TranslatingSoliton.IsIntrinsicCompleteGraphOn Ω u
      (_root_.TranslatingSoliton.isGraphicalTranslatorOn_iff.mp hu).2.2.2.1) :
    (Ω.1 = Set.univ ∧ IsRigidRadialBowlGraph2D u) ∨
      IsRigidTiltedGrimReaper2D Ω.1 u ∨
      IsDeltaWingGraph2D Ω.1 u

/-! ### 4. Base-case witnesses, disjointness, and hypothesis-sharpness counterexamples -/

/-- Base-case witness (standard Lean axioms): the canonical 2D radial bowl soliton realizes the
first alternative of `hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem isRigidRadialBowlGraph2D_radialBowlGraph :
    IsRigidRadialBowlGraph2D PaperLib.GeometricFlow.radialBowlGraph :=
  ⟨0, 0, fun x ↦ by simp⟩

/-- Base-case witness (standard Lean axioms): the 2D grim reaper cylinder realizes the second
alternative of `hoffman_ilmanen_martin_white_complete_vertical_translator_2d` at `θ = 0`. -/
theorem isRigidTiltedGrimReaper2D_grimReaperFun :
    IsRigidTiltedGrimReaper2D (_root_.TranslatingSoliton.grimReaperSlab 1)
      (_root_.TranslatingSoliton.grimReaperFun (n := 1)) := by
  refine ⟨0, LinearIsometryEquiv.refl ℝ _, 0, 0,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · ext x
    simp [_root_.TranslatingSoliton.mem_grimReaperSlab_iff,
      _root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff, abs_lt, neg_div]
  · intro x _
    simp [_root_.TranslatingSoliton.grimReaperFun_apply,
      _root_.TranslatingSoliton.tiltedGrimReaperFun_apply]

/-- Family disjointness (standard Lean axioms): no tilted grim reaper cylinder is a Δ-wing graph
(even over slabs of width `π / cos θ > π`), because every tilted grim reaper is affine along the
slab axis and hence not strictly convex. -/
theorem not_isDeltaWingGraph2D_tiltedGrimReaperFun {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ¬ IsDeltaWingGraph2D (_root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ)
      (_root_.TranslatingSoliton.tiltedGrimReaperFun (n := 0) θ) := by
  intro hdw
  have hsc := strictConvexOn_of_isDeltaWingGraph2D hdw
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hR_pos : 0 < Real.pi / (2 * Real.cos θ) := div_pos Real.pi_pos (by positivity)
  let p : EuclideanSpace ℝ (Fin 2) := 0
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp : p ∈ _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ := by
    rw [_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff]
    simpa [p] using hR_pos
  have hq : q ∈ _root_.TranslatingSoliton.tiltedGrimReaperSlab 0 θ := by
    rw [_root_.TranslatingSoliton.mem_tiltedGrimReaperSlab_iff]
    simpa [q] using hR_pos
  have hpq : p ≠ q := by
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [p, q] at h1
  have hlt := hsc.2 hp hq hpq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [_root_.TranslatingSoliton.tiltedGrimReaperFun_apply, p, q, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add] at hlt
  norm_num at hlt

/-- Non-translator rejection witness (standard Lean axioms): `u(x) = ‖x‖²` is smooth and strictly
convex on the open slab `deltaWingSlab 4` of width `4 > π`, yet is not a Δ-wing graph because its
graph over `deltaWingSlab 4` is not closed in `ℝ³` (and does not solve the translator PDE). -/
theorem not_isDeltaWingGraph2D_norm_sq :
    ¬ IsDeltaWingGraph2D (deltaWingSlab 4) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  intro hdw
  have hclosed := isClosed_image_of_isDeltaWingGraph2D hdw
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ EuclideanSpace.single (0 : Fin 2) (2 - 1 / ((k : ℝ) + 1))
  let limX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  have hseq_mem : ∀ k : ℕ,
      graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (seq k) ∈
        graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' deltaWingSlab 4 := by
    intro k
    refine ⟨seq k, ?_, rfl⟩
    rw [mem_deltaWingSlab_iff]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 1) := div_pos one_pos hk
    have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk]; linarith
    have hseq0 : seq k 0 = 2 - 1 / ((k : ℝ) + 1) := by simp [seq]
    rw [hseq0]
    exact ⟨by linarith, by linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 limX) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    have hsmul : Continuous (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
      continuous_id.smul continuous_const
    have h2 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) - 1 / ((k : ℝ) + 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop
        (𝓝 ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
      (hsmul.tendsto 2).comp h1
    have hlim_eq : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = limX := by
      ext i; fin_cases i <;> simp [limX]
    rw [hlim_eq] at h2
    exact h2.congr fun k ↦ by ext i; fin_cases i <;> simp [seq]
  have hgi_cont : Continuous
      (graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)) := by
    have hfun : graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
          (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (‖x‖ ^ 2)) := by
      ext x k; simp [graphImmersion_def]
    rw [hfun]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
    refine continuous_pi fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hlast : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (‖x‖ ^ 2) (Fin.last 2)) = fun x ↦ ‖x‖ ^ 2 :=
        funext fun x ↦ Fin.snoc_last (α := fun _ ↦ ℝ) _ _
      rw [hlast]
      exact continuous_norm.pow 2
    · have hcs : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (‖x‖ ^ 2) i.castSucc) = fun x ↦ x i :=
        funext fun x ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i
      rw [hcs]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hlim_mem : graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) limX ∈
      graphImmersion (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' deltaWingSlab 4 :=
    hclosed.mem_of_tendsto (hgi_cont.tendsto limX |>.comp hseq_tend)
      (Filter.Eventually.of_forall hseq_mem)
  rcases hlim_mem with ⟨y, hy, hyEq⟩
  have hy_eq : y = limX := by
    have h := congrArg _root_.TranslatingSoliton.horizontalProj hyEq
    simpa using h
  rw [hy_eq, mem_deltaWingSlab_iff] at hy
  have hlim0 : limX 0 = 2 := by simp [limX]
  rw [hlim0] at hy
  norm_num at hy

private lemma not_slab_of_ball {r : ℝ} (hr : 0 < r) :
    ¬ ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      ‖e‖ = 1 ∧ a < b ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
  rintro ⟨e, a, b, he, hab, hEq⟩
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(-e 1), e 0]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have he_sq : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at he_sq
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    nlinarith [norm_nonneg v]
  have hv_orth : ⟪v, e⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  rw [hEq] at h0_mem
  simp only [Set.mem_ofPred_eq, inner_zero_left] at h0_mem
  have hv_mem : (r • v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [hEq]
    simp only [Set.mem_ofPred_eq, real_inner_smul_left, hv_orth, mul_zero]
    exact h0_mem
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv_norm,
    mul_one] at hv_mem
  exact lt_irrefl r hv_mem

/-- Sharpness counterexample (standard Lean axioms): restricting the grim reaper cylinder to
`Metric.ball 0 (1 / 2)` yields a nonempty open connected smooth vertical graphical translating
soliton that fails all three HIMW alternatives, showing that intrinsic completeness cannot be
omitted from `hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem exists_incomplete_vertical_translator_not_himw :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      Ω.1.Nonempty ∧ IsConnected Ω.1 ∧
        _root_.TranslatingSoliton.IsGraphicalTranslatorOn Ω.1
          (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u ∧
        ¬ ((Ω.1 = Set.univ ∧ IsRigidRadialBowlGraph2D u) ∨
            IsRigidTiltedGrimReaper2D Ω.1 u ∨
            IsDeltaWingGraph2D Ω.1 u) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), Metric.isOpen_ball⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hne : Ω.1.Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hconn : IsConnected Ω.1 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).isConnected hne
  have hsub : Ω.1 ⊆ _root_.TranslatingSoliton.grimReaperSlab 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hpi : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.two_le_pi]
    rw [_root_.TranslatingSoliton.mem_grimReaperSlab_iff]
    rcases abs_lt.mp (lt_of_le_of_lt hcoord (lt_trans hx hpi)) with ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  have htr := (_root_.TranslatingSoliton.isGraphicalTranslatorOn_grimReaperFun 1).mono
    hsub hne Ω.2
  refine ⟨Ω, _root_.TranslatingSoliton.grimReaperFun (n := 1), hne, hconn, htr, ?_⟩
  rintro (⟨huniv, _⟩ | hgr | hdw)
  · have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Ω.1 := by rw [huniv]; trivial
    rw [Metric.mem_ball, dist_zero_right] at hmem
    simp at hmem
    norm_num at hmem
  · exact not_slab_of_ball hr (exists_slab_of_isRigidTiltedGrimReaper2D hgr)
  · exact not_slab_of_ball hr (exists_slab_of_isDeltaWingGraph2D hdw)

/-- Sharpness counterexample (standard Lean axioms): the zero function `u ≡ 0` on `ℝ²` is an entire
(hence intrinsically complete) graphical translating soliton moving horizontally along `e₁`, yet is
neither a rigid radial bowl graph nor defined over an open slab, showing that the vertical velocity
hypothesis `T = e₃` cannot be omitted from
`hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
theorem exists_nonVertical_entire_translator_not_himw :
    ∃ (T : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      ‖T‖ = 1 ∧ T ≠ EuclideanSpace.single (Fin.last 2) (1 : ℝ) ∧
        _root_.TranslatingSoliton.IsEntireGraphicalTranslator T u ∧
        ¬ (IsRigidRadialBowlGraph2D u ∨
            IsRigidTiltedGrimReaper2D Set.univ u ∨
            IsDeltaWingGraph2D Set.univ u) := by
  let T : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hT_norm : ‖T‖ = 1 := by simp [T]
  have hT_ne : T ≠ EuclideanSpace.single (Fin.last 2) (1 : ℝ) := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) (0 : Fin 3)
    simp [T] at h0
  have hu_tr : _root_.TranslatingSoliton.IsEntireGraphicalTranslator T u := by
    rw [_root_.TranslatingSoliton.isEntireGraphicalTranslator_iff]
    refine ⟨hT_norm, contDiff_const, fun x ↦ ?_⟩
    have hgrad0 : ∇ u x = 0 := by ext i; simp [u]
    have hH0 : graphMeanCurvature u x = 0 := by
      rw [graphMeanCurvature_eq_sum (contDiff_const.contDiffAt)]
      simp
    rw [hH0]
    have hN0 : graphUpwardNormal u x = EuclideanSpace.single (Fin.last 2) (1 : ℝ) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [graphUpwardNormal_last]
        simp [graphAreaElement_apply, hgrad0]
      · rw [graphUpwardNormal_castSucc]
        simp only [hgrad0, PiLp.zero_apply, mul_zero, PiLp.single_apply,
          ite_eq_right (Fin.castSucc_ne_last i)]
    rw [hN0]
    simp [T, EuclideanSpace.inner_single_right]
  refine ⟨T, u, hT_norm, hT_ne, hu_tr, ?_⟩
  rintro (hbowl | hgr | hdw)
  · rcases hbowl with ⟨x₀, c, hEq⟩
    have h0 : (0 : ℝ) = PaperLib.GeometricFlow.radialBowlGraph 0 + c := by
      simpa [u] using hEq x₀
    have hc0 : c = 0 := by
      rw [PaperLib.GeometricFlow.radialBowlGraph_zero, zero_add] at h0; linarith
    let p : EuclideanSpace ℝ (Fin 2) := x₀ + EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
    have hp : (0 : ℝ) = PaperLib.GeometricFlow.radialBowlGraph
        (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) := by
      have h1 := hEq p
      simp only [u, p, add_sub_cancel_left, hc0, add_zero] at h1
      exact h1
    have hquad := PaperLib.GeometricFlow.radialBowlGraph_lower_quad
      (EuclideanSpace.single (0 : Fin 2) (2 : ℝ))
    have hnorm2 : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by simp
    rw [hnorm2, ← hp] at hquad
    norm_num at hquad
  · rcases exists_slab_of_isRigidTiltedGrimReaper2D hgr with ⟨e, a, b, he, _, hEq⟩
    have hmem : (b • e) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := Set.mem_univ _
    rw [hEq] at hmem
    have hinner : ⟪b • e, e⟫_ℝ = b := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith [hmem.2]
  · rcases exists_slab_of_isDeltaWingGraph2D hdw with ⟨e, a, b, he, _, hEq⟩
    have hmem : (b • e) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := Set.mem_univ _
    rw [hEq] at hmem
    have hinner : ⟪b • e, e⟫_ℝ = b := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith [hmem.2]

end PaperLib.TranslatingSoliton
