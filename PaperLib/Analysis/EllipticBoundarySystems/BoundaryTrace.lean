/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import PaperLib.Analysis.EllipticBoundarySystems.DomainTraceBound
import PaperLib.Analysis.EllipticBoundarySystems.DomainTraceLift
import PaperLib.Analysis.EllipticBoundarySystems.HigherOrderLift
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Boundary Traces, Rellich--Kondrachov, and Gagliardo Fractional Trace/Lifting

Canonical Euclidean boundary trace theory, mixed-Dirichlet Hilbert Sobolev spaces,
Rellich--Kondrachov compactness on bounded Lipschitz domains, (under standard Lean axioms) base-case
witnesses and sharpness counterexamples, and the Gagliardo fractional trace, right-inverse lifting,
and trace-dependent higher-order $W^{k+1,2}$ projection theorem built directly over
`TauCeti.W1p.frontierTrace`, `TauCeti.Wkp`, `TauCeti.PDE.euclideanSplitEquiv`,
`TauCeti.PDE.euclideanSurfaceMeasure`, and `MeasureTheory.gagliardoSeminorm`.

## Main declarations

* Under standard Lean axioms, traces & mixed-Dirichlet subspaces:
  `TauCeti.PDE.frontierTraceEuclidL`,
  `TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn`,
  `TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero`,
  `TauCeti.PDE.ker_frontierTraceEuclidL`, `TauCeti.PDE.vecFrontierTraceEuclidL`,
  `TauCeti.PDE.vecFrontierTraceEuclidL_apply`,
  `TauCeti.PDE.mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero`,
  `TauCeti.PDE.partialBoundaryTraceL`, `TauCeti.PDE.vecPartialBoundaryTraceL`,
  `TauCeti.PDE.mixedDirichletSubmodule`, `TauCeti.PDE.MixedDirichletH1Vec`,
  `TauCeti.PDE.isClosed_mixedDirichletSubmodule`,
  `TauCeti.PDE.completeSpace_mixedDirichletSubmodule`,
  `TauCeti.PDE.mixedDirichletSubmodule_pureDirichlet_eq`,
  `TauCeti.PDE.mixedDirichletSubmodule_pureNeumann_eq_top`,
  `TauCeti.PDE.sobolevH10VecInclL_mem_mixedDirichletSubmodule`,
  `TauCeti.PDE.wkpCastLEL_one_eq_firstOrderL`.
* standard Lean axioms Rellich--Kondrachov compactness:
  `TauCeti.PDE.isCompactOperator_wkpCastLEL_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.exists_subseq_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain`.
* Witnesses (under standard Lean axioms) & sharpness counterexamples:
  `TauCeti.PDE.gagliardoSeminorm_congr_ae`,
  `TauCeti.PDE.frontierTraceEuclidL_constW1p_ae`,
  `TauCeti.PDE.gagliardoSeminorm_frontierTraceEuclidL_constW1p`, `TauCeti.PDE.coordW1pBall`,
  `TauCeti.PDE.frontierTraceEuclidL_coord_ball_witness`,
  `TauCeti.PDE.frontierTraceEuclidL_coord_ball_two_witness`,
  `TauCeti.PDE.const_one_not_mem_w1p0Submodule_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.const_one_not_mem_w1p0Submodule_ball`,
  `TauCeti.PDE.not_exists_l2_const_lift_euclideanUpperHalfSpace`.
* Gagliardo fractional trace, lifting, and trace-dependent projection theorems:
  `TauCeti.PDE.gagliardo_lions_magenes_trace_lifting`,
  `TauCeti.PDE.gagliardoSeminorm_frontierTraceEuclidL_le`,
  `TauCeti.PDE.exists_slobodeckij_trace_rightInverse`,
  `TauCeti.PDE.exists_vec_slobodeckij_trace_rightInverse`,
  `TauCeti.PDE.exists_higherOrder_trace_lift_of_eq_trace`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### Private Helpers -/

section Helpers

private def piLpMapCLM {d : ℕ} {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) : PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private def lp2MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α) (Γ : Set α) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict Γ) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))

private theorem coeFn_lp2MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) (f : Lp ℝ 2 μ) : lp2MeasureRestrictL μ Γ f =ᵐ[μ.restrict Γ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ)) f

private theorem norm_lp2MeasureRestrictL_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) (f : Lp ℝ 2 μ) : ‖lp2MeasureRestrictL μ Γ f‖ ≤ ‖f‖ := by
  have hop : ‖lp2MeasureRestrictL μ Γ‖ ≤ 1 := by
    simpa [lp2MeasureRestrictL] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
      (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))
  exact ((lp2MeasureRestrictL μ Γ).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans_eq (one_mul _))

private theorem euclideanSurfaceMeasure_univ_eq_frontier {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanSurfaceMeasure Ω univ = euclideanSurfaceMeasure Ω (frontier Ω) := by
  rw [euclideanSurfaceMeasure_univ, euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet,
    inter_self]

private abbrev splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitOpens_eq_preimage {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem measurePreserving_euclideanSplitEquiv_surface {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨euclideanSplitEquiv hd x, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]; exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹'
      frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change (euclideanSplitEquiv hd) ⁻¹'
        frontier ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

end Helpers

/-! ### Section 1: standard Lean axioms Euclidean Frontier Trace, Partial Trace, and
Mixed-Dirichlet Subspace -/

section FrontierTrace

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Canonical Euclidean boundary trace `W^{1,2}(Ω) →L[ℝ] L²(∂Ω, σ_∂)` on a bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), conjugating `TauCeti.W1p.frontierTrace` by `euclideanSplitEquiv`. -/
def frontierTraceEuclidL :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := 2)
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `u ∈ W^{1,2}(Ω)` agrees a.e. on `Ω`
with `f` continuous on `closure Ω`, then `frontierTraceEuclidL hd hΩ u =ᵐ[σ_∂] f`. -/
theorem frontierTraceEuclidL_ae_eq_of_continuousOn {u : W1p volume Ω 2}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    frontierTraceEuclidL hd hΩ u =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      f := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd Ω
  let u' := W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hd Ω) u
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm
      (closure (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun y hy ↦ by
    change y ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩; change e.symm (euclideanSplitEquiv hd x) ∈ _; rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [(splitOpens_eq_preimage hd Ω).symm] at h1
  have hu' : W1p.value u' =ᵐ[volume.restrict (splitOpens hd Ω : Set _)] fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpens_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
        hLD.choose_spec.1 hLD.choose_spec.2 u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp
    (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
      hLD.choose_spec.1 hLD.choose_spec.2 u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- Kernel characterization: `u ∈ W^{1,2}_0(Ω)` iff `frontierTraceEuclidL hd hΩ u = 0`. -/
theorem mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (u : W1p volume Ω 2) :
    u ∈ w1p0Submodule volume Ω 2 ↔ frontierTraceEuclidL hd hΩ u = 0 := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)
  have hdef : frontierTraceEuclidL hd hΩ u =
      backLI (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
        hLD.choose_spec.1 hLD.choose_spec.2
        (W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hd Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpens hd Ω) (p := 2) (by simp)
    hLD.choose_spec.1 hLD.choose_spec.2 e (splitOpens_eq_preimage hd Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- The kernel of `frontierTraceEuclidL` is `W^{1,2}_0(Ω)`. -/
theorem ker_frontierTraceEuclidL :
    LinearMap.ker (frontierTraceEuclidL hd hΩ).toLinearMap =
      (w1p0Submodule volume Ω 2).toSubmodule := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ]

/-- Componentwise vector-valued Euclidean boundary trace `H¹(Ω; ℝ^d) →L[ℝ] L²(∂Ω, σ_∂)^d`. -/
def vecFrontierTraceEuclidL :
    SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  piLpMapCLM (frontierTraceEuclidL hd hΩ)

@[simp] theorem vecFrontierTraceEuclidL_apply (u : SobolevH1Vec Ω) (i : Fin d) :
    vecFrontierTraceEuclidL hd hΩ u i = frontierTraceEuclidL hd hΩ (u i) := by rfl

/-- A field `u ∈ H¹(Ω; ℝ^d)` lies in the range of `sobolevH10VecInclL` iff its trace vanishes. -/
theorem mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero (u : SobolevH1Vec Ω) :
    u ∈ LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap ↔
      vecFrontierTraceEuclidL hd hΩ u = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    refine PiLp.ext fun i ↦ ?_
    simp only [vecFrontierTraceEuclidL_apply, ContinuousLinearMap.coe_coe,
      sobolevH10VecInclL_apply, PiLp.zero_apply]
    exact (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mp (w i).property
  · intro hu
    have hmem : ∀ i : Fin d, u i ∈ w1p0Submodule volume Ω 2 := fun i ↦
      (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ (u i)).mpr <| by
        simpa [vecFrontierTraceEuclidL_apply] using congrArg (fun v ↦ v i) hu
    refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ ⟨u i, hmem i⟩), PiLp.ext fun i ↦ ?_⟩
    simp only [ContinuousLinearMap.coe_coe, sobolevH10VecInclL_apply]

/-- Scalar partial boundary trace `γ_Γ : W^{1,2}(Ω) →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)` onto `Γ ⊆ ℝ^d`. -/
def partialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  (lp2MeasureRestrictL (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ).comp
    (frontierTraceEuclidL hd hΩ)

/-- Almost everywhere for `σ_∂ ⌞ Γ`, `partialBoundaryTraceL` agrees with `frontierTraceEuclidL`. -/
theorem partialBoundaryTraceL_ae_eq (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    partialBoundaryTraceL hd hΩ Γ u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      frontierTraceEuclidL hd hΩ u :=
  coeFn_lp2MeasureRestrictL _ Γ (frontierTraceEuclidL hd hΩ u)

/-- Restricting the scalar frontier trace to `Γ` does not increase the `L²` norm. -/
theorem norm_partialBoundaryTraceL_le (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    ‖partialBoundaryTraceL hd hΩ Γ u‖ ≤ ‖frontierTraceEuclidL hd hΩ u‖ :=
  norm_lp2MeasureRestrictL_le _ Γ (frontierTraceEuclidL hd hΩ u)

/-- Vector-valued partial boundary trace `H¹(Ω; ℝ^d) →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)^d`. -/
def vecPartialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)) :=
  piLpMapCLM (partialBoundaryTraceL hd hΩ Γ)

@[simp] theorem vecPartialBoundaryTraceL_apply (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) (i : Fin d) :
    vecPartialBoundaryTraceL hd hΩ Γ u i = partialBoundaryTraceL hd hΩ Γ (u i) := by rfl

/-- Restricting the vector frontier trace to `Γ` does not increase the `L²` norm. -/
theorem norm_vecPartialBoundaryTraceL_le (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) :
    ‖vecPartialBoundaryTraceL hd hΩ Γ u‖ ≤ ‖vecFrontierTraceEuclidL hd hΩ u‖ :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ by
      gcongr; exact norm_partialBoundaryTraceL_le hd hΩ Γ (u i)) (norm_nonneg _)

/-- Mixed-Dirichlet Sobolev subspace `H¹_{Γ_D}(Ω; ℝ^d) := ker (vecPartialBoundaryTraceL Γ_D)`. -/
def mixedDirichletSubmodule (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (SobolevH1Vec Ω) :=
  LinearMap.ker (vecPartialBoundaryTraceL hd hΩ ΓD).toLinearMap

/-- Type-level mixed-Dirichlet Hilbert Sobolev space `H¹_{Γ_D}(Ω; ℝ^d)`. -/
abbrev MixedDirichletH1Vec (ΓD : Set (EuclideanSpace ℝ (Fin d))) :=
  mixedDirichletSubmodule hd hΩ ΓD

@[simp] theorem mem_mixedDirichletSubmodule_iff (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) :
    u ∈ mixedDirichletSubmodule hd hΩ ΓD ↔ vecPartialBoundaryTraceL hd hΩ ΓD u = 0 := by rfl

/-- The mixed-Dirichlet subspace `H¹_{Γ_D}(Ω; ℝ^d)` is norm-closed in `H¹(Ω; ℝ^d)`. -/
theorem isClosed_mixedDirichletSubmodule (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (mixedDirichletSubmodule hd hΩ ΓD : Set (SobolevH1Vec Ω)) :=
  (vecPartialBoundaryTraceL hd hΩ ΓD).isClosed_ker

/-- `H¹_{Γ_D}(Ω; ℝ^d)` is a complete real Hilbert space as a closed subspace of `H¹(Ω; ℝ^d)`. -/
instance completeSpace_mixedDirichletSubmodule (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (mixedDirichletSubmodule hd hΩ ΓD) :=
  (isClosed_mixedDirichletSubmodule hd hΩ ΓD).completeSpace_coe

/-- Pure-Dirichlet specialization (`Γ_D = ∂Ω`): `H¹_{∂Ω}(Ω; ℝ^d)` equals the range of
`sobolevH10VecInclL`. -/
theorem mixedDirichletSubmodule_pureDirichlet_eq :
    mixedDirichletSubmodule hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap := by
  have hmeas :
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_self]
  ext u
  rw [mem_mixedDirichletSubmodule_iff,
    mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero hd hΩ]
  constructor
  · intro hu
    refine PiLp.ext fun i ↦ Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have hi : partialBoundaryTraceL hd hΩ (frontier (Ω : Set _)) (u i) = 0 := by
      simpa [vecPartialBoundaryTraceL_apply] using congrArg (fun v ↦ v i) hu
    have hae := (partialBoundaryTraceL_ae_eq hd hΩ (frontier (Ω : Set _)) (u i)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hi)
    rwa [hmeas] at hae
  · intro hu
    refine PiLp.ext fun i ↦ ?_
    have hi : frontierTraceEuclidL hd hΩ (u i) = 0 := by
      simpa [vecFrontierTraceEuclidL_apply] using congrArg (fun v ↦ v i) hu
    change lp2MeasureRestrictL _ _ (frontierTraceEuclidL hd hΩ (u i)) = 0; rw [hi, map_zero]

/-- Pure-Neumann specialization (`Γ_D = ∅`): `H¹_∅(Ω; ℝ^d) = ⊤`. -/
theorem mixedDirichletSubmodule_pureNeumann_eq_top :
    mixedDirichletSubmodule hd hΩ ∅ = ⊤ := by
  ext u; simp only [mem_mixedDirichletSubmodule_iff, Submodule.mem_top, iff_true]
  refine PiLp.ext fun i ↦ Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr ?_)
  exact le_antisymm
    ((measure_mono (subset_univ _)).trans_eq (by rw [Measure.restrict_apply_univ, measure_empty]))
    zero_le

/-- Every zero-boundary vector field `u ∈ H¹₀(Ω; ℝ^d)` lies in `H¹_{Γ_D}(Ω; ℝ^d)` for any `Γ_D`. -/
theorem sobolevH10VecInclL_mem_mixedDirichletSubmodule (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH10Vec Ω) : sobolevH10VecInclL u ∈ mixedDirichletSubmodule hd hΩ ΓD := by
  rw [mem_mixedDirichletSubmodule_iff]
  refine PiLp.ext fun i ↦ ?_
  have hi : frontierTraceEuclidL hd hΩ (sobolevH10VecInclL u i) = 0 := by
    rw [sobolevH10VecInclL_apply]
    exact (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mp (u i).property
  change lp2MeasureRestrictL _ ΓD (frontierTraceEuclidL hd hΩ (sobolevH10VecInclL u i)) = 0
  rw [hi, map_zero]

end FrontierTrace

/-- Pointwise agreement between `wkpCastLEL` down to order `1` and `TauCeti.Wkp.firstOrderL k`. -/
theorem wkpCastLEL_one_eq_firstOrderL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ)
    (u : Wkp volume Ω 2 (k + 1)) :
    (wkpCastLEL (Ω := Ω) (Nat.succ_le_succ (Nat.zero_le k)) u : W1p volume Ω 2) =
      Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) k u := by
  refine W1p.ext_value ?_
  have h1 : W1p.value (wkpCastLEL (Ω := Ω) (Nat.succ_le_succ (Nat.zero_le k)) u : W1p volume Ω 2) =
      Wkp.value (k + 1) u := by
    simpa [Wkp.value_succ, Wkp.lowerOrder_zero] using
      value_wkpCastLEL (Ω := Ω) (Nat.succ_le_succ (Nat.zero_le k)) u
  have h2 : ∀ j (v : Wkp volume Ω 2 (j + 1)),
      W1p.value (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) j v) =
        Wkp.value (j + 1) v := by
    intro j; induction j with
    | zero =>
      intro v; rw [Wkp.firstOrderL_apply, Wkp.firstOrder_zero, Wkp.value_succ, Wkp.value_zero,
        Wkp.lowerOrder_zero]
    | succ j ih =>
      intro v; rw [Wkp.firstOrderL_apply, Wkp.firstOrder_succ, ← Wkp.firstOrderL_apply, ih,
        ← Wkp.value_succ]
  exact h1.trans (h2 k u).symm

/-! ### Section 2: standard Lean axioms Rellich--Kondrachov Compactness on Bounded Lipschitz
Domains -/

section RellichLipschitz

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Scalar Rellich--Kondrachov compactness on bounded Lipschitz domains**: for `0 < d`, any
bounded Lipschitz domain `Ω ⊆ ℝ^d`, and `k < m`, `W^{m,2}(Ω) → W^{k,2}(Ω)` is compact. -/
theorem isCompactOperator_wkpCastLEL_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m) :
    IsCompactOperator (wkpCastLEL (Ω := Ω) hkm.le) := by
  obtain ⟨L, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  exact isCompactOperator_wkpCastLEL_of_isLipschitzDomainWith
    (euclideanSplitEquiv hd).toAffineIsometryEquiv hLD (isBoundedLipschitzDomain_iff.mp hΩ).1 hkm

/-- **Vector-valued Rellich--Kondrachov compactness on bounded Lipschitz domains**: for `0 < d`,
any bounded Lipschitz domain `Ω ⊆ ℝ^d`, and `k < m`, `H^m(Ω; ℝ^d) → H^k(Ω; ℝ^d)` is compact. -/
theorem isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m) :
    IsCompactOperator (sobolevHkVecCastLEL (Ω := Ω) hkm.le) := by
  obtain ⟨L, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  exact isCompactOperator_sobolevHkVecCastLEL_of_isLipschitzDomainWith
    (euclideanSplitEquiv hd).toAffineIsometryEquiv hLD (isBoundedLipschitzDomain_iff.mp hΩ).1 hkm

/-- **Sequential Rellich--Kondrachov extraction**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`0 < d`), every bounded sequence in `H^m(Ω; ℝ^d)` has a subsequence converging in `H^k(Ω; ℝ^d)`
for every `k < m`. -/
theorem exists_subseq_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m)
    (u : ℕ → SobolevHkVec Ω m) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : SobolevHkVec Ω k) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ sobolevHkVecCastLEL (Ω := Ω) hkm.le (u (φ n))) atTop (𝓝 v) := by
  have hcomp := isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain hd hΩ hkm
  have hbdd : IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_subset_compact_of_bounded
    (f := (sobolevHkVecCastLEL (Ω := Ω) hkm.le).toLinearMap) hcomp hbdd
  obtain ⟨v, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun n ↦ hsub ⟨u n, mem_range_self n, rfl⟩)
  exact ⟨v, φ, hφ, hlim⟩

end RellichLipschitz

/-! ### Section 3: Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

variable {d : ℕ}

/-- The Gagliardo--Slobodeckij seminorm respects almost-everywhere equality for `μ.restrict S`. -/
theorem gagliardoSeminorm_congr_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (m : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E)
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict S] v) :
    gagliardoSeminorm m s p S μ u = gagliardoSeminorm m s p S μ v := by
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply]
  refine eLpNorm'_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with z h1 h2
  simp only [gagliardoDiffQuotient_apply, h1, h2]

/-- **Base-case witness 1 (constant trace)**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`),
`constW1p hfin c` has frontier trace equal to `c` a.e. -/
theorem frontierTraceEuclidL_constW1p_ae (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    frontierTraceEuclidL hd hΩ (constW1p hfin c) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
  frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const (value_constW1p_ae hfin c)

/-- **Base-case witness 1 (zero `H^{1/2}` seminorm)**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`0 < d`), the frontier trace of `constW1p hfin c` has vanishing `H^{1/2}` Gagliardo seminorm. -/
theorem gagliardoSeminorm_frontierTraceEuclidL_constW1p (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    gagliardoSeminorm (d - 1) (1 / 2) 2 univ
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (frontierTraceEuclidL hd hΩ (constW1p hfin c)) = 0 := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [euclideanSurfaceMeasure_univ_eq_frontier]
        exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hae : (frontierTraceEuclidL hd hΩ (constW1p hfin c) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict univ] fun _ ↦ c := by
    rw [Measure.restrict_univ]; exact frontierTraceEuclidL_constW1p_ae hd hΩ hfin c
  rw [gagliardoSeminorm_congr_ae (d - 1) (1 / 2) 2 univ _ hae]
  exact gagliardoSeminorm_const (d - 1) (1 / 2) zero_lt_two univ _ c

private lemma memLp_coord_ball (R : ℝ) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.mono' (memLp_const R) (PiLp.continuous_apply 2 _ i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  rw [mem_ball_zero_iff] at hx; exact (PiLp.norm_apply_le x i).trans hx.le

/-- The coordinate linear function `x ↦ x i` as an element of `W^{1,2}(B(0, R))`. -/
def coordW1pBall (R : ℝ) (i : Fin d) :
    W1p volume (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) 2 :=
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let hmem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := memLp_coord_ball R i
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let gLp : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := Lp.const 2 _ e_i
  W1p.mk (hmem.toLp _) gLp <| by
    have hdiff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x := fun x _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt
    have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x = innerSL ℝ e_i := fun x ↦ by
      have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x =
          (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.fderiv
      rw [h1]; ext v; change v i = ⟪e_i, v⟫_ℝ; simp [e_i, EuclideanSpace.inner_single_left]
    have hloc : LocallyIntegrableOn
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)) (U : Set _) volume := by
      rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = fun _ ↦ innerSL ℝ e_i from
        funext hfderiv]
      exact locallyIntegrableOn_const _
    have hg_ae : (gLp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ e_i :=
      Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) e_i
    refine ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := U) hloc hdiff).congr_ae
      hmem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_ae] with x hx; rw [hfderiv x, hx]

/-- Almost everywhere on `B(0, R)`, the value of `coordW1pBall R i` is `x ↦ x i`. -/
theorem value_coordW1pBall_ae (R : ℝ) (i : Fin d) :
    W1p.value (coordW1pBall R i) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)] fun x ↦ x i := by
  rw [coordW1pBall, W1p.value_mk]; exact (memLp_coord_ball R i).coeFn_toLp

private lemma isometry_swapCoord (i j : Fin d) :
    Isometry (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun k : Fin d ↦ x (Equiv.swap i j k))) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (fun k : Fin d ↦ x (Equiv.swap i j k)) -
      WithLp.toLp 2 (fun k : Fin d ↦ y (Equiv.swap i j k))‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ ‖x k - y k‖ ^ 2
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- **Base-case witness 2 (nontrivial coordinate trace on balls, `d ≥ 2`)**: on `B(0, R) ⊆ ℝ^d`
(`2 ≤ d`, `0 < R`), `coordW1pBall R i` has nonzero frontier trace agreeing a.e. with `x ↦ x i`. -/
theorem frontierTraceEuclidL_coord_ball_witness {R : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (i : Fin d) :
    let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hR 0).isBoundedLipschitzDomain
    frontierTraceEuclidL (by omega) hLip (coordW1pBall R i) =ᵐ[
        euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin d)) R)] (fun x ↦ x i) ∧
      frontierTraceEuclidL (by omega) hLip (coordW1pBall R i) ≠ 0 := by
  intro U hLip
  have hae : frontierTraceEuclidL (by omega) hLip (coordW1pBall R i) =ᵐ[
      euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin d)) R)] (fun x ↦ x i) :=
    frontierTraceEuclidL_ae_eq_of_continuousOn (by omega) hLip
      (PiLp.continuous_apply 2 _ i).continuousOn (value_coordW1pBall_ae R i)
  refine ⟨hae, fun h0 ↦ ?_⟩
  have hnull_i : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      ({x | x i ≠ 0} ∩ frontier (ball 0 R)) = 0 := by
    have h1 : euclideanSurfaceMeasure (ball 0 R) {x : EuclideanSpace ℝ (Fin d) | x i ≠ 0} = 0 :=
      ae_iff.mp (hae.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0))
    rwa [euclideanSurfaceMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet] at h1
  have hnull_all : ∀ j : Fin d, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      ({x | x j ≠ 0} ∩ frontier (ball 0 R)) = 0 := fun j ↦ by
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ WithLp.toLp 2 (fun k ↦ x (Equiv.swap i j k))
    have hφ_iso : Isometry φ := isometry_swapCoord i j
    have hφ_norm : ∀ x, ‖φ x‖ = ‖x‖ := fun x ↦ by
      have hdist := hφ_iso.dist_eq x 0; have hφ0 : φ 0 = 0 := by ext k; simp [φ]
      rwa [hφ0, dist_zero_right, dist_zero_right] at hdist
    have hφ_img : φ '' ({x | x i ≠ 0} ∩ frontier (ball 0 R)) =
        {x | x j ≠ 0} ∩ frontier (ball 0 R) := by
      ext y; constructor
      · rintro ⟨x, ⟨hxi, hxfr⟩, rfl⟩
        refine ⟨by simpa [φ] using hxi, ?_⟩
        rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hxfr ⊢
        exact (hφ_norm x).trans hxfr
      · rintro ⟨hyj, hyfr⟩
        rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hyfr
        refine ⟨φ y, ⟨by simpa [φ] using hyj, ?_⟩, by ext k; simp [φ]⟩
        rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm]; exact (hφ_norm y).trans hyfr
    rw [← hφ_img, hφ_iso.euclideanHausdorffMeasure_image, hnull_i]
  have hcov : frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R) ⊆
      ⋃ j : Fin d, ({x : EuclideanSpace ℝ (Fin d) | x j ≠ 0} ∩ frontier (ball 0 R)) := fun x hx ↦ by
    have hxne : x ≠ 0 := by
      rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hx
      intro h0'; rw [h0', norm_zero] at hx; linarith
    have hex : ∃ j : Fin d, x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hxne (PiLp.ext hall)
    rcases hex with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, hj, hx⟩
  have hfr0 : euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin d)) R)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R)) = 0 := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    exact measure_mono_null hcov (measure_iUnion_null hnull_all)
  exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
    ⟨0, mem_ball_self hR⟩).ne' hfr0

/-- **Base-case witness 2 (explicit finite `H^{1/2}` Gagliardo seminorm on `B(0, R) ⊆ ℝ²`)**: on
`B(0, R) ⊆ ℝ²` (`0 < R`), `coordW1pBall R i` has nonzero trace with finite `H^{1/2}` seminorm. -/
theorem frontierTraceEuclidL_coord_ball_two_witness {R : ℝ} (hR : 0 < R) (i : Fin 2) :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 R, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one hR
        0).isBoundedLipschitzDomain
    frontierTraceEuclidL (by omega) hLip (coordW1pBall R i) ≠ 0 ∧
      gagliardoSeminorm 1 (1 / 2) 2 univ
        (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) R))
        (frontierTraceEuclidL (by omega) hLip (coordW1pBall R i)) < ⊤ := by
  intro U hLip
  obtain ⟨hae, hne⟩ := frontierTraceEuclidL_coord_ball_witness (d := 2) le_rfl hR i
  have : IsFiniteMeasure (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    ⟨by rw [euclideanSurfaceMeasure_univ_eq_frontier]
        exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hLip⟩
  refine ⟨hne, ?_⟩
  have hae' : (frontierTraceEuclidL (by omega) hLip (coordW1pBall R i) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) R)).restrict univ]
      fun x ↦ x i := by rw [Measure.restrict_univ]; exact hae
  rw [gagliardoSeminorm_congr_ae 1 (1 / 2) 2 univ _ hae', gagliardoSeminorm_apply,
    eLpNorm'_eq_lintegral_eNorm]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖gagliardoDiffQuotient 1 (1 / 2) 2 (fun x ↦ x i) z‖ₑ ≤ 1 := fun z ↦ by
    have hexp : (((1 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2 = 1 := by norm_num
    rw [gagliardoDiffQuotient_apply, hexp, Real.rpow_one, Real.eNorm_eq_ofReal_abs, abs_div,
      abs_norm]
    refine ENNReal.ofReal_le_one.mpr ?_
    by_cases h0 : ‖z.1 - z.2‖ = 0
    · rw [h0, div_zero]; exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.1 - z.2) i
  let ν := ((euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) R)).restrict univ).prod
    ((euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) R)).restrict univ)
  have hlin : ∫⁻ z, ‖gagliardoDiffQuotient 1 (1 / 2) 2 (fun x ↦ x i) z‖ₑ ^ (2 : ℝ) ∂ν ≤
      ∫⁻ _z, (1 : ℝ≥0∞) ∂ν :=
    lintegral_mono fun z ↦ by simpa using ENNReal.rpow_le_rpow (hpt z) (by positivity : (0 : ℝ) ≤ 2)
  refine (ENNReal.rpow_le_rpow hlin (by positivity)).trans_lt ?_
  rw [lintegral_const, one_mul]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top ν univ)

/-- **Sharpness counterexample 1 (general bounded Lipschitz domains)**: on any nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), `constW1p hfin 1 ∉ W^{1,2}_0(Ω)`. -/
theorem const_one_not_mem_w1p0Submodule_of_isBoundedLipschitzDomain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    constW1p hfin 1 ∉ w1p0Submodule volume Ω 2 := by
  intro hmem
  have h10 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    (frontierTraceEuclidL_constW1p_ae hd hΩ hfin 1).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp
      ((mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mp hmem))
  have hnull : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ = 0 := by
    have h := ae_iff.mp h10; simpa [one_ne_zero] using h
  have hpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ := by
    rw [euclideanSurfaceMeasure_univ_eq_frontier]
    exact euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  exact hpos.ne' hnull

/-- **Sharpness counterexample 1 (Euclidean balls, all `0 < d`)**: on `B(0, R) ⊆ ℝ^d`
(`0 < d`, `0 < R`), `constW1p _ 1 ∉ W^{1,2}_0(B(0, R))`, proving `W^{1,2}_0 ⊊ W^{1,2}`. -/
theorem const_one_not_mem_w1p0Submodule_ball (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    constW1p (Ω := (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d)))) measure_ball_lt_top 1 ∉
      w1p0Submodule volume (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))) 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; intro hmem
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R, isOpen_ball⟩
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) (Omega := U)
    (Subset.rfl : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 R) hmem
  rw [gradient_constW1p, norm_zero, mul_zero] at hpoinc
  have hval0 : ‖W1p.value (constW1p (Ω := U) measure_ball_lt_top 1)‖ = 0 :=
    le_antisymm hpoinc (norm_nonneg _)
  have hnorm0 : ‖constW1p (Ω := U) measure_ball_lt_top 1‖ ^ 2 = 0 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval0, gradient_constW1p, norm_zero]
    ring
  rw [norm_constW1p_sq, one_pow, one_mul] at hnorm0
  exact (ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) hR).ne'
    measure_ball_lt_top.ne).ne' hnorm0

/-- **Sharpness counterexample 2 (unboundedness obstruction on `ℝ^d_+`)**: for `d ≥ 2`, the
constant `1` neither belongs to `L²(∂ℝ^d_+, σ_∂)` nor lifts to a constant `W^{1,2}(ℝ^d_+)`
function, demonstrating the necessity of boundedness. -/
theorem not_exists_l2_const_lift_euclideanUpperHalfSpace (hd : 2 ≤ d) :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2
        (euclideanSurfaceMeasure (euclideanUpperHalfSpace d)) ∧
      ¬ ∃ u : W1p volume
          (⟨euclideanUpperHalfSpace d, isOpen_euclideanUpperHalfSpace d⟩ :
            Opens (EuclideanSpace ℝ (Fin d))) 2,
          W1p.value u =ᵐ[volume.restrict (euclideanUpperHalfSpace d)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩; have hd0 : 0 < m + 2 := by omega
  have hbdry_inf : euclideanSurfaceMeasure (euclideanUpperHalfSpace (m + 2)) univ = ⊤ := by
    rw [euclideanSurfaceMeasure_univ]
    have himg : (fun y' : EuclideanSpace ℝ (Fin (m + 1)) ↦
        @euclideanSplitJoin (m + 2) y' 0) '' univ = frontier (euclideanUpperHalfSpace (m + 2)) := by
      rw [frontier_euclideanUpperHalfSpace hd0]; ext x
      exact ⟨fun ⟨y', _, h⟩ ↦ h ▸ verticalCoord_euclideanSplitJoin hd0 y' 0,
        fun hx0 ↦ ⟨tangentialCoord x, mem_univ _,
          hx0 ▸ euclideanSplitJoin_tangentialCoord_verticalCoord x⟩⟩
    have hme : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 2))))
        ((fun y' : EuclideanSpace ℝ (Fin (m + 1)) ↦ @euclideanSplitJoin (m + 2) y' 0) '' univ) =
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) univ :=
      (isometry_euclideanSplitJoin_zero (n := m + 2)).euclideanHausdorffMeasure_image univ
    change (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 2))))
      (frontier (euclideanUpperHalfSpace (m + 2))) = ⊤
    rw [← himg, hme, EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1)]; simp
  have hvol_inf : volume (euclideanUpperHalfSpace (m + 2)) = ⊤ := by
    by_contra hne
    have hlt : volume (euclideanUpperHalfSpace (m + 2)) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hpos : 0 < volume (euclideanUpperHalfSpace (m + 2)) :=
      (isOpen_euclideanUpperHalfSpace (m + 2)).measure_pos volume
        ⟨@euclideanSplitJoin (m + 2) 0 1, by
          rw [mem_euclideanUpperHalfSpace, verticalCoord_euclideanSplitJoin hd0]; exact zero_lt_one⟩
    have hsmul : (2 : ℝ) • euclideanUpperHalfSpace (m + 2) = euclideanUpperHalfSpace (m + 2) := by
      ext x; simp only [mem_smul_set, mem_euclideanUpperHalfSpace]; constructor
      · rintro ⟨y, hy, rfl⟩
        rw [verticalCoord_apply_of_pos hd0, PiLp.smul_apply, smul_eq_mul,
          ← verticalCoord_apply_of_pos hd0]; linarith
      · intro hx; refine ⟨(2⁻¹ : ℝ) • x, ?_, by rw [smul_smul]; norm_num⟩
        rw [verticalCoord_apply_of_pos hd0, PiLp.smul_apply, smul_eq_mul,
          ← verticalCoord_apply_of_pos hd0]; linarith
    have hmul := Measure.addHaar_smul volume (2 : ℝ) (euclideanUpperHalfSpace (m + 2))
    rw [hsmul, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2))] at hmul
    have hv_eq := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hv_eq
    have hv_pos : 0 < (volume (euclideanUpperHalfSpace (m + 2))).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt.ne
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      simpa using pow_le_pow_right₀ one_le_two (show 1 ≤ m + 2 by omega)
    nlinarith
  refine ⟨fun hlp ↦ ?_, ?_⟩
  · rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hlp with h1 | hfin
    · exact one_ne_zero h1
    · rw [hbdry_inf] at hfin; exact lt_irrefl ⊤ hfin
  · rintro ⟨u, hu⟩
    have hlp : MemLp (fun _ : EuclideanSpace ℝ (Fin (m + 2)) ↦ (1 : ℝ)) 2
        (volume.restrict (euclideanUpperHalfSpace (m + 2))) := (Lp.memLp (W1p.value u)).ae_eq hu
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hlp with h1 | hfin
    · exact one_ne_zero h1
    · rw [Measure.restrict_apply_univ, hvol_inf] at hfin; exact lt_irrefl ⊤ hfin

end WitnessesAndSharpness

/-! ### Section 4: Canonical Gagliardo--Lions--Magenes Trace and Lifting Theorem -/

section GagliardoLionsMagenes

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Invariance of the `L^2` Gagliardo seminorm under precomposition by a measure-preserving
linear isometry equivalence. -/
private theorem gagliardoSeminorm_compMeasurePreserving_isometry
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ]
    (e : X ≃ₗᵢ[ℝ] Y) (hmp : MeasurePreserving e μ ν)
    (n : ℕ) (s : ℝ) (f : Lp ℝ 2 ν) :
    gagliardoSeminorm n s 2 univ μ (Lp.compMeasurePreserving e hmp f) =
      gagliardoSeminorm n s 2 univ ν f := by
  have hae : (Lp.compMeasurePreserving e hmp f : X → ℝ) =ᵐ[μ.restrict univ] (f ∘ e) := by
    rw [Measure.restrict_univ]; exact Lp.coeFn_compMeasurePreserving f hmp
  rw [gagliardoSeminorm_congr_ae n s 2 univ μ hae, gagliardoSeminorm_apply,
    gagliardoSeminorm_apply, Measure.restrict_univ, Measure.restrict_univ]
  have hcomp : gagliardoDiffQuotient n s 2 (f ∘ e) =
      gagliardoDiffQuotient n s 2 f ∘ Prod.map e e := by
    ext ⟨x₁, x₂⟩
    simp only [gagliardoDiffQuotient_apply, Function.comp_apply, Prod.map_apply,
      ← map_sub e, e.norm_map]
  rw [hcomp, eLpNorm', eLpNorm']
  have hemb : MeasurableEmbedding (Prod.map (e : X → Y) (e : X → Y)) :=
    (e.toHomeomorph.toMeasurableEquiv.prodCongr
      e.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  congr 1
  simpa [Function.comp_def] using (hmp.prod hmp).lintegral_comp_emb hemb
    (fun z : Y × Y ↦ ‖gagliardoDiffQuotient n s 2 f z‖ₑ ^ (2 : ℝ))

private lemma gagliardoSeminorm_congr_dim {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (s p : ℝ) (S : Set X) (μ : Measure X) (f : X → ℝ) :
    gagliardoSeminorm n₁ s p S μ f = gagliardoSeminorm n₂ s p S μ f := by
  subst hn; rfl

private lemma frontierTraceEuclidL_eq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ u =
      Lp.compMeasurePreserving (euclideanSplitEquiv hd)
        (measurePreserving_euclideanSplitEquiv_surface hd Ω)
        (W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
          (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd).choose_spec.1
          (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd).choose_spec.2
          (W1p.compAffineIsometryEquivL (p := 2)
            (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm
            (splitOpens_eq_preimage hd Ω) u)) :=
  rfl

/-- **Gagliardo Fractional Trace, Right-Inverse Lifting, and Trace-Dependent Higher-Order
Projection Theorem** (Gagliardo 1957; Grisvard 1985, Theorem 1.5.1.2):
on every bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), the canonical
Euclidean frontier trace $\gamma = \mathrm{frontierTraceEuclidL}$ satisfies:
1. $H^{1/2}(\partial\Omega)$ Slobodeckij trace regularity: $[\gamma u]_{H^{1/2}(\partial\Omega)}
   \le C_{\mathrm{tr}} \|u\|_{H^1(\Omega)}$ for all $u \in W^{1,2}(\Omega)$;
2. Bounded $H^{1/2}(\partial\Omega) \to W^{1,2}(\Omega)$ right-inverse lifting: every
   $g \in L^2(\partial\Omega)$ with $[g]_{H^{1/2}(\partial\Omega)} < \infty$ lifts to
   $\mathrm{lift}(g) \in W^{1,2}(\Omega)$ with $\gamma(\mathrm{lift}(g)) = g$ and
   $\|\mathrm{lift}(g)\|_{H^1(\Omega)} \le C_{\mathrm{lift}} (\|g\|_{L^2(\partial\Omega)} +
   [g]_{H^{1/2}(\partial\Omega)})$;
3. Trace-dependent higher-order $W^{k+1,2}(\Omega)$ Hilbert-complement projection: for every
   $k \in \mathbb{N}$ there exists a continuous linear operator
   $E_k : W^{k+1,2}(\Omega) \to W^{k+1,2}(\Omega)$ depending only on the boundary trace
   $\gamma(u)$ and preserving $\gamma(E_k u) = \gamma(u)$. -/
theorem gagliardo_lions_magenes_trace_lifting (hd : 2 ≤ d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (C_tr C_lift : ℝ)
      (lift : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        W1p volume Ω 2)
      (liftHigh : ∀ k : ℕ, Wkp volume Ω 2 (k + 1) →L[ℝ] Wkp volume Ω 2 (k + 1)),
      0 < C_tr ∧ 0 < C_lift ∧
      (∀ u : W1p volume Ω 2,
        gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ u) ≤
          ENNReal.ofReal (C_tr * ‖u‖)) ∧
      (∀ g : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g < ⊤ →
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ (lift g) = g ∧
        ‖lift g‖ ≤ C_lift * (‖g‖ + (gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g).toReal)) ∧
      (∀ (k : ℕ) (u : Wkp volume Ω 2 (k + 1)),
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ
          (Wkp.firstOrderL k (liftHigh k u)) =
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ
          (Wkp.firstOrderL k u)) ∧
      (∀ (k : ℕ) (u₁ u₂ : Wkp volume Ω 2 (k + 1)),
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ
          (Wkp.firstOrderL k u₁) =
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ
          (Wkp.firstOrderL k u₂) →
        liftHigh k u₁ = liftHigh k u₂) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  have hE : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d - 1)
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd0
  let e_lin := euclideanSplitEquiv hd0
  let e := e_lin.toAffineIsometryEquiv
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd0 Ω
  let hmp_symm : MeasurePreserving e_lin.symm
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd0 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    MeasurePreserving.symm e_lin.toHomeomorph.toMeasurableEquiv hmp
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [euclideanSurfaceMeasure_univ_eq_frontier]
        exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have _ : IsFiniteMeasure
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd0 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) :=
    isFiniteMeasure_restrict.mpr
      (frontier_surfaceMeasure_lt_top hLD.choose_spec.1 hLD.choose_spec.2).ne
  have hpre_e :
      (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        e ⁻¹' (splitOpens hd0 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    (e_lin.injective.preimage_image _).symm
  obtain ⟨C_tr, hC_tr_pos, htr_split⟩ :=
    exists_gagliardoSeminorm_frontierTrace_le (Ω := splitOpens hd0 Ω)
      hLD.choose_spec.1 hLD.choose_spec.2
  obtain ⟨C_lift, lift_split, hC_lift_pos, hlift_split⟩ :=
    exists_frontierTrace_rightInverse (Ω := splitOpens hd0 Ω) hE
      hLD.choose_spec.1 hLD.choose_spec.2
  choose liftHigh' hliftHigh' using fun k : ℕ ↦
    exists_wkp_trace_liftHigh Ω (k + 1)
      ((frontierTraceEuclidL hd0 hΩ).comp (Wkp.firstOrderL k))
  let lift : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      W1p volume Ω 2 := fun g ↦
    W1p.compAffineIsometryEquivL e hpre_e
      (lift_split (Lp.compMeasurePreserving e_lin.symm hmp_symm g))
  refine ⟨C_tr, C_lift, lift, liftHigh', hC_tr_pos, hC_lift_pos, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [frontierTraceEuclidL_eq hd0 hΩ u,
      gagliardoSeminorm_compMeasurePreserving_isometry e_lin hmp,
      gagliardoSeminorm_congr_dim hdim_eq.symm]
    refine (htr_split _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (W1p.norm_compAffineIsometryEquivL_le e.symm (splitOpens_eq_preimage hd0 Ω) u)
      hC_tr_pos.le
  · intro g hg_lt
    let g' := Lp.compMeasurePreserving e_lin.symm hmp_symm g
    have hgag_eq :
        gagliardoSeminorm (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (1 / 2) 2 univ
            ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
              Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
              (frontier (splitOpens hd0 Ω : Set _))) g' =
          gagliardoSeminorm (d - 1) (1 / 2) 2 univ
            (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g := by
      rw [gagliardoSeminorm_congr_dim hdim_eq]
      exact gagliardoSeminorm_compMeasurePreserving_isometry e_lin.symm hmp_symm (d - 1) (1 / 2) g
    have hg'_lt :
        gagliardoSeminorm (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (1 / 2) 2 univ
          ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
            Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
            (frontier (splitOpens hd0 Ω : Set _))) g' < ⊤ := by
      rw [hgag_eq]; exact hg_lt
    obtain ⟨htr_g', hnorm_g'⟩ := hlift_split g' hg'_lt
    constructor
    · have hpull_cancel :
          W1p.compAffineIsometryEquivL (p := 2)
            (euclideanSplitEquiv hd0).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hd0 Ω)
            (lift g) = lift_split g' :=
        W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hpre_e
          (splitOpens_eq_preimage hd0 Ω) (lift_split g')
      refine (frontierTraceEuclidL_eq hd0 hΩ (lift g)).trans ?_
      refine (congrArg (Lp.compMeasurePreserving e_lin hmp)
        ((congrArg (W1p.frontierTrace (Ω := splitOpens hd0 Ω) (p := 2) (by simp)
          hLD.choose_spec.1 hLD.choose_spec.2) hpull_cancel).trans htr_g')).trans ?_
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving g' hmp,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hmp_symm)] with x hx1 hx2
      rw [hx1, Function.comp_apply]
      dsimp only [g']
      rw [hx2, Function.comp_apply, e_lin.symm_apply_apply]
    · calc
        ‖lift g‖ ≤ ‖lift_split g'‖ :=
          W1p.norm_compAffineIsometryEquivL_le e hpre_e (lift_split g')
        _ ≤ C_lift * (‖g'‖ + (gagliardoSeminorm
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))) (1 / 2) 2 univ
              ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
                Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
                (frontier (splitOpens hd0 Ω : Set _))) g').toReal) := hnorm_g'
        _ = C_lift * (‖g‖ + (gagliardoSeminorm (d - 1) (1 / 2) 2 univ
              (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g).toReal) := by
          dsimp only [g']
          rw [Lp.norm_compMeasurePreserving g hmp_symm, hgag_eq]
  · intro k u
    exact (hliftHigh' k).1 u
  · intro k u₁ u₂ hu
    exact (hliftHigh' k).2 u₁ u₂ hu

/-- **Boundedness of `H^1(Ω) → H^{1/2}(∂Ω)`** on bounded Lipschitz domains ($d \ge 1$). -/
theorem gagliardoSeminorm_frontierTraceEuclidL_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      gagliardoSeminorm (d - 1) (1 / 2) 2 univ
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (frontierTraceEuclidL hd hΩ u) ≤ ENNReal.ofReal (C * ‖u‖) := by
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d - 1)
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e_lin := euclideanSplitEquiv hd
  let e := e_lin.toAffineIsometryEquiv
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd Ω
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [euclideanSurfaceMeasure_univ_eq_frontier]
        exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have _ : IsFiniteMeasure
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) :=
    isFiniteMeasure_restrict.mpr
      (frontier_surfaceMeasure_lt_top hLD.choose_spec.1 hLD.choose_spec.2).ne
  obtain ⟨C_tr, hC_tr_pos, htr_split⟩ :=
    exists_gagliardoSeminorm_frontierTrace_le (Ω := splitOpens hd Ω)
      hLD.choose_spec.1 hLD.choose_spec.2
  refine ⟨C_tr, hC_tr_pos, fun u ↦ ?_⟩
  rw [frontierTraceEuclidL_eq hd hΩ u,
    gagliardoSeminorm_compMeasurePreserving_isometry e_lin hmp,
    gagliardoSeminorm_congr_dim hdim_eq.symm]
  refine (htr_split _).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left
    (W1p.norm_compAffineIsometryEquivL_le e.symm (splitOpens_eq_preimage hd Ω) u)
    hC_tr_pos.le

/-- **Surjectivity & bounded right-inverse lifting `H^{1/2}(∂Ω) → H^1(Ω)`** on bounded Lipschitz
domains ($d \ge 2$). -/
theorem exists_slobodeckij_trace_rightInverse (hd : 2 ≤ d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (C : ℝ)
      (lift : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        W1p volume Ω 2),
      0 < C ∧
      ∀ g : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g < ⊤ →
        frontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ (lift g) = g ∧
        ‖lift g‖ ≤ C * (‖g‖ + (gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) g).toReal) := by
  obtain ⟨_, C_lift, lift, _, _, hC_lift, _, hlift, _, _⟩ :=
    gagliardo_lions_magenes_trace_lifting hd hΩ
  exact ⟨C_lift, lift, hC_lift, hlift⟩

/-- **Vector-valued bounded right-inverse lifting `H^{1/2}(∂Ω; ℝ^d) → H^1(Ω; ℝ^d)`** on bounded
Lipschitz domains ($d \ge 2$). -/
theorem exists_vec_slobodeckij_trace_rightInverse (hd : 2 ≤ d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (C : ℝ)
      (liftVec :
        PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
        SobolevH1Vec Ω),
      0 < C ∧
      ∀ g : PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        (∀ i : Fin d, gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (g i) < ⊤) →
        vecFrontierTraceEuclidL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hΩ (liftVec g) = g ∧
        ‖liftVec g‖ ≤ C * (‖g‖ + Real.sqrt (∑ i : Fin d, (gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (g i)).toReal ^ 2)) := by
  obtain ⟨C, lift, hC, hlift⟩ := exists_slobodeckij_trace_rightInverse hd hΩ
  refine ⟨2 * C, fun g ↦ WithLp.toLp 2 (fun i ↦ lift (g i)), by positivity, fun g hg ↦ ?_⟩
  refine ⟨PiLp.ext fun i ↦ (hlift (g i) (hg i)).1, ?_⟩
  let μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set S : ℝ := ∑ i : Fin d, (gagliardoSeminorm (d - 1) (1 / 2) 2 univ μ (g i)).toReal ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity)
    (add_nonneg (norm_nonneg g) (Real.sqrt_nonneg S)))
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : (∑ i : Fin d, ‖lift (g i)‖ ^ 2) ≤ C ^ 2 * ∑ i : Fin d,
      (‖g i‖ + (gagliardoSeminorm (d - 1) (1 / 2) 2 univ μ (g i)).toReal) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hlift (g i) (hg i)).2 2).trans_eq (mul_pow _ _ 2)
  have h2 : ∑ i : Fin d, (‖g i‖ + (gagliardoSeminorm (d - 1) (1 / 2) 2 univ μ (g i)).toReal) ^ 2 ≤
      2 * (‖g‖ ^ 2 + S) := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (‖g i‖ - (gagliardoSeminorm (d - 1) (1 / 2) 2 univ μ (g i)).toReal)]
  have h3 : ‖g‖ ^ 2 + S ≤ (‖g‖ + Real.sqrt S) ^ 2 := by
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nonneg
    nlinarith [mul_nonneg (norm_nonneg g) (Real.sqrt_nonneg S)]
  have h4 : (2 * C * (‖g‖ + Real.sqrt S)) ^ 2 = 4 * C ^ 2 * (‖g‖ + Real.sqrt S) ^ 2 := by ring
  rw [h4]; nlinarith [sq_nonneg C, sq_nonneg ‖g‖]

/-- **Higher-order `W^{k+1,2}(Ω)` trace-preserving Hilbert-complement projection**: on every
bounded Lipschitz domain ($d \ge 1$) and every $k \in \mathbb{N}$, there exists a continuous linear
idempotent $E : W^{k+1,2}(\Omega) \to W^{k+1,2}(\Omega)$ preserving the boundary trace, depending
only on the boundary trace, and satisfying `‖E u‖ ≤ C * ‖v‖` whenever `γ u = γ v`. -/
theorem exists_higherOrder_trace_lift_of_eq_trace (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    ∃ (C : ℝ) (E : Wkp volume Ω 2 (k + 1) →L[ℝ] Wkp volume Ω 2 (k + 1)),
      0 < C ∧
      (∀ u : Wkp volume Ω 2 (k + 1),
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k (E u)) =
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k u)) ∧
      (∀ u₁ u₂ : Wkp volume Ω 2 (k + 1),
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k u₁) =
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k u₂) →
        E u₁ = E u₂) ∧
      (∀ u : Wkp volume Ω 2 (k + 1), E (E u) = E u) ∧
      (∀ u v : Wkp volume Ω 2 (k + 1),
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k u) =
        frontierTraceEuclidL hd hΩ (Wkp.firstOrderL k v) →
        ‖E u‖ ≤ C * ‖v‖) := by
  obtain ⟨E, htr, hdep⟩ := exists_wkp_trace_liftHigh Ω (k + 1)
    ((frontierTraceEuclidL hd hΩ).comp (Wkp.firstOrderL k))
  refine ⟨‖E‖ + 1, E, by positivity, htr, hdep,
    fun u ↦ hdep (E u) u (htr u), fun u v huv ↦ ?_⟩
  rw [hdep u v huv]
  exact (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

end GagliardoLionsMagenes

end TauCeti.PDE
