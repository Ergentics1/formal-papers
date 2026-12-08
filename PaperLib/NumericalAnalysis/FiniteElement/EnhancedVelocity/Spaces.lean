module

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.RectMesh
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Enhanced Velocity and Piecewise-Constant Pressure Spaces on Non-Matching Rectangular Grids

This module formalizes the piecewise-constant pressure space, its `L^2`-orthogonal projection,
global and interface-strip pressure approximation estimates for piecewise-`C^1` and broken
piecewise-`C^1` functions, and the enhanced-velocity mixed finite element space (degrees of
freedom, normal-flux conformity, velocity reconstruction, discrete divergence, and boundary normal
flux) on non-matching hyperrectangular meshes in `EuclideanSpace ℝ (Fin (n + 1))`. The discrete
inverse inequality, exterior divergence orthogonality, and global discrete Gauss–Green identity
are established in `PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.DiscreteOperators`.

## Main declarations

- `PaperLib.FiniteElement.cellIndicator`, `PaperLib.FiniteElement.piecewiseConstantSpace`,
  `PaperLib.FiniteElement.pressureProj`, `PaperLib.FiniteElement.pressureProjVal`,
  `PaperLib.FiniteElement.inner_sub_pressureProjVal_eq_zero`,
  `PaperLib.FiniteElement.pressureProjVal_coeFn_ae`:
  the piecewise-constant pressure space $W_h \subset L^2(\Omega)$ and its $L^2$-projection $\Pi_h$.
- `PaperLib.FiniteElement.IsPiecewiseC1OnMesh`, `PaperLib.FiniteElement.IsBrokenPiecewiseC1OnMesh`,
  `PaperLib.FiniteElement.pressureProjVal_sub_norm_sq_le_of_broken`,
  `PaperLib.FiniteElement.pressureProjVal_sub_norm_le_of_broken`,
  `PaperLib.FiniteElement.pressureProjVal_sub_interfaceStrip_le_of_broken`,
  `PaperLib.FiniteElement.pressureProjVal_sub_interfaceStrip_le_of_grad_bound_of_broken`,
  `PaperLib.FiniteElement.pressureProjVal_sub_norm_sq_le`,
  `PaperLib.FiniteElement.pressureProjVal_sub_norm_le`,
  `PaperLib.FiniteElement.pressureProjVal_sub_interfaceStrip_le`,
  `PaperLib.FiniteElement.pressureProjVal_sub_interfaceStrip_le_of_grad_bound`:
  global and interface-strip pressure projection approximation estimates.
- `PaperLib.FiniteElement.FluxDof`, `PaperLib.FiniteElement.IsNormalFluxConforming`,
  `PaperLib.FiniteElement.reconstructVelocity`,
  `PaperLib.FiniteElement.reconstructVelocity_injective`,
  `PaperLib.FiniteElement.enhancedVelocitySpace`, `PaperLib.FiniteElement.enhancedDiv`,
  `PaperLib.FiniteElement.isInteriorSubface`, `PaperLib.FiniteElement.isBoundarySubface`,
  `PaperLib.FiniteElement.boundaryNormalFlux`:
  normal-flux DOFs, enhanced velocity space $V_h \subset L^2(\Omega; \mathbb{R}^{n+1})$, discrete
  divergence $\nabla \cdot \mathbf{u}_h$, and boundary normal flux.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace PaperLib.FiniteElement

open _root_.FiniteElement

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Piecewise-Constant Pressure Space and Orthogonal Projection -/

section PressureSpace

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma finiteMeasure_domain (mesh : EnhancedMesh n Ω) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Vec n))) :=
  ⟨by simpa using mesh.volume_ne_top.lt_top⟩

private lemma finiteMeasure_cell (T : RectCell n) :
    IsFiniteMeasure (volume.restrict (T.openSet : Set (Vec n))) :=
  ⟨by simpa using T.volume_openSet_ne_top.lt_top⟩

private lemma finiteMeasure_face (T : RectCell n) (i : Fin (n + 1)) :
    IsFiniteMeasure (volume.restrict (T.faceSet i)) :=
  ⟨by simpa using (T.volume_faceSet_ne_top i).lt_top⟩

private lemma measurableSet_faceSet (T : RectCell n) (i : Fin (n + 1)) :
    MeasurableSet (T.faceSet i) := by
  rw [RectCell.faceSet_def]; exact (openBox _ _).isOpen.measurableSet

private lemma restrict_volume_cell_eq (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    (volume.restrict (Ω : Set (Vec n))) ((mesh.cell T).openSet : Set (Vec n)) =
      ENNReal.ofReal (mesh.cell T).measure := by
  rw [Measure.restrict_apply (mesh.cell T).openSet.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)), RectCell.volume_openSet]

/-- Finiteness of `(volume.restrict Ω) (mesh.cell T).openSet`. -/
theorem restrict_volume_cell_ne_top (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := by
  rw [restrict_volume_cell_eq]; exact ENNReal.ofReal_ne_top

private lemma restrict_volume_cell_real (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    (volume.restrict (Ω : Set (Vec n))).real ((mesh.cell T).openSet : Set (Vec n)) =
      (mesh.cell T).measure := by
  rw [measureReal_def, restrict_volume_cell_eq, ENNReal.toReal_ofReal (mesh.cell T).measure_pos.le]

/-- Indicator function `1_T` of cell `T` in `L^2(Ω)`. -/
def cellIndicator (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  indicatorConstLp 2 (mesh.cell T).openSet.isOpen.measurableSet
    (restrict_volume_cell_ne_top mesh T) (1 : ℝ)

/-- Definitional unfolding of `cellIndicator`. -/
theorem cellIndicator_def (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    cellIndicator mesh T = indicatorConstLp 2 (mesh.cell T).openSet.isOpen.measurableSet
      (restrict_volume_cell_ne_top mesh T) (1 : ℝ) := by rfl

private lemma inner_cellIndicator_self (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    ⟪cellIndicator mesh T, cellIndicator mesh T⟫_ℝ = (mesh.cell T).measure := by
  rw [cellIndicator_def, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (hμs := restrict_volume_cell_ne_top mesh T) (hμt := restrict_volume_cell_ne_top mesh T),
    inter_self, restrict_volume_cell_real]

private lemma inner_cellIndicator_of_ne (mesh : EnhancedMesh n Ω) {T₁ T₂ : mesh.Elem}
    (hne : T₁ ≠ T₂) : ⟪cellIndicator mesh T₁, cellIndicator mesh T₂⟫_ℝ = 0 := by
  rw [cellIndicator_def, cellIndicator_def, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (hμs := restrict_volume_cell_ne_top mesh T₁) (hμt := restrict_volume_cell_ne_top mesh T₂),
    (mesh.pairwise_disjoint hne).inter_eq, measureReal_empty]

private lemma inner_cellIndicator_right (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) (T : mesh.Elem) :
    ⟪p, cellIndicator mesh T⟫_ℝ =
      ∫ y in ((mesh.cell T).openSet : Set (Vec n)), (p : Vec n → ℝ) y := by
  rw [real_inner_comm, cellIndicator_def, L2.inner_indicatorConstLp_one,
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))]

/-- Finite-dimensional subspace `W_h ⊂ L^2(Ω)` of piecewise-constant functions on `mesh`. -/
def piecewiseConstantSpace (mesh : EnhancedMesh n Ω) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :=
  Submodule.span ℝ (Set.range (cellIndicator mesh))

/-- Definitional unfolding of `piecewiseConstantSpace`. -/
theorem piecewiseConstantSpace_def (mesh : EnhancedMesh n Ω) :
    piecewiseConstantSpace mesh = Submodule.span ℝ (Set.range (cellIndicator mesh)) := by rfl

/-- Every cell indicator belongs to `piecewiseConstantSpace mesh`. -/
theorem cellIndicator_mem_piecewiseConstantSpace (mesh : EnhancedMesh n Ω) (T : mesh.Elem) :
    cellIndicator mesh T ∈ piecewiseConstantSpace mesh := Submodule.subset_span ⟨T, rfl⟩

/-- `piecewiseConstantSpace mesh` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPiecewiseConstantSpace (mesh : EnhancedMesh n Ω) :
    FiniteDimensional ℝ (piecewiseConstantSpace mesh) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (cellIndicator mesh))

/-- `piecewiseConstantSpace mesh` is a complete subspace of `L^2(Ω)`. -/
instance instCompleteSpacePiecewiseConstantSpace (mesh : EnhancedMesh n Ω) :
    CompleteSpace (piecewiseConstantSpace mesh) :=
  FiniteDimensional.completeSpace ℝ (piecewiseConstantSpace mesh)

/-- Orthogonal `L^2(Ω)` projection `Π_h : L^2(Ω) →L[ℝ] W_h` onto `piecewiseConstantSpace mesh`. -/
def pressureProj (mesh : EnhancedMesh n Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      piecewiseConstantSpace mesh :=
  (piecewiseConstantSpace mesh).orthogonalProjectionOnto

/-- Value of the `L^2(Ω)` orthogonal projection `Π_h p` viewed in `L^2(Ω)`. -/
def pressureProjVal (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (pressureProj mesh p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))

/-- Definitional unfolding of `pressureProjVal`. -/
theorem pressureProjVal_def (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    pressureProjVal mesh p = (piecewiseConstantSpace mesh).starProjection p := by rfl

/-- `pressureProjVal mesh p` lies in `piecewiseConstantSpace mesh`. -/
theorem pressureProjVal_mem (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    pressureProjVal mesh p ∈ piecewiseConstantSpace mesh := (pressureProj mesh p).2

/-- Galerkin orthogonality `(p - Π_h p, q)_Ω = 0` for all `q ∈ W_h`. -/
theorem inner_sub_pressureProjVal_eq_zero (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hq : q ∈ piecewiseConstantSpace mesh) :
    ⟪p - pressureProjVal mesh p, q⟫_ℝ = 0 :=
  (piecewiseConstantSpace mesh).starProjection_inner_eq_zero p q hq

private def cellAvgSumLp (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  ∑ T : mesh.Elem, ((mesh.cell T).measure⁻¹ *
    ∫ y in ((mesh.cell T).openSet : Set (Vec n)), (p : Vec n → ℝ) y) • cellIndicator mesh T

private lemma pressureProjVal_eq_cellAvgSumLp (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) :
    pressureProjVal mesh p = cellAvgSumLp mesh p := by
  rw [pressureProjVal_def]
  refine (piecewiseConstantSpace mesh).eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun T _ ↦
      Submodule.smul_mem _ _ (cellIndicator_mem_piecewiseConstantSpace mesh T)) fun q hq ↦ ?_
  induction hq using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨K, rfl⟩
    rw [inner_sub_left, inner_cellIndicator_right, cellAvgSumLp, sum_inner]
    simp_rw [real_inner_smul_left]; rw [Finset.sum_eq_single K]
    · rw [inner_cellIndicator_self, mul_right_comm,
        inv_mul_cancel₀ (mesh.cell K).measure_pos.ne', one_mul, sub_self]
    · intro T _ hne; rw [inner_cellIndicator_of_ne mesh hne, mul_zero]
    · intro hK; exact absurd (Finset.mem_univ K) hK
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

private lemma coeFn_sum_cellIndicator (mesh : EnhancedMesh n Ω) (c : mesh.Elem → ℝ)
    (s : Finset mesh.Elem) :
    ((∑ T ∈ s, c T • cellIndicator mesh T :
        Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) : Vec n → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Vec n))]
        fun x ↦ ∑ T ∈ s, by classical exact if x ∈ (mesh.cell T).openSet then c T else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hind : (cellIndicator mesh a : Vec n → ℝ) =ᵐ[volume.restrict (Ω : Set (Vec n))]
        ((mesh.cell a).openSet : Set (Vec n)).indicator 1 := by
      rw [cellIndicator_def]; exact indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_add (c a • cellIndicator mesh a) (∑ T ∈ s, c T • cellIndicator mesh T),
      Lp.coeFn_smul (c a) (cellIndicator mesh a), hind, ih] with x hadd hsmul ha_ind hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      SetLike.mem_coe] at hadd hsmul ha_ind ⊢
    rw [hadd, hsmul, ha_ind, hih]; split_ifs <;> simp

/-- Almost-everywhere cell-average formula for `pressureProjVal mesh p` on `Ω`. -/
theorem pressureProjVal_coeFn_ae (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (pressureProjVal mesh p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x ↦ ∑ T : mesh.Elem, by classical
          exact if x ∈ (mesh.cell T).openSet then (mesh.cell T).measure⁻¹ *
            ∫ y in ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              (p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y else 0 := by
  rw [pressureProjVal_eq_cellAvgSumLp]; exact coeFn_sum_cellIndicator mesh _ Finset.univ

private lemma pressureProjVal_coeFn_ae_on_cell (mesh : EnhancedMesh n Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) (T : mesh.Elem) :
    ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      (pressureProjVal mesh p : Vec n → ℝ) x = (mesh.cell T).measure⁻¹ *
        ∫ y in ((mesh.cell T).openSet : Set (Vec n)), (p : Vec n → ℝ) y := by
  classical
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) (pressureProjVal_coeFn_ae mesh p),
    ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hx hxT
  rw [hx, Finset.sum_eq_single T]
  · exact ite_eq_left hxT
  · intro K _ hne
    exact ite_eq_right (Set.disjoint_left.mp (mesh.pairwise_disjoint hne.symm) hxT)
  · intro hT; exact absurd (Finset.mem_univ T) hT

end PressureSpace

/-! ### 2. Piecewise-C¹ Functions and Pressure Approximation Estimates -/

section PressureApprox

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma convex_closedBox {m : ℕ} (a b : Fin m → ℝ) : Convex ℝ (closedBox a b) := by
  intro x hx y hy c d hc hd hcd
  rw [mem_closedBox_iff]; intro i
  have hxi := mem_closedBox_iff.mp hx i; have hyi := mem_closedBox_iff.mp hy i
  have ha : a i = c * a i + d * a i := by linear_combination -a i * hcd
  have hb : b i = c * b i + d * b i := by linear_combination -b i * hcd
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩

private lemma uniqueDiffOn_cell_closedSet (T : RectCell n) : UniqueDiffOn ℝ T.closedSet := by
  refine uniqueDiffOn_convex (by rw [RectCell.closedSet_def]; exact convex_closedBox T.lo T.hi) ?_
  obtain ⟨x, hx⟩ := nonempty_openBox T.lt
  exact ⟨x, interior_maximal T.openSet_subset_closedSet T.openSet.isOpen
    (by rwa [RectCell.openSet_def])⟩

private lemma hasFDerivAt_of_contDiffOn_cell {T : RectCell n} {g : Vec n → ℝ}
    (hg : ContDiffOn ℝ 1 g T.closedSet) {x : Vec n} (hx : x ∈ T.openSet) :
    HasFDerivAt g (fderivWithin ℝ g T.closedSet x) x :=
  (hg.differentiableOn one_ne_zero x (T.openSet_subset_closedSet hx)).hasFDerivWithinAt.hasFDerivAt
    (Filter.mem_of_superset (T.openSet.isOpen.mem_nhds hx) T.openSet_subset_closedSet)

private lemma fderivWithin_eq_fderiv_of_contDiffOn_cell {T : RectCell n} {g : Vec n → ℝ}
    (hg : ContDiffOn ℝ 1 g T.closedSet) {x : Vec n} (hx : x ∈ T.openSet) :
    fderivWithin ℝ g T.closedSet x = fderiv ℝ g x :=
  (hasFDerivAt_of_contDiffOn_cell hg hx).fderiv.symm

/-- Predicate stating that `p : ℝ^{n+1} → ℝ` is continuously differentiable up to the boundary on
every closed cell of `mesh` (allowing gradient kinks across faces while staying continuous). -/
def IsPiecewiseC1OnMesh (mesh : EnhancedMesh n Ω) (p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  ∀ T : mesh.Elem, ContDiffOn ℝ 1 p (mesh.cell T).closedSet

/-- Definitional unfolding of `IsPiecewiseC1OnMesh`. -/
@[grind =]
theorem isPiecewiseC1OnMesh_iff (mesh : EnhancedMesh n Ω)
    (p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsPiecewiseC1OnMesh mesh p ↔ ∀ T : mesh.Elem, ContDiffOn ℝ 1 p (mesh.cell T).closedSet := by
  rfl

/-- Every globally `C^1` function satisfies `IsPiecewiseC1OnMesh mesh p`. -/
theorem isPiecewiseC1OnMesh_of_contDiff (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : ContDiff ℝ 1 p) :
    IsPiecewiseC1OnMesh mesh p := fun _ ↦ hp.contDiffOn

/-- `C^1` regularity of `p` on each closed cell under `IsPiecewiseC1OnMesh`. -/
theorem IsPiecewiseC1OnMesh.contDiffOn_cell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem) :
    ContDiffOn ℝ 1 p (mesh.cell T).closedSet := hp T

/-- Continuity of `p` on each closed cell under `IsPiecewiseC1OnMesh`. -/
theorem IsPiecewiseC1OnMesh.continuousOn_cell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem) :
    ContinuousOn p (mesh.cell T).closedSet := (hp T).continuousOn

/-- Continuity of the cellwise derivative `fderivWithin ℝ p (mesh.cell T).closedSet` on `T`. -/
theorem IsPiecewiseC1OnMesh.continuousOn_fderivWithin_cell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem) :
    ContinuousOn (fderivWithin ℝ p (mesh.cell T).closedSet) (mesh.cell T).closedSet :=
  (hp T).continuousOn_fderivWithin (uniqueDiffOn_cell_closedSet (mesh.cell T)) le_rfl

/-- Fréchet differentiability of `p` within each closed cell under `IsPiecewiseC1OnMesh`. -/
theorem IsPiecewiseC1OnMesh.hasFDerivWithinAt_cell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (mesh.cell T).closedSet) :
    HasFDerivWithinAt p (fderivWithin ℝ p (mesh.cell T).closedSet x) (mesh.cell T).closedSet x :=
  ((hp T).differentiableOn one_ne_zero x hx).hasFDerivWithinAt

/-- Ambient Fréchet differentiability of `p` on each open cell under `IsPiecewiseC1OnMesh`. -/
theorem IsPiecewiseC1OnMesh.hasFDerivAt_openCell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (mesh.cell T).openSet) :
    HasFDerivAt p (fderiv ℝ p x) x := by
  have h := hasFDerivAt_of_contDiffOn_cell (hp T) hx; rwa [h.fderiv]

/-- On every open cell, the cellwise Fréchet derivative agrees with the ambient `fderiv ℝ p`. -/
theorem IsPiecewiseC1OnMesh.fderivWithin_eq_fderiv_openCell {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) (T : mesh.Elem)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (mesh.cell T).openSet) :
    fderivWithin ℝ p (mesh.cell T).closedSet x = fderiv ℝ p x :=
  fderivWithin_eq_fderiv_of_contDiffOn_cell (hp T) hx

/-- Broken piecewise-`C^1` predicate on `mesh`: on each open cell `T`, `p` agrees with a function
`g ∈ C^1(T.closedSet)`, allowing both value jumps and gradient kinks across cell faces. -/
def IsBrokenPiecewiseC1OnMesh (mesh : EnhancedMesh n Ω)
    (p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  ∀ T : mesh.Elem, ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
    EqOn p g ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
    ContDiffOn ℝ 1 g (mesh.cell T).closedSet

/-- Definitional unfolding of `IsBrokenPiecewiseC1OnMesh`. -/
@[grind =]
theorem isBrokenPiecewiseC1OnMesh_iff (mesh : EnhancedMesh n Ω)
    (p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsBrokenPiecewiseC1OnMesh mesh p ↔
      ∀ T : mesh.Elem, ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        EqOn p g ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        ContDiffOn ℝ 1 g (mesh.cell T).closedSet := by rfl

/-- Every continuous piecewise-`C^1` function on `mesh` is broken piecewise-`C^1`. -/
theorem IsPiecewiseC1OnMesh.toBroken {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) :
    IsBrokenPiecewiseC1OnMesh mesh p := fun T ↦ ⟨p, eqOn_refl _ _, hp T⟩

/-- Every globally `C^1` function satisfies `IsBrokenPiecewiseC1OnMesh mesh p`. -/
theorem isBrokenPiecewiseC1OnMesh_of_contDiff (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : ContDiff ℝ 1 p) :
    IsBrokenPiecewiseC1OnMesh mesh p := (isPiecewiseC1OnMesh_of_contDiff mesh hp).toBroken

private lemma memLp_of_continuousOn_cell (T : RectCell n) {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : ContinuousOn f T.closedSet) :
    MemLp f 2 (volume.restrict (T.openSet : Set (Vec n))) := by
  have := finiteMeasure_cell T
  obtain ⟨C, hC⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hf
  exact MemLp.of_bound
    ((hf.mono T.openSet_subset_closedSet).aestronglyMeasurable T.openSet.isOpen.measurableSet) C
    ((ae_restrict_mem T.openSet.isOpen.measurableSet).mono fun x hx ↦
      hC x (T.openSet_subset_closedSet hx))

private lemma ae_eq_iUnion_cells_local (mesh : EnhancedMesh n Ω) :
    (Ω : Set (Vec n)) =ᵐ[volume] ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) :=
  ae_eq_set.mpr ⟨mesh.cover_ae, by
    rw [sdiff_eq_empty.mpr (Set.iUnion_subset fun T ↦
      SetLike.coe_subset_coe.mpr (mesh.cell_subset T)), measure_empty]⟩

private lemma memLp_of_broken_continuousOn (mesh : EnhancedMesh n Ω)
    {E : Type*} [NormedAddCommGroup E] {f : Vec n → E}
    (hf : ∀ T : mesh.Elem, ∃ g : Vec n → E,
      EqOn f g ((mesh.cell T).openSet : Set (Vec n)) ∧ ContinuousOn g (mesh.cell T).closedSet) :
    MemLp f 2 (volume.restrict (Ω : Set (Vec n))) := by
  have := finiteMeasure_domain mesh
  choose g hg_eq hg_cont using hf
  choose C hC using fun T : mesh.Elem ↦
    (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn (hg_cont T)
  have haesm : AEStronglyMeasurable f (volume.restrict (Ω : Set (Vec n))) := by
    rw [Measure.restrict_congr_set (ae_eq_iUnion_cells_local mesh), aestronglyMeasurable_iUnion_iff]
    intro T
    refine (memLp_of_continuousOn_cell (mesh.cell T) (hg_cont T)).aestronglyMeasurable.congr
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono
        fun _ hx ↦ (hg_eq T hx).symm)
  refine MemLp.of_bound haesm (Finset.univ.sup' Finset.univ_nonempty fun T ↦ max (C T) 0) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (by convert mesh.cover_ae using 2)] with x hx hΩ
  rcases Set.mem_iUnion.mp (by by_contra hnot; exact hx ⟨hΩ, hnot⟩) with ⟨T, hxT⟩
  rw [hg_eq T hxT]
  exact (hC T x ((mesh.cell T).openSet_subset_closedSet hxT)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun K ↦ max (C K) 0) (Finset.mem_univ T)))

/-- Every broken piecewise-`C^1` function on `mesh` belongs to `L^2(Ω)`. -/
theorem IsBrokenPiecewiseC1OnMesh.memLp {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p) :
    MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  memLp_of_broken_continuousOn mesh fun T ↦ let ⟨g, hEq, hg⟩ := hp T; ⟨g, hEq, hg.continuousOn⟩

/-- Every function satisfying `IsPiecewiseC1OnMesh mesh p` belongs to `L^2(Ω)`. -/
theorem IsPiecewiseC1OnMesh.memLp {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) :
    MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  hp.toBroken.memLp

/-- Each squared partial derivative `(∂_i p)^2` of a broken piecewise-`C^1` function is integrable
on `Ω`. -/
theorem IsBrokenPiecewiseC1OnMesh.integrableOn_partial_sq {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p)
    (i : Fin (n + 1)) :
    IntegrableOn (fun x ↦ (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
  have := finiteMeasure_domain mesh
  refine (memLp_of_broken_continuousOn mesh fun T ↦ ?_).integrable one_le_two
  obtain ⟨g, hEq, hg⟩ := hp T
  refine ⟨fun x ↦ (fderivWithin ℝ g (mesh.cell T).closedSet x (EuclideanSpace.single i 1)) ^ 2,
    fun x hx ↦ ?_, ?_⟩
  · have hfd : HasFDerivAt p (fderivWithin ℝ g (mesh.cell T).closedSet x) x :=
      (hasFDerivAt_of_contDiffOn_cell hg hx).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((mesh.cell T).openSet.isOpen.mem_nhds hx) hEq)
    dsimp only; rw [hfd.fderiv]
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      (hg.continuousOn_fderivWithin (uniqueDiffOn_cell_closedSet (mesh.cell T)) le_rfl)).pow 2

/-- Each squared partial derivative `(∂_i p)^2` of a piecewise-`C^1` function is integrable. -/
theorem IsPiecewiseC1OnMesh.integrableOn_partial_sq {mesh : EnhancedMesh n Ω}
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p)
    (i : Fin (n + 1)) :
    IntegrableOn (fun x ↦ (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
  hp.toBroken.integrableOn_partial_sq i

private lemma cell_poincare_of_contDiffOn (T : RectCell n) {g : Vec n → ℝ}
    (hg : ContDiffOn ℝ 1 g T.closedSet) :
    ∫ x in (T.openSet : Set (Vec n)),
      (g x - T.measure⁻¹ * ∫ z in (T.openSet : Set (Vec n)), g z) ^ 2 ≤
      ∑ i : Fin (n + 1), (T.side i) ^ 2 *
        ∫ x in (T.openSet : Set (Vec n)), (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  have := finiteMeasure_cell T
  have hg_cont : ContinuousOn g T.closedSet := hg.continuousOn
  have hdf_cont : ContinuousOn (fderivWithin ℝ g T.closedSet) T.closedSet :=
    hg.continuousOn_fderivWithin (uniqueDiffOn_cell_closedSet T) le_rfl
  obtain ⟨C, hC⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hg_cont
  let B : ℝ := max C 0
  have hB : ∀ x ∈ T.closedSet, ‖g x‖ ≤ B := fun x hx ↦ (hC x hx).trans (le_max_left C 0)
  let θ : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) + 2))⁻¹
  let a : ℕ → Fin (n + 1) → ℝ := fun k i ↦ T.lo i + θ k * T.side i
  let b : ℕ → Fin (n + 1) → ℝ := fun k i ↦ T.hi i - θ k * T.side i
  have hθ_pos : ∀ k, 0 < θ k := fun _ ↦ by positivity
  have hθ_lt : ∀ k, 2 * θ k < 1 := fun k ↦ by
    dsimp only [θ]; rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))]; linarith
  have hside_k : ∀ k i, b k i - a k i = (1 - 2 * θ k) * T.side i := fun k i ↦ by
    dsimp only [a, b]; rw [RectCell.side_def]; ring
  have hab_k : ∀ k i, a k i < b k i := fun k i ↦ by
    rw [← sub_pos, hside_k k i]; exact mul_pos (sub_pos.mpr (hθ_lt k)) (T.side_pos i)
  have hclosed_sub : ∀ k, closedBox (a k) (b k) ⊆ (T.openSet : Set (Vec n)) := fun k x hx ↦ by
    rw [SetLike.mem_coe, T.mem_openSet_iff]; intro i
    have hi := mem_closedBox_iff.mp hx i
    have hpos := mul_pos (hθ_pos k) (T.side_pos i)
    exact ⟨by dsimp only [a] at hi; linarith, by dsimp only [b] at hi; linarith⟩
  have hopen_sub : ∀ k, (openBox (a k) (b k) : Set (Vec n)) ⊆ (T.openSet : Set (Vec n)) :=
    fun k ↦ (openBox_subset_closedBox (a k) (b k)).trans (hclosed_sub k)
  have hrew : ∀ (k : ℕ) (f : Vec n → ℝ), (∫ z in (openBox (a k) (b k) : Set (Vec n)), f z) =
      ∫ z in (T.openSet : Set (Vec n)), (openBox (a k) (b k) : Set (Vec n)).indicator f z :=
    fun k _ ↦ by rw [setIntegral_indicator (openBox (a k) (b k)).isOpen.measurableSet,
      inter_eq_self_of_subset_right (hopen_sub k)]
  have hint_partial : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2) (T.openSet : Set (Vec n)) volume :=
    fun i ↦ by
      refine ((memLp_of_continuousOn_cell T (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf_cont).pow 2)).integrable
        one_le_two).congr ?_
      filter_upwards [ae_restrict_mem T.openSet.isOpen.measurableSet] with x hx
      dsimp only [Function.comp_apply, Pi.pow_apply, ContinuousLinearMap.apply_apply]
      rw [fderivWithin_eq_fderiv_of_contDiffOn_cell hg hx]
  have hstep : ∀ k : ℕ,
      ∫ x in (openBox (a k) (b k) : Set (Vec n)),
        (g x - (∏ i : Fin (n + 1), (b k i - a k i))⁻¹ *
          ∫ z in (openBox (a k) (b k) : Set (Vec n)), g z) ^ 2 ≤
        ∑ i : Fin (n + 1), (T.side i) ^ 2 *
          ∫ x in (T.openSet : Set (Vec n)), (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := by
    intro k
    refine (openBox_integral_sub_avg_sq_le (hab_k k)
      (hg_cont.mono ((hclosed_sub k).trans T.openSet_subset_closedSet))
      ((hdf_cont.mono ((hclosed_sub k).trans T.openSet_subset_closedSet)).congr fun x hx ↦
        (fderivWithin_eq_fderiv_of_contDiffOn_cell hg (hclosed_sub k hx)).symm)
      (fun x hx ↦ by
        have h := hasFDerivAt_of_contDiffOn_cell hg (hclosed_sub k hx); rwa [h.fderiv])).trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_
        (setIntegral_mono_set (hint_partial i) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun x hx ↦ hopen_sub k hx))
        (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    rw [hside_k k i]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hθ_lt k).le) (T.side_pos i).le)
      (by nlinarith [hθ_pos k, T.side_pos i]) 2
  have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hmem_ev : ∀ x ∈ (T.openSet : Set (Vec n)),
      ∀ᶠ k in Filter.atTop, x ∈ (openBox (a k) (b k) : Set (Vec n)) := fun x hx ↦ by
    refine (Filter.eventually_all.mpr fun i ↦ ?_).mono fun k hk ↦ mem_openBox_iff.mpr hk
    have hi := (T.mem_openSet_iff.mp hx) i
    exact ((by simpa [a] using tendsto_const_nhds.add (hθ_tendsto.mul_const (T.side i)) :
        Filter.Tendsto (fun k ↦ a k i) Filter.atTop (nhds (T.lo i))).eventually
          (gt_mem_nhds hi.1)).and
      ((by simpa [b] using tendsto_const_nhds.sub (hθ_tendsto.mul_const (T.side i)) :
        Filter.Tendsto (fun k ↦ b k i) Filter.atTop (nhds (T.hi i))).eventually (lt_mem_nhds hi.2))
  have hg_aem := (memLp_of_continuousOn_cell T hg_cont).aestronglyMeasurable
  have hint_g_tendsto : Filter.Tendsto (fun k ↦ ∫ z in (openBox (a k) (b k) : Set (Vec n)), g z)
      Filter.atTop (nhds (∫ z in (T.openSet : Set (Vec n)), g z)) := by
    simp_rw [hrew _ g]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun k ↦ hg_aem.indicator (openBox (a k) (b k)).isOpen.measurableSet)
      (integrable_const B) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem T.openSet.isOpen.measurableSet] with z hz
      rw [norm_indicator_eq_indicator_norm, Set.indicator_apply]; split_ifs
      · exact hB z (T.openSet_subset_closedSet hz)
      · exact le_max_right C 0
    · filter_upwards [ae_restrict_mem T.openSet.isOpen.measurableSet] with z hz
      exact tendsto_const_nhds.congr' ((hmem_ev z hz).mono fun k hk ↦ (indicator_of_mem hk g).symm)
  have hmeas_tendsto : Filter.Tendsto (fun k ↦ (∏ i : Fin (n + 1), (b k i - a k i))⁻¹)
      Filter.atTop (nhds T.measure⁻¹) := by
    have hmeas_k : ∀ k, ∏ i : Fin (n + 1), (b k i - a k i) = (1 - 2 * θ k) ^ (n + 1) * T.measure :=
      fun k ↦ by simp_rw [hside_k k]; rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, RectCell.measure_def]
    simp_rw [hmeas_k]
    exact (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hθ_tendsto.const_mul 2)).pow (n + 1)).mul_const T.measure :
      Filter.Tendsto _ Filter.atTop (nhds T.measure)).inv₀ T.measure_pos.ne'
  let m : ℕ → ℝ := fun k ↦
    (∏ i : Fin (n + 1), (b k i - a k i))⁻¹ * ∫ z in (openBox (a k) (b k) : Set (Vec n)), g z
  have hm_bound : ∀ k, ‖m k‖ ≤ B := fun k ↦ by
    have hpos : 0 < ∏ i, (b k i - a k i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab_k k i)
    have hbd : ‖∫ z in (openBox (a k) (b k) : Set (Vec n)), g z‖ ≤ B * ∏ i, (b k i - a k i) := by
      have hreal : volume.real (openBox (a k) (b k) : Set (Vec n)) = ∏ i, (b k i - a k i) := by
        rw [measureReal_def, volume_openBox_of_le fun i ↦ (hab_k k i).le,
          ENNReal.toReal_ofReal hpos.le]
      rw [← hreal]
      exact norm_setIntegral_le_of_norm_le_const (volume_openBox_ne_top (a k) (b k)).lt_top
        fun z hz ↦ hB z (T.openSet_subset_closedSet (hopen_sub k hz))
    dsimp only [m]; rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])
  have hlhs_tendsto : Filter.Tendsto
      (fun k ↦ ∫ x in (openBox (a k) (b k) : Set (Vec n)), (g x - m k) ^ 2)
      Filter.atTop (nhds (∫ x in (T.openSet : Set (Vec n)),
        (g x - T.measure⁻¹ * ∫ z in (T.openSet : Set (Vec n)), g z) ^ 2)) := by
    simp_rw [hrew _ (fun x ↦ (g x - m _) ^ 2)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
      (fun k ↦ ((hg_aem.sub aestronglyMeasurable_const).pow 2).indicator
        (openBox (a k) (b k)).isOpen.measurableSet) (integrable_const ((2 * B) ^ 2)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem T.openSet.isOpen.measurableSet] with x hx
      rw [norm_indicator_eq_indicator_norm, Set.indicator_apply]; split_ifs
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          ((add_le_add (hB x (T.openSet_subset_closedSet hx)) (hm_bound k)).trans_eq (by ring))) 2
      · exact sq_nonneg _
    · filter_upwards [ae_restrict_mem T.openSet.isOpen.measurableSet] with x hx
      exact ((tendsto_const_nhds.sub (hmeas_tendsto.mul hint_g_tendsto)).pow 2).congr'
        ((hmem_ev x hx).mono fun k hk ↦ (indicator_of_mem hk _).symm)
  exact le_of_tendsto hlhs_tendsto (Filter.Eventually.of_forall hstep)

private lemma integrableOn_pressure_err_sq (mesh : EnhancedMesh n Ω) {p : Vec n → ℝ}
    (hp : IsBrokenPiecewiseC1OnMesh mesh p) :
    IntegrableOn (fun x ↦ ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2)
      (Ω : Set (Vec n)) volume := by
  let pLp := hp.memLp.toLp p
  refine (L2.integrable_inner (𝕜 := ℝ) (pLp - pressureProjVal mesh pLp)
    (pLp - pressureProjVal mesh pLp)).congr ?_
  filter_upwards [Lp.coeFn_sub pLp (pressureProjVal mesh pLp), hp.memLp.coeFn_toLp] with x hx1 hx2
  simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, real_inner_self_eq_norm_sq]

private lemma cell_pressure_proj_err_sq_le (mesh : EnhancedMesh n Ω) {p : Vec n → ℝ}
    (hp : IsBrokenPiecewiseC1OnMesh mesh p) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
          ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
            (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 := by
  obtain ⟨g, hEq, hg⟩ := hp T
  have hcell_int : ∫ y in ((mesh.cell T).openSet : Set (Vec n)),
      (hp.memLp.toLp p : Vec n → ℝ) y = ∫ y in ((mesh.cell T).openSet : Set (Vec n)), g y :=
    integral_congr_ae <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) hp.memLp.coeFn_toLp,
        ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with y hy hyT
      rw [hy, hEq hyT]
  rw [integral_congr_ae (by
    filter_upwards [pressureProjVal_coeFn_ae_on_cell mesh (hp.memLp.toLp p) T,
      ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hx hxT
    rw [hx, hcell_int, hEq hxT, Real.norm_eq_abs, sq_abs])]
  refine (cell_poincare_of_contDiffOn (mesh.cell T) hg).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 =
      ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 from
    setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet fun x hx ↦ by
      have hfg := hasFDerivAt_of_contDiffOn_cell hg hx
      have hfp := hfg.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((mesh.cell T).openSet.isOpen.mem_nhds hx) hEq)
      rw [hfg.fderiv, hfp.fderiv]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((mesh.cell T).side_pos i).le
    (((mesh.cell T).side_le_meshSize i).trans (mesh.cell_meshSize_le T)) 2)
    (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma subcollection_pressure_proj_err_sq_le (mesh : EnhancedMesh n Ω) {p : Vec n → ℝ}
    (hp : IsBrokenPiecewiseC1OnMesh mesh p) (s : Finset mesh.Elem) :
    ∫ x in ⋃ T ∈ s, ((mesh.cell T).openSet : Set (Vec n)),
      ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
          ∫ x in ⋃ T ∈ s, ((mesh.cell T).openSet : Set (Vec n)),
            (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 := by
  have hsplit : ∀ {f : Vec n → ℝ}, IntegrableOn f (Ω : Set (Vec n)) volume →
      ∫ x in ⋃ T ∈ s, ((mesh.cell T).openSet : Set (Vec n)), f x =
        ∑ T ∈ s, ∫ x in ((mesh.cell T).openSet : Set (Vec n)), f x :=
    fun hf ↦ integral_biUnion_finset s (fun T _ ↦ (mesh.cell T).openSet.isOpen.measurableSet)
      (fun T₁ _ T₂ _ hne ↦ mesh.pairwise_disjoint hne)
      (fun T _ ↦ hf.mono_set (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)))
  rw [hsplit (integrableOn_pressure_err_sq mesh hp)]
  refine (Finset.sum_le_sum fun T _ ↦ cell_pressure_proj_err_sq_le mesh hp T).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hsplit (hp.integrableOn_partial_sq i)).symm

/-- Global squared `L^2(Ω)` pressure projection error estimate for broken piecewise-`C^1` functions
(allowing value jumps and gradient kinks across faces). -/
theorem pressureProjVal_sub_norm_sq_le_of_broken (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p) :
    ‖hp.memLp.toLp p - pressureProjVal mesh (hp.memLp.toLp p)‖ ^ 2 ≤
      mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 := by
  let pLp := hp.memLp.toLp p
  have haeΩ : (Ω : Set (Vec n)) =ᵐ[volume]
      ⋃ T ∈ (Finset.univ : Finset mesh.Elem), ((mesh.cell T).openSet : Set (Vec n)) := by
    simpa only [Finset.mem_univ, iUnion_true] using ae_eq_iUnion_cells_local mesh
  have hnorm : ‖pLp - pressureProjVal mesh pLp‖ ^ 2 =
      ∫ x in (Ω : Set (Vec n)), ‖p x - (pressureProjVal mesh pLp) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub pLp (pressureProjVal mesh pLp), hp.memLp.coeFn_toLp] with x hx1 hx2
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, real_inner_self_eq_norm_sq]
  rw [hnorm, setIntegral_congr_set haeΩ]; simp_rw [setIntegral_congr_set haeΩ]
  exact subcollection_pressure_proj_err_sq_le mesh hp Finset.univ

/-- Global `L^2(Ω)` pressure projection error estimate for broken piecewise-`C^1` functions. -/
theorem pressureProjVal_sub_norm_le_of_broken (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p) :
    ‖hp.memLp.toLp p - pressureProjVal mesh (hp.memLp.toLp p)‖ ≤
      mesh.meshSize * Real.sqrt (∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq mesh.meshSize_pos.le,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (pressureProjVal_sub_norm_sq_le_of_broken mesh hp)

/-- Interface-strip `L^2(Ω^*)` pressure projection error for broken piecewise-`C^1` functions. -/
theorem pressureProjVal_sub_interfaceStrip_le_of_broken (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p) :
    ∫ x in mesh.interfaceStrip, ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
      mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
        ∫ x in mesh.interfaceStrip, (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  rw [show mesh.interfaceStrip = ⋃ T ∈ Finset.univ.filter mesh.isInterfaceCell,
      ((mesh.cell T).openSet : Set (Vec n)) by ext x; simp [EnhancedMesh.interfaceStrip_def]]
  exact subcollection_pressure_proj_err_sq_le mesh hp (Finset.univ.filter mesh.isInterfaceCell)

/-- Interface-strip `L^2(Ω^*)` pressure projection error bound for broken piecewise-`C^1` functions
under a uniform gradient bound `M` on `Ω^*`. -/
theorem pressureProjVal_sub_interfaceStrip_le_of_grad_bound_of_broken (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsBrokenPiecewiseC1OnMesh mesh p) {M : ℝ}
    (hM : ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1), (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 ≤ M ^ 2) :
    ∫ x in mesh.interfaceStrip, ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
      mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * M ^ 2 := by
  have hint_i : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2) mesh.interfaceStrip volume :=
    fun i ↦ (hp.integrableOn_partial_sq i).mono_set (by
      rw [EnhancedMesh.interfaceStrip_def]; exact Set.iUnion_subset fun T ↦
        Set.iUnion_subset fun _ ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T))
  have hsum_le : ∑ i : Fin (n + 1),
      ∫ x in mesh.interfaceStrip, (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 ≤
      mesh.interfaceStripMeasure * M ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
    refine (setIntegral_mono_on (integrable_finsetSum _ fun i _ ↦ hint_i i)
      (integrableOn_const (by rw [mesh.volume_interfaceStrip]; exact ENNReal.ofReal_ne_top))
      (by rw [EnhancedMesh.interfaceStrip_def]; exact MeasurableSet.iUnion fun T ↦
        MeasurableSet.iUnion fun _ ↦ (mesh.cell T).openSet.isOpen.measurableSet) hM).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, mesh.volume_interfaceStrip,
      ENNReal.toReal_ofReal mesh.interfaceStripMeasure_nonneg]
  exact (pressureProjVal_sub_interfaceStrip_le_of_broken mesh hp).trans
    ((mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by ring))

/-- Global squared `L^2(Ω)` pressure projection error estimate `‖p - Π_h p‖^2 ≤ h^2 ‖∇p‖^2`. -/
theorem pressureProjVal_sub_norm_sq_le (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) :
    ‖hp.memLp.toLp p - pressureProjVal mesh (hp.memLp.toLp p)‖ ^ 2 ≤
      mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 :=
  pressureProjVal_sub_norm_sq_le_of_broken mesh hp.toBroken

/-- Global `L^2(Ω)` pressure projection error estimate `‖p - Π_h p‖ ≤ h ‖∇p‖`. -/
theorem pressureProjVal_sub_norm_le (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) :
    ‖hp.memLp.toLp p - pressureProjVal mesh (hp.memLp.toLp p)‖ ≤
      mesh.meshSize * Real.sqrt (∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2) :=
  pressureProjVal_sub_norm_le_of_broken mesh hp.toBroken

/-- Interface-strip `L^2(Ω^*)` pressure projection error estimate. -/
theorem pressureProjVal_sub_interfaceStrip_le (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) :
    ∫ x in mesh.interfaceStrip, ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
      mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
        ∫ x in mesh.interfaceStrip, (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 :=
  pressureProjVal_sub_interfaceStrip_le_of_broken mesh hp.toBroken

/-- Interface-strip `L^2(Ω^*)` pressure projection error bound under a uniform gradient bound. -/
theorem pressureProjVal_sub_interfaceStrip_le_of_grad_bound (mesh : EnhancedMesh n Ω)
    {p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hp : IsPiecewiseC1OnMesh mesh p) {M : ℝ}
    (hM : ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1), (fderiv ℝ p x (EuclideanSpace.single i 1)) ^ 2 ≤ M ^ 2) :
    ∫ x in mesh.interfaceStrip, ‖p x - (pressureProjVal mesh (hp.memLp.toLp p)) x‖ ^ 2 ≤
      mesh.meshSize ^ 2 * mesh.interfaceStripMeasure * M ^ 2 :=
  pressureProjVal_sub_interfaceStrip_le_of_grad_bound_of_broken mesh hp.toBroken hM

/-- Concrete witness showing `IsPiecewiseC1OnMesh` admits a gradient kink across `x₀ = 1/2`. -/
theorem isPiecewiseC1OnMesh_abs_interface_twoBlock :
    IsPiecewiseC1OnMesh twoBlockNonMatchingMesh
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - 1 / 2|) := by
  intro T
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hL : ∀ k : Fin 3, (twoBlockNonMatchingMesh.cell k).hi 0 = 1 / 2 →
      ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - 1 / 2|)
        (twoBlockNonMatchingMesh.cell k).closedSet := fun k hk ↦
    ((contDiff_const (c := (1 / 2 : ℝ))).sub hproj).contDiffOn.congr fun x hx ↦ by
      have h0 := ((twoBlockNonMatchingMesh.cell k).mem_closedSet_iff.mp hx) 0
      rw [abs_of_nonpos (by linarith [h0.2, hk])]; ring
  fin_cases T
  · exact hL 0 (by simp [twoBlockNonMatchingMesh])
  · exact hL 1 (by simp [twoBlockNonMatchingMesh])
  · refine (hproj.sub (contDiff_const (c := (1 / 2 : ℝ)))).contDiffOn.congr fun x hx ↦ ?_
    have h0 := ((twoBlockNonMatchingMesh.cell (2 : Fin 3)).mem_closedSet_iff.mp hx) 0
    simp [twoBlockNonMatchingMesh] at h0; rw [abs_of_nonneg (by linarith)]

/-- Concrete witness showing `IsBrokenPiecewiseC1OnMesh` admits a face jump across `x₀ = 1/2`. -/
theorem isBrokenPiecewiseC1OnMesh_step_interface_twoBlock :
    IsBrokenPiecewiseC1OnMesh twoBlockNonMatchingMesh
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ if x 0 < 1 / 2 then (0 : ℝ) else 1) := by
  intro T; fin_cases T
  · exact ⟨fun _ ↦ 0, fun x hx ↦ ite_eq_left (by
      have h0 := ((twoBlockNonMatchingMesh.cell (0 : Fin 3)).mem_openSet_iff.mp hx) 0
      simp [twoBlockNonMatchingMesh] at h0; linarith), contDiffOn_const⟩
  · exact ⟨fun _ ↦ 0, fun x hx ↦ ite_eq_left (by
      have h0 := ((twoBlockNonMatchingMesh.cell (1 : Fin 3)).mem_openSet_iff.mp hx) 0
      simp [twoBlockNonMatchingMesh] at h0; linarith), contDiffOn_const⟩
  · exact ⟨fun _ ↦ 1, fun x hx ↦ ite_eq_right (not_lt.mpr (by
      have h0 := ((twoBlockNonMatchingMesh.cell (2 : Fin 3)).mem_openSet_iff.mp hx) 0
      simp [twoBlockNonMatchingMesh] at h0; linarith)), contDiffOn_const⟩

end PressureApprox

/-! ### 3. Enhanced Velocity Degrees of Freedom, Reconstruction, Divergence, and Boundary Flux -/

section VelocitySpace

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Sub-face normal-flux degrees of freedom `α_{T, i, ±, k}` on `mesh`. -/
abbrev FluxDof (mesh : EnhancedMesh n Ω) : Type :=
  (T : mesh.Elem) → (i : Fin (n + 1)) → (s : Bool) → mesh.FaceIdx T i s → ℝ

/-- Normal-flux conformity across every shared interior sub-face of `mesh`. -/
def IsNormalFluxConforming (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) : Prop :=
  ∀ (T₁ T₂ : mesh.Elem) (i : Fin (n + 1)),
    (mesh.cell T₁).hi i = (mesh.cell T₂).lo i →
    ∀ (k₁ : mesh.FaceIdx T₁ i true) (k₂ : mesh.FaceIdx T₂ i false),
      (mesh.facePart T₁ i true).sub k₁ = (mesh.facePart T₂ i false).sub k₂ →
      α T₁ i true k₁ = α T₂ i false k₂

/-- Definitional unfolding of `IsNormalFluxConforming`. -/
@[grind =]
theorem isNormalFluxConforming_iff (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    IsNormalFluxConforming mesh α ↔
      ∀ (T₁ T₂ : mesh.Elem) (i : Fin (n + 1)),
        (mesh.cell T₁).hi i = (mesh.cell T₂).lo i →
        ∀ (k₁ : mesh.FaceIdx T₁ i true) (k₂ : mesh.FaceIdx T₂ i false),
          (mesh.facePart T₁ i true).sub k₁ = (mesh.facePart T₂ i false).sub k₂ →
          α T₁ i true k₁ = α T₂ i false k₂ := by rfl

/-- Submodule of normal-flux-conforming degrees of freedom in `FluxDof mesh`. -/
def conformingFluxSpace (mesh : EnhancedMesh n Ω) : Submodule ℝ (FluxDof mesh) where
  carrier := {α | IsNormalFluxConforming mesh α}
  zero_mem' _ _ _ _ _ _ _ := rfl
  add_mem' {α β} hα hβ T₁ T₂ i hhi k₁ k₂ hsub := by
    simp only [Pi.add_apply, hα T₁ T₂ i hhi k₁ k₂ hsub, hβ T₁ T₂ i hhi k₁ k₂ hsub]
  smul_mem' c {α} hα T₁ T₂ i hhi k₁ k₂ hsub := by
    simp only [Pi.smul_apply, smul_eq_mul, hα T₁ T₂ i hhi k₁ k₂ hsub]

/-- Face flux lookup on face `(i, s)` of cell `T` at transverse point `y`. -/
def faceFluxAt (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact ∑ k : mesh.FaceIdx T i s, if y ∈ ((mesh.facePart T i s).sub k).set then α T i s k else 0

/-- Cell-restricted indicator value `if x ∈ T.openSet then v else 0`. -/
def onCell (mesh : EnhancedMesh n Ω) (T : mesh.Elem)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : ℝ) : ℝ := by
  classical exact if x ∈ (mesh.cell T).openSet then v else 0

/-- Definitional unfolding of `faceFluxAt`. -/
theorem faceFluxAt_def (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) :
    faceFluxAt mesh α T i s y = by
      classical
      exact ∑ k : mesh.FaceIdx T i s,
        if y ∈ ((mesh.facePart T i s).sub k).set then α T i s k else 0 := by rfl

/-- Definitional unfolding of `onCell`. -/
theorem onCell_def (mesh : EnhancedMesh n Ω) (T : mesh.Elem)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : ℝ) :
    onCell mesh T x v = by classical exact if x ∈ (mesh.cell T).openSet then v else 0 := by rfl

private lemma faceFluxAt_eq_of_mem (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (k : mesh.FaceIdx T i s) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ((mesh.facePart T i s).sub k).set) : faceFluxAt mesh α T i s y = α T i s k := by
  classical simp only [faceFluxAt]; rw [Finset.sum_eq_single k]
  · simp only [hy, ↓reduceIte]
  · intro m _ hne
    simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
      ↓reduceIte]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma abs_faceFluxAt_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) :
    |faceFluxAt mesh α T i s y| ≤ ∑ k : mesh.FaceIdx T i s, |α T i s k| := by
  classical simp only [faceFluxAt]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp)

private lemma measurable_faceFluxAt_dropCoord (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) :
    Measurable fun x : Vec n ↦ faceFluxAt mesh α T i s (dropCoord i x) := by
  classical simp only [faceFluxAt]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
      (continuous_dropCoord i)).measurableSet) measurable_const measurable_const

private lemma faceFluxAt_add (mesh : EnhancedMesh n Ω) (α β : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) :
    faceFluxAt mesh (α + β) T i s y = faceFluxAt mesh α T i s y + faceFluxAt mesh β T i s y := by
  classical simp only [faceFluxAt, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]

private lemma faceFluxAt_smul (mesh : EnhancedMesh n Ω) (c : ℝ) (α : FluxDof mesh) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin n)) :
    faceFluxAt mesh (c • α) T i s y = c * faceFluxAt mesh α T i s y := by
  classical simp only [faceFluxAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private lemma onCell_of_mem {mesh : EnhancedMesh n Ω} {T : mesh.Elem} {x : Vec n}
    (hx : x ∈ (mesh.cell T).openSet) (v : ℝ) : onCell mesh T x v = v := by
  classical simp only [onCell, hx, ↓reduceIte]

private lemma onCell_of_notMem {mesh : EnhancedMesh n Ω} {T : mesh.Elem} {x : Vec n}
    (hx : x ∉ (mesh.cell T).openSet) (v : ℝ) : onCell mesh T x v = 0 := by
  classical simp only [onCell, hx, ↓reduceIte]

private lemma measurable_onCell (mesh : EnhancedMesh n Ω) (T : mesh.Elem) {f : Vec n → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ onCell mesh T x (f x) := by
  classical exact Measurable.ite (mesh.cell T).openSet.isOpen.measurableSet hf measurable_const

private lemma measurable_coord_euclid {m : ℕ} (i : Fin m) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x i :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).measurable

private lemma memLp_restrict_cell {E : Type*} [NormedAddCommGroup E] {mesh : EnhancedMesh n Ω}
    (T : mesh.Elem) {f : Vec n → E} (hf : MemLp f 2 (volume.restrict (Ω : Set (Vec n)))) :
    MemLp f 2 (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
  hf.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)

private lemma memLp_of_measurable_bound_cell (T : RectCell n) {f : Vec n → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : MemLp f 2 (volume.restrict (T.openSet : Set (Vec n))) := by
  have := finiteMeasure_cell T
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private def coordSplit {m : ℕ} (i : Fin (m + 1)) : ℝ × EuclideanSpace ℝ (Fin m) ≃ᵐ Vec m :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans <|
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm).trans <|
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)

private lemma coordSplit_apply {m : ℕ} (i : Fin (m + 1)) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    coordSplit i p = insertCoord i p.1 p.2 := by
  ext j; refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
  · exact (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i p.1 p.2.ofLp).trans
      (insertCoord_apply_self i p.1 p.2).symm
  · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i p.1 p.2.ofLp r).trans
      (insertCoord_apply_succAbove i p.1 p.2 r).symm

private lemma measurePreserving_coordSplit {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (coordSplit i) (volume.prod volume) volume :=
  ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm).comp
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m)))

private def coordSplitSwap {m : ℕ} (i : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin m) × ℝ ≃ᵐ Vec m :=
  MeasurableEquiv.prodComm.trans (coordSplit i)

private lemma coordSplitSwap_apply {m : ℕ} (i : Fin (m + 1))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : coordSplitSwap i p = insertCoord i p.2 p.1 :=
  coordSplit_apply i (p.2, p.1)

private lemma measurePreserving_coordSplitSwap {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (coordSplitSwap i) (volume.prod volume) volume :=
  (measurePreserving_coordSplit i).comp Measure.measurePreserving_swap

/-- Pointwise enhanced-velocity field reconstructed from sub-face flux values `α`. -/
def reconstructVelocityFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ ∑ T : mesh.Elem, onCell mesh T x
    ((((mesh.cell T).hi i - x i) / (mesh.cell T).side i) *
        faceFluxAt mesh α T i false (dropCoord i x) +
      ((x i - (mesh.cell T).lo i) / (mesh.cell T).side i) *
        faceFluxAt mesh α T i true (dropCoord i x))

/-- Definitional unfolding of `reconstructVelocityFun`. -/
theorem reconstructVelocityFun_def (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    reconstructVelocityFun mesh α x = WithLp.toLp 2 fun i ↦ ∑ T : mesh.Elem, onCell mesh T x
      ((((mesh.cell T).hi i - x i) / (mesh.cell T).side i) *
          faceFluxAt mesh α T i false (dropCoord i x) +
        ((x i - (mesh.cell T).lo i) / (mesh.cell T).side i) *
          faceFluxAt mesh α T i true (dropCoord i x)) := by rfl

/-- Exact componentwise evaluation of `reconstructVelocityFun` on a cell `T`. -/
theorem reconstructVelocityFun_apply_of_mem_cell (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxT : x ∈ (mesh.cell T).openSet) :
    reconstructVelocityFun mesh α x i =
      (((mesh.cell T).hi i - x i) / (mesh.cell T).side i) *
          faceFluxAt mesh α T i false (dropCoord i x) +
        ((x i - (mesh.cell T).lo i) / (mesh.cell T).side i) *
          faceFluxAt mesh α T i true (dropCoord i x) := by
  rw [reconstructVelocityFun_def]; change (∑ K : mesh.Elem, _) = _
  rw [Finset.sum_eq_single T]
  · exact onCell_of_mem hxT _
  · intro K _ hne
    exact onCell_of_notMem (Set.disjoint_left.mp (mesh.pairwise_disjoint hne.symm) hxT) _
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- Exact componentwise evaluation of `reconstructVelocityFun` on a common sub-prism
`P_{T, i}(S_{kMinus} ∩ S_{kPlus})`. -/
theorem reconstructVelocityFun_apply_of_mem_prism (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1))
    (kMinus : mesh.FaceIdx T i false) (kPlus : mesh.FaceIdx T i true)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxT : x ∈ (mesh.cell T).openSet)
    (hyMinus : dropCoord i x ∈ ((mesh.facePart T i false).sub kMinus).set)
    (hyPlus : dropCoord i x ∈ ((mesh.facePart T i true).sub kPlus).set) :
    reconstructVelocityFun mesh α x i =
      (((mesh.cell T).hi i - x i) / (mesh.cell T).side i) * α T i false kMinus +
        ((x i - (mesh.cell T).lo i) / (mesh.cell T).side i) * α T i true kPlus := by
  rw [reconstructVelocityFun_apply_of_mem_cell mesh α T i hxT,
    faceFluxAt_eq_of_mem mesh α T i false kMinus hyMinus,
    faceFluxAt_eq_of_mem mesh α T i true kPlus hyPlus]

private lemma measurable_reconstructVelocityFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    Measurable (reconstructVelocityFun mesh α) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun T _ ↦ measurable_onCell mesh T
      ((((measurable_const.sub (measurable_coord_euclid i)).div_const _).mul
        (measurable_faceFluxAt_dropCoord mesh α T i false)).add
        ((((measurable_coord_euclid i).sub measurable_const).div_const _).mul
          (measurable_faceFluxAt_dropCoord mesh α T i true))))

private lemma abs_reconstructVelocityFun_coord_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : Vec n) (i : Fin (n + 1)) :
    |reconstructVelocityFun mesh α x i| ≤
      2 * ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
        |α T j s k| := by
  let A := ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s, |α T j s k|
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hex : ∃ T : mesh.Elem, x ∈ (mesh.cell T).openSet
  · rcases hex with ⟨T, hxT⟩; rw [reconstructVelocityFun_apply_of_mem_cell mesh α T i hxT]
    have hh := (mesh.cell T).side_pos i
    have hw1 : |((mesh.cell T).hi i - x i) / (mesh.cell T).side i| ≤ 1 := by
      rw [abs_of_pos (div_pos (sub_pos.mpr ((mesh.cell T).mem_openSet_iff.mp hxT i).2) hh),
        div_le_one hh, RectCell.side_def]; linarith [((mesh.cell T).mem_openSet_iff.mp hxT i).1]
    have hw2 : |(x i - (mesh.cell T).lo i) / (mesh.cell T).side i| ≤ 1 := by
      rw [abs_of_pos (div_pos (sub_pos.mpr ((mesh.cell T).mem_openSet_iff.mp hxT i).1) hh),
        div_le_one hh, RectCell.side_def]; linarith [((mesh.cell T).mem_openSet_iff.mp hxT i).2]
    have hfl : ∀ s : Bool, |faceFluxAt mesh α T i s (dropCoord i x)| ≤ A := fun s ↦
      (abs_faceFluxAt_le mesh α T i s _).trans <|
        (Finset.single_le_sum (f := fun s' : Bool ↦ ∑ k : mesh.FaceIdx T i s', |α T i s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans <|
        (Finset.single_le_sum
          (f := fun j : Fin (n + 1) ↦ ∑ s' : Bool, ∑ k : mesh.FaceIdx T j s', |α T j s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans <|
        Finset.single_le_sum (f := fun K : mesh.Elem ↦
            ∑ j : Fin (n + 1), ∑ s' : Bool, ∑ k : mesh.FaceIdx K j s', |α K j s' k|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ T)
    exact ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
      ((add_le_add (mul_le_mul hw1 (hfl false) (abs_nonneg _) zero_le_one)
        (mul_le_mul hw2 (hfl true) (abs_nonneg _) zero_le_one)).trans_eq (by ring))
  · push Not at hex; rw [reconstructVelocityFun_def]; change |∑ T : mesh.Elem, _| ≤ 2 * A
    rw [Finset.sum_eq_zero fun T _ ↦ onCell_of_notMem (hex T) _, abs_zero]; linarith

private lemma norm_reconstructVelocityFun_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : Vec n) :
    ‖reconstructVelocityFun mesh α x‖ ≤ Real.sqrt (n + 1 : ℝ) *
      (2 * ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
        |α T j s k|) := by
  let A : ℝ := ∑ T : mesh.Elem, ∑ j : Fin (n + 1), ∑ s : Bool, ∑ k : mesh.FaceIdx T j s,
    |α T j s k|
  have _hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (n + 1), ‖reconstructVelocityFun mesh α x i‖ ^ 2 ≤
      (n + 1 : ℝ) * (2 * A) ^ 2 := by
    have hterm : ∀ i : Fin (n + 1), ‖reconstructVelocityFun mesh α x i‖ ^ 2 ≤ (2 * A) ^ 2 :=
      fun i ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_reconstructVelocityFun_coord_le mesh α x i) 2
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one])
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    ((Real.sqrt_mul (by positivity) _).trans
      (congrArg _ (Real.sqrt_sq (by positivity))))

/-- Square-integrability of `reconstructVelocityFun mesh α` on `Ω`. -/
theorem memLp_reconstructVelocityFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    MemLp (reconstructVelocityFun mesh α) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  exact MemLp.of_bound (measurable_reconstructVelocityFun mesh α).aestronglyMeasurable _
    (ae_of_all _ (norm_reconstructVelocityFun_le mesh α))

/-- `L^2(Ω; ℝ^{n+1})` enhanced-velocity reconstruction of sub-face fluxes `α : FluxDof mesh`. -/
def reconstructVelocity (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (memLp_reconstructVelocityFun mesh α).toLp (reconstructVelocityFun mesh α)

/-- Definitional unfolding of `reconstructVelocity`. -/
theorem reconstructVelocity_def (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    reconstructVelocity mesh α =
      (memLp_reconstructVelocityFun mesh α).toLp (reconstructVelocityFun mesh α) := by rfl

/-- Almost-everywhere pointwise characterization of `reconstructVelocity mesh α` on `Ω`. -/
theorem reconstructVelocity_coeFn_ae (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    (reconstructVelocity mesh α : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        reconstructVelocityFun mesh α := (memLp_reconstructVelocityFun mesh α).coeFn_toLp

/-- Additivity of `reconstructVelocity`. -/
@[simp, grind =]
theorem reconstructVelocity_add (mesh : EnhancedMesh n Ω) (α β : FluxDof mesh) :
    reconstructVelocity mesh (α + β) =
      reconstructVelocity mesh α + reconstructVelocity mesh β := by
  apply Lp.ext
  filter_upwards [reconstructVelocity_coeFn_ae mesh (α + β),
    Lp.coeFn_add (reconstructVelocity mesh α) (reconstructVelocity mesh β),
    reconstructVelocity_coeFn_ae mesh α, reconstructVelocity_coeFn_ae mesh β] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h2 ⊢; rw [h1, h2, h3, h4]
  classical ext i; simp only [reconstructVelocityFun_def, PiLp.add_apply]
  change (∑ T : mesh.Elem, _) = (∑ T : mesh.Elem, _) + (∑ T : mesh.Elem, _)
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [onCell, faceFluxAt_add]; split_ifs <;> ring

/-- Scalar homogeneity of `reconstructVelocity`. -/
@[simp, grind =]
theorem reconstructVelocity_smul (mesh : EnhancedMesh n Ω) (c : ℝ) (α : FluxDof mesh) :
    reconstructVelocity mesh (c • α) = c • reconstructVelocity mesh α := by
  apply Lp.ext
  filter_upwards [reconstructVelocity_coeFn_ae mesh (c • α),
    Lp.coeFn_smul c (reconstructVelocity mesh α),
    reconstructVelocity_coeFn_ae mesh α] with x h1 h2 h3
  simp only [Pi.smul_apply] at h2 ⊢; rw [h1, h2, h3]
  classical ext i; simp only [reconstructVelocityFun_def, PiLp.smul_apply, smul_eq_mul]
  change (∑ T : mesh.Elem, _) = c * (∑ T : mesh.Elem, _)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [onCell, faceFluxAt_smul]; split_ifs <;> ring

/-- Zero preservation of `reconstructVelocity`. -/
@[simp, grind =]
theorem reconstructVelocity_zero (mesh : EnhancedMesh n Ω) : reconstructVelocity mesh 0 = 0 := by
  simpa using reconstructVelocity_smul mesh 0 0

/-- Subtraction preservation of `reconstructVelocity`. -/
@[simp, grind =]
theorem reconstructVelocity_sub (mesh : EnhancedMesh n Ω) (α β : FluxDof mesh) :
    reconstructVelocity mesh (α - β) =
      reconstructVelocity mesh α - reconstructVelocity mesh β := by
  rw [sub_eq_add_neg, reconstructVelocity_add, ← neg_one_smul ℝ β, reconstructVelocity_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Linear map bundling `reconstructVelocity mesh`. -/
def reconstructVelocityLinearMap (mesh : EnhancedMesh n Ω) :
    FluxDof mesh →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) where
  toFun := reconstructVelocity mesh
  map_add' := reconstructVelocity_add mesh
  map_smul' := reconstructVelocity_smul mesh

private lemma exists_overlapping_opposing_subface (mesh : EnhancedMesh n Ω) (T : mesh.Elem)
    (i : Fin (n + 1)) (s : Bool) (k : mesh.FaceIdx T i s) :
    ∃ k' : mesh.FaceIdx T i (!s),
      (((mesh.facePart T i s).sub k).set ∩ ((mesh.facePart T i (!s)).sub k').set).Nonempty := by
  by_contra hall; push Not at hall
  let S := (mesh.facePart T i s).sub k
  have hdiff : S.set ⊆ (mesh.cell T).faceSet i \
      ⋃ k' : mesh.FaceIdx T i (!s), ((mesh.facePart T i (!s)).sub k').set := by
    intro y hy; refine ⟨?_, ?_⟩
    · rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset k hy
    · rw [Set.mem_iUnion]; rintro ⟨k', hy'⟩
      exact Set.not_nonempty_iff_eq_empty.mpr (hall k') ⟨y, hy, hy'⟩
  have hcover := (mesh.facePart T i (!s)).cover_ae ((mesh.cell T).face_lt i)
  rw [← RectCell.faceSet_def] at hcover
  have hnull : volume S.set = 0 := le_antisymm ((measure_mono hdiff).trans_eq hcover) bot_le
  rw [S.volume_set, ENNReal.ofReal_eq_zero] at hnull; exact not_lt_of_ge hnull S.measure_pos

private lemma nonempty_of_measure_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : 0 < μ s) : s.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hs

private lemma affine_eq_zero_of_ae_Ioo {a b c₀ c₁ : ℝ} (hab : a < b)
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁ = 0) : c₀ = 0 ∧ c₁ = 0 := by
  let E : Set ℝ := {t | ((b - t) / (b - a)) * c₀ + ((t - a) / (b - a)) * c₁ ≠ 0}
  have hE_null : volume (Ioo a b ∩ E) = 0 := by
    convert ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae) using 2
    ext t; simp [E, mem_Ioo, and_assoc]
  have hpos1 : 0 < volume (Ioo a b \ E) := by
    have hle := (measure_mono (fun t ht ↦ if h : t ∈ E then Or.inr ⟨ht, h⟩ else Or.inl ⟨ht, h⟩ :
      Ioo a b ⊆ (Ioo a b \ E) ∪ (Ioo a b ∩ E))).trans (measure_union_le (μ := volume) _ _)
    rw [hE_null, add_zero, Real.volume_Ioo] at hle
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le hle
  rcases nonempty_of_measure_pos hpos1 with ⟨t₁, _, ht₁⟩
  have ht₁' : ((b - t₁) / (b - a)) * c₀ + ((t₁ - a) / (b - a)) * c₁ = 0 := by
    by_contra h; exact ht₁ h
  have hpos2 : 0 < volume ((Ioo a b \ {t₁}) \ E) := by
    have hsub2 : Ioo a b ⊆ ((Ioo a b \ {t₁}) \ E) ∪ (Ioo a b ∩ E) ∪ {t₁} := fun t ht ↦
      if h1 : t = t₁ then Or.inr h1
      else if h2 : t ∈ E then Or.inl (Or.inr ⟨ht, h2⟩)
      else Or.inl (Or.inl ⟨⟨ht, h1⟩, h2⟩)
    have hle := (measure_mono hsub2).trans
      ((measure_union_le (μ := volume) ((Ioo a b \ {t₁}) \ E ∪ Ioo a b ∩ E) {t₁}).trans
        (add_le_add_left (measure_union_le (μ := volume) ((Ioo a b \ {t₁}) \ E) (Ioo a b ∩ E))
          (volume {t₁})))
    rw [hE_null, measure_singleton, add_zero, add_zero, Real.volume_Ioo] at hle
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le hle
  rcases nonempty_of_measure_pos hpos2 with ⟨t₂, ⟨_, ht₂_ne⟩, ht₂⟩
  have ht₂' : ((b - t₂) / (b - a)) * c₀ + ((t₂ - a) / (b - a)) * c₁ = 0 := by
    by_contra h; exact ht₂ h
  have hh : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hdiff : ((t₁ - t₂) / (b - a)) * (c₁ - c₀) = 0 := by
    have hsub : (((b - t₁) / (b - a)) * c₀ + ((t₁ - a) / (b - a)) * c₁) -
        (((b - t₂) / (b - a)) * c₀ + ((t₂ - a) / (b - a)) * c₁) = 0 := by rw [ht₁', ht₂', sub_self]
    convert hsub using 1; field_simp [hh]; ring
  have hc_eq : c₁ = c₀ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (div_ne_zero (sub_ne_zero.mpr (Ne.symm ht₂_ne)) hh))
  rw [hc_eq] at ht₁'
  have hsum : (((b - t₁) / (b - a)) + ((t₁ - a) / (b - a))) * c₀ = 0 := by linarith
  have hone : ((b - t₁) / (b - a)) + ((t₁ - a) / (b - a)) = 1 := by field_simp [hh]; ring
  rw [hone, one_mul] at hsum; exact ⟨hsum, hc_eq.trans hsum⟩

/-- Injectivity of the enhanced-velocity reconstruction operator `reconstructVelocity mesh`. -/
theorem reconstructVelocity_injective (mesh : EnhancedMesh n Ω) :
    Function.Injective (reconstructVelocity mesh) := by
  change Function.Injective (reconstructVelocityLinearMap mesh)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  change ∀ α : FluxDof mesh, reconstructVelocity mesh α = 0 → α = 0
  intro α hzero
  have haeΩ : reconstructVelocityFun mesh α =ᵐ[volume.restrict (Ω : Set (Vec n))] 0 := by
    filter_upwards [reconstructVelocity_coeFn_ae mesh α,
      Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ω : Set (Vec n)))] with x hx1 hx2
    rw [← hx1, hzero, hx2]
  ext T i s k
  obtain ⟨k', y₀, hy₀_s, hy₀_s'⟩ := exists_overlapping_opposing_subface mesh T i s k
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    ((mesh.facePart T i s).sub k).set ∩ ((mesh.facePart T i (!s)).sub k').set
  have hS₀_open : IsOpen S₀ :=
    ((mesh.facePart T i s).sub k).isOpen_set.inter ((mesh.facePart T i (!s)).sub k').isOpen_set
  have hSsub : ((mesh.facePart T i s).sub k).set ⊆ (mesh.cell T).faceSet i := by
    rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset k
  have haeT_i : ∀ᵐ x ∂volume.restrict ((mesh.cell T).openSet : Set (Vec n)),
      reconstructVelocityFun mesh α x i = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) haeΩ] with x hx; simp [hx]
  let P₀ : Set (Vec n) :=
    {x | (mesh.cell T).lo i < x i ∧ x i < (mesh.cell T).hi i ∧ dropCoord i x ∈ S₀}
  have hP₀_sub : P₀ ⊆ ((mesh.cell T).openSet : Set (Vec n)) := fun x hx ↦ by
    simpa only [insertCoord_dropCoord, SetLike.mem_coe] using
      ((mesh.cell T).insertCoord_mem_openSet_iff i (x i) (dropCoord i x)).mpr
        ⟨⟨hx.1, hx.2.1⟩, hSsub hx.2.2.1⟩
  have hP₀_open : IsOpen P₀ := by
    have hEq : P₀ = ((EuclideanSpace.proj i) ⁻¹' Ioo ((mesh.cell T).lo i) ((mesh.cell T).hi i)) ∩
        ((dropCoord i) ⁻¹' S₀) := by ext x; simp [P₀, mem_Ioo, and_assoc]
    rw [hEq]; exact (isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous).inter
      (hS₀_open.preimage (continuous_dropCoord i))
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := S₀ ×ˢ Ioo ((mesh.cell T).lo i) ((mesh.cell T).hi i)
  have hnull_U :
      volume {p ∈ U | reconstructVelocityFun mesh α (insertCoord i p.2 p.1) i ≠ 0} = 0 := by
    have hnull_P₀ : volume {x ∈ P₀ | reconstructVelocityFun mesh α x i ≠ 0} = 0 := by
      have hae_P₀ : ∀ᵐ x ∂volume.restrict P₀, reconstructVelocityFun mesh α x i = 0 :=
        ae_restrict_of_ae_restrict_of_subset hP₀_sub haeT_i
      rw [ae_restrict_iff' hP₀_open.measurableSet] at hae_P₀
      simpa only [ae_iff, not_imp] using hae_P₀
    have hmeas_set : MeasurableSet {x ∈ P₀ | reconstructVelocityFun mesh α x i ≠ 0} :=
      hP₀_open.measurableSet.inter ((measurable_coord_euclid i).comp
        (measurable_reconstructVelocityFun mesh α) (measurableSet_singleton 0).compl)
    refine le_antisymm ((measure_mono fun p hp ↦ ?_).trans_eq
      (((measurePreserving_coordSplitSwap i).measure_preimage hmeas_set.nullMeasurableSet).trans
        hnull_P₀)) bot_le
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [coordSplitSwap_apply, insertCoord_apply_self]; exact hp.1.2.1
    · rw [coordSplitSwap_apply, insertCoord_apply_self]; exact hp.1.2.2
    · rw [coordSplitSwap_apply, dropCoord_insertCoord]; exact hp.1.1
    · rw [coordSplitSwap_apply]; exact hp.2
  have hae_curried : ∀ᵐ y ∂volume.restrict S₀,
      ∀ᵐ t ∂volume.restrict (Ioo ((mesh.cell T).lo i) ((mesh.cell T).hi i)),
        reconstructVelocityFun mesh α (insertCoord i t y) i = 0 := by
    refine Measure.ae_ae_of_ae_prod
      (p := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        reconstructVelocityFun mesh α (insertCoord i q.2 q.1) i = 0) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (hS₀_open.prod isOpen_Ioo).measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr hnull_U] with p hp hpU; by_contra hne; exact hp ⟨hpU, hne⟩
  have hS₀_pos : (volume : Measure (EuclideanSpace ℝ (Fin n))) S₀ ≠ 0 :=
    (hS₀_open.measure_pos volume ⟨y₀, hy₀_s, hy₀_s'⟩).ne'
  have : Filter.NeBot (ae (volume.restrict S₀)) := ae_neBot.mpr (by simp [hS₀_pos])
  rcases (hae_curried.and (ae_restrict_mem hS₀_open.measurableSet)).exists with ⟨y, hy_ae, hyS₀⟩
  cases s
  · refine (affine_eq_zero_of_ae_Ioo (c₀ := α T i false k) (c₁ := α T i true k')
        ((mesh.cell T).lt i) ?_).1
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨htIoo, hSsub hyS₀.1⟩
    rw [reconstructVelocityFun_apply_of_mem_prism mesh α T i k k' hxT
      (by rw [dropCoord_insertCoord]; exact hyS₀.1)
      (by rw [dropCoord_insertCoord]; exact hyS₀.2),
      insertCoord_apply_self, RectCell.side_def] at ht
    exact ht
  · refine (affine_eq_zero_of_ae_Ioo (c₀ := α T i false k') (c₁ := α T i true k)
        ((mesh.cell T).lt i) ?_).2
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨htIoo, hSsub hyS₀.1⟩
    rw [reconstructVelocityFun_apply_of_mem_prism mesh α T i k' k hxT
      (by rw [dropCoord_insertCoord]; exact hyS₀.2)
      (by rw [dropCoord_insertCoord]; exact hyS₀.1),
      insertCoord_apply_self, RectCell.side_def] at ht
    exact ht

/-- The enhanced-velocity finite element space `V_h ⊂ L^2(Ω; ℝ^{n+1})`, defined as the image of
normal-flux-conforming degrees of freedom under `reconstructVelocity mesh`. -/
def enhancedVelocitySpace (mesh : EnhancedMesh n Ω) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :=
  (conformingFluxSpace mesh).map (reconstructVelocityLinearMap mesh)

/-- Definitional unfolding of `enhancedVelocitySpace`. -/
theorem enhancedVelocitySpace_def (mesh : EnhancedMesh n Ω) :
    enhancedVelocitySpace mesh =
      (conformingFluxSpace mesh).map (reconstructVelocityLinearMap mesh) := by rfl

/-- Membership characterization for `enhancedVelocitySpace mesh`. -/
@[grind =]
theorem mem_enhancedVelocitySpace_iff (mesh : EnhancedMesh n Ω)
    (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    u ∈ enhancedVelocitySpace mesh ↔
      ∃ α : FluxDof mesh, IsNormalFluxConforming mesh α ∧ reconstructVelocity mesh α = u := by rfl

/-- Pointwise cellwise discrete divergence `∇ · u_h` associated with `α : FluxDof mesh`. -/
def enhancedDivFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ T : mesh.Elem, onCell mesh T x
    (∑ i : Fin (n + 1), (faceFluxAt mesh α T i true (dropCoord i x) -
      faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i)

/-- Definitional unfolding of `enhancedDivFun`. -/
theorem enhancedDivFun_def (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    enhancedDivFun mesh α x = ∑ T : mesh.Elem, onCell mesh T x
      (∑ i : Fin (n + 1), (faceFluxAt mesh α T i true (dropCoord i x) -
        faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i) := by rfl

/-- Exact evaluation of `enhancedDivFun` inside an open cell `T`. -/
theorem enhancedDivFun_apply_of_mem_cell (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) {x : EuclideanSpace ℝ (Fin (n + 1))} (hxT : x ∈ (mesh.cell T).openSet) :
    enhancedDivFun mesh α x = ∑ i : Fin (n + 1),
      (faceFluxAt mesh α T i true (dropCoord i x) -
        faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i := by
  rw [enhancedDivFun_def, Finset.sum_eq_single T]
  · exact onCell_of_mem hxT _
  · intro K _ hne
    exact onCell_of_notMem (Set.disjoint_left.mp (mesh.pairwise_disjoint hne.symm) hxT) _
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- Constant value `(α_{T,i,+,kPlus} - α_{T,i,-,kMinus}) / h_i(T)` of the `i`-th divergence
contribution on the common sub-prism `P_{T,i}(S_{kMinus} ∩ S_{kPlus})`. -/
theorem enhancedDivFun_cell_of_mem_prism (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1))
    (kMinus : mesh.FaceIdx T i false) (kPlus : mesh.FaceIdx T i true)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hyMinus : dropCoord i x ∈ ((mesh.facePart T i false).sub kMinus).set)
    (hyPlus : dropCoord i x ∈ ((mesh.facePart T i true).sub kPlus).set) :
    (faceFluxAt mesh α T i true (dropCoord i x) -
      faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i =
    (α T i true kPlus - α T i false kMinus) / (mesh.cell T).side i := by
  rw [faceFluxAt_eq_of_mem mesh α T i true kPlus hyPlus,
    faceFluxAt_eq_of_mem mesh α T i false kMinus hyMinus]

private lemma measurable_enhancedDivFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    Measurable (enhancedDivFun mesh α) :=
  Finset.measurable_sum Finset.univ fun T _ ↦ measurable_onCell mesh T
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_faceFluxAt_dropCoord mesh α T i true).sub
        (measurable_faceFluxAt_dropCoord mesh α T i false)).div_const _)

private lemma abs_cell_div_coord_le (mesh : EnhancedMesh n Ω) (α : FluxDof mesh)
    (T : mesh.Elem) (i : Fin (n + 1)) (x : Vec n) :
    |(faceFluxAt mesh α T i true (dropCoord i x) -
        faceFluxAt mesh α T i false (dropCoord i x)) / (mesh.cell T).side i| ≤
      ((∑ kPlus : mesh.FaceIdx T i true, |α T i true kPlus|) +
        (∑ kMinus : mesh.FaceIdx T i false, |α T i false kMinus|)) / (mesh.cell T).side i := by
  rw [abs_div, abs_of_pos ((mesh.cell T).side_pos i)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    (abs_faceFluxAt_le mesh α T i true _) (abs_faceFluxAt_le mesh α T i false _)))
    ((mesh.cell T).side_pos i).le

/-- Square-integrability of `enhancedDivFun mesh α` on `Ω`. -/
theorem memLp_enhancedDivFun (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    MemLp (enhancedDivFun mesh α) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  let cellBd : mesh.Elem → ℝ := fun T ↦ ∑ i : Fin (n + 1),
    ((∑ kPlus : mesh.FaceIdx T i true, |α T i true kPlus|) +
      (∑ kMinus : mesh.FaceIdx T i false, |α T i false kMinus|)) / (mesh.cell T).side i
  have hcellBd_nn : ∀ T : mesh.Elem, 0 ≤ cellBd T := fun T ↦
    Finset.sum_nonneg fun i _ ↦ div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ((mesh.cell T).side_pos i).le
  refine MemLp.of_bound (measurable_enhancedDivFun mesh α).aestronglyMeasurable
    (∑ T : mesh.Elem, cellBd T) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hex : ∃ T : mesh.Elem, x ∈ (mesh.cell T).openSet
  · rcases hex with ⟨T, hxT⟩; rw [enhancedDivFun_apply_of_mem_cell mesh α T hxT]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_cell_div_coord_le mesh α T i x)).trans
      (Finset.single_le_sum (fun K _ ↦ hcellBd_nn K) (Finset.mem_univ T))
  · push Not at hex; rw [enhancedDivFun_def]
    rw [Finset.sum_eq_zero fun T _ ↦ onCell_of_notMem (hex T) _, abs_zero]
    exact Finset.sum_nonneg fun K _ ↦ hcellBd_nn K

/-- Discrete divergence `∇ · u_h ∈ L^2(Ω)` of the enhanced velocity field associated with `α`. -/
def enhancedDiv (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (memLp_enhancedDivFun mesh α).toLp (enhancedDivFun mesh α)

/-- Definitional unfolding of `enhancedDiv`. -/
theorem enhancedDiv_def (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    enhancedDiv mesh α = (memLp_enhancedDivFun mesh α).toLp (enhancedDivFun mesh α) := by rfl

/-- Almost-everywhere pointwise characterization of `enhancedDiv mesh α` on `Ω`. -/
theorem enhancedDiv_coeFn_ae (mesh : EnhancedMesh n Ω) (α : FluxDof mesh) :
    (enhancedDiv mesh α : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        enhancedDivFun mesh α := (memLp_enhancedDivFun mesh α).coeFn_toLp

/-- Additivity of `enhancedDiv`. -/
@[simp, grind =]
theorem enhancedDiv_add (mesh : EnhancedMesh n Ω) (α β : FluxDof mesh) :
    enhancedDiv mesh (α + β) = enhancedDiv mesh α + enhancedDiv mesh β := by
  apply Lp.ext
  filter_upwards [enhancedDiv_coeFn_ae mesh (α + β),
    Lp.coeFn_add (enhancedDiv mesh α) (enhancedDiv mesh β),
    enhancedDiv_coeFn_ae mesh α, enhancedDiv_coeFn_ae mesh β] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h2 ⊢; rw [h1, h2, h3, h4]
  classical simp only [enhancedDivFun_def]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [onCell, faceFluxAt_add]; split_ifs with hx
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp

/-- Scalar homogeneity of `enhancedDiv`. -/
@[simp, grind =]
theorem enhancedDiv_smul (mesh : EnhancedMesh n Ω) (c : ℝ) (α : FluxDof mesh) :
    enhancedDiv mesh (c • α) = c • enhancedDiv mesh α := by
  apply Lp.ext
  filter_upwards [enhancedDiv_coeFn_ae mesh (c • α), Lp.coeFn_smul c (enhancedDiv mesh α),
    enhancedDiv_coeFn_ae mesh α] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢; rw [h1, h2, h3]
  classical simp only [enhancedDivFun_def]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [onCell, faceFluxAt_smul]; split_ifs with hx
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp

/-- Zero preservation of `enhancedDiv`. -/
@[simp, grind =]
theorem enhancedDiv_zero (mesh : EnhancedMesh n Ω) : enhancedDiv mesh 0 = 0 := by
  simpa using enhancedDiv_smul mesh 0 0

/-- Subtraction preservation of `enhancedDiv`. -/
@[simp, grind =]
theorem enhancedDiv_sub (mesh : EnhancedMesh n Ω) (α β : FluxDof mesh) :
    enhancedDiv mesh (α - β) = enhancedDiv mesh α - enhancedDiv mesh β := by
  rw [sub_eq_add_neg, enhancedDiv_add, ← neg_one_smul ℝ β, enhancedDiv_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Predicate characterizing an interior sub-face `(T, i, s, k)` that admits a matching opposing
sub-face on an adjacent cell of `mesh`. -/
def isInteriorSubface (mesh : EnhancedMesh n Ω) (T : mesh.Elem) (i : Fin (n + 1))
    (s : Bool) (k : mesh.FaceIdx T i s) : Prop :=
  match s with
  | true => ∃ (T' : mesh.Elem) (k' : mesh.FaceIdx T' i false),
      (mesh.cell T).hi i = (mesh.cell T').lo i ∧
      (mesh.facePart T i true).sub k = (mesh.facePart T' i false).sub k'
  | false => ∃ (T' : mesh.Elem) (k' : mesh.FaceIdx T' i true),
      (mesh.cell T').hi i = (mesh.cell T).lo i ∧
      (mesh.facePart T' i true).sub k' = (mesh.facePart T i false).sub k

/-- Definitional unfolding of `isInteriorSubface` on a positive face (`s = true`). -/
@[grind =]
theorem isInteriorSubface_true_iff (mesh : EnhancedMesh n Ω) (T : mesh.Elem) (i : Fin (n + 1))
    (k : mesh.FaceIdx T i true) :
    isInteriorSubface mesh T i true k ↔
      ∃ (T' : mesh.Elem) (k' : mesh.FaceIdx T' i false),
        (mesh.cell T).hi i = (mesh.cell T').lo i ∧
        (mesh.facePart T i true).sub k = (mesh.facePart T' i false).sub k' := by rfl

/-- Definitional unfolding of `isInteriorSubface` on a negative face (`s = false`). -/
@[grind =]
theorem isInteriorSubface_false_iff (mesh : EnhancedMesh n Ω) (T : mesh.Elem) (i : Fin (n + 1))
    (k : mesh.FaceIdx T i false) :
    isInteriorSubface mesh T i false k ↔
      ∃ (T' : mesh.Elem) (k' : mesh.FaceIdx T' i true),
        (mesh.cell T').hi i = (mesh.cell T).lo i ∧
        (mesh.facePart T' i true).sub k' = (mesh.facePart T i false).sub k := by rfl

/-- Predicate characterizing a boundary sub-face `(T, i, s, k)` lacking an interior opposing
partner. -/
def isBoundarySubface (mesh : EnhancedMesh n Ω) (T : mesh.Elem) (i : Fin (n + 1))
    (s : Bool) (k : mesh.FaceIdx T i s) : Prop :=
  ¬ isInteriorSubface mesh T i s k

/-- Definitional unfolding of `isBoundarySubface`. -/
@[simp, grind =]
theorem isBoundarySubface_iff (mesh : EnhancedMesh n Ω) (T : mesh.Elem) (i : Fin (n + 1))
    (s : Bool) (k : mesh.FaceIdx T i s) :
    isBoundarySubface mesh T i s k ↔ ¬ isInteriorSubface mesh T i s k := by rfl

/-- Discrete boundary normal flux functional
`⟨u_h · ν, g⟩_{∂Ω} = ∑_{(T, i, ±, k) ∈ B_h} (±1) α_{T, i, ±, k} ∫_{S_k} g(ι_i(x^±_{T, i}, y)) dy`.
-/
def boundaryNormalFlux (mesh : EnhancedMesh n Ω)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (α : FluxDof mesh) : ℝ := by
  classical
  exact ∑ T : mesh.Elem, ∑ i : Fin (n + 1), ∑ s : Bool,
    ∑ k ∈ Finset.univ.filter (isBoundarySubface mesh T i s),
      (if s then (1 : ℝ) else -1) * α T i s k *
        ∫ y in ((mesh.facePart T i s).sub k).set,
          g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y)

/-- Definitional unfolding of `boundaryNormalFlux`. -/
theorem boundaryNormalFlux_def (mesh : EnhancedMesh n Ω)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (α : FluxDof mesh) :
    boundaryNormalFlux mesh g α = by classical
      exact ∑ T : mesh.Elem, ∑ i : Fin (n + 1), ∑ s : Bool,
        ∑ k ∈ Finset.univ.filter (isBoundarySubface mesh T i s),
          (if s then (1 : ℝ) else -1) * α T i s k *
            ∫ y in ((mesh.facePart T i s).sub k).set,
              g (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) := by rfl

end VelocitySpace

end PaperLib.FiniteElement
