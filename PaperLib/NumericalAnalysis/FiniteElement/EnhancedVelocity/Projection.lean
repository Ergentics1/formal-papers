module

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.DiscreteOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Enhanced Velocity Raviart–Thomas Projection and Interpolation Estimates

This module formalizes the local normal-flux projection $\Pi^* : (C^1)^d \to V_h$ onto the
enhanced velocity space on non-matching hyperrectangular meshes in
`EuclideanSpace ℝ (Fin (n + 1))`, proves that its normal-flux degrees of freedom are conforming,
establishes discrete divergence commutativity
$(\nabla \cdot (\Pi^* \mathbf{q} - \mathbf{q}), w)_\Omega = 0$
for all $w \in W_h$, and proves the optimal $O(h)$ $L^2(\Omega)$ interpolation error bound.

## Main declarations

* `PaperLib.FiniteElement.IsVectorPiecewiseC1OnMesh`, `PaperLib.FiniteElement.strongDiv`:
  piecewise-$C^1$ regularity and strong divergence $\nabla \cdot \mathbf{q}$ for vector fields.
* `PaperLib.FiniteElement.piStarDof`, `PaperLib.FiniteElement.piStarDof_conforming`:
  sub-face normal-flux degrees of freedom
  $\alpha_{T, i, \pm, S}(\mathbf{q}) = |S|^{-1} \int_S q_i(\iota_i(x_{T, i}^\pm, y))\,dy$ and
  proof of normal-flux conformity across non-matching interfaces.
* `PaperLib.FiniteElement.piStar`, `PaperLib.FiniteElement.piStar_mem_enhancedVelocitySpace`,
  `PaperLib.FiniteElement.piStar_add`, `PaperLib.FiniteElement.piStar_smul`:
  the enhanced velocity projection $\Pi^* \mathbf{q} \in V_h$ and its linearity API.
* `PaperLib.FiniteElement.cell_integral_enhancedDiv_piStar_eq`,
  `PaperLib.FiniteElement.inner_enhancedDiv_piStar_sub_div_eq_zero`:
  cellwise divergence conservation and discrete divergence orthogonality
  $(\nabla \cdot (\Pi^* \mathbf{q} - \mathbf{q}), w)_\Omega = 0$ for all $w \in W_h$.
* `PaperLib.FiniteElement.piStar_sub_norm_sq_le`, `PaperLib.FiniteElement.piStar_sub_norm_le`:
  global $L^2(\Omega)$ interpolation error bounds
  $\|\mathbf{q} - \Pi^* \mathbf{q}\|_{L^2(\Omega)} \le 4 h \|\nabla \mathbf{q}\|_{L^2(\Omega)}$.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace PaperLib.FiniteElement

open _root_.FiniteElement

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Piecewise-C¹ Vector Fields and Strong Divergence -/

section VectorRegularity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Predicate stating that every component `x ↦ q x i` of a vector field
`q : ℝ^{n+1} → ℝ^{n+1}` is continuously differentiable up to the boundary on each closed cell of
`mesh`. -/
def IsVectorPiecewiseC1OnMesh (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i : Fin (n + 1), IsPiecewiseC1OnMesh mesh (fun x ↦ q x i)

/-- Definitional unfolding of `IsVectorPiecewiseC1OnMesh`. -/
@[grind =]
theorem isVectorPiecewiseC1OnMesh_iff (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    IsVectorPiecewiseC1OnMesh mesh q ↔
      ∀ i : Fin (n + 1), IsPiecewiseC1OnMesh mesh (fun x ↦ q x i) := by rfl

/-- Every globally `C^1` vector field satisfies `IsVectorPiecewiseC1OnMesh mesh q`. -/
theorem isVectorPiecewiseC1OnMesh_of_contDiff (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : ContDiff ℝ 1 q) : IsVectorPiecewiseC1OnMesh mesh q := fun i ↦
  isPiecewiseC1OnMesh_of_contDiff mesh
    (((ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap).contDiff.comp hq)

private lemma finiteMeasure_domain (mesh : EnhancedMesh n Ω) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Vec n))) :=
  ⟨by simpa using mesh.volume_ne_top.lt_top⟩

private lemma finiteMeasure_cell (T : RectCell n) :
    IsFiniteMeasure (volume.restrict (T.openSet : Set (Vec n))) :=
  ⟨by simpa using T.volume_openSet_ne_top.lt_top⟩

private lemma ae_eq_iUnion_cells_local (mesh : EnhancedMesh n Ω) :
    (Ω : Set (Vec n)) =ᵐ[volume] ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) :=
  ae_eq_set.mpr ⟨mesh.cover_ae, by
    rw [sdiff_eq_empty.mpr (Set.iUnion_subset fun T ↦
      SetLike.coe_subset_coe.mpr (mesh.cell_subset T)), measure_empty]⟩

/-- Every vector field satisfying `IsVectorPiecewiseC1OnMesh mesh q` belongs to `L^2(Ω; ℝ^{n+1})`.
-/
theorem IsVectorPiecewiseC1OnMesh.memLp {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    MemLp q 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  have hcont : ∀ T : mesh.Elem, ContinuousOn q (mesh.cell T).closedSet := fun T ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hq i).continuousOn_cell T)
  choose C hC using fun T : mesh.Elem ↦
    (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn (hcont T)
  have haesm : AEStronglyMeasurable q (volume.restrict (Ω : Set (Vec n))) := by
    rw [Measure.restrict_congr_set (ae_eq_iUnion_cells_local mesh), aestronglyMeasurable_iUnion_iff]
    exact fun T ↦ ((hcont T).mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
      (mesh.cell T).openSet.isOpen.measurableSet
  refine MemLp.of_bound haesm
    (Finset.univ.sup' Finset.univ_nonempty fun T ↦ max (C T) 0) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (by convert mesh.cover_ae using 2)] with x hx hΩ
  have hex : x ∈ ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) := by
    by_contra hnot; exact hx ⟨hΩ, hnot⟩
  rcases Set.mem_iUnion.mp hex with ⟨T, hxT⟩
  exact (hC T x ((mesh.cell T).openSet_subset_closedSet hxT)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun K ↦ max (C K) 0) (Finset.mem_univ T)))

/-- Pointwise strong divergence `∇ · q = ∑_i ∂_i q_i` of a vector field `q : ℝ^{n+1} → ℝ^{n+1}`. -/
def strongDiv (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1), fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `strongDiv`. -/
theorem strongDiv_def (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    strongDiv q x = ∑ i : Fin (n + 1), fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1) := by
  rfl

/-- Every vector field satisfying `IsVectorPiecewiseC1OnMesh mesh q` has `strongDiv q ∈ L^2(Ω)`. -/
theorem IsVectorPiecewiseC1OnMesh.memLp_strongDiv {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    MemLp (strongDiv q) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  let g : mesh.Elem → Vec n → ℝ := fun T x ↦
    ∑ i : Fin (n + 1),
      fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x (EuclideanSpace.single i 1)
  have hcont : ∀ T : mesh.Elem, ContinuousOn (g T) (mesh.cell T).closedSet := fun T ↦ by
    have hterm : ∀ i : Fin (n + 1),
        ContinuousOn (fun x ↦ fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x
            (EuclideanSpace.single i 1))
          (mesh.cell T).closedSet := fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        ((hq i).continuousOn_fderivWithin_cell T)
    change ContinuousOn
      (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x (EuclideanSpace.single i 1))
      (mesh.cell T).closedSet
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s,
          fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x (EuclideanSpace.single i 1)) =
          (fun x ↦ fderivWithin ℝ (fun z ↦ q z a) (mesh.cell T).closedSet x
            (EuclideanSpace.single a 1) +
            ∑ i ∈ s, fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x
              (EuclideanSpace.single i 1)) := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hterm a).add ih
  have hg_eq : ∀ T : mesh.Elem, ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
      strongDiv q x = g T x := fun T x hxT ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [(hq i).fderivWithin_eq_fderiv_openCell T hxT]
  choose C hC using fun T : mesh.Elem ↦
    (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn (hcont T)
  have haesm : AEStronglyMeasurable (strongDiv q) (volume.restrict (Ω : Set (Vec n))) := by
    rw [Measure.restrict_congr_set (ae_eq_iUnion_cells_local mesh), aestronglyMeasurable_iUnion_iff]
    intro T
    exact (((hcont T).mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
      (mesh.cell T).openSet.isOpen.measurableSet).congr
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hxT ↦
        (hg_eq T x hxT).symm)
  refine MemLp.of_bound haesm
    (Finset.univ.sup' Finset.univ_nonempty fun T ↦ max (C T) 0) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (by convert mesh.cover_ae using 2)] with x hx hΩ
  have hex : x ∈ ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) := by
    by_contra hnot; exact hx ⟨hΩ, hnot⟩
  rcases Set.mem_iUnion.mp hex with ⟨T, hxT⟩
  rw [hg_eq T x hxT]
  exact (hC T x ((mesh.cell T).openSet_subset_closedSet hxT)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun K ↦ max (C K) 0) (Finset.mem_univ T)))

/-- Each squared partial derivative `(∂_j q_i)^2` of a piecewise-`C^1` vector field is integrable
on `Ω`. -/
theorem IsVectorPiecewiseC1OnMesh.integrableOn_partial_sq {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) (i j : Fin (n + 1)) :
    IntegrableOn (fun x ↦ (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
  (hq i).integrableOn_partial_sq j

end VectorRegularity

/-! ### 2. Enhanced Velocity Projection Operator Π* -/

section ProjectionDef

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Normal-flux degrees of freedom of the enhanced velocity projection `Π^* q`:
on each sub-face `(T, i, ±, k)`, the face-averaged normal component
`|S_k|^{-1} ∫_{S_k} q_i(ι_i(x^±_{T, i}, y)) dy`. -/
def piStarDof (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : FluxDof mesh :=
  fun T i s k ↦ ((mesh.facePart T i s).sub k).measure⁻¹ *
    ∫ y in ((mesh.facePart T i s).sub k).set,
      q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i

/-- Definitional unfolding of `piStarDof`. -/
theorem piStarDof_def (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStarDof mesh q = fun T i s k ↦ ((mesh.facePart T i s).sub k).measure⁻¹ *
      ∫ y in ((mesh.facePart T i s).sub k).set,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := by rfl

/-- Pointwise evaluation of `piStarDof`. -/
@[simp, grind =]
theorem piStarDof_apply (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) (k : mesh.FaceIdx T i s) :
    piStarDof mesh q T i s k = ((mesh.facePart T i s).sub k).measure⁻¹ *
      ∫ y in ((mesh.facePart T i s).sub k).set,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := by rfl

/-- Normal-flux conformity of `piStarDof mesh q` across all shared interior sub-faces of `mesh`. -/
theorem piStarDof_conforming (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    IsNormalFluxConforming mesh (piStarDof mesh q) := by
  rw [isNormalFluxConforming_iff]
  intro T₁ T₂ i hhi k₁ k₂ hsub
  simp only [piStarDof_apply, ↓reduceIte, Bool.false_eq_true]
  rw [hhi, hsub]

/-- Enhanced velocity Raviart–Thomas projection `Π^* q ∈ V_h ⊂ L^2(Ω; ℝ^{n+1})` defined by
reconstructing the sub-face normal-flux averages `piStarDof mesh q`. -/
def piStar (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  reconstructVelocity mesh (piStarDof mesh q)

/-- Definitional unfolding of `piStar`. -/
theorem piStar_def (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh q = reconstructVelocity mesh (piStarDof mesh q) := by rfl

/-- `piStar mesh q` always lies in `enhancedVelocitySpace mesh`. -/
theorem piStar_mem_enhancedVelocitySpace (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh q ∈ enhancedVelocitySpace mesh := by
  rw [mem_enhancedVelocitySpace_iff]
  exact ⟨piStarDof mesh q, piStarDof_conforming mesh q, rfl⟩

/-- Additivity of `piStarDof` for piecewise-`C^1` vector fields. -/
theorem piStarDof_add (mesh : EnhancedMesh n Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : IsVectorPiecewiseC1OnMesh mesh q₁) (hq₂ : IsVectorPiecewiseC1OnMesh mesh q₂) :
    piStarDof mesh (q₁ + q₂) = piStarDof mesh q₁ + piStarDof mesh q₂ := by
  ext T i s k
  simp only [piStarDof_apply, Pi.add_apply, PiLp.add_apply]
  have hint : ∀ (q : Vec n → Vec n), IsVectorPiecewiseC1OnMesh mesh q →
      IntegrableOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (((mesh.facePart T i s).sub k).set) volume := fun q hq ↦ by
    let S := (mesh.facePart T i s).sub k
    have hc : ContinuousOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (closedBox S.lo S.hi) :=
      ((hq i).continuousOn_cell T).comp ((continuous_insertCoord i).comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy ↦ by
        rw [mem_closedBox_iff] at hy
        refine ((mesh.cell T).insertCoord_mem_closedSet_iff i _ y).mpr
          ⟨by cases s <;> simp [((mesh.cell T).lt i).le], ?_⟩
        rw [mem_closedBox_iff]
        intro j
        exact ⟨((mesh.facePart T i s).lo_ge k j).trans (hy j).1,
               (hy j).2.trans ((mesh.facePart T i s).hi_le k j)⟩
    have : IsFiniteMeasure (volume.restrict S.set) :=
      ⟨by rw [Measure.restrict_apply_univ, S.volume_set]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBox S.lo S.hi).exists_bound_of_continuousOn hc
    refine Integrable.of_bound
      ((hc.mono (by rw [S.set_def]; exact openBox_subset_closedBox _ _)).aestronglyMeasurable
        S.isOpen_set.measurableSet)
      C ((ae_restrict_mem S.isOpen_set.measurableSet).mono fun y hy ↦ by
        rw [S.set_def] at hy; exact hC y (openBox_subset_closedBox _ _ hy))
  rw [integral_add (hint q₁ hq₁) (hint q₂ hq₂), mul_add]

/-- Scalar homogeneity of `piStarDof`. -/
theorem piStarDof_smul (mesh : EnhancedMesh n Ω) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStarDof mesh (c • q) = c • piStarDof mesh q := by
  ext T i s k
  simp only [piStarDof_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Additivity of `piStar` for piecewise-`C^1` vector fields. -/
theorem piStar_add (mesh : EnhancedMesh n Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : IsVectorPiecewiseC1OnMesh mesh q₁) (hq₂ : IsVectorPiecewiseC1OnMesh mesh q₂) :
    piStar mesh (q₁ + q₂) = piStar mesh q₁ + piStar mesh q₂ := by
  rw [piStar_def, piStarDof_add mesh hq₁ hq₂, reconstructVelocity_add]; rfl

/-- Scalar homogeneity of `piStar`. -/
theorem piStar_smul (mesh : EnhancedMesh n Ω) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh (c • q) = c • piStar mesh q := by
  rw [piStar_def, piStarDof_smul mesh c q, reconstructVelocity_smul]; rfl

end ProjectionDef

/-! ### 3. Discrete Divergence Commutativity (∇ · (Π* q - q), w) = 0 -/

section DivergenceCommutativity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Cellwise divergence conservation of `Π^* q`:
`∫_T (∇ · Π^* q) dx = ∫_T (∇ · q) dx` for every cell `T ∈ T_h`. -/
theorem cell_integral_enhancedDiv_piStar_eq (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (enhancedDiv mesh (piStarDof mesh q)) x =
      ∫ x in ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        strongDiv q x := by
  have hsub : ((mesh.cell T).openSet : Set (Vec n)) ⊆ Ω :=
    SetLike.coe_subset_coe.mpr (mesh.cell_subset T)
  have hlhs_fun : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      (enhancedDiv mesh (piStarDof mesh q)) x =
      ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        enhancedDivFun mesh (piStarDof mesh q) x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
      (enhancedDiv_coeFn_ae mesh (piStarDof mesh q)))
  rw [hlhs_fun]
  -- Compute cell integral of `enhancedDivFun mesh (piStarDof mesh q)` via FTC on each coordinate
  have hint_cell : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x) -
        faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) / (mesh.cell T).side i)
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    have := finiteMeasure_cell (mesh.cell T)
    let B : ℝ := ((∑ kPlus : mesh.FaceIdx T i true, |piStarDof mesh q T i true kPlus|) +
      (∑ kMinus : mesh.FaceIdx T i false, |piStarDof mesh q T i false kMinus|)) /
        (mesh.cell T).side i
    have hff_meas : ∀ s : Bool, Measurable
        (fun x : Vec n ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := fun s ↦ by
      classical
      conv => arg 1; ext x; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
        Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
          (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
    refine Integrable.of_bound
      (((hff_meas true).sub (hff_meas false)).div_const _).aestronglyMeasurable
      B (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ((mesh.cell T).side_pos i)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
      ((mesh.cell T).side_pos i).le
    · classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    · classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  have hdiv_cell : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      enhancedDivFun mesh (piStarDof mesh q) x =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x) -
          faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) / (mesh.cell T).side i := by
    rw [setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet
      (fun x hxT ↦ enhancedDivFun_apply_of_mem_cell mesh (piStarDof mesh q) T hxT),
      integral_finsetSum _ fun i _ ↦ hint_cell i]
  have hint_qi : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1))
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    have := finiteMeasure_cell (mesh.cell T)
    have hc := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      ((hq i).continuousOn_fderivWithin_cell T)
    obtain ⟨C, hC⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hc
    refine (Integrable.of_bound
      ((hc.mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
        (mesh.cell T).openSet.isOpen.measurableSet) C
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hx ↦
        hC x ((mesh.cell T).openSet_subset_closedSet hx))).congr ?_
    filter_upwards [ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet] with x hx
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [(hq i).fderivWithin_eq_fderiv_openCell T hx]
  have hrhs_cell : ∫ x in ((mesh.cell T).openSet : Set (Vec n)), strongDiv q x =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1) := by
    simp_rw [strongDiv_def]
    exact integral_finsetSum _ fun i _ ↦ hint_qi i
  rw [hdiv_cell, hrhs_cell]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_cell i),
    setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_qi i)]
  have hface_meas : MeasurableSet ((mesh.cell T).faceSet i) := by
    rw [RectCell.faceSet_def]; exact (openBox _ _).isOpen.measurableSet
  -- Evaluate inner interval integrals for each y ∈ faceSet i
  have hlhs_inner : ∀ y ∈ (mesh.cell T).faceSet i,
      (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
        (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i (insertCoord i t y)) -
          faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i (insertCoord i t y))) /
            (mesh.cell T).side i) =
      faceFluxAt mesh (piStarDof mesh q) T i true y -
        faceFluxAt mesh (piStarDof mesh q) T i false y := fun y _ ↦ by
    simp_rw [dropCoord_insertCoord]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← RectCell.side_def,
      mul_div_cancel₀ _ ((mesh.cell T).side_pos i).ne']
  have hrhs_inner : ∀ y ∈ (mesh.cell T).faceSet i,
      (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
        fderiv ℝ (fun z ↦ q z i) (insertCoord i t y) (EuclideanSpace.single i 1)) =
      q (insertCoord i ((mesh.cell T).hi i) y) i -
        q (insertCoord i ((mesh.cell T).lo i) y) i := fun y hy ↦ by
    have hdf_cont := (hq i).continuousOn_fderivWithin_cell T
    have hmaps : MapsTo (fun t ↦ insertCoord i t y)
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) (mesh.cell T).closedSet := fun t ht ↦
      ((mesh.cell T).insertCoord_mem_closedSet_iff i t y).mpr
        ⟨ht, openBox_subset_closedBox _ _ (RectCell.faceSet_def (mesh.cell T) i ▸ hy)⟩
    have hins : ContinuousOn (fun t ↦ insertCoord i t y)
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) :=
      ((continuous_insertCoord i).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hcont_t : ContinuousOn
        (fun t ↦ fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet
          (insertCoord i t y) (EuclideanSpace.single i 1))
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf_cont).comp hins hmaps
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ((mesh.cell T).lt i).le
      (((hq i).continuousOn_cell T).comp hins hmaps)
      (fun t ht ↦ by
        have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨ht, hy⟩
        have hfd : HasFDerivAt (fun z ↦ q z i)
            (fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet (insertCoord i t y))
            (insertCoord i t y) := by
          rw [(hq i).fderivWithin_eq_fderiv_openCell T hxT]
          exact (hq i).hasFDerivAt_openCell T hxT
        exact hfd.comp_hasDerivAt t (hasDerivAt_insertCoord i y t))
      (hcont_t.intervalIntegrable_of_Icc ((mesh.cell T).lt i).le)
    have hcongr_oo :
        (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          fderiv ℝ (fun z ↦ q z i) (insertCoord i t y) (EuclideanSpace.single i 1)) =
        ∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
          fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet
            (insertCoord i t y) (EuclideanSpace.single i 1) := by
      rw [intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        intervalIntegral.integral_of_le ((mesh.cell T).lt i).le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxT := ((mesh.cell T).insertCoord_mem_openSet_iff i t y).mpr ⟨ht, hy⟩
      rw [(hq i).fderivWithin_eq_fderiv_openCell T hxT]
    rw [hcongr_oo, hftc]
    rfl
  rw [setIntegral_congr_fun hface_meas hlhs_inner, setIntegral_congr_fun hface_meas hrhs_inner]
  -- Integrate faceFluxAt over faceSet i using facePart
  have hint_face : ∀ s : Bool, IntegrableOn
      (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
      ((mesh.cell T).faceSet i) volume := fun s ↦ by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    have hc : ContinuousOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (closedBox ((mesh.cell T).faceLo i) ((mesh.cell T).faceHi i)) :=
      ((hq i).continuousOn_cell T).comp ((continuous_insertCoord i).comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy ↦
        ((mesh.cell T).insertCoord_mem_closedSet_iff i _ y).mpr
          ⟨by cases s <;> simp [((mesh.cell T).lt i).le], hy⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc
    refine Integrable.of_bound
      (by rw [RectCell.faceSet_def] at hface_meas ⊢
          exact (hc.mono (openBox_subset_closedBox _ _)).aestronglyMeasurable hface_meas) C
      ((ae_restrict_mem hface_meas).mono fun y hy ↦ by
        rw [RectCell.faceSet_def] at hy; exact hC y (openBox_subset_closedBox _ _ hy))
  have hflux_int : ∀ s : Bool,
      (∫ y in (mesh.cell T).faceSet i, faceFluxAt mesh (piStarDof mesh q) T i s y) =
      ∫ y in (mesh.cell T).faceSet i,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := fun s ↦ by
    have hsplit_face := (mesh.facePart T i s).setIntegral_eq_sum ((mesh.cell T).face_lt i)
      (by rw [← RectCell.faceSet_def]; exact hint_face s)
    rw [← RectCell.faceSet_def] at hsplit_face
    rw [hsplit_face]
    have hsplit_flux :
        (∫ y in (mesh.cell T).faceSet i, faceFluxAt mesh (piStarDof mesh q) T i s y) =
        ∑ k : mesh.FaceIdx T i s,
          ∫ y in ((mesh.facePart T i s).sub k).set,
            faceFluxAt mesh (piStarDof mesh q) T i s y := by
      have hff_int : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i s)
          ((mesh.cell T).faceSet i) volume := by
        have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
          ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
        classical
        refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
          conv => arg 1; ext y; rw [faceFluxAt_def]
          exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
            Measurable.ite ((mesh.facePart T i s).sub k).isOpen_set.measurableSet
              measurable_const measurable_const))
          (∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, faceFluxAt_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      have hsf := (mesh.facePart T i s).setIntegral_eq_sum ((mesh.cell T).face_lt i)
        (by rw [← RectCell.faceSet_def]; exact hff_int)
      rw [← RectCell.faceSet_def] at hsf; exact hsf
    rw [hsplit_flux]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let S := (mesh.facePart T i s).sub k
    have hcongr_k : ∀ y ∈ S.set,
        faceFluxAt mesh (piStarDof mesh q) T i s y = piStarDof mesh q T i s k := fun y hy ↦ by
      classical rw [faceFluxAt_def]; dsimp only [S] at hy; rw [Finset.sum_eq_single k]
      · simp only [hy, ↓reduceIte]
      · intro m _ hne
        simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
          ↓reduceIte]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [setIntegral_congr_fun S.isOpen_set.measurableSet hcongr_k, setIntegral_const, smul_eq_mul,
      S.measureReal_set, piStarDof_apply, ← mul_assoc, mul_inv_cancel₀ S.measure_pos.ne', one_mul]
  have hint_ff_true : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i true)
      ((mesh.cell T).faceSet i) volume := by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    classical
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
      conv => arg 1; ext y; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i true)) fun k _ ↦
        Measurable.ite ((mesh.facePart T i true).sub k).isOpen_set.measurableSet
          measurable_const measurable_const))
      (∑ k : mesh.FaceIdx T i true, |piStarDof mesh q T i true k|) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, faceFluxAt_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hint_ff_false : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i false)
      ((mesh.cell T).faceSet i) volume := by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    classical
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
      conv => arg 1; ext y; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i false)) fun k _ ↦
        Measurable.ite ((mesh.facePart T i false).sub k).isOpen_set.measurableSet
          measurable_const measurable_const))
      (∑ k : mesh.FaceIdx T i false, |piStarDof mesh q T i false k|) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, faceFluxAt_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h1 := hflux_int true; have h2 := hflux_int false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have hf1 := hint_face true; have hf2 := hint_face false
  simp only [↓reduceIte, Bool.false_eq_true] at hf1 hf2
  rw [integral_sub hint_ff_true hint_ff_false, integral_sub hf1 hf2, h1, h2]

/-- Discrete divergence commutativity `(∇ · (Π^* q - q), w)_Ω = 0` for all `w ∈ W_h`. -/
theorem inner_enhancedDiv_piStar_sub_div_eq_zero (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪enhancedDiv mesh (piStarDof mesh q) - hq.memLp_strongDiv.toLp (strongDiv q), w⟫_ℝ = 0 := by
  rw [piecewiseConstantSpace_def] at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨T, rfl⟩
    rw [inner_sub_left,
      real_inner_comm (cellIndicator mesh T) (enhancedDiv mesh (piStarDof mesh q)),
      real_inner_comm (cellIndicator mesh T) (hq.memLp_strongDiv.toLp (strongDiv q)),
      cellIndicator_def,
      L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)),
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) hq.memLp_strongDiv.coeFn_toLp),
      cell_integral_enhancedDiv_piStar_eq mesh hq T, sub_self]
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

end DivergenceCommutativity

/-! ### 4. Global L²(Ω) Interpolation Error Estimate for Π* -/

section ProjectionApprox

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma sum_coord_deriv_sq_le_opNorm_sq_local {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 ≤ ‖L‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ L (EuclideanSpace.single j 1))
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hLv : L v = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
    have hv_sum : v = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) • EuclideanSpace.single j 1 := by
      simpa [v, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v).symm
    rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, sq]
  have hbound : ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 ≤ ‖L‖ * ‖v‖ :=
    hLv.symm.le.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (L.le_opNorm v)))
  by_cases hv0 : ‖v‖ = 0
  · rw [← hv_sq, hv0, zero_pow two_ne_zero]; exact sq_nonneg _
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hle : ‖v‖ ≤ ‖L‖ := by rw [← hv_sq, sq] at hbound; nlinarith
    rw [← hv_sq]; exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private lemma opNorm_fderiv_sq_le_sum_partial_sq {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
  have hop : ‖L‖ ≤ Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun x ↦ ?_
    have hx_sum : x = ∑ j : Fin m, (x j) • EuclideanSpace.single j 1 := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
    have hLx : |L x| ≤
        Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) *
          Real.sqrt (∑ j : Fin m, (x j) ^ 2) := by
      conv_lhs => rw [hx_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      calc |∑ j : Fin m, x j * L (EuclideanSpace.single j 1)|
          ≤ ∑ j : Fin m, |L (EuclideanSpace.single j 1)| * |x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul, mul_comm])
        _ ≤ Real.sqrt (∑ j : Fin m, |L (EuclideanSpace.single j 1)| ^ 2) *
              Real.sqrt (∑ j : Fin m, |x j| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) *
              Real.sqrt (∑ j : Fin m, (x j) ^ 2) := by simp only [sq_abs]
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using hLx
  exact ((sq_le_sq₀ (norm_nonneg L) (Real.sqrt_nonneg _)).mpr hop).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma prism_poincare_and_faceAvg (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {g : Vec n → ℝ} (hg_cont : ContinuousOn g T.closedSet)
    (hdf_cont : ContinuousOn (fderivWithin ℝ g T.closedSet) T.closedSet)
    (hderiv : ∀ x ∈ (T.openSet : Set (Vec n)), HasFDerivAt g (fderiv ℝ g x) x)
    (heq : ∀ x ∈ (T.openSet : Set (Vec n)), fderivWithin ℝ g T.closedSet x = fderiv ℝ g x)
    (s : Bool) :
    (∫ x in prismSet T i S,
        (g x - (prismMeasure T i S)⁻¹ * ∫ z in prismSet T i S, g z) ^ 2 ≤
      T.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in prismSet T i S, (fderiv ℝ g x (EuclideanSpace.single j 1)) ^ 2) ∧
    ((T.side i * S.measure) *
      (S.measure⁻¹ * (∫ y in S.set, g (insertCoord i (if s then T.hi i else T.lo i) y)) -
        (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, g x) ^ 2 ≤
      (T.side i) ^ 2 *
        ∫ x in prismSet T i S, (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2) := by
  classical
  let a₀ : Fin (n + 1) → ℝ := i.insertNth (α := fun _ ↦ ℝ) (T.lo i) S.lo
  let b₀ : Fin (n + 1) → ℝ := i.insertNth (α := fun _ ↦ ℝ) (T.hi i) S.hi
  have hab₀ : ∀ j, a₀ j < b₀ j := fun j ↦
    Fin.succAboveCases i (by simpa [a₀, b₀] using T.lt i) (fun r ↦ by simpa [a₀, b₀] using S.lt r) j
  let P₀ : RectCell n := ⟨a₀, b₀, hab₀⟩
  have hSsub : S.set ⊆ T.faceSet i := fun y hy ↦ (T.mem_faceSet_iff i).mpr fun j ↦ by
    have hj := hS j
    rw [RectCell.faceLo_apply, RectCell.faceHi_apply] at hj
    exact ⟨lt_of_le_of_lt hj.1 ((OpenSubBox.mem_set_iff _).mp hy j).1,
      lt_of_lt_of_le ((OpenSubBox.mem_set_iff _).mp hy j).2 hj.2⟩
  have hP₀_open : (P₀.openSet : Set (Vec n)) = prismSet T i S := by
    ext x
    simp only [SetLike.mem_coe, RectCell.mem_openSet_iff, mem_prismSet_iff, OpenSubBox.mem_set_iff,
      dropCoord_apply, P₀, a₀, b₀]
    refine ⟨fun h ↦ ⟨(by simpa using (h i).1), (by simpa using (h i).2),
      fun j ↦ by simpa using h (i.succAbove j)⟩,
      fun ⟨h1, h2, h3⟩ j ↦ Fin.succAboveCases i (by simpa using ⟨h1, h2⟩)
        (fun r ↦ by simpa using h3 r) j⟩
  have hP₀_sub_open : (P₀.openSet : Set (Vec n)) ⊆ (T.openSet : Set (Vec n)) :=
    hP₀_open.symm ▸ prismSet_subset_openSet T i S hSsub
  have hP₀_closed : P₀.closedSet ⊆ T.closedSet := fun x hx ↦
    T.mem_closedSet_iff.mpr fun j ↦
      Fin.succAboveCases i (by simpa [P₀, a₀, b₀] using (P₀.mem_closedSet_iff.mp hx) i) (fun r ↦ by
        have hr := (P₀.mem_closedSet_iff.mp hx) (i.succAbove r)
        have hs := hS r
        rw [RectCell.faceLo_apply, RectCell.faceHi_apply] at hs
        simp only [P₀, a₀, b₀, Fin.insertNth_apply_succAbove] at hr
        exact ⟨hs.1.trans hr.1, hr.2.trans hs.2⟩) j
  have hP₀_meas : P₀.measure = prismMeasure T i S := by
    rw [RectCell.measure_def, prismMeasure_def, Fin.prod_univ_succAbove _ i]
    simp [P₀, a₀, b₀, RectCell.side_def, OpenSubBox.measure_def]
  have hP₀_lo_i : P₀.lo i = T.lo i := by simp [P₀, a₀]
  have hP₀_hi_i : P₀.hi i = T.hi i := by simp [P₀, b₀]
  have hP₀_side_i : P₀.side i = T.side i := by simp [RectCell.side_def, hP₀_lo_i, hP₀_hi_i]
  have hP₀_side_le : ∀ j : Fin (n + 1), P₀.side j ≤ T.meshSize := fun j ↦
    Fin.succAboveCases i (by rw [hP₀_side_i]; exact T.side_le_meshSize i) (fun r ↦ by
      have hEq : P₀.side (i.succAbove r) = S.hi r - S.lo r := by
        simp [RectCell.side_def, P₀, a₀, b₀]
      have hle : S.hi r - S.lo r ≤ T.side (i.succAbove r) := by
        have := hS r; simp only [RectCell.faceLo_apply, RectCell.faceHi_apply,
          RectCell.side_def] at this ⊢; linarith
      exact (hEq ▸ hle).trans (T.side_le_meshSize (i.succAbove r))) j
  have := finiteMeasure_cell P₀
  obtain ⟨C, hC⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hg_cont
  let B : ℝ := max C 0
  have hB : ∀ x ∈ T.closedSet, ‖g x‖ ≤ B := fun x hx ↦ (hC x hx).trans (le_max_left C 0)
  let θ : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) + 2))⁻¹
  let a : ℕ → Fin (n + 1) → ℝ := fun k j ↦ P₀.lo j + θ k * P₀.side j
  let b : ℕ → Fin (n + 1) → ℝ := fun k j ↦ P₀.hi j - θ k * P₀.side j
  have hθ_pos : ∀ k, 0 < θ k := fun _ ↦ by positivity
  have hθ_lt : ∀ k, 2 * θ k < 1 := fun k ↦ by
    dsimp only [θ]; rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))]; linarith
  have hside_k : ∀ k j, b k j - a k j = (1 - 2 * θ k) * P₀.side j := fun k j ↦ by
    dsimp only [a, b]; rw [RectCell.side_def]; ring
  have hab_k : ∀ k j, a k j < b k j := fun k j ↦ by
    rw [← sub_pos, hside_k k j]; exact mul_pos (sub_pos.mpr (hθ_lt k)) (P₀.side_pos j)
  let Pk : ℕ → RectCell n := fun k ↦ ⟨a k, b k, hab_k k⟩
  have hclosed_sub : ∀ k, (Pk k).closedSet ⊆ (P₀.openSet : Set (Vec n)) := fun k x hx ↦ by
    rw [SetLike.mem_coe, P₀.mem_openSet_iff]; intro j
    have hj := (Pk k).mem_closedSet_iff.mp hx j
    have hpos := mul_pos (hθ_pos k) (P₀.side_pos j)
    exact ⟨by dsimp only [Pk, a] at hj; linarith, by dsimp only [Pk, b] at hj; linarith⟩
  have hclosed_sub_T : ∀ k, (Pk k).closedSet ⊆ (T.openSet : Set (Vec n)) :=
    fun k ↦ (hclosed_sub k).trans hP₀_sub_open
  have hopen_sub : ∀ k, ((Pk k).openSet : Set (Vec n)) ⊆ (P₀.openSet : Set (Vec n)) :=
    fun k ↦ (Pk k).openSet_subset_closedSet.trans (hclosed_sub k)
  have hrew : ∀ (k : ℕ) (f : Vec n → ℝ), (∫ z in ((Pk k).openSet : Set (Vec n)), f z) =
      ∫ z in (P₀.openSet : Set (Vec n)), ((Pk k).openSet : Set (Vec n)).indicator f z :=
    fun k _ ↦ by rw [setIntegral_indicator (Pk k).openSet.isOpen.measurableSet,
      inter_eq_self_of_subset_right (hopen_sub k)]
  have hint_partial : ∀ j : Fin (n + 1), IntegrableOn
      (fun x ↦ (fderiv ℝ g x (EuclideanSpace.single j 1)) ^ 2)
      (P₀.openSet : Set (Vec n)) volume := fun j ↦ by
    have hc : ContinuousOn
        (fun x ↦ (fderivWithin ℝ g T.closedSet x (EuclideanSpace.single j 1)) ^ 2)
        T.closedSet :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j 1)).continuous.comp_continuousOn hdf_cont).pow 2
    obtain ⟨Cd, hCd⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hc
    refine (Integrable.of_bound
      ((hc.mono (P₀.openSet_subset_closedSet.trans hP₀_closed)).aestronglyMeasurable
        P₀.openSet.isOpen.measurableSet) Cd
      ((ae_restrict_mem P₀.openSet.isOpen.measurableSet).mono fun x hx ↦
        hCd x (T.openSet_subset_closedSet (hP₀_sub_open hx)))).congr ?_
    filter_upwards [ae_restrict_mem P₀.openSet.isOpen.measurableSet] with x hx
    rw [heq x (hP₀_sub_open hx)]
  have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hmem_ev : ∀ x ∈ (P₀.openSet : Set (Vec n)),
      ∀ᶠ k in Filter.atTop, x ∈ ((Pk k).openSet : Set (Vec n)) := fun x hx ↦ by
    refine (Filter.eventually_all.mpr fun j ↦ ?_).mono fun k hk ↦ (Pk k).mem_openSet_iff.mpr hk
    have hj := (P₀.mem_openSet_iff.mp hx) j
    exact ((by simpa [Pk, a] using tendsto_const_nhds.add (hθ_tendsto.mul_const (P₀.side j)) :
        Filter.Tendsto (fun k ↦ a k j) Filter.atTop (nhds (P₀.lo j))).eventually
          (gt_mem_nhds hj.1)).and
      ((by simpa [Pk, b] using tendsto_const_nhds.sub (hθ_tendsto.mul_const (P₀.side j)) :
        Filter.Tendsto (fun k ↦ b k j) Filter.atTop (nhds (P₀.hi j))).eventually (lt_mem_nhds hj.2))
  have hg_aem : AEStronglyMeasurable g (volume.restrict (P₀.openSet : Set (Vec n))) :=
    (hg_cont.mono (P₀.openSet_subset_closedSet.trans hP₀_closed)).aestronglyMeasurable
      P₀.openSet.isOpen.measurableSet
  have hint_g_tendsto : Filter.Tendsto (fun k ↦ ∫ z in ((Pk k).openSet : Set (Vec n)), g z)
      Filter.atTop (nhds (∫ z in (P₀.openSet : Set (Vec n)), g z)) := by
    simp_rw [hrew _ g]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun k ↦ hg_aem.indicator (Pk k).openSet.isOpen.measurableSet)
      (integrable_const B) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem P₀.openSet.isOpen.measurableSet] with z hz
      rw [norm_indicator_eq_indicator_norm, Set.indicator_apply]; split_ifs
      · exact hB z (T.openSet_subset_closedSet (hP₀_sub_open hz))
      · exact le_max_right C 0
    · filter_upwards [ae_restrict_mem P₀.openSet.isOpen.measurableSet] with z hz
      exact tendsto_const_nhds.congr' ((hmem_ev z hz).mono fun k hk ↦ (indicator_of_mem hk g).symm)
  have hmeas_k : ∀ k, (Pk k).measure = (1 - 2 * θ k) ^ (n + 1) * P₀.measure := fun k ↦ by
    rw [RectCell.measure_def, RectCell.measure_def]
    simp_rw [RectCell.side_def, show ∀ j, (Pk k).hi j - (Pk k).lo j = (1 - 2 * θ k) * P₀.side j from
      hside_k k]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [RectCell.side_def]
  have hmeas_val_tendsto :
      Filter.Tendsto (fun k ↦ (Pk k).measure) Filter.atTop (nhds P₀.measure) := by
    simp_rw [hmeas_k]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hθ_tendsto.const_mul 2)).pow (n + 1)).mul_const P₀.measure
  have hmeas_inv_tendsto :
      Filter.Tendsto (fun k ↦ ((Pk k).measure)⁻¹) Filter.atTop (nhds P₀.measure⁻¹) :=
    hmeas_val_tendsto.inv₀ P₀.measure_pos.ne'
  have hg_cont_k : ∀ k, ContinuousOn g (Pk k).closedSet :=
    fun k ↦ hg_cont.mono ((hclosed_sub_T k).trans T.openSet_subset_closedSet)
  have hdf_cont_k : ∀ k, ContinuousOn (fderiv ℝ g) (Pk k).closedSet := fun k ↦
    (hdf_cont.mono ((hclosed_sub_T k).trans T.openSet_subset_closedSet)).congr fun x hx ↦
      (heq x (hclosed_sub_T k hx)).symm
  have hderiv_k : ∀ k, ∀ x ∈ (Pk k).closedSet, HasFDerivAt g (fderiv ℝ g x) x :=
    fun k x hx ↦ hderiv x (hclosed_sub_T k hx)
  refine ⟨?_, ?_⟩
  · -- Part 1: Poincaré inequality on prismSet T i S
    rw [← hP₀_open, ← hP₀_meas]
    let m : ℕ → ℝ := fun k ↦ ((Pk k).measure)⁻¹ * ∫ z in ((Pk k).openSet : Set (Vec n)), g z
    have hm_bound : ∀ k, ‖m k‖ ≤ B := fun k ↦ by
      have hpos : 0 < (Pk k).measure := (Pk k).measure_pos
      have hbd : ‖∫ z in ((Pk k).openSet : Set (Vec n)), g z‖ ≤ B * (Pk k).measure := by
        rw [← (Pk k).measureReal_openSet]
        exact norm_setIntegral_le_of_norm_le_const (Pk k).volume_openSet_ne_top.lt_top
          fun z hz ↦ hB z (T.openSet_subset_closedSet (hP₀_sub_open (hopen_sub k hz)))
      dsimp only [m]; rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)).trans_eq
        (by field_simp [hpos.ne'])
    have hstep1 : ∀ k : ℕ,
        ∫ x in ((Pk k).openSet : Set (Vec n)), (g x - m k) ^ 2 ≤
          T.meshSize ^ 2 * ∑ j : Fin (n + 1),
            ∫ x in (P₀.openSet : Set (Vec n)), (fderiv ℝ g x (EuclideanSpace.single j 1)) ^ 2 := by
      intro k
      have hbox := openBox_integral_sub_avg_sq_le (hab_k k)
        (RectCell.closedSet_def (Pk k) ▸ hg_cont_k k)
        (RectCell.closedSet_def (Pk k) ▸ hdf_cont_k k)
        (RectCell.closedSet_def (Pk k) ▸ hderiv_k k)
      have hPk_meas : ∏ j : Fin (n + 1), (b k j - a k j) = (Pk k).measure := by
        rw [RectCell.measure_def]; simp_rw [RectCell.side_def]; rfl
      have hPk_open : (openBox (a k) (b k) : Set (Vec n)) = ((Pk k).openSet : Set (Vec n)) := by
        rw [RectCell.openSet_def]
      rw [hPk_meas, hPk_open] at hbox
      change ∫ x in ((Pk k).openSet : Set (Vec n)), (g x - m k) ^ 2 ≤ _
      refine hbox.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_
        (setIntegral_mono_set (hint_partial j) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun x hx ↦ hopen_sub k hx))
        (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      rw [hside_k k j]
      have hle : (1 - 2 * θ k) * P₀.side j ≤ T.meshSize :=
        (by nlinarith [hθ_pos k, P₀.side_pos j] : (1 - 2 * θ k) * P₀.side j ≤ P₀.side j).trans
          (hP₀_side_le j)
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hθ_lt k).le) (P₀.side_pos j).le) hle 2
    have hlhs1_tendsto : Filter.Tendsto
        (fun k ↦ ∫ x in ((Pk k).openSet : Set (Vec n)), (g x - m k) ^ 2)
        Filter.atTop (nhds (∫ x in (P₀.openSet : Set (Vec n)),
          (g x - P₀.measure⁻¹ * ∫ z in (P₀.openSet : Set (Vec n)), g z) ^ 2)) := by
      simp_rw [hrew _ (fun x ↦ (g x - m _) ^ 2)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
        (fun k ↦ ((hg_aem.sub aestronglyMeasurable_const).pow 2).indicator
          (Pk k).openSet.isOpen.measurableSet) (integrable_const ((2 * B) ^ 2)) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem P₀.openSet.isOpen.measurableSet] with x hx
        rw [norm_indicator_eq_indicator_norm, Set.indicator_apply]; split_ifs
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            ((add_le_add (hB x (T.openSet_subset_closedSet (hP₀_sub_open hx)))
              (hm_bound k)).trans_eq (by ring))) 2
        · exact sq_nonneg _
      · filter_upwards [ae_restrict_mem P₀.openSet.isOpen.measurableSet] with x hx
        exact ((tendsto_const_nhds.sub (hmeas_inv_tendsto.mul hint_g_tendsto)).pow 2).congr'
          ((hmem_ev x hx).mono fun k hk ↦ (indicator_of_mem hk _).symm)
    exact le_of_tendsto hlhs1_tendsto (Filter.Eventually.of_forall hstep1)
  · -- Part 2: Face-average to prism-average bound on prismSet T i S
    rw [← hP₀_open]
    let Sk : ℕ → OpenSubBox n := fun k ↦ ⟨(Pk k).faceLo i, (Pk k).faceHi i, (Pk k).face_lt i⟩
    have hSk_lo : ∀ k j, (Sk k).lo j = S.lo j + θ k * (S.hi j - S.lo j) := fun k j ↦ by
      simp [Sk, RectCell.faceLo_apply, Pk, a, RectCell.side_def, P₀, a₀, b₀]
    have hSk_hi : ∀ k j, (Sk k).hi j = S.hi j - θ k * (S.hi j - S.lo j) := fun k j ↦ by
      simp [Sk, RectCell.faceHi_apply, Pk, b, RectCell.side_def, P₀, a₀, b₀]
    have hSk_sub : ∀ k, (Sk k).set ⊆ S.set := fun k y hy ↦ by
      rw [OpenSubBox.mem_set_iff] at hy ⊢; intro j
      have hj := hy j; rw [hSk_lo, hSk_hi] at hj
      have hpos := mul_pos (hθ_pos k) (sub_pos.mpr (S.lt j))
      exact ⟨by linarith, by linarith⟩
    have hSk_meas : ∀ k, (Sk k).measure = (1 - 2 * θ k) ^ n * S.measure := fun k ↦ by
      rw [OpenSubBox.measure_def, OpenSubBox.measure_def]
      have hdiff : ∀ j, (Sk k).hi j - (Sk k).lo j = (1 - 2 * θ k) * (S.hi j - S.lo j) := fun j ↦ by
        rw [hSk_lo, hSk_hi]; ring
      simp_rw [hdiff]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hSk_meas_inv_tendsto :
        Filter.Tendsto (fun k ↦ ((Sk k).measure)⁻¹) Filter.atTop (nhds S.measure⁻¹) := by
      have hval : Filter.Tendsto (fun k ↦ (Sk k).measure) Filter.atTop (nhds S.measure) := by
        simp_rw [hSk_meas]
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (hθ_tendsto.const_mul 2)).pow n).mul_const S.measure
      exact hval.inv₀ S.measure_pos.ne'
    have hSk_side_mul_meas : ∀ k, (Pk k).side i * (Sk k).measure = (Pk k).measure := fun k ↦ by
      rw [mul_comm, ← (Pk k).faceMeasure_mul_side i]
      congr 1
      rw [OpenSubBox.measure_def, RectCell.faceMeasure_def]
      simp [Sk, RectCell.faceLo_apply, RectCell.faceHi_apply, RectCell.side_def]
    have hSk_prism : ∀ k, prismSet (Pk k) i (Sk k) = ((Pk k).openSet : Set (Vec n)) := fun k ↦ by
      ext x
      have hset : (Sk k).set = (Pk k).faceSet i := by
        rw [OpenSubBox.set_def, RectCell.faceSet_def]
      simp only [mem_prismSet_iff, hset, SetLike.mem_coe]
      have h := (Pk k).insertCoord_mem_openSet_iff i (x i) (dropCoord i x)
      rw [insertCoord_dropCoord] at h; rw [h, and_assoc]
    let tk : ℕ → ℝ := fun k ↦ if s then (Pk k).hi i else (Pk k).lo i
    let t₀ : ℝ := if s then T.hi i else T.lo i
    have htk_mem : ∀ k, tk k ∈ Icc (T.lo i) (T.hi i) := fun k ↦ by
      have hpos := mul_pos (hθ_pos k) (T.side_pos i)
      have hlt : θ k * T.side i < T.side i := by nlinarith [hθ_lt k, T.side_pos i]
      cases s
      · simp only [tk, Bool.false_eq_true, ↓reduceIte, Pk, a, hP₀_lo_i, hP₀_side_i, mem_Icc]
        rw [RectCell.side_def] at hpos hlt ⊢; exact ⟨by linarith, by linarith⟩
      · simp only [tk, ↓reduceIte, Pk, b, hP₀_hi_i, hP₀_side_i, mem_Icc]
        rw [RectCell.side_def] at hpos hlt ⊢; exact ⟨by linarith, by linarith⟩
    have htk_tendsto : Filter.Tendsto tk Filter.atTop (nhds t₀) := by
      cases s
      · simp only [tk, t₀, Bool.false_eq_true, ↓reduceIte, Pk, a, hP₀_lo_i, hP₀_side_i]
        simpa using tendsto_const_nhds.add (hθ_tendsto.mul_const (T.side i))
      · simp only [tk, t₀, ↓reduceIte, Pk, b, hP₀_hi_i, hP₀_side_i]
        simpa using tendsto_const_nhds.sub (hθ_tendsto.mul_const (T.side i))
    have hmem_ev_face : ∀ y ∈ S.set, ∀ᶠ k in Filter.atTop, y ∈ (Sk k).set := fun y hy ↦ by
      refine (Filter.eventually_all.mpr fun j ↦ ?_).mono fun k hk ↦
        (OpenSubBox.mem_set_iff _).mpr hk
      have hj := (OpenSubBox.mem_set_iff _).mp hy j
      have hlo : Filter.Tendsto (fun k ↦ (Sk k).lo j) Filter.atTop (nhds (S.lo j)) := by
        simp_rw [hSk_lo]
        simpa using tendsto_const_nhds.add (hθ_tendsto.mul_const (S.hi j - S.lo j))
      have hhi : Filter.Tendsto (fun k ↦ (Sk k).hi j) Filter.atTop (nhds (S.hi j)) := by
        simp_rw [hSk_hi]
        simpa using tendsto_const_nhds.sub (hθ_tendsto.mul_const (S.hi j - S.lo j))
      exact (hlo.eventually (gt_mem_nhds hj.1)).and (hhi.eventually (lt_mem_nhds hj.2))
    have hface_tendsto : Filter.Tendsto
        (fun k ↦ ∫ y in (Sk k).set, g (insertCoord i (tk k) y)) Filter.atTop
        (nhds (∫ y in S.set, g (insertCoord i t₀ y))) := by
      have : IsFiniteMeasure (volume.restrict S.set) :=
        ⟨by rw [Measure.restrict_apply_univ, S.volume_set]; exact ENNReal.ofReal_lt_top⟩
      have hrew_f : ∀ k, (∫ y in (Sk k).set, g (insertCoord i (tk k) y)) =
          ∫ y in S.set, (Sk k).set.indicator (fun y ↦ g (insertCoord i (tk k) y)) y := fun k ↦ by
        rw [setIntegral_indicator (Sk k).isOpen_set.measurableSet,
          inter_eq_self_of_subset_right (hSk_sub k)]
      simp_rw [hrew_f]
      have hins_mem : ∀ (t : ℝ) (_ : t ∈ Icc (T.lo i) (T.hi i)) (y : EuclideanSpace ℝ (Fin n)),
          y ∈ closedBox S.lo S.hi → insertCoord i t y ∈ T.closedSet := fun t ht y hy ↦ by
        rw [mem_closedBox_iff] at hy
        refine (T.insertCoord_mem_closedSet_iff i t y).mpr ⟨ht, ?_⟩
        rw [mem_closedBox_iff]
        intro j; exact ⟨(hS j).1.trans (hy j).1, (hy j).2.trans (hS j).2⟩
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun k ↦ ?_) (integrable_const B) (fun k ↦ ?_) ?_
      · have hc : ContinuousOn (fun y ↦ g (insertCoord i (tk k) y)) (closedBox S.lo S.hi) :=
          hg_cont.comp ((continuous_insertCoord i).comp
            (continuous_const.prodMk continuous_id)).continuousOn (hins_mem (tk k) (htk_mem k))
        exact ((hc.mono (by
          rw [S.set_def]; exact openBox_subset_closedBox _ _)).aestronglyMeasurable
          S.isOpen_set.measurableSet).indicator (Sk k).isOpen_set.measurableSet
      · filter_upwards [ae_restrict_mem S.isOpen_set.measurableSet] with y hy
        rw [norm_indicator_eq_indicator_norm, Set.indicator_apply]; split_ifs
        · exact hB _ (hins_mem (tk k) (htk_mem k) y
            (openBox_subset_closedBox _ _ (by rwa [← S.set_def])))
        · exact le_max_right C 0
      · filter_upwards [ae_restrict_mem S.isOpen_set.measurableSet] with y hy
        have hy_closed : y ∈ closedBox S.lo S.hi :=
          openBox_subset_closedBox _ _ (by rwa [← S.set_def])
        have ht₀_mem : t₀ ∈ Icc (T.lo i) (T.hi i) := by
          cases s <;> simp [t₀, (T.lt i).le]
        have hpt_tendsto : Filter.Tendsto (fun k ↦ g (insertCoord i (tk k) y)) Filter.atTop
            (nhds (g (insertCoord i t₀ y))) := by
          have hcwa := hg_cont (insertCoord i t₀ y) (hins_mem t₀ ht₀_mem y hy_closed)
          have hcoord : Filter.Tendsto (fun k ↦ insertCoord i (tk k) y) Filter.atTop
              (nhdsWithin (insertCoord i t₀ y) T.closedSet) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (((continuous_insertCoord i).comp
                (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp htk_tendsto)
              (Filter.Eventually.of_forall fun k ↦ hins_mem (tk k) (htk_mem k) y hy_closed)
          exact hcwa.tendsto.comp hcoord
        exact hpt_tendsto.congr'
          ((hmem_ev_face y hy).mono fun k hk ↦ (indicator_of_mem hk _).symm)
    have hstep2 : ∀ k : ℕ,
        ((Pk k).measure) *
          (((Sk k).measure)⁻¹ * (∫ y in (Sk k).set, g (insertCoord i (tk k) y)) -
            ((Pk k).measure)⁻¹ * ∫ x in ((Pk k).openSet : Set (Vec n)), g x) ^ 2 ≤
        (T.side i) ^ 2 *
          ∫ x in (P₀.openSet : Set (Vec n)), (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := by
      intro k
      have hraw : ((Pk k).side i * (Sk k).measure) *
          (((Sk k).measure)⁻¹ * (∫ y in (Sk k).set, g (insertCoord i (tk k) y)) -
            ((Pk k).side i * (Sk k).measure)⁻¹ * ∫ x in prismSet (Pk k) i (Sk k), g x) ^ 2 ≤
          ((Pk k).side i) ^ 2 *
            ∫ x in prismSet (Pk k) i (Sk k), (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := by
        cases s
        · exact prism_faceAvg_sub_cellAvg_sq_le_lo (Pk k) i (Sk k) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
            (hg_cont_k k) (hdf_cont_k k) (hderiv_k k)
        · exact prism_faceAvg_sub_cellAvg_sq_le_hi (Pk k) i (Sk k) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
            (hg_cont_k k) (hdf_cont_k k) (hderiv_k k)
      rw [hSk_side_mul_meas k, hSk_prism k] at hraw
      refine hraw.trans (mul_le_mul ?_
        (setIntegral_mono_set (hint_partial i) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun x hx ↦ hopen_sub k hx))
        (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      have hsi : (Pk k).side i = (1 - 2 * θ k) * T.side i := by
        rw [RectCell.side_def, show (Pk k).hi i - (Pk k).lo i = (1 - 2 * θ k) * P₀.side i from
          hside_k k i, hP₀_side_i]
      rw [hsi]
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hθ_lt k).le) (T.side_pos i).le)
        (by nlinarith [hθ_pos k, T.side_pos i]) 2
    have hP₀_meas_eq : P₀.measure = T.side i * S.measure := by
      rw [hP₀_meas, prismMeasure_def]
    have hlhs2_tendsto : Filter.Tendsto
        (fun k ↦ ((Pk k).measure) *
          (((Sk k).measure)⁻¹ * (∫ y in (Sk k).set, g (insertCoord i (tk k) y)) -
            ((Pk k).measure)⁻¹ * ∫ x in ((Pk k).openSet : Set (Vec n)), g x) ^ 2)
        Filter.atTop
        (nhds ((T.side i * S.measure) *
          (S.measure⁻¹ * (∫ y in S.set, g (insertCoord i t₀ y)) -
            (T.side i * S.measure)⁻¹ * ∫ x in (P₀.openSet : Set (Vec n)), g x) ^ 2)) := by
      rw [← hP₀_meas_eq]
      exact hmeas_val_tendsto.mul
        (((hSk_meas_inv_tendsto.mul hface_tendsto).sub
          (hmeas_inv_tendsto.mul hint_g_tendsto)).pow 2)
    exact le_of_tendsto hlhs2_tendsto (Filter.Eventually.of_forall hstep2)

private lemma side_face_err_sq_le (mesh : EnhancedMesh n Ω)
    {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 ≤
      4 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  have := finiteMeasure_cell (mesh.cell T)
  have hq_cont := (hq i).continuousOn_cell T
  have hdf_cont := (hq i).continuousOn_fderivWithin_cell T
  have hq_deriv : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
      HasFDerivAt (fun z ↦ q z i) (fderiv ℝ (fun z ↦ q z i) x) x :=
    fun x hx ↦ (hq i).hasFDerivAt_openCell T hx
  have hq_eq : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
      fderivWithin ℝ (fun z ↦ q z i) (mesh.cell T).closedSet x = fderiv ℝ (fun z ↦ q z i) x :=
    fun x hx ↦ (hq i).fderivWithin_eq_fderiv_openCell T hx
  have hint_err : IntegrableOn
      (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := by
    obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
    let Bf : ℝ := ∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|
    have hBf_nn : 0 ≤ Bf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hff_meas : Measurable
        (fun x ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := by
      classical
      conv => arg 1; ext x; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
        Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
          (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
    have haesm : AEStronglyMeasurable
        (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
      (continuous_pow 2).comp_aestronglyMeasurable
        (((hq i).memLp.mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))
            le_rfl)).aestronglyMeasurable.sub hff_meas.aestronglyMeasurable)
    refine Integrable.of_bound haesm ((max Cq 0 + Bf) ^ 2)
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hxT ↦ ?_)
    have hCq_nn : 0 ≤ Cq :=
      (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet hxT))
    rw [Real.norm_eq_abs, abs_pow,
      sq_le_sq₀ (abs_nonneg _) (add_nonneg (le_max_of_le_left hCq_nn) hBf_nn)]
    have hq_le : |q x i| ≤ max Cq 0 :=
      (hCq x ((mesh.cell T).openSet_subset_closedSet hxT)).trans (le_max_left _ _)
    have hf_le : |faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)| ≤ Bf := by
      classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    exact (abs_sub _ _).trans (add_le_add hq_le hf_le)
  rw [setIntegral_rectCell_eq_sum_prismSet (mesh.cell T) i (mesh.facePart T i s) hint_err]
  have hprism_le : ∀ k : mesh.FaceIdx T i s,
      ∫ x in prismSet (mesh.cell T) i ((mesh.facePart T i s).sub k),
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 ≤
      4 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in prismSet (mesh.cell T) i ((mesh.facePart T i s).sub k),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := fun k ↦ by
    let S := (mesh.facePart T i s).sub k
    let P := prismSet (mesh.cell T) i S
    let cFace : ℝ := piStarDof mesh q T i s k
    let cPrism : ℝ := (prismMeasure (mesh.cell T) i S)⁻¹ * ∫ z in P, q z i
    have hS_bounds : ∀ j : Fin n,
        (mesh.cell T).faceLo i j ≤ S.lo j ∧ S.hi j ≤ (mesh.cell T).faceHi i j :=
      fun j ↦ ⟨(mesh.facePart T i s).lo_ge k j, (mesh.facePart T i s).hi_le k j⟩
    have hSsub : S.set ⊆ (mesh.cell T).faceSet i := by
      rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset k
    have hPsub : P ⊆ ((mesh.cell T).openSet : Set (Vec n)) :=
      prismSet_subset_openSet (mesh.cell T) i S hSsub
    have hPmeas : MeasurableSet P := prismSet_measurableSet (mesh.cell T) i S
    have hcongr_face : ∀ x ∈ P,
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 =
        (q x i - cFace) ^ 2 := fun x hx ↦ by
      have hy : dropCoord i x ∈ S.set := ((mem_prismSet_iff (mesh.cell T) i S).mp hx).2.2
      dsimp only [S] at hy
      have hff : faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x) = cFace := by
        classical rw [faceFluxAt_def]; dsimp only [cFace]; rw [Finset.sum_eq_single k]
        · simp only [hy, ↓reduceIte]
        · intro m _ hne
          simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
            ↓reduceIte]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hff]
    rw [setIntegral_congr_fun hPmeas hcongr_face]
    have hq_sq_P_int : IntegrableOn (fun x ↦ (q x i - cPrism) ^ 2) P volume := by
      obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
      have : IsFiniteMeasure (volume.restrict P) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_prismSet]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound
        (((hq_cont.sub continuousOn_const).pow 2 |>.mono fun x hx ↦
          (mesh.cell T).openSet_subset_closedSet (hPsub hx)).aestronglyMeasurable hPmeas)
        ((Cq + |cPrism|) ^ 2) ((ae_restrict_mem hPmeas).mono fun x hx ↦ ?_)
      have hCq_nn : 0 ≤ Cq :=
        (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet (hPsub hx)))
      rw [Real.norm_eq_abs, abs_pow, sq_le_sq₀ (abs_nonneg _) (add_nonneg hCq_nn (abs_nonneg _))]
      exact (abs_sub _ _).trans (add_le_add
        (hCq x ((mesh.cell T).openSet_subset_closedSet (hPsub hx))) le_rfl)
    have hsplit_sq : ∫ x in P, (q x i - cFace) ^ 2 ≤
        (2 * ∫ x in P, (q x i - cPrism) ^ 2) + 2 * ∫ _ in P, (cPrism - cFace) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : Vec n ↦ (cPrism - cFace) ^ 2) P volume :=
        integrableOn_const (volume_prismSet_ne_top (mesh.cell T) i S)
      calc ∫ x in P, (q x i - cFace) ^ 2
          ≤ ∫ x in P, (2 * (q x i - cPrism) ^ 2 + 2 * (cPrism - cFace) ^ 2) := by
            refine setIntegral_mono_on
              ((hint_err.mono_set hPsub).congr_fun hcongr_face hPmeas)
              ((hq_sq_P_int.const_mul 2).add (hconst_int.const_mul 2))
              hPmeas fun x _ ↦ ?_
            have hdecomp : q x i - cFace = (q x i - cPrism) + (cPrism - cFace) := by ring
            rw [hdecomp]; nlinarith [sq_nonneg ((q x i - cPrism) - (cPrism - cFace))]
        _ = (2 * ∫ x in P, (q x i - cPrism) ^ 2) + 2 * ∫ _ in P, (cPrism - cFace) ^ 2 := by
            rw [integral_add (hq_sq_P_int.const_mul 2) (hconst_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    obtain ⟨hp1, hface_est_raw⟩ := prism_poincare_and_faceAvg (mesh.cell T) i S hS_bounds
      hq_cont hdf_cont hq_deriv hq_eq s
    have hterm1 : ∫ x in P, (q x i - cPrism) ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
          ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
      have hT_le : (mesh.cell T).meshSize ^ 2 ≤ mesh.meshSize ^ 2 :=
        pow_le_pow_left₀ (mesh.cell T).meshSize_pos.le (mesh.cell_meshSize_le T) 2
      exact hp1.trans (mul_le_mul_of_nonneg_right hT_le
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hterm2 : ∫ _ in P, (cPrism - cFace) ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
          ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_prismSet, prismMeasure_def]
      have hsq_symm : (cPrism - cFace) ^ 2 = (cFace - cPrism) ^ 2 := by ring
      rw [hsq_symm]
      have hface_est : ((mesh.cell T).side i * S.measure) * (cFace - cPrism) ^ 2 ≤
          ((mesh.cell T).side i) ^ 2 *
            ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) ^ 2 := by
        dsimp only [cFace, cPrism, S]
        rw [prismMeasure_def, piStarDof_apply]
        exact hface_est_raw
      have hside_le : ((mesh.cell T).side i) ^ 2 ≤ mesh.meshSize ^ 2 :=
        pow_le_pow_left₀ ((mesh.cell T).side_pos i).le
          (((mesh.cell T).side_le_meshSize i).trans (mesh.cell_meshSize_le T)) 2
      have hsingle : ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) ^ 2 ≤
          ∑ j : Fin (n + 1),
            ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hface_est.trans ((mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hside_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
    linarith
  refine (Finset.sum_le_sum fun k _ ↦ hprism_le k).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (setIntegral_rectCell_eq_sum_prismSet (mesh.cell T) i (mesh.facePart T i s)
    ((hq.integrableOn_partial_sq i j).mono_set
      (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)))).symm

private lemma cell_piStar_err_sq_le (mesh : EnhancedMesh n Ω)
    {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  have := finiteMeasure_cell (mesh.cell T)
  have hint_comp : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      ((memLp_restrict_cell_coord hq T i).sub
        (memLp_reconstructVelocity_cell_coord mesh (piStarDof mesh q) T i)).norm.integrable_sq
  have hnorm_sum : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_comp i]
    refine setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet fun x _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum]
  have hcomp_bound : ∀ i : Fin (n + 1),
      ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := fun i ↦ by
    have hint_side : ∀ s : Bool, IntegrableOn
        (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
        ((mesh.cell T).openSet : Set (Vec n)) volume := fun s ↦ by
      have hq_cont := (hq i).continuousOn_cell T
      obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
      let Bf : ℝ := ∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|
      have hBf_nn : 0 ≤ Bf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hff_meas : Measurable
          (fun x ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := by
        classical
        conv => arg 1; ext x; rw [faceFluxAt_def]
        exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
          Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
            (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
      have haesm : AEStronglyMeasurable
          (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
          (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
        (continuous_pow 2).comp_aestronglyMeasurable
          (((hq i).memLp.mono_measure
            (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))
              le_rfl)).aestronglyMeasurable.sub hff_meas.aestronglyMeasurable)
      refine Integrable.of_bound haesm ((max Cq 0 + Bf) ^ 2)
        ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hxT ↦ ?_)
      have hCq_nn : 0 ≤ Cq :=
        (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet hxT))
      rw [Real.norm_eq_abs, abs_pow,
        sq_le_sq₀ (abs_nonneg _) (add_nonneg (le_max_of_le_left hCq_nn) hBf_nn)]
      have hq_le : |q x i| ≤ max Cq 0 :=
        (hCq x ((mesh.cell T).openSet_subset_closedSet hxT)).trans (le_max_left _ _)
      have hf_le : |faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)| ≤ Bf := by
        classical rw [faceFluxAt_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      exact (abs_sub _ _).trans (add_le_add hq_le hf_le)
    have hpt : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 ≤
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) ^ 2 +
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) ^ 2 := by
      intro x hxT
      rw [reconstructVelocityFun_apply_of_mem_cell mesh (piStarDof mesh q) T i hxT]
      have hh := (mesh.cell T).side_pos i
      have hxb := (mesh.cell T).mem_openSet_iff.mp hxT i
      let w0 : ℝ := ((mesh.cell T).hi i - x i) / (mesh.cell T).side i
      let w1 : ℝ := (x i - (mesh.cell T).lo i) / (mesh.cell T).side i
      have hw0_pos : 0 < w0 := div_pos (sub_pos.mpr hxb.2) hh
      have hw1_pos : 0 < w1 := div_pos (sub_pos.mpr hxb.1) hh
      have hw_sum : w0 + w1 = 1 := by
        dsimp only [w0, w1]; rw [RectCell.side_def]
        field_simp [(sub_pos.mpr ((mesh.cell T).lt i)).ne']
        ring
      have _hw0_le : w0 ≤ 1 := by linarith
      have _hw1_le : w1 ≤ 1 := by linarith
      set d0 : ℝ := q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)
      set d1 : ℝ := q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)
      have hid : q x i - (w0 * faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x) +
          w1 * faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) =
          w0 * d0 + w1 * d1 := by
        dsimp only [d0, d1]
        calc q x i - (w0 * _ + w1 * _)
            = (w0 + w1) * q x i - (w0 * _ + w1 * _) := by rw [hw_sum, one_mul]
          _ = w0 * (q x i - _) + w1 * (q x i - _) := by ring
      rw [hid]
      have h1 : (w0 * d0 + w1 * d1) ^ 2 ≤ 2 * (w0 * d0) ^ 2 + 2 * (w1 * d1) ^ 2 := by
        nlinarith [sq_nonneg (w0 * d0 - w1 * d1)]
      have h2 : (w0 * d0) ^ 2 ≤ d0 ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      have h3 : (w1 * d1) ^ 2 ≤ d1 ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      linarith
    have hint_rhs : IntegrableOn
        (fun x ↦ 2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) ^ 2 +
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) ^ 2)
        ((mesh.cell T).openSet : Set (Vec n)) volume :=
      ((hint_side false).const_mul 2).add ((hint_side true).const_mul 2)
    have hint_bound := setIntegral_mono_on (hint_comp i) hint_rhs
      (mesh.cell T).openSet.isOpen.measurableSet hpt
    rw [integral_add ((hint_side false).const_mul 2) ((hint_side true).const_mul 2),
      integral_const_mul, integral_const_mul] at hint_bound
    have hs0 := side_face_err_sq_le mesh hq T i false
    have hs1 := side_face_err_sq_le mesh hq T i true
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ hcomp_bound i).trans_eq (Finset.mul_sum _ _ _).symm
where
  memLp_restrict_cell_coord {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
      {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem)
      (i : Fin (n + 1)) :
      MemLp (fun x ↦ q x i) 2 (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
    (hq i).memLp.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)
  memLp_reconstructVelocity_cell_coord {n : ℕ} {Ω : Opens (Vec n)} (mesh : EnhancedMesh n Ω)
      (α : FluxDof mesh) (T : mesh.Elem) (i : Fin (n + 1)) :
      MemLp (fun x ↦ reconstructVelocityFun mesh α x i) 2
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) := by
    have hrec : MemLp (reconstructVelocityFun mesh α) 2
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
      (memLp_reconstructVelocityFun mesh α).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)
    exact hrec.norm.mono'
      (((ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap).continuous.comp_aestronglyMeasurable
        hrec.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (reconstructVelocityFun mesh α x) i)

/-- Global squared `L^2(Ω; ℝ^{n+1})` interpolation error bound for `Π^*`:
`‖q - Π^* q‖_{L^2(Ω)}^2 ≤ 16 h^2 ∑_{i, j} ∫_Ω (∂_j q_i)^2`. -/
theorem piStar_sub_norm_sq_le (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    ‖hq.memLp.toLp q - piStar mesh q‖ ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  let qLp := hq.memLp.toLp q
  have hnorm : ‖qLp - piStar mesh q‖ ^ 2 =
      ∫ x in (Ω : Set (Vec n)),
        ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub qLp (piStar mesh q), hq.memLp.coeFn_toLp,
      reconstructVelocity_coeFn_ae mesh (piStarDof mesh q)] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, piStar_def, hx3, real_inner_self_eq_norm_sq]
  have hint_err : IntegrableOn
      (fun x ↦ ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2)
      (Ω : Set (Vec n)) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) (qLp - piStar mesh q) (qLp - piStar mesh q)).congr ?_
    filter_upwards [Lp.coeFn_sub qLp (piStar mesh q), hq.memLp.coeFn_toLp,
      reconstructVelocity_coeFn_ae mesh (piStarDof mesh q)] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, piStar_def, hx3, real_inner_self_eq_norm_sq]
  rw [hnorm, mesh.setIntegral_eq_sum_cells hint_err]
  refine (Finset.sum_le_sum fun T _ ↦ cell_piStar_err_sq_le mesh hq T).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mesh.setIntegral_eq_sum_cells (hq.integrableOn_partial_sq i j)).symm

/-- Global `L^2(Ω; ℝ^{n+1})` interpolation error bound for `Π^*`:
`‖q - Π^* q‖_{L^2(Ω)} ≤ 4 h (∑_{i, j} ∫_Ω (∂_j q_i)^2)^{1/2}`. -/
theorem piStar_sub_norm_le (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    ‖hq.memLp.toLp q - piStar mesh q‖ ≤
      4 * mesh.meshSize * Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2) := by
  have h16 : (16 : ℝ) * mesh.meshSize ^ 2 = (4 * mesh.meshSize) ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (by norm_num) mesh.meshSize_pos.le),
    ← Real.sqrt_mul (sq_nonneg _), ← h16]
  exact Real.sqrt_le_sqrt (piStar_sub_norm_sq_le mesh hq)

end ProjectionApprox

end PaperLib.FiniteElement
