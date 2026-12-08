/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.Operators
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Geometry.Manifold.Foliation.Leaf

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Codimension-One Foliation Differential Calculus on Euclidean Space

Differential-geometric calculus for a transversely oriented codimension-one foliation `F` on a
finite-dimensional Euclidean space `E` (in particular `EuclideanSpace ℝ (Fin (n + 1))`), defined
by a smooth unit normal vector field `N : E → E`:

1. **Core operators**: shape operator `shapeOp`, normal curvature vector `normalCurvatureVec`,
   Euclidean divergence `divVec` (linked to `TauCeti.Manifold.divergence` and the divergence
   theorem `integral_divVec_eq_zero`), leafwise mean curvature `leafMeanCurvature`, leafwise
   gradient `leafGrad`, normal derivative `normalDeriv`, tangential trace `tangentialTrace`,
   squared norm `shapeOpNormSq`, leafwise divergence `leafDiv`, and leafwise Laplacian
   `leafLaplacian`, with bridges to `foliatedGrad`, `foliatedDiv`, and `foliatedLaplacian`.
2. **Symmetry, Cauchy–Schwarz, and leafwise constancy**: involutivity implies symmetry of
   `shapeOp` on `F.distribution` (`inner_shapeOp_comm`), Frobenius formula and nonnegativity for
   `shapeOpNormSq`, the pointwise bound `n * H² ≤ |A|²`
   (`mul_sq_leafMeanCurvature_le_shapeOpNormSq`), and `isLeafConstant_iff_forall_fderiv_eq_zero`.
3. **Differential identities for CMC and minimal foliations**: `gradient_leafMeanCurvature_eq`,
   `fderiv_normalDeriv_leafMeanCurvature`, `leafGrad_normalDeriv_leafMeanCurvature`,
   `normalDeriv_leafMeanCurvature_constant_sign_on_leaf`, `divVec_normalCurvatureVec`,
   `divVec_eq_leafDiv_sub_inner_normalCurvatureVec`,
   `leafLaplacian_eq_tangentialTrace_hessian_add`, `leafDiv_normalCurvatureVec_of_minimal`, and
   `oshikiri_pointwise_stability_identity`.
4. **Concrete `[Nontrivial]` witnesses**: horizontal hyperplane foliation on
   `EuclideanSpace ℝ (Fin (n + 1))` and a smooth non-minimal, non-CMC unit normal on `ℝ²`.

## Main declarations
- `TauCeti.Manifold.shapeOp`, `TauCeti.Manifold.normalCurvatureVec`,
  `PaperLib.Geometry.Foliation.divVec`, `TauCeti.Manifold.leafMeanCurvature`,
  `TauCeti.Manifold.normalDeriv`, `TauCeti.Manifold.leafGrad`, `TauCeti.Manifold.tangentialTrace`,
  `TauCeti.Manifold.shapeOpNormSq`, `TauCeti.Manifold.leafDiv`, `TauCeti.Manifold.leafLaplacian`.
- `TauCeti.Manifold.IsLeafConstant`, `TauCeti.Manifold.IsCMCFoliation`,
  `TauCeti.Manifold.inner_shapeOp_comm`,
  `TauCeti.Manifold.mul_sq_leafMeanCurvature_le_shapeOpNormSq`,
  `TauCeti.Manifold.gradient_leafMeanCurvature_eq`,
  `TauCeti.Manifold.leafGrad_normalDeriv_leafMeanCurvature`,
  `TauCeti.Manifold.normalDeriv_leafMeanCurvature_constant_sign_on_leaf`,
  `TauCeti.Manifold.divVec_normalCurvatureVec`,
  `TauCeti.Manifold.divVec_eq_leafDiv_sub_inner_normalCurvatureVec`,
  `TauCeti.Manifold.leafLaplacian_eq_tangentialTrace_hessian_add`,
  `TauCeti.Manifold.oshikiri_pointwise_stability_identity`.
-/

public section

open Filter Function Manifold MeasureTheory Module Set VectorField
open scoped Bundle ContDiff Gradient InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace PaperLib.Geometry.Foliation

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Ambient Euclidean divergence** `div X(x) = tr (D X(x))` of a vector field `X : E → E`. -/
def divVec (X : E → E) (x : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap

theorem divVec_def (X : E → E) (x : E) :
    divVec X x = LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap := (rfl)

@[simp] theorem divVec_zero (x : E) : divVec (0 : E → E) x = 0 := by simp [divVec_def]
end

end PaperLib.Geometry.Foliation

namespace TauCeti.Manifold
open PaperLib.Geometry.Foliation (divVec divVec_def divVec_zero)

/-! ### 1. Private linear-algebra and calculus helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adjoining a unit vector `u` to an orthonormal basis `b` of `(ℝ ∙ u)ᗮ` yields an orthonormal
basis of `E`. -/
private def adjoinUnitNormal {ι : Type*} [Fintype ι] {u : E} (hu : ‖u‖ = 1)
    (b : OrthonormalBasis ι ℝ (ℝ ∙ u)ᗮ) : OrthonormalBasis (ι ⊕ Unit) ℝ E := by
  classical
  let v : ι ⊕ Unit → E := Sum.elim (fun i ↦ (b i : E)) (fun _ ↦ u)
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b.orthonormal i j
    · simpa only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte] using
        Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self u) (b i).2
    · simpa only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte] using
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u) (b j).2
    · simp only [v, Sum.elim_inr, ↓reduceIte, hu_inner]
  refine OrthonormalBasis.mk hv fun w _ ↦ ?_
  have hw_orth : w - ⟪w, u⟫ • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      hu_inner, mul_one, sub_self]
  rw [(sub_add_cancel w (⟪w, u⟫ • u)).symm]
  refine add_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
  have hcoe : w - ⟪w, u⟫ • u = ∑ i, ⟪(b i : E), w - ⟪w, u⟫ • u⟫ • (b i : E) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using
      congrArg Subtype.val (b.sum_repr' ⟨w - ⟪w, u⟫ • u, hw_orth⟩).symm
  rw [hcoe]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)

private theorem adjoinUnitNormal_inl {ι : Type*} [Fintype ι] {u : E} (hu : ‖u‖ = 1)
    (b : OrthonormalBasis ι ℝ (ℝ ∙ u)ᗮ) (i : ι) :
    adjoinUnitNormal hu b (Sum.inl i) = (b i : E) := by simp [adjoinUnitNormal]

private theorem adjoinUnitNormal_inr {ι : Type*} [Fintype ι] {u : E} (hu : ‖u‖ = 1)
    (b : OrthonormalBasis ι ℝ (ℝ ∙ u)ᗮ) (u₀ : Unit) :
    adjoinUnitNormal hu b (Sum.inr u₀) = u := by simp [adjoinUnitNormal]

/-- Differentiating `‖N y‖ = 1` at `x` yields `⟪fderiv ℝ N x v, N x⟫ = 0`. -/
private theorem inner_fderiv_unit_normal {N : E → E} {x : E}
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) (v : E) :
    ⟪fderiv ℝ N x v, N x⟫ = 0 := by
  have hconst : (fun y ↦ ⟪N y, N y⟫) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq, hN_unit y, one_pow]
  have hfd : HasFDerivAt (fun y ↦ ⟪N y, N y⟫)
      ((innerSL ℝ (N x)).comp (fderiv ℝ N x) + (innerSL ℝ (N x)).comp (fderiv ℝ N x)) x := by
    refine (hN.hasFDerivAt.inner ℝ hN.hasFDerivAt).congr_fderiv ?_
    ext w; simp [fderivInnerCLM_apply, real_inner_comm]
  have hzero : fderiv ℝ (fun y ↦ ⟪N y, N y⟫) x = 0 := by rw [hconst, fderiv_const_apply]
  have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hfd.fderiv.symm.trans hzero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at heval
  rw [real_inner_comm]; linarith

/-- Canonical linear isometry `TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E`. -/
private def tangentToModelIsometry (x : E) : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E :=
  { (NormedSpace.fromTangentSpace x).toLinearEquiv with
    norm_map' := fun v ↦ by
      change ‖NormedSpace.fromTangentSpace x v‖ = ‖v‖
      have h : ‖NormedSpace.fromTangentSpace x v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← inner_tangentSpace_vectorSpace]
      nlinarith [norm_nonneg v, norm_nonneg (NormedSpace.fromTangentSpace x v)] }

/-- Transport an orthonormal basis of `D ⊆ TangentSpace 𝓘(ℝ, E) x` with `v ∈ D ↔ ⟪u, v⟫ = 0` to
an orthonormal basis of `(ℝ ∙ u)ᗮ ⊆ E`. -/
private def basisTangentSubmoduleToOrthogonal {x : E}
    {D : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {u : E}
    (hD : ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ D ↔ ⟪u, v⟫ = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ D) :
    OrthonormalBasis ι ℝ (ℝ ∙ u)ᗮ :=
  let φ := tangentToModelIsometry x
  b.map
    { toFun := fun z ↦ ⟨φ z.1, Submodule.mem_orthogonal_singleton_iff_inner_right.2
        ((hD (φ z.1)).1 z.2)⟩
      invFun := fun w ↦ ⟨φ.symm w.1, (hD (φ (φ.symm w.1))).2 <| by
        rw [φ.apply_symm_apply]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (φ.map_add z₁.1 z₂.1)
      map_smul' := fun c z ↦ Subtype.ext (φ.map_smul c z.1)
      norm_map' := fun z ↦ φ.norm_map z.1 }

private theorem basisTangentSubmoduleToOrthogonal_apply {x : E}
    {D : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {u : E}
    (hD : ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ D ↔ ⟪u, v⟫ = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ D) (i : ι) :
    (basisTangentSubmoduleToOrthogonal hD b i : E) =
      NormedSpace.fromTangentSpace x (b i).1 := rfl

/-- Transport an orthonormal basis of `E` to `TangentSpace 𝓘(ℝ, E) x`. -/
private def basisModelToTangent (x : E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  b.map (tangentToModelIsometry x).symm

private theorem basisModelToTangent_apply (x : E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (i : ι) :
    NormedSpace.fromTangentSpace x (basisModelToTangent x b i) = b i :=
  (NormedSpace.fromTangentSpace x).apply_symm_apply (b i)

/-- The trace of a rank-one operator `v ↦ L v • w` is `L w`. -/
private theorem trace_smulRight [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) (w : E) :
    LinearMap.trace ℝ E (L.smulRight w).toLinearMap = L w := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc ∑ i, ⟪b i, L (b i) • w⟫
      = ∑ i, L (b i) * ⟪b i, w⟫ := Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    _ = L (∑ i, ⟪b i, w⟫ • b i) := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = L w := by rw [b.sum_repr']

/-- The Fréchet derivative of `∇ f` is symmetric whenever `f` is `C²` at `x`. -/
private theorem inner_fderiv_gradient_symm [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    ⟪fderiv ℝ (∇ f) x u, v⟫ = ⟪fderiv ℝ (∇ f) x v, u⟫ := by
  have hgrad_diff : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd_eq (a b : E) : ⟪fderiv ℝ (∇ f) x a, b⟫ = fderiv ℝ (fderiv ℝ f) x a b := by
    have h1 : HasFDerivAt (fun y ↦ ⟪∇ f y, b⟫) ((innerSL ℝ b).comp (fderiv ℝ (∇ f) x)) x := by
      refine (hgrad_diff.hasFDerivAt.inner ℝ (hasFDerivAt_const b x)).congr_fderiv ?_
      ext w; simp [fderivInnerCLM_apply, real_inner_comm]
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y b)
        ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
        ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    rw [show (fun y ↦ ⟪∇ f y, b⟫) = fun y ↦ fderiv ℝ f y b from
      funext fun _ ↦ inner_gradient_left] at h1
    simpa [innerSL_apply_apply, real_inner_comm] using
      congrArg (fun L : E →L[ℝ] ℝ ↦ L a) (h1.unique h2)
  rw [hfd_eq u v, hfd_eq v u]
  exact (hf.isSymmSndFDerivAt (by simp)).eq u v

end Helpers

/-! ### 2. Core codimension-one Euclidean operators -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Extended shape operator** `A(x) = -D N(x)` of a unit normal vector field `N : E → E`. -/
def shapeOp (N : E → E) (x : E) : E →L[ℝ] E := -(fderiv ℝ N x)

theorem shapeOp_def (N : E → E) (x : E) : shapeOp N x = -(fderiv ℝ N x) := (rfl)

@[simp, grind =]
theorem shapeOp_apply (N : E → E) (x v : E) : shapeOp N x v = -(fderiv ℝ N x v) := (rfl)

/-- For a differentiable unit normal field `N`, `shapeOp N x v` is orthogonal to `N x`. -/
theorem inner_shapeOp_normal {N : E → E} {x : E} (hN : DifferentiableAt ℝ N x)
    (hN_unit : ∀ y, ‖N y‖ = 1) (v : E) : ⟪shapeOp N x v, N x⟫ = 0 := by
  rw [shapeOp_apply, inner_neg_left, inner_fderiv_unit_normal hN hN_unit v, neg_zero]

/-- Regularity of `shapeOp N` for a `C^(r+1)` vector field `N`. -/
theorem contDiff_shapeOp {r : ℕ∞ω} {N : E → E} (hN : ContDiff ℝ (r + 1) N) :
    ContDiff ℝ r (shapeOp N) := (hN.fderiv_right le_rfl).neg

/-- **Normal curvature vector** `T(x) = ∇_{N(x)} N = D N(x)(N(x))` of a unit normal field `N`. -/
def normalCurvatureVec (N : E → E) (x : E) : E := fderiv ℝ N x (N x)

theorem normalCurvatureVec_def (N : E → E) (x : E) :
    normalCurvatureVec N x = fderiv ℝ N x (N x) := (rfl)

theorem normalCurvatureVec_eq_neg_shapeOp (N : E → E) (x : E) :
    normalCurvatureVec N x = -(shapeOp N x (N x)) := by
  rw [normalCurvatureVec_def, shapeOp_apply, neg_neg]

/-- For a differentiable unit normal field `N`, `normalCurvatureVec N x` is orthogonal to `N x`. -/
theorem inner_normalCurvatureVec_normal {N : E → E} {x : E} (hN : DifferentiableAt ℝ N x)
    (hN_unit : ∀ y, ‖N y‖ = 1) : ⟪normalCurvatureVec N x, N x⟫ = 0 :=
  inner_fderiv_unit_normal hN hN_unit (N x)

/-- For a foliation `F` orthogonal to a differentiable unit normal field `N`, `T(x)` lies in
`F.distribution x`. -/
theorem normalCurvatureVec_mem_distribution {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {N : E → E} {x : E}
    (hFN : ∀ y (v : E),
      (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    (normalCurvatureVec N x : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x :=
  (hFN x (normalCurvatureVec N x)).2 <| by
    rw [real_inner_comm]; exact inner_normalCurvatureVec_normal hN hN_unit

/-- Regularity of `normalCurvatureVec N` for a `C^(r+1)` vector field `N`. -/
theorem contDiff_normalCurvatureVec {r : ℕ∞ω} {N : E → E} (hN : ContDiff ℝ (r + 1) N) :
    ContDiff ℝ r (normalCurvatureVec N) := (hN.fderiv_right le_rfl).clm_apply (hN.of_le le_self_add)

@[simp] theorem divVec_const (c x : E) : divVec (fun _ : E ↦ c) x = 0 := by simp [divVec_def]

theorem divVec_add {X Y : E → E} {x : E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) : divVec (X + Y) x = divVec X x + divVec Y x := by
  rw [divVec_def, divVec_def, divVec_def, fderiv_add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add]

theorem divVec_sub {X Y : E → E} {x : E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) : divVec (X - Y) x = divVec X x - divVec Y x := by
  rw [divVec_def, divVec_def, divVec_def, fderiv_sub hX hY,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

theorem divVec_neg (X : E → E) (x : E) : divVec (-X) x = -divVec X x := by
  rw [divVec_def, divVec_def, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

theorem divVec_smul_const (c : ℝ) {X : E → E} {x : E} (hX : DifferentiableAt ℝ X x) :
    divVec (c • X) x = c * divVec X x := by
  rw [divVec_def, divVec_def, (hX.hasFDerivAt.const_smul c).fderiv,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Basis expansion `divVec X x = ∑ i, ⟪fderiv ℝ X x (b i), b i⟫` in an orthonormal basis `b`. -/
theorem divVec_eq_sum_orthonormal {ι : Type*} [Fintype ι] (X : E → E) (x : E)
    (b : OrthonormalBasis ι ℝ E) : divVec X x = ∑ i, ⟪fderiv ℝ X x (b i), b i⟫ := by
  rw [divVec_def, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- **Leafwise mean curvature** `H = -(div N) / (dim E - 1)` of a unit normal field `N : E → E`
(so `div N = -n H` on `EuclideanSpace ℝ (Fin (n + 1))` for `1 ≤ n`). -/
def leafMeanCurvature (N : E → E) (x : E) : ℝ :=
  -(divVec N x) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ)

theorem leafMeanCurvature_def (N : E → E) (x : E) :
    leafMeanCurvature N x = -(divVec N x) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := (rfl)

/-- **Normal directional derivative** `N(f)(x) = fderiv ℝ f x (N x)`. -/
def normalDeriv (N : E → E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (N x)

theorem normalDeriv_def (N : E → E) (f : E → ℝ) (x : E) :
    normalDeriv N f x = fderiv ℝ f x (N x) := (rfl)

/-- Regularity of `normalDeriv N f` for `C^r` `N` and `C^(r+1)` `f`. -/
theorem contDiff_normalDeriv {r : ℕ∞ω} {N : E → E} {f : E → ℝ}
    (hN : ContDiff ℝ r N) (hf : ContDiff ℝ (r + 1) f) :
    ContDiff ℝ r (normalDeriv N f) := (hf.fderiv_right le_rfl).clm_apply hN

/-- **Leafwise gradient** `∇_L f(x) = ∇ f(x) - ⟪∇ f(x), N(x)⟫ • N(x)`. -/
def leafGrad [CompleteSpace E] (N : E → E) (f : E → ℝ) (x : E) : E :=
  ∇ f x - ⟪∇ f x, N x⟫ • N x

theorem leafGrad_def [CompleteSpace E] (N : E → E) (f : E → ℝ) (x : E) :
    leafGrad N f x = ∇ f x - ⟪∇ f x, N x⟫ • N x := (rfl)

@[simp]
theorem inner_leafGrad_normal [CompleteSpace E] {N : E → E} (f : E → ℝ) {x : E}
    (hN_unit : ‖N x‖ = 1) : ⟪leafGrad N f x, N x⟫ = 0 := by
  rw [leafGrad_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_unit,
    one_pow, mul_one, sub_self]

theorem inner_leafGrad_of_orthogonal [CompleteSpace E] {N : E → E} (f : E → ℝ) {x v : E}
    (hv : ⟪N x, v⟫ = 0) : ⟪leafGrad N f x, v⟫ = fderiv ℝ f x v := by
  rw [leafGrad_def, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero,
    inner_gradient_left]

theorem normalDeriv_eq_inner_gradient [CompleteSpace E] (N : E → E) (f : E → ℝ) (x : E) :
    normalDeriv N f x = ⟪∇ f x, N x⟫ := by rw [normalDeriv_def, inner_gradient_left]

/-- Regularity of `leafGrad N f` for `C^r` `N` and `C^(r+1)` `f`. -/
theorem contDiff_leafGrad [CompleteSpace E] {r : ℕ∞ω} {N : E → E} {f : E → ℝ}
    (hN : ContDiff ℝ r N) (hf : ContDiff ℝ (r + 1) f) : ContDiff ℝ r (leafGrad N f) :=
  (hf.gradient_right le_rfl).sub (((hf.gradient_right le_rfl).inner ℝ hN).smul hN)

/-- **Tangential trace** `tr_{TL} S = tr S - ⟪S (N x), N x⟫` of `S : E →L[ℝ] E`. -/
def tangentialTrace (N : E → E) (S : E →L[ℝ] E) (x : E) : ℝ :=
  LinearMap.trace ℝ E S.toLinearMap - ⟪S (N x), N x⟫

theorem tangentialTrace_def (N : E → E) (S : E →L[ℝ] E) (x : E) :
    tangentialTrace N S x = LinearMap.trace ℝ E S.toLinearMap - ⟪S (N x), N x⟫ := (rfl)

@[simp] theorem tangentialTrace_zero (N : E → E) (x : E) : tangentialTrace N 0 x = 0 := by
  simp [tangentialTrace_def]

theorem tangentialTrace_add (N : E → E) (S T : E →L[ℝ] E) (x : E) :
    tangentialTrace N (S + T) x = tangentialTrace N S x + tangentialTrace N T x := by
  simp only [tangentialTrace_def, ContinuousLinearMap.toLinearMap_add, map_add, add_apply,
    inner_add_left]; ring

theorem tangentialTrace_sub (N : E → E) (S T : E →L[ℝ] E) (x : E) :
    tangentialTrace N (S - T) x = tangentialTrace N S x - tangentialTrace N T x := by
  simp only [tangentialTrace_def, ContinuousLinearMap.toLinearMap_sub, map_sub, sub_apply,
    inner_sub_left]; ring

theorem tangentialTrace_neg (N : E → E) (S : E →L[ℝ] E) (x : E) :
    tangentialTrace N (-S) x = -tangentialTrace N S x := by
  simp only [tangentialTrace_def, ContinuousLinearMap.toLinearMap_neg, map_neg, neg_apply,
    inner_neg_left]; ring

theorem tangentialTrace_smul (N : E → E) (c : ℝ) (S : E →L[ℝ] E) (x : E) :
    tangentialTrace N (c • S) x = c * tangentialTrace N S x := by
  simp only [tangentialTrace_def, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    smul_apply, real_inner_smul_left]; ring

/-- `tr_{TL} A = -div N` for any differentiable unit normal vector field `N`. -/
theorem tangentialTrace_shapeOp_eq_neg_divVec {N : E → E} {x : E}
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    tangentialTrace N (shapeOp N x) x = -divVec N x := by
  rw [tangentialTrace_def, inner_shapeOp_normal hN hN_unit (N x), sub_zero, shapeOp_def,
    ContinuousLinearMap.toLinearMap_neg, map_neg, ← divVec_def]

/-- **Squared Frobenius norm of the shape operator** `|A|² = tr (A ∘ A)`. -/
def shapeOpNormSq (N : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((shapeOp N x).comp (shapeOp N x)).toLinearMap

theorem shapeOpNormSq_def (N : E → E) (x : E) :
    shapeOpNormSq N x = LinearMap.trace ℝ E ((shapeOp N x).comp (shapeOp N x)).toLinearMap := (rfl)

/-- **Leafwise divergence** `div_L X(x) = tr_{TL} (D X(x))` of a vector field `X : E → E`. -/
def leafDiv (N : E → E) (X : E → E) (x : E) : ℝ := tangentialTrace N (fderiv ℝ X x) x

theorem leafDiv_def (N : E → E) (X : E → E) (x : E) :
    leafDiv N X x = tangentialTrace N (fderiv ℝ X x) x := (rfl)

@[simp]
theorem leafDiv_zero (N : E → E) (x : E) : leafDiv N 0 x = 0 := by simp [leafDiv_def]

theorem leafDiv_add (N : E → E) {X Y : E → E} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    leafDiv N (X + Y) x = leafDiv N X x + leafDiv N Y x := by
  rw [leafDiv_def, leafDiv_def, leafDiv_def, fderiv_add hX hY, tangentialTrace_add]

theorem leafDiv_sub (N : E → E) {X Y : E → E} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    leafDiv N (X - Y) x = leafDiv N X x - leafDiv N Y x := by
  rw [leafDiv_def, leafDiv_def, leafDiv_def, fderiv_sub hX hY, tangentialTrace_sub]

theorem leafDiv_smul_const (N : E → E) (c : ℝ) {X : E → E} {x : E}
    (hX : DifferentiableAt ℝ X x) : leafDiv N (c • X) x = c * leafDiv N X x := by
  rw [leafDiv_def, leafDiv_def, (hX.hasFDerivAt.const_smul c).fderiv, tangentialTrace_smul]

/-- **Leafwise Laplacian** `Δ_L f(x) = div_L (∇_L f)(x)` of a scalar function `f : E → ℝ`. -/
def leafLaplacian [CompleteSpace E] (N : E → E) (f : E → ℝ) (x : E) : ℝ :=
  leafDiv N (leafGrad N f) x

theorem leafLaplacian_def [CompleteSpace E] (N : E → E) (f : E → ℝ) (x : E) :
    leafLaplacian N f x = leafDiv N (leafGrad N f) x := (rfl)

end CoreDefs

section CoreFinDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space with its standard flat metric, `divVec`
agrees with the Riemannian divergence `TauCeti.Manifold.divergence`. -/
theorem divVec_eq_divergence {X : E → E} {x : E} (hX : DifferentiableAt ℝ X x) :
    divVec X x = divergence 𝓘(ℝ, E) X x := by
  let b := stdOrthonormalBasis ℝ E
  rw [divVec_eq_sum_orthonormal X x b,
    divergence_eq_sum_inner 𝓘(ℝ, E) X x (basisModelToTangent x b)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlc := leviCivitaConnection_eq_fderiv_model_space (F := E) (V := X) (x := x) hX (b i)
  rw [inner_tangentSpace_vectorSpace, basisModelToTangent_apply]
  exact congrArg (fun w : E ↦ ⟪w, b i⟫) hlc.symm

/-- **Product rule for Euclidean divergence**:
`divVec (f • X) x = f x * divVec X x + ⟪∇ f x, X x⟫`. -/
theorem divVec_smul {f : E → ℝ} {X : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
    divVec (f • X) x = f x * divVec X x + ⟪∇ f x, X x⟫ := by
  rw [divVec_def, (hf.hasFDerivAt.smul hX.hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul, ← divVec_def, trace_smulRight, inner_gradient_left]

/-- Regularity of `divVec X` for a `C^(r+1)` vector field `X`. -/
theorem contDiff_divVec {r : ℕ∞ω} {X : E → E} (hX : ContDiff ℝ (r + 1) X) :
    ContDiff ℝ r (divVec X) := by
  rw [show divVec X = fun x ↦ TauCeti.traceCLM ℝ E (fderiv ℝ X x) from
    funext fun x ↦ (TauCeti.traceCLM_apply (fderiv ℝ X x)).symm]
  exact (TauCeti.traceCLM ℝ E).contDiff.comp (hX.fderiv_right le_rfl)

/-- **Euclidean divergence theorem**: the integral of `divVec X` against any additive Haar measure
vanishes for every compactly supported `C¹` vector field `X : E → E`. -/
theorem integral_divVec_eq_zero [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {X : E → E}
    (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) :
    ∫ x, divVec X x ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hfun : divVec X = fun x ↦ ∑ i, ⟪fderiv ℝ X x (b i), b i⟫ :=
    funext fun x ↦ divVec_eq_sum_orthonormal X x b
  have hcomp_deriv (i : Fin (Module.finrank ℝ E)) (x : E) :
      HasFDerivAt (fun y ↦ ⟪X y, b i⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ X x)) x :=
    (((innerSL ℝ (b i)).hasFDerivAt).comp x
      ((hX.differentiable one_ne_zero x).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [real_inner_comm])
  have hint (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ ⟪fderiv ℝ X x (b i), b i⟫) μ :=
    (((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      continuous_const).integrable_of_hasCompactSupport
      ((hXc.fderiv_apply ℝ (b i)).comp_left (g := fun w : E ↦ ⟪w, b i⟫) (inner_zero_left _))
  rw [hfun, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := μ)
    (f := fun y ↦ ⟪X y, b i⟫) (D := fun x ↦ (innerSL ℝ (b i)).comp (fderiv ℝ X x))
    countable_empty (hX.continuous.inner continuous_const)
    (hXc.comp_left (g := fun w : E ↦ ⟪w, b i⟫) (inner_zero_left _))
    (fun x _ ↦ hcomp_deriv i x) (b i)
  simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using hzero

theorem leafMeanCurvature_euclideanSpace {n : ℕ}
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    leafMeanCurvature N x = -(divVec N x) / (n : ℝ) := by
  simp [leafMeanCurvature_def]

theorem mul_leafMeanCurvature_eq_neg_divVec {n : ℕ} (hn : 1 ≤ n)
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (n : ℝ) * leafMeanCurvature N x = -divVec N x := by
  rw [leafMeanCurvature_euclideanSpace, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)

/-- Regularity of `leafMeanCurvature N` for a `C^(r+1)` vector field `N`. -/
theorem contDiff_leafMeanCurvature {r : ℕ∞ω} {N : E → E} (hN : ContDiff ℝ (r + 1) N) :
    ContDiff ℝ r (leafMeanCurvature N) :=
  (contDiff_divVec hN).neg.div_const _

/-- `leafGrad` coincides with `TauCeti.Manifold.foliatedGrad` for `D x = (ℝ ∙ N x)ᗮ`. -/
theorem leafGrad_eq_foliatedGrad {D : Π y : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) y)}
    {N : E → E} (f : E → ℝ) {x : E}
    (hDN : ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ D x ↔ ⟪N x, v⟫ = 0)
    (hN_unit : ‖N x‖ = 1) :
    (leafGrad N f x : TangentSpace 𝓘(ℝ, E) x) = foliatedGrad 𝓘(ℝ, E) D f x := by
  rw [foliatedGrad_def, mgradient_eq_gradient f x]
  have hmem : (leafGrad N f x : TangentSpace 𝓘(ℝ, E) x) ∈ D x :=
    (hDN (leafGrad N f x)).2 <| by rw [real_inner_comm]; exact inner_leafGrad_normal f hN_unit
  have horth : (∇ f x : TangentSpace 𝓘(ℝ, E) x) - (leafGrad N f x : TangentSpace 𝓘(ℝ, E) x) ∈
      (D x)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_tangentSpace_vectorSpace]
    let w₀ : E := w
    change ⟪w₀, ∇ f x - leafGrad N f x⟫ = 0
    rw [leafGrad_def, sub_sub_cancel, real_inner_smul_right, real_inner_comm (N x) w₀,
      (hDN w₀).1 hw, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

omit [FiniteDimensional ℝ E] in
/-- Basis formula `tangentialTrace N S x = ∑ i, ⟪S (b i), b i⟫` for any orthonormal basis `b`
of `(ℝ ∙ N x)ᗮ`. -/
theorem tangentialTrace_eq_sum_orthonormal {ι : Type*} [Fintype ι] {N : E → E}
    (S : E →L[ℝ] E) {x : E} (hN_unit : ‖N x‖ = 1) (b : OrthonormalBasis ι ℝ (ℝ ∙ N x)ᗮ) :
    tangentialTrace N S x = ∑ i, ⟪S (b i), b i⟫ := by
  let B := adjoinUnitNormal hN_unit b
  rw [tangentialTrace_def, LinearMap.trace_eq_sum_inner _ B, Fintype.sum_sum_type]
  simp only [B, Fintype.sum_unique, adjoinUnitNormal_inr, ContinuousLinearMap.coe_coe,
    real_inner_comm (N x) (S (N x)), add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoinUnitNormal_inl, real_inner_comm]

/-- Operator-norm bound `|tangentialTrace N S x| ≤ n * ‖S‖` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem abs_tangentialTrace_le {n : ℕ}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hN_unit : ‖N x‖ = 1) :
    |tangentialTrace N S x| ≤ (n : ℝ) * ‖S‖ := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ N x)ᗮ
  rw [tangentialTrace_eq_sum_orthonormal S hN_unit b]
  have hfin : Module.finrank ℝ (ℝ ∙ N x)ᗮ = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N x)
    have hne : N x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hN_unit; norm_num at hN_unit
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
    omega
  calc |∑ i, ⟪S (b i), b i⟫|
      ≤ ∑ i, |⟪S (b i), b i⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (ℝ ∙ N x)ᗮ), ‖S‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbi : ‖(b i : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := b.orthonormal.1 i
        calc |⟪S (b i), b i⟫|
            ≤ ‖S (b i)‖ * ‖(b i : EuclideanSpace ℝ (Fin (n + 1)))‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖S‖ * ‖(b i : EuclideanSpace ℝ (Fin (n + 1)))‖) *
                ‖(b i : EuclideanSpace ℝ (Fin (n + 1)))‖ :=
              mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
          _ = ‖S‖ := by rw [hbi, mul_one, mul_one]
    _ = (n : ℝ) * ‖S‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfin, nsmul_eq_mul]

/-- `tr_{TL} A = n H` on `EuclideanSpace ℝ (Fin (n + 1))` for `1 ≤ n`. -/
theorem tangentialTrace_shapeOp_eq_mul_leafMeanCurvature {n : ℕ} (hn : 1 ≤ n)
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    tangentialTrace N (shapeOp N x) x = (n : ℝ) * leafMeanCurvature N x := by
  rw [tangentialTrace_shapeOp_eq_neg_divVec hN hN_unit, mul_leafMeanCurvature_eq_neg_divVec hn]

/-- Regularity of `shapeOpNormSq N` for a `C^(r+1)` vector field `N`. -/
theorem contDiff_shapeOpNormSq {r : ℕ∞ω} {N : E → E} (hN : ContDiff ℝ (r + 1) N) :
    ContDiff ℝ r (shapeOpNormSq N) := by
  rw [show shapeOpNormSq N = fun x ↦ TauCeti.traceCLM ℝ E ((shapeOp N x).comp (shapeOp N x)) from
    funext fun x ↦ (TauCeti.traceCLM_apply _).symm]
  exact (TauCeti.traceCLM ℝ E).contDiff.comp ((contDiff_shapeOp hN).clm_comp (contDiff_shapeOp hN))

omit [FiniteDimensional ℝ E] in
/-- **Symmetry of the shape operator on `F.distribution x`**: involutivity of a foliation `F`
orthogonal to `N` implies `⟪shapeOp N x u, v⟫ = ⟪u, shapeOp N x v⟫` for all
`u, v ∈ F.distribution x`. -/
theorem inner_shapeOp_comm {r : ℕ∞ω} {k : ℕ} {F : TauCeti.Foliation 𝓘(ℝ, E) r E k}
    {N : E → E} {x : E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) {u v : E}
    (hu : (u : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x)
    (hv : (v : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x) :
    ⟪shapeOp N x u, v⟫ = ⟪u, shapeOp N x v⟫ := by
  obtain ⟨U, hU, hxU, X, hXcmd, hXD, hXx⟩ :=
    (F.isContMDiffDistribution.of_le F.one_le).exists_contMDiffOn_apply_eq ⟨u, hu⟩
  obtain ⟨V, hV, hxV, Y, hYcmd, hYD, hYx⟩ :=
    (F.isContMDiffDistribution.of_le F.one_le).exists_contMDiffOn_apply_eq ⟨v, hv⟩
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hXm : MDiff[W] (T% X) := (hXcmd.mono inter_subset_left).mdifferentiableOn one_ne_zero
  have hYm : MDiff[W] (T% Y) := (hYcmd.mono inter_subset_right).mdifferentiableOn one_ne_zero
  let X₀ : E → E := fun y ↦ X y
  let Y₀ : E → E := fun y ↦ Y y
  have hXa : DifferentiableAt ℝ X₀ x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hXm x hxW).mdifferentiableAt (hW.mem_nhds hxW))
  have hYa : DifferentiableAt ℝ Y₀ x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hYm x hxW).mdifferentiableAt (hW.mem_nhds hxW))
  have hzero_deriv (Z : E → E) (hZ : DifferentiableAt ℝ Z x)
      (hZD : ∀ y ∈ W, ⟪N y, Z y⟫ = 0) (w : E) :
      ⟪fderiv ℝ N x w, Z x⟫ + ⟪N x, fderiv ℝ Z x w⟫ = 0 := by
    have hev : (fun y ↦ ⟪N y, Z y⟫) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hW.mem_nhds hxW) hZD
    have hfd : HasFDerivAt (fun y ↦ ⟪N y, Z y⟫)
        ((innerSL ℝ (Z x)).comp (fderiv ℝ N x) + (innerSL ℝ (N x)).comp (fderiv ℝ Z x)) x := by
      refine (hN.hasFDerivAt.inner ℝ hZ.hasFDerivAt).congr_fderiv ?_
      ext a; simp [fderivInnerCLM_apply, real_inner_comm, add_comm]
    have h0 : fderiv ℝ (fun y ↦ ⟪N y, Z y⟫) x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hfd.fderiv.symm.trans h0)
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at heval
    rwa [real_inner_comm (fderiv ℝ N x w) (Z x)] at heval
  have h1 := hzero_deriv Y₀ hYa (fun y hy ↦ (hFN y (Y₀ y)).1 (hYD y hy.2)) u
  have h2 := hzero_deriv X₀ hXa (fun y hy ↦ (hFN y (X₀ y)).1 (hXD y hy.1)) v
  have hbr_mem : mlieBracket 𝓘(ℝ, E) X Y x ∈ F.distribution x :=
    F.isInvolutiveDistribution.mlieBracket_mem hW hXm hYm
      (fun y hy ↦ hXD y hy.1) (fun y hy ↦ hYD y hy.2) hxW
  let vbr : E := mlieBracket 𝓘(ℝ, E) X Y x
  have hbr_eq : vbr = fderiv ℝ Y₀ x u - fderiv ℝ X₀ x v := by
    have hml : vbr = lieBracket ℝ X₀ Y₀ x := congrFun mlieBracket_eq_lieBracket x
    rw [hml, lieBracket_eq]; dsimp only
    rw [show X₀ x = u from hXx, show Y₀ x = v from hYx]
  have hbr_orth : ⟪N x, fderiv ℝ Y₀ x u - fderiv ℝ X₀ x v⟫ = 0 :=
    hbr_eq ▸ (hFN x vbr).1 hbr_mem
  rw [inner_sub_right] at hbr_orth
  rw [show Y₀ x = v from hYx] at h1
  rw [show X₀ x = u from hXx] at h2
  rw [shapeOp_apply, shapeOp_apply, inner_neg_left, inner_neg_right,
    real_inner_comm (fderiv ℝ N x v) u]
  linarith

omit [FiniteDimensional ℝ E] in
/-- Frobenius sum formula `shapeOpNormSq N x = ∑ i, ∑ j, ⟪shapeOp N x (b i), b j⟫ ^ 2` for any
orthonormal basis `b` of `F.distribution x`. -/
theorem shapeOpNormSq_eq_sum_sq {r : ℕ∞ω} {k : ℕ} {F : TauCeti.Foliation 𝓘(ℝ, E) r E k}
    {N : E → E} {x : E} {ι : Type*} [Fintype ι]
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1)
    (b : OrthonormalBasis ι ℝ (F.distribution x)) :
    shapeOpNormSq N x =
      ∑ i, ∑ j,
        ⟪shapeOp N x (NormedSpace.fromTangentSpace x (b i).1),
          NormedSpace.fromTangentSpace x (b j).1⟫ ^ 2 := by
  let b' := basisTangentSubmoduleToOrthogonal (hFN x) b
  let e : ι → E := fun i ↦ NormedSpace.fromTangentSpace x (b i).1
  have hb'e (l : ι) : (b' l : E) = e l := basisTangentSubmoduleToOrthogonal_apply (hFN x) b l
  let B := adjoinUnitNormal (hN_unit x) b'
  rw [shapeOpNormSq_def, LinearMap.trace_eq_sum_inner _ B, Fintype.sum_sum_type]
  simp only [B, Fintype.sum_unique, adjoinUnitNormal_inr]
  have hnorm_zero : ⟪N x, ((shapeOp N x).comp (shapeOp N x)).toLinearMap (N x)⟫ = 0 := by
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, real_inner_comm]
    exact inner_shapeOp_normal hN hN_unit _
  rw [hnorm_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoinUnitNormal_inl, hb'e i, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  have hAbi_orth : shapeOp N x (e i) ∈ (ℝ ∙ N x)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (inner_shapeOp_normal hN hN_unit _)
  have hrep : shapeOp N x (e i) = ∑ j, ⟪e j, shapeOp N x (e i)⟫ • e j := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, hb'e] using
      congrArg Subtype.val (b'.sum_repr' ⟨shapeOp N x (e i), hAbi_orth⟩).symm
  have he_mem (l : ι) : (e l : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x :=
    (hFN x (e l)).2 <| Submodule.mem_orthogonal_singleton_iff_inner_right.1 <| by
      rw [← hb'e l]; exact (b' l).2
  change ⟪e i, shapeOp N x (shapeOp N x (e i))⟫ = ∑ j, ⟪shapeOp N x (e i), e j⟫ ^ 2
  conv_lhs => rw [hrep, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_right, ← inner_shapeOp_comm hFN hN (he_mem i) (he_mem j),
    real_inner_comm (e j), sq]

/-- `shapeOpNormSq N x ≥ 0` for a foliation orthogonal to a differentiable unit normal field `N`. -/
theorem shapeOpNormSq_nonneg {r : ℕ∞ω} {k : ℕ} {F : TauCeti.Foliation 𝓘(ℝ, E) r E k}
    {N : E → E} {x : E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    0 ≤ shapeOpNormSq N x := by
  rw [shapeOpNormSq_eq_sum_sq hFN hN hN_unit (stdOrthonormalBasis ℝ (F.distribution x))]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `shapeOpNormSq N x = 0` iff `shapeOp N x` vanishes on `F.distribution x`. -/
theorem shapeOpNormSq_eq_zero_iff {r : ℕ∞ω} {k : ℕ} {F : TauCeti.Foliation 𝓘(ℝ, E) r E k}
    {N : E → E} {x : E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    shapeOpNormSq N x = 0 ↔
      ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x → shapeOp N x v = 0 := by
  let b := stdOrthonormalBasis ℝ (F.distribution x)
  let b' := basisTangentSubmoduleToOrthogonal (hFN x) b
  let e : Fin (Module.finrank ℝ (F.distribution x)) → E :=
    fun i ↦ NormedSpace.fromTangentSpace x (b i).1
  have hb'e (l : Fin (Module.finrank ℝ (F.distribution x))) : (b' l : E) = e l :=
    basisTangentSubmoduleToOrthogonal_apply (hFN x) b l
  rw [shapeOpNormSq_eq_sum_sq hFN hN hN_unit b]
  constructor
  · intro hsum v hv
    have hij (i j : Fin (Module.finrank ℝ (F.distribution x))) : ⟪shapeOp N x (e i), e j⟫ = 0 := by
      have hi : ∑ l, ⟪shapeOp N x (e i), e l⟫ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hi j
        (Finset.mem_univ j))
    have hAbi (i : Fin (Module.finrank ℝ (F.distribution x))) : shapeOp N x (e i) = 0 := by
      have horth : shapeOp N x (e i) ∈ (ℝ ∙ N x)ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 (inner_shapeOp_normal hN hN_unit _)
      have h := congrArg Subtype.val (b'.sum_repr' ⟨shapeOp N x (e i), horth⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, Submodule.coe_zero,
        hb'e, real_inner_comm (shapeOp N x (e i)), hij i, zero_smul, Finset.sum_const_zero] using h
    have hv_orth : v ∈ (ℝ ∙ N x)ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 ((hFN x v).1 hv)
    have hv_rep : v = ∑ i, ⟪e i, v⟫ • e i := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, hb'e] using
        congrArg Subtype.val (b'.sum_repr' ⟨v, hv_orth⟩).symm
    rw [hv_rep, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hAbi i, smul_zero]
  · intro h0
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hmem : (e i : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x :=
        (hFN x (e i)).2 <| Submodule.mem_orthogonal_singleton_iff_inner_right.1 <| by
          rw [← hb'e i]; exact (b' i).2
      change ⟪shapeOp N x (e i), e j⟫ ^ 2 = 0
      rw [h0 (e i) hmem, inner_zero_left, zero_pow two_ne_zero]

/-- **Cauchy–Schwarz inequality** `n * H² ≤ |A|²` for a codimension-one foliation of
`EuclideanSpace ℝ (Fin (n + 1))` with `1 ≤ n`. -/
theorem mul_sq_leafMeanCurvature_le_shapeOpNormSq {n : ℕ} (hn : 1 ≤ n) {r : ℕ∞ω}
    {F : TauCeti.Foliation 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) r
      (EuclideanSpace ℝ (Fin (n + 1))) n}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hFN : ∀ y (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) :
    (n : ℝ) * (leafMeanCurvature N x) ^ 2 ≤ shapeOpNormSq N x := by
  let b := stdOrthonormalBasis ℝ (F.distribution x)
  let e : Fin (Module.finrank ℝ (F.distribution x)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ NormedSpace.fromTangentSpace x (b i).1
  have htr : (n : ℝ) * leafMeanCurvature N x = ∑ i, ⟪shapeOp N x (e i), e i⟫ := by
    rw [← tangentialTrace_shapeOp_eq_mul_leafMeanCurvature hn hN hN_unit,
      tangentialTrace_eq_sum_orthonormal (shapeOp N x) (hN_unit x)
        (basisTangentSubmoduleToOrthogonal (hFN x) b)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [basisTangentSubmoduleToOrthogonal_apply]
  have hcs : (∑ i, ⟪shapeOp N x (e i), e i⟫) ^ 2 ≤
      (n : ℝ) * ∑ i, ⟪shapeOp N x (e i), e i⟫ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin, F.finrank_distribution x] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin (Module.finrank ℝ (F.distribution x)) ↦ ⟪shapeOp N x (e i), e i⟫)
  have hdiag : ∑ i, ⟪shapeOp N x (e i), e i⟫ ^ 2 ≤ shapeOpNormSq N x := by
    rw [shapeOpNormSq_eq_sum_sq hFN hN hN_unit b]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun j ↦ ⟪shapeOp N x (e i), e j⟫ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
  rw [← htr] at hcs
  exact le_of_mul_le_mul_left (by
    calc (n : ℝ) * ((n : ℝ) * (leafMeanCurvature N x) ^ 2)
        = ((n : ℝ) * leafMeanCurvature N x) ^ 2 := by ring
      _ ≤ (n : ℝ) * _ := hcs
      _ ≤ (n : ℝ) * shapeOpNormSq N x := mul_le_mul_of_nonneg_left hdiag hn_pos.le) hn_pos

/-- `leafDiv` agrees with `TauCeti.Manifold.foliatedDiv` for `D x = (ℝ ∙ N x)ᗮ`. -/
theorem leafDiv_eq_foliatedDiv {D : Π y : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) y)}
    {N X : E → E} {x : E}
    (hDN : ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ D x ↔ ⟪N x, v⟫ = 0)
    (hN_unit : ‖N x‖ = 1) (hX : DifferentiableAt ℝ X x) :
    leafDiv N X x = foliatedDiv 𝓘(ℝ, E) D X x := by
  let b := stdOrthonormalBasis ℝ (D x)
  let e : Fin (Module.finrank ℝ (D x)) → E := fun i ↦ NormedSpace.fromTangentSpace x (b i).1
  rw [leafDiv_def,
    tangentialTrace_eq_sum_orthonormal (fderiv ℝ X x) hN_unit
      (basisTangentSubmoduleToOrthogonal hDN b),
    foliatedDiv_eq_sum_inner D X x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlc := leviCivitaConnection_eq_fderiv_model_space (F := E) (V := X) (x := x) hX (e i)
  rw [basisTangentSubmoduleToOrthogonal_apply, inner_tangentSpace_vectorSpace]
  exact congrArg (fun w : E ↦ ⟪w, e i⟫) hlc.symm

/-- **Product rule for leafwise divergence**:
`leafDiv N (f • X) x = f x * leafDiv N X x + ⟪leafGrad N f x, X x⟫`. -/
theorem leafDiv_smul (N : E → E) {f : E → ℝ} {X : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
    leafDiv N (f • X) x = f x * leafDiv N X x + ⟪leafGrad N f x, X x⟫ := by
  rw [leafDiv_def, (hf.hasFDerivAt.smul hX.hasFDerivAt).fderiv, tangentialTrace_add,
    tangentialTrace_smul, ← leafDiv_def, tangentialTrace_def, trace_smulRight,
    ContinuousLinearMap.smulRight_apply, real_inner_smul_left, leafGrad_def, inner_sub_left,
    real_inner_smul_left, inner_gradient_left, inner_gradient_left, real_inner_comm (N x) (X x)]

/-- `leafLaplacian` agrees with `TauCeti.Manifold.foliatedLaplacian` for `D y = (ℝ ∙ N y)ᗮ`. -/
theorem leafLaplacian_eq_foliatedLaplacian {D : Π y : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) y)}
    {N : E → E} {f : E → ℝ} {x : E}
    (hDN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ D y ↔ ⟪N y, v⟫ = 0)
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) (hf : ContDiffAt ℝ 2 f x) :
    leafLaplacian N f x = foliatedLaplacian 𝓘(ℝ, E) D f x := by
  have hgrad_eq : (fun y : E ↦ (leafGrad N f y : TangentSpace 𝓘(ℝ, E) y)) =
      foliatedGrad 𝓘(ℝ, E) D f :=
    funext fun y ↦ leafGrad_eq_foliatedGrad f (hDN y) (hN_unit y)
  have hgf : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hlg_diff : DifferentiableAt ℝ (leafGrad N f) x := by
    rw [show leafGrad N f = fun y ↦ ∇ f y - ⟪∇ f y, N y⟫ • N y from funext fun _ ↦ rfl]
    exact hgf.sub ((hgf.inner ℝ hN).smul hN)
  rw [leafLaplacian_def, foliatedLaplacian_def,
    leafDiv_eq_foliatedDiv (hDN x) (hN_unit x) hlg_diff]
  exact congrArg (fun V ↦ foliatedDiv 𝓘(ℝ, E) D V x) hgrad_eq

end CoreFinDim

/-! ### 3. Leaf-constant functions and CMC foliations -/

section LeafConstant

/-- A function `f : M → α` is **leaf-constant** for a foliation `F` if it takes the same value at
any two points lying on the same leaf of `F`. -/
def IsLeafConstant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (r + 1) M]
    (F : TauCeti.Foliation I r M k) {α : Type*} (f : M → α) : Prop :=
  ∀ x y, F.SameLeaf x y → f x = f y

@[simp, grind =]
theorem isLeafConstant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (r + 1) M]
    (F : TauCeti.Foliation I r M k) {α : Type*} (f : M → α) :
    IsLeafConstant F f ↔ ∀ x y, F.SameLeaf x y → f x = f y :=
  Iff.rfl

/-- A `C¹` function `f : E → ℝ` on a Banach space `E` is leaf-constant for a foliation `F` if and
only if its derivative vanishes on `F.distribution x` at every point `x`. -/
theorem isLeafConstant_iff_forall_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IsLeafConstant F f ↔
      ∀ x, ∀ v : E, (v : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x → fderiv ℝ f x v = 0 := by
  constructor
  · intro hconst x v hv
    obtain ⟨U, hU, hxU, X, hXcmd, hXD, hXx⟩ :=
      (F.isContMDiffDistribution.of_le F.one_le).exists_contMDiffOn_apply_eq ⟨v, hv⟩
    obtain ⟨γ, hγ0, hγ_at⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := (0 : ℝ))
      (hXcmd.contMDiffAt (hU.mem_nhds hxU))
    obtain ⟨s, hs, hγ_on⟩ := isMIntegralCurveAt_iff.1 hγ_at
    have hγ_ode : IsIntegralCurveOn γ (fun _ y ↦ (X y : E)) s :=
      TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.1 hγ_on
    have hU_mem : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      ((hγ_ode 0 (mem_of_mem_nhds hs)).continuousWithinAt.continuousAt hs).preimage_mem_nhds
        (by rw [hγ0]; exact hU.mem_nhds hxU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs hU_mem)
    let δ := ε / 2
    have hδε : δ = ε / 2 := rfl
    have hδ : 0 < δ := half_pos hε
    have hsub : Icc (-δ) δ ⊆ s ∩ γ ⁻¹' U := fun t ht ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hδε]
    have hγ_deriv : ∀ t ∈ Icc (-δ) δ, HasDerivAt γ (X (γ t) : E) t := fun t ht ↦
      (hγ_ode t (hsub ht).1).hasDerivAt <| Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hδε])
        (hball.trans inter_subset_left)
    have hX_cont : ContinuousOn (fun y : E ↦ (X y : E)) U := fun y hy ↦
      (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.1 (hXcmd y hy)).continuousWithinAt
    have hγ_c1 : ContDiffOn ℝ 1 γ (Icc (-δ) δ) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by linarith : -δ < δ))]
      refine ⟨fun t ht ↦ (hγ_deriv t ht).differentiableAt.differentiableWithinAt,
        (hX_cont.comp (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
          fun t ht ↦ (hsub ht).2).congr fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (by linarith : -δ < δ) t ht)⟩
    have hγ_tan : ∀ t ∈ Icc (-δ) δ,
        curveVelocityWithin 𝓘(ℝ, E) γ (Icc (-δ) δ) t ∈ F.distribution (γ t) := fun t ht ↦ by
      have hvel : (curveVelocityWithin 𝓘(ℝ, E) γ (Icc (-δ) δ) t : E) = (X (γ t) : E) := by
        rw [curveVelocityWithin_eq_derivWithin,
          (hγ_deriv t ht).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (by linarith : -δ < δ) t ht)]
      exact hvel.symm ▸ hXD (γ t) (hsub ht).2
    have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hfγ_ev : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f x := by
      filter_upwards [Icc_mem_nhds (by linarith : -δ < 0) hδ] with t ht
      have hsame := F.sameLeaf_of_contMDiffOn_of_tangent hγ_c1.contMDiffOn hγ_tan h0_mem ht
      rw [hγ0] at hsame
      exact (hconst x (γ t) hsame).symm
    have hX0 : (X (γ 0) : E) = v := by rw [hγ0]; exact hXx
    have hγ0_deriv : HasDerivAt γ v (0 : ℝ) := hX0 ▸ hγ_deriv 0 h0_mem
    have hder1 : HasDerivAt (f ∘ γ) (fderiv ℝ f x v) (0 : ℝ) := by
      simpa only [hγ0] using
        ((hf.differentiable one_ne_zero (γ 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ0_deriv
    exact hder1.unique ((hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hfγ_ev)
  · intro hzero
    refine F.sameLeaf_le ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩ fun x y hxy ↦ ?_
    obtain ⟨γ, hγ, htan, rfl, rfl⟩ := TauCeti.Foliation.joinedByTangentCurve_iff.mp hxy
    have hdiff : DifferentiableOn ℝ γ (Icc 0 1) :=
      (contMDiffOn_iff_contDiffOn.1 hγ).differentiableOn one_ne_zero
    have hconst := constant_of_derivWithin_zero
      ((hf.differentiable one_ne_zero).comp_differentiableOn hdiff) (fun t ht ↦ ?_) 1
      (right_mem_Icc.mpr zero_le_one)
    · exact hconst.symm
    · have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      rw [(((hf.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivWithinAt t
        ((hdiff t ht').hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')]
      have hmem := htan t ht'
      rw [curveVelocityWithin_eq_derivWithin] at hmem
      exact hzero (γ t) _ hmem

/-- A codimension-one foliation `F` on `E` with unit normal `N` is a **constant mean curvature
(CMC) foliation** if `leafMeanCurvature N` is constant along every leaf of `F`. -/
def IsCMCFoliation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {k : ℕ} (F : TauCeti.Foliation 𝓘(ℝ, E) r E k) (N : E → E) : Prop :=
  IsLeafConstant F (leafMeanCurvature N)

@[simp, grind =]
theorem isCMCFoliation_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {k : ℕ} (F : TauCeti.Foliation 𝓘(ℝ, E) r E k) (N : E → E) :
    IsCMCFoliation F N ↔ IsLeafConstant F (leafMeanCurvature N) :=
  Iff.rfl

end LeafConstant

/-! ### 4. Differential identities for CMC and minimal foliations -/

section Identities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gradient of the mean curvature of a CMC foliation**: if `F` is a CMC foliation orthogonal
to a `C²` unit normal field `N`, then `∇ H = N(H) • N`. -/
theorem gradient_leafMeanCurvature_eq {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {N : E → E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ y, ‖N y‖ = 1) (hCMC : IsCMCFoliation F N) (x : E) :
    ∇ (leafMeanCurvature N) x = normalDeriv N (leafMeanCurvature N) x • N x := by
  have hvan := ((isLeafConstant_iff_forall_fderiv_eq_zero
    (contDiff_leafMeanCurvature (r := 1) hN)).1 hCMC) x
  have hlg_mem : (leafGrad N (leafMeanCurvature N) x : TangentSpace 𝓘(ℝ, E) x) ∈
      F.distribution x :=
    (hFN x (leafGrad N (leafMeanCurvature N) x)).2 <| by
      rw [real_inner_comm]; exact inner_leafGrad_normal _ (hN_unit x)
  have hlg_zero : leafGrad N (leafMeanCurvature N) x = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).1 <|
      (inner_leafGrad_of_orthogonal (leafMeanCurvature N) ((hFN x _).1 hlg_mem)).trans
        (hvan _ hlg_mem)
  rw [leafGrad_def, sub_eq_zero, ← normalDeriv_eq_inner_gradient] at hlg_zero
  exact hlg_zero

/-- **Oshikiri's derivative identity for `g = N(H)`**: for a CMC foliation with `C³` unit normal
`N` and any `v ∈ F.distribution x`, `fderiv ℝ (N(H)) x v = N(H)(x) * ⟪T(x), v⟫`. -/
theorem fderiv_normalDeriv_leafMeanCurvature {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {N : E → E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : ContDiff ℝ 3 N) (hN_unit : ∀ y, ‖N y‖ = 1) (hCMC : IsCMCFoliation F N)
    {x v : E} (hv : (v : TangentSpace 𝓘(ℝ, E) x) ∈ F.distribution x) :
    fderiv ℝ (normalDeriv N (leafMeanCurvature N)) x v =
      normalDeriv N (leafMeanCurvature N) x * ⟪normalCurvatureVec N x, v⟫ := by
  set H := leafMeanCurvature N
  set g := normalDeriv N H
  have hN1 : DifferentiableAt ℝ N x := hN.differentiable (by norm_num) x
  have hH2 : ContDiff ℝ 2 H := contDiff_leafMeanCurvature (r := 2) (by norm_num; exact hN)
  have hg_diff : DifferentiableAt ℝ g x :=
    (contDiff_normalDeriv (r := 1) (hN.of_le (by norm_num)) hH2).differentiable one_ne_zero x
  have hgrad_eq : ∇ H = fun y ↦ g y • N y :=
    funext fun y ↦ gradient_leafMeanCurvature_eq hFN (hN.of_le (by norm_num)) hN_unit hCMC y
  have hfd_grad (w : E) :
      fderiv ℝ (∇ H) x w = fderiv ℝ g x w • N x + g x • fderiv ℝ N x w := by
    have h' : fderiv ℝ (∇ H) x = g x • fderiv ℝ N x + (fderiv ℝ g x).smulRight (N x) := by
      rw [hgrad_eq]; exact (hg_diff.hasFDerivAt.smul hN1.hasFDerivAt).fderiv
    rw [h', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
  have hsymm := inner_fderiv_gradient_symm (x := x) hH2.contDiffAt v (N x)
  rw [hfd_grad v, hfd_grad (N x), inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    show ⟪N x, N x⟫ = 1 by rw [real_inner_self_eq_norm_sq, hN_unit x, one_pow],
    (hFN x v).1 hv, inner_fderiv_unit_normal hN1 hN_unit v, mul_one, mul_zero, mul_zero,
    add_zero, zero_add] at hsymm
  exact hsymm

/-- **Oshikiri's leafwise gradient identity** `∇_L (N(H)) = N(H) • T` for a CMC foliation with
`C³` unit normal `N`. -/
theorem leafGrad_normalDeriv_leafMeanCurvature {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {N : E → E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : ContDiff ℝ 3 N) (hN_unit : ∀ y, ‖N y‖ = 1) (hCMC : IsCMCFoliation F N) (x : E) :
    leafGrad N (normalDeriv N (leafMeanCurvature N)) x =
      normalDeriv N (leafMeanCurvature N) x • normalCurvatureVec N x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hN1 : DifferentiableAt ℝ N x := hN.differentiable (by norm_num) x
  have hNN : ⟪N x, N x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN_unit x, one_pow]
  let wT := w - ⟪w, N x⟫ • N x
  have hwT_orth : ⟪N x, wT⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hNN, mul_one, real_inner_comm, sub_self]
  rw [(sub_add_cancel w (⟪w, N x⟫ • N x)).symm, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_leafGrad_normal _ (hN_unit x),
    real_inner_smul_left, real_inner_smul_left, inner_normalCurvatureVec_normal hN1 hN_unit,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero, inner_leafGrad_of_orthogonal _ hwT_orth]
  exact fderiv_normalDeriv_leafMeanCurvature hFN hN hN_unit hCMC ((hFN x wT).2 hwT_orth)

/-- **Oshikiri's constant-sign lemma**: for a CMC foliation with `C³` unit normal `N`, the normal
derivative `g = N(H)` has constant sign on each leaf `F.leaf x₀`. -/
theorem normalDeriv_leafMeanCurvature_constant_sign_on_leaf {r : ℕ∞ω} {k : ℕ}
    {F : TauCeti.Foliation 𝓘(ℝ, E) r E k} {N : E → E}
    (hFN : ∀ y (v : E), (v : TangentSpace 𝓘(ℝ, E) y) ∈ F.distribution y ↔ ⟪N y, v⟫ = 0)
    (hN : ContDiff ℝ 3 N) (hN_unit : ∀ y, ‖N y‖ = 1) (hCMC : IsCMCFoliation F N) (x₀ : E) :
    (∀ x ∈ F.leaf x₀, normalDeriv N (leafMeanCurvature N) x = 0) ∨
      (∀ x ∈ F.leaf x₀, 0 < normalDeriv N (leafMeanCurvature N) x) ∨
      (∀ x ∈ F.leaf x₀, normalDeriv N (leafMeanCurvature N) x < 0) := by
  set g := normalDeriv N (leafMeanCurvature N)
  have hH2 : ContDiff ℝ 2 (leafMeanCurvature N) :=
    contDiff_leafMeanCurvature (r := 2) (by norm_num; exact hN)
  have hg1 : ContDiff ℝ 1 g := contDiff_normalDeriv (r := 1) (hN.of_le (by norm_num)) hH2
  have hT_cont : Continuous (normalCurvatureVec N) :=
    (contDiff_normalCurvatureVec (r := 2) (by norm_num; exact hN)).continuous
  have hcurve : ∀ x y, F.JoinedByTangentCurve x y → ∃ c > (0 : ℝ), g y = g x * c := by
    intro x y hxy
    obtain ⟨γ, hγ, htan, rfl, rfl⟩ := TauCeti.Foliation.joinedByTangentCurve_iff.mp hxy
    have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 hγ
    have hdiff : DifferentiableOn ℝ γ (Icc 0 1) := hγ1.differentiableOn one_ne_zero
    let a : ℝ → ℝ := fun t ↦ ⟪normalCurvatureVec N (γ t), derivWithin γ (Icc 0 1) t⟫
    have ha_cont : ContinuousOn a (Icc 0 1) :=
      (hT_cont.comp_continuousOn hγ1.continuousOn).inner
        ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).1 hγ1).2
    have ha_int : IntervalIntegrable a volume 0 1 := ha_cont.intervalIntegrable_of_Icc zero_le_one
    let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
    let φ : ℝ → ℝ := fun t ↦ g (γ t) * Real.exp (-A t)
    have hA_cont : ContinuousOn A (Icc 0 1) := by
      have ha_on : IntegrableOn a (uIcc (0 : ℝ) 1) volume := by
        rw [uIcc_of_le zero_le_one]; exact ha_cont.integrableOn_Icc
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval ha_on
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      (hg1.continuous.comp_continuousOn hγ1.continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hA_cont.neg)
    have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht ↦ by
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have ht_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hA_at : HasDerivAt A (a t) t := intervalIntegral.integral_hasDerivAt_right
        (ha_int.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le zero_le_one])))
        ((ha_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((ha_cont t htIcc).continuousAt ht_nhds)
      have hγ_at : HasDerivAt γ (derivWithin γ (Icc 0 1) t) t :=
        (hdiff t htIcc).hasDerivWithinAt.hasDerivAt ht_nhds
      have hmem : (derivWithin γ (Icc 0 1) t : TangentSpace 𝓘(ℝ, E) (γ t)) ∈
          F.distribution (γ t) := by
        have h := htan t htIcc; rwa [curveVelocityWithin_eq_derivWithin] at h
      have hgγ : HasDerivAt (fun s ↦ g (γ s)) (a t * g (γ t)) t := by
        have h1 : HasDerivAt (fun s ↦ g (γ s))
            (fderiv ℝ g (γ t) (derivWithin γ (Icc 0 1) t)) t :=
          ((hg1.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t hγ_at
        have hfg : fderiv ℝ g (γ t) (derivWithin γ (Icc 0 1) t) = g (γ t) * a t :=
          fderiv_normalDeriv_leafMeanCurvature hFN hN hN_unit hCMC hmem
        rw [hfg, mul_comm] at h1
        exact h1
      have hprod := hgγ.mul hA_at.neg.exp
      convert hprod using 1
      change (0 : ℝ) = a t * g (γ t) * Real.exp (-A t) + g (γ t) * (Real.exp (-A t) * -a t)
      ring
    obtain ⟨_, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) zero_lt_one hφ_cont hφ_deriv
    have hφ10 : φ 1 = φ 0 := by linarith
    refine ⟨Real.exp (A 1), Real.exp_pos _, ?_⟩
    have h0 : g (γ 1) * Real.exp (-A 1) = g (γ 0) := by
      simpa [φ, A, intervalIntegral.integral_same] using hφ10
    calc g (γ 1) = (g (γ 1) * Real.exp (-A 1)) * Real.exp (A 1) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = g (γ 0) * Real.exp (A 1) := by rw [h0]
  have hsame : ∀ x y, F.SameLeaf x y → ∃ c > (0 : ℝ), g y = g x * c := fun x y h ↦
    TauCeti.Foliation.SameLeaf.induction_on h hcurve
      (fun _ ↦ ⟨1, zero_lt_one, by simp⟩)
      (fun _ _ _ ⟨c, hc, hxy⟩ ↦ ⟨c⁻¹, inv_pos.2 hc, by
        rw [hxy, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]⟩)
      (fun _ _ _ _ _ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ ↦
        ⟨c₁ * c₂, mul_pos hc₁ hc₂, by rw [h2, h1, mul_assoc]⟩)
  rcases lt_trichotomy (g x₀) 0 with hneg | hzero | hpos
  · right; right; intro x hx
    obtain ⟨c, hc, hgx⟩ := hsame x₀ x (TauCeti.Foliation.mem_leaf.1 hx)
    exact hgx ▸ mul_neg_of_neg_of_pos hneg hc
  · left; intro x hx
    obtain ⟨c, _, hgx⟩ := hsame x₀ x (TauCeti.Foliation.mem_leaf.1 hx)
    rw [hgx, hzero, zero_mul]
  · right; left; intro x hx
    obtain ⟨c, hc, hgx⟩ := hsame x₀ x (TauCeti.Foliation.mem_leaf.1 hx)
    exact hgx ▸ mul_pos hpos hc

/-- **General divergence identity for `T = ∇_N N`**: for any `C²` vector field `N : E → E`,
`divVec (normalCurvatureVec N) x = shapeOpNormSq N x + normalDeriv N (divVec N) x`. -/
theorem divVec_normalCurvatureVec_eq_add_normalDeriv_divVec {N : E → E} {x : E}
    (hN : ContDiffAt ℝ 2 N x) :
    divVec (normalCurvatureVec N) x = shapeOpNormSq N x + normalDeriv N (divVec N) x := by
  let b := stdOrthonormalBasis ℝ E
  have hN1 : DifferentiableAt ℝ N x := hN.differentiableAt (by norm_num)
  have hdN1 : DifferentiableAt ℝ (fderiv ℝ N) x :=
    (hN.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd_T : HasFDerivAt (normalCurvatureVec N)
      ((fderiv ℝ N x).comp (fderiv ℝ N x) +
        (ContinuousLinearMap.apply ℝ E (N x)).comp (fderiv ℝ (fderiv ℝ N) x)) x :=
    (hdN1.hasFDerivAt.clm_apply hN1.hasFDerivAt).congr_fderiv <| by
      ext v; simp [ContinuousLinearMap.flip_apply]
  have hsymm := hN.isSymmSndFDerivAt (by simp)
  have hfd_div : HasFDerivAt (divVec N)
      ((TauCeti.traceCLM ℝ E).comp (fderiv ℝ (fderiv ℝ N) x)) x := by
    rw [show divVec N = fun y ↦ TauCeti.traceCLM ℝ E (fderiv ℝ N y) from
      funext fun y ↦ (TauCeti.traceCLM_apply (fderiv ℝ N y)).symm]
    exact (TauCeti.traceCLM ℝ E).hasFDerivAt.comp x hdN1.hasFDerivAt
  rw [divVec_eq_sum_orthonormal _ x b, hfd_T.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    inner_add_left, Finset.sum_add_distrib]
  congr 1
  · rw [shapeOpNormSq_def, LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [shapeOp_def, real_inner_comm]
  · rw [normalDeriv_def, hfd_div.fderiv, ContinuousLinearMap.comp_apply, TauCeti.traceCLM_apply,
      LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.coe_coe, hsymm.eq (b i) (N x), real_inner_comm]

/-- **Barbosa–Kenmotsu–Oshikiri identity for `div T`**: on `EuclideanSpace ℝ (Fin (n + 1))`
with `1 ≤ n` and `C²` `N`, `divVec (normalCurvatureVec N) x = shapeOpNormSq N x - n * N(H)(x)`. -/
theorem divVec_normalCurvatureVec {n : ℕ} (hn : 1 ≤ n)
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hN : ContDiffAt ℝ 2 N x) :
    divVec (normalCurvatureVec N) x =
      shapeOpNormSq N x - (n : ℝ) * normalDeriv N (leafMeanCurvature N) x := by
  rw [divVec_normalCurvatureVec_eq_add_normalDeriv_divVec hN]
  have hdiv_eq : divVec N = fun y ↦ -(n : ℝ) * leafMeanCurvature N y :=
    funext fun y ↦ by linarith [mul_leafMeanCurvature_eq_neg_divVec hn N y]
  have hH_diff : DifferentiableAt ℝ (leafMeanCurvature N) x := by
    have h1 : ContDiffAt ℝ 1 (divVec N) x := by
      rw [show divVec N = fun y ↦ TauCeti.traceCLM ℝ _ (fderiv ℝ N y) from
        funext fun y ↦ (TauCeti.traceCLM_apply _).symm]
      exact (TauCeti.traceCLM ℝ _).contDiff.contDiffAt.comp x (hN.fderiv_right (m := 1) le_rfl)
    exact (h1.neg.div_const _).differentiableAt one_ne_zero
  have hnd : normalDeriv N (divVec N) x = -(n : ℝ) * normalDeriv N (leafMeanCurvature N) x := by
    rw [normalDeriv_def, normalDeriv_def, hdiv_eq,
      (hH_diff.hasFDerivAt.const_mul (-(n : ℝ))).fderiv, smul_apply, smul_eq_mul]
  rw [hnd]; ring

omit [FiniteDimensional ℝ E] in
/-- **Barbosa–Kenmotsu–Oshikiri identity for tangential fields**: for `C¹` `X : E → E` orthogonal
to a differentiable field `N`, `divVec X x = leafDiv N X x - ⟪X x, normalCurvatureVec N x⟫`. -/
theorem divVec_eq_leafDiv_sub_inner_normalCurvatureVec {N X : E → E} {x : E}
    (hN : DifferentiableAt ℝ N x) (hX : DifferentiableAt ℝ X x) (hNX : ∀ y, ⟪N y, X y⟫ = 0) :
    divVec X x = leafDiv N X x - ⟪X x, normalCurvatureVec N x⟫ := by
  have hfd : HasFDerivAt (fun y ↦ ⟪N y, X y⟫)
      ((innerSL ℝ (X x)).comp (fderiv ℝ N x) + (innerSL ℝ (N x)).comp (fderiv ℝ X x)) x := by
    refine (hN.hasFDerivAt.inner ℝ hX.hasFDerivAt).congr_fderiv ?_
    ext w; simp [fderivInnerCLM_apply, real_inner_comm, add_comm]
  have h0 : fderiv ℝ (fun y ↦ ⟪N y, X y⟫) x = 0 := by
    rw [show (fun y ↦ ⟪N y, X y⟫) = fun _ ↦ (0 : ℝ) from funext hNX]
    exact fderiv_const_apply (0 : ℝ)
  have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (N x)) (hfd.fderiv.symm.trans h0)
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at heval
  rw [leafDiv_def, tangentialTrace_def, ← divVec_def, normalCurvatureVec_def,
    real_inner_comm (N x) (fderiv ℝ X x (N x))]
  linarith

/-- **General leafwise Laplacian identity**: for a differentiable unit normal `N` and `C²` `f`,
`leafLaplacian N f x = tangentialTrace N (fderiv ℝ (∇ f) x) x - divVec N x * normalDeriv N f x`. -/
theorem leafLaplacian_eq_tangentialTrace_hessian_sub_divVec_mul {N : E → E} {f : E → ℝ} {x : E}
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) (hf : ContDiffAt ℝ 2 f x) :
    leafLaplacian N f x =
      tangentialTrace N (fderiv ℝ (∇ f) x) x - divVec N x * normalDeriv N f x := by
  have hgf : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnd : DifferentiableAt ℝ (normalDeriv N f) x := by
    rw [show normalDeriv N f = fun y ↦ ⟪∇ f y, N y⟫ from
      funext fun y ↦ normalDeriv_eq_inner_gradient N f y]
    exact hgf.inner ℝ hN
  have hlg_eq : leafGrad N f = ∇ f - normalDeriv N f • N := funext fun y ↦ by
    change leafGrad N f y = ∇ f y - normalDeriv N f y • N y
    rw [leafGrad_def, normalDeriv_eq_inner_gradient]
  have hleafDivN : leafDiv N N x = divVec N x := by
    rw [leafDiv_def, tangentialTrace_def, inner_fderiv_unit_normal hN hN_unit (N x), sub_zero,
      ← divVec_def]
  rw [leafLaplacian_def, hlg_eq, leafDiv_sub N hgf (hnd.smul hN),
    leafDiv_smul N hnd hN, inner_leafGrad_normal _ (hN_unit x), add_zero, hleafDivN, leafDiv_def,
    mul_comm]

/-- **Leafwise Laplacian identity** on `EuclideanSpace ℝ (Fin (n + 1))` (`1 ≤ n`):
`leafLaplacian N f x = tangentialTrace N (fderiv ℝ (∇ f) x) x + n * H(x) * N(f)(x)`. -/
theorem leafLaplacian_eq_tangentialTrace_hessian_add {n : ℕ} (hn : 1 ≤ n)
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hN : DifferentiableAt ℝ N x) (hN_unit : ∀ y, ‖N y‖ = 1) (hf : ContDiffAt ℝ 2 f x) :
    leafLaplacian N f x =
      tangentialTrace N (fderiv ℝ (∇ f) x) x +
        (n : ℝ) * leafMeanCurvature N x * normalDeriv N f x := by
  rw [leafLaplacian_eq_tangentialTrace_hessian_sub_divVec_mul hN hN_unit hf,
    mul_leafMeanCurvature_eq_neg_divVec hn]
  ring

/-- For a minimal codimension-one foliation (`leafMeanCurvature N = 0`) on
`EuclideanSpace ℝ (Fin (n + 1))` with `1 ≤ n`, `div_L T = |A|² + ‖T‖²`. -/
theorem leafDiv_normalCurvatureVec_of_minimal {n : ℕ} (hn : 1 ≤ n)
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ y, ‖N y‖ = 1)
    (hmin : ∀ y, leafMeanCurvature N y = 0) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    leafDiv N (normalCurvatureVec N) x =
      shapeOpNormSq N x + ‖normalCurvatureVec N x‖ ^ 2 := by
  have hdivT := divVec_normalCurvatureVec hn (hN.contDiffAt (x := x))
  have hnd0 : normalDeriv N (leafMeanCurvature N) x = 0 := by
    rw [normalDeriv_def, show leafMeanCurvature N = fun _ ↦ (0 : ℝ) from funext hmin,
      fderiv_const_apply (0 : ℝ), zero_apply]
  rw [hnd0, mul_zero, sub_zero] at hdivT
  have hdivX := divVec_eq_leafDiv_sub_inner_normalCurvatureVec
    (hN.differentiable (by norm_num) x)
    ((contDiff_normalCurvatureVec (r := 1) hN).differentiable one_ne_zero x) fun y ↦ by
      rw [real_inner_comm]
      exact inner_normalCurvatureVec_normal (hN.differentiable (by norm_num) y) hN_unit
  rw [real_inner_self_eq_norm_sq] at hdivX
  linarith

/-- **Oshikiri's pointwise stability identity**: for a minimal codimension-one foliation on
`EuclideanSpace ℝ (Fin (n + 1))` (`1 ≤ n`) with `C²` unit normal `N` and any `C¹` function `u`,
`‖∇_L u‖² - |A|² u² = ‖∇_L u + u T‖² - div_L (u² T)`. -/
theorem oshikiri_pointwise_stability_identity {n : ℕ} (hn : 1 ≤ n)
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ y, ‖N y‖ = 1)
    (hmin : ∀ y, leafMeanCurvature N y = 0)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : DifferentiableAt ℝ u x) :
    ‖leafGrad N u x‖ ^ 2 - shapeOpNormSq N x * (u x) ^ 2 =
      ‖leafGrad N u x + u x • normalCurvatureVec N x‖ ^ 2 -
        leafDiv N (fun y ↦ (u y) ^ 2 • normalCurvatureVec N y) x := by
  have hT1 : DifferentiableAt ℝ (normalCurvatureVec N) x :=
    (contDiff_normalCurvatureVec (r := 1) hN).differentiable one_ne_zero x
  have hdiv_smul := leafDiv_smul N (f := fun y ↦ (u y) ^ 2) (X := normalCurvatureVec N)
    (hu.pow 2) hT1
  have hgrad_u2 : leafGrad N (fun y ↦ (u y) ^ 2) x = (2 * u x) • leafGrad N u x := by
    have hfd : fderiv ℝ (fun y ↦ (u y) ^ 2) x = (2 * u x) • fderiv ℝ u x := by
      simpa [mul_comm, pow_one, smul_smul] using (hu.hasFDerivAt.pow 2).fderiv
    have hg : ∇ (fun y ↦ (u y) ^ 2) x = (2 * u x) • ∇ u x := ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left, hfd, smul_apply, real_inner_smul_left, inner_gradient_left,
        smul_eq_mul]
    rw [leafGrad_def, leafGrad_def, hg, real_inner_smul_left, smul_sub, smul_smul]
  have hnorm_add :
      ‖leafGrad N u x + u x • normalCurvatureVec N x‖ ^ 2 =
        ‖leafGrad N u x‖ ^ 2 + 2 * u x * ⟪leafGrad N u x, normalCurvatureVec N x⟫ +
          (u x) ^ 2 * ‖normalCurvatureVec N x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  change _ = _ - leafDiv N ((fun y ↦ (u y) ^ 2) • normalCurvatureVec N) x
  rw [hdiv_smul, leafDiv_normalCurvatureVec_of_minimal hn hN hN_unit hmin x, hgrad_u2,
    real_inner_smul_left, hnorm_add]
  ring

end Identities

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- **Positive CMC/minimal witness**: the horizontal hyperplane foliation of
`EuclideanSpace ℝ (Fin (n + 1))` with constant unit normal `e_n` is a CMC and minimal
foliation with vanishing `leafMeanCurvature`, `shapeOpNormSq`, and `normalCurvatureVec`. -/
theorem exists_horizontal_hyperplane_cmc_minimal (n : ℕ) :
    let N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun _ ↦ EuclideanSpace.single (Fin.last n) (1 : ℝ)
    ∃ F : TauCeti.Foliation 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (EuclideanSpace ℝ (Fin (n + 1))) n,
      (∀ x, ‖N x‖ = 1) ∧
      (∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x) ∈ F.distribution x ↔
          ⟪N x, v⟫ = 0) ∧
      IsCMCFoliation F N ∧
      (∀ x, leafMeanCurvature N x = 0) ∧
      (∀ x, shapeOpNormSq N x = 0) ∧
      (∀ x, normalCurvatureVec N x = 0) := by
  intro N
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ eLast)ᗮ
  have hnorm_e : ‖eLast‖ = 1 := by
    have hsq : ‖eLast‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
      simp [eLast, EuclideanSpace.single]
    nlinarith [norm_nonneg eLast]
  have hfin : Module.finrank ℝ S = n := by
    have hne : eLast ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_e; norm_num at hnorm_e
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ eLast)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ S = n + 1 at hsum; omega
  let F0 := TauCeti.Foliation.ofSubmodule S (n := ∞) (by simp)
  let F : TauCeti.Foliation 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (EuclideanSpace ℝ (Fin (n + 1))) n :=
    { one_le := by simp
      distribution := F0.distribution
      isContMDiffDistribution := Eq.ndrec (motive := fun k ↦
        TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ k F0.distribution)
        F0.isContMDiffDistribution hfin
      isInvolutiveDistribution := F0.isInvolutiveDistribution }
  have hH0 : ∀ x, leafMeanCurvature N x = 0 := fun x ↦ by
    rw [leafMeanCurvature_euclideanSpace, divVec_const, neg_zero, zero_div]
  have hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x) ∈ F.distribution x ↔
        ⟪N x, v⟫ = 0 := fun x v ↦ by
    have hdist : F.distribution x = S := TauCeti.Foliation.ofSubmodule_distribution S _ x
    rw [hdist]; exact Submodule.mem_orthogonal_singleton_iff_inner_right
  refine ⟨F, fun _ ↦ hnorm_e, hFN, fun x y _ ↦ by rw [hH0 x, hH0 y], hH0,
    fun x ↦ by simp [shapeOpNormSq_def, shapeOp_def, N],
    fun x ↦ by simp [normalCurvatureVec_def, N]⟩

private theorem isInvolutiveDistribution_span_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T₀ : E → E} (hT₀_cmd : ContDiff ℝ ∞ T₀)
    (hT₀_unit : ∀ x, ‖T₀ x‖ = 1) :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E) fun x ↦
      (Submodule.span ℝ {T₀ x} : Submodule ℝ E).map
        (NormedSpace.fromTangentSpace x).symm.toLinearMap := by
  let D : Π x : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦
    (Submodule.span ℝ {T₀ x} : Submodule ℝ E).map (NormedSpace.fromTangentSpace x).symm.toLinearMap
  have hmemD (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
      v ∈ D x ↔ ∃ c : ℝ, c • T₀ x = NormedSpace.fromTangentSpace x v := by
    simp only [D, Submodule.mem_map, Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hw⟩ ↦ ⟨c, by simpa using congrArg (NormedSpace.fromTangentSpace x) hw⟩,
      fun ⟨c, hc⟩ ↦ ⟨c • T₀ x, ⟨c, rfl⟩,
        (NormedSpace.fromTangentSpace x).injective (by simpa using hc)⟩⟩
  rw [TauCeti.isInvolutiveDistribution_iff]; intro U hU X Y hX hY hXD hYD x hx
  let X₀ : E → E := fun y ↦ X y; let Y₀ : E → E := fun y ↦ Y y
  have hXa : DifferentiableAt ℝ X₀ x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hX x hx).mdifferentiableAt (hU.mem_nhds hx))
  have hYa : DifferentiableAt ℝ Y₀ x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hY x hx).mdifferentiableAt (hU.mem_nhds hx))
  let fX : E → ℝ := fun y ↦ ⟪T₀ y, X₀ y⟫; let fY : E → ℝ := fun y ↦ ⟪T₀ y, Y₀ y⟫
  have hT_sq (y : E) : ⟪T₀ y, T₀ y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT₀_unit y, one_pow]
  have hX_eq : ∀ y ∈ U, X₀ y = fX y • T₀ y := fun y hy ↦ by
    obtain ⟨c, hc⟩ := (hmemD y (X y)).1 (hXD y hy); have hc' : c • T₀ y = X₀ y := hc
    rw [show fX y = c by simp only [fX, ← hc', real_inner_smul_right, hT_sq y, mul_one], hc']
  have hY_eq : ∀ y ∈ U, Y₀ y = fY y • T₀ y := fun y hy ↦ by
    obtain ⟨c, hc⟩ := (hmemD y (Y y)).1 (hYD y hy); have hc' : c • T₀ y = Y₀ y := hc
    rw [show fY y = c by simp only [fY, ← hc', real_inner_smul_right, hT_sq y, mul_one], hc']
  have hT_diff : DifferentiableAt ℝ T₀ x := hT₀_cmd.differentiable (by simp) x
  have hX_ev : X₀ =ᶠ[𝓝 x] fun y ↦ fX y • T₀ y := Filter.eventually_of_mem (hU.mem_nhds hx) hX_eq
  have hY_ev : Y₀ =ᶠ[𝓝 x] fun y ↦ fY y • T₀ y := Filter.eventually_of_mem (hU.mem_nhds hx) hY_eq
  have hfdX : fderiv ℝ X₀ x = fX x • fderiv ℝ T₀ x + (fderiv ℝ fX x).smulRight (T₀ x) := by
    rw [hX_ev.fderiv_eq]; exact ((hT_diff.inner ℝ hXa).hasFDerivAt.smul hT_diff.hasFDerivAt).fderiv
  have hfdY : fderiv ℝ Y₀ x = fY x • fderiv ℝ T₀ x + (fderiv ℝ fY x).smulRight (T₀ x) := by
    rw [hY_ev.fderiv_eq]; exact ((hT_diff.inner ℝ hYa).hasFDerivAt.smul hT_diff.hasFDerivAt).fderiv
  let vbr : E := mlieBracket 𝓘(ℝ, E) X Y x
  have hbr_val : vbr = (fderiv ℝ fY x (fX x • T₀ x) - fderiv ℝ fX x (fY x • T₀ x)) • T₀ x := by
    have hml : vbr = lieBracket ℝ X₀ Y₀ x := congrFun mlieBracket_eq_lieBracket x
    rw [hml, lieBracket_eq]; dsimp only; rw [hfdX, hfdY, hX_eq x hx, hY_eq x hx]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add,
      smul_smul, smul_eq_mul]
    rw [add_sub_add_comm, show fX x * fY x = fY x * fX x from mul_comm _ _, sub_self, zero_add,
      ← sub_smul]
  exact (hmemD x (mlieBracket 𝓘(ℝ, E) X Y x)).2 ⟨_, hbr_val.symm⟩

/-- **Nontrivial non-minimal witness on `ℝ²`**: the globally smooth unit normal field
`N(x) = cos(x 0) • e₀ + sin(x 0) • e₁` on `EuclideanSpace ℝ (Fin 2)` satisfies
`leafMeanCurvature N x = Real.sin (x 0)` (nonzero at `(π/2, 0)`), has `normalCurvatureVec N 0 ≠ 0`,
and defines a smooth codimension-one foliation on `ℝ²` that is not CMC. -/
theorem exists_smooth_unit_normal_nonminimal_plane :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ Real.cos (x 0) • e₀ + Real.sin (x 0) • e₁
    ContDiff ℝ ∞ N ∧
      (∀ x, ‖N x‖ = 1) ∧
      (∀ x, leafMeanCurvature N x = Real.sin (x 0)) ∧
      leafMeanCurvature N ((Real.pi / 2) • e₀) ≠ 0 ∧
      normalCurvatureVec N 0 ≠ 0 ∧
      ∃ F : TauCeti.Foliation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2)) 1,
        (∀ x (v : EuclideanSpace ℝ (Fin 2)),
          (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0) ∧
        ¬ IsCMCFoliation F N := by
  intro e₀ e₁ N
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have he0_apply (i : Fin 2) : e₀ i = if i = 0 then (1 : ℝ) else 0 := by
    simp [e₀, EuclideanSpace.single, PiLp.single_apply]
  have he1_apply (i : Fin 2) : e₁ i = if i = 1 then (1 : ℝ) else 0 := by
    simp [e₁, EuclideanSpace.single, PiLp.single_apply]
  have hp0_e0 : p₀ e₀ = 1 := by change e₀ 0 = 1; simpa using he0_apply 0
  have hp0_e1 : p₀ e₁ = 0 := by change e₁ 0 = 0; simpa using he1_apply 0
  have hN_cmd : ContDiff ℝ ∞ N :=
    ((Real.contDiff_cos.comp p₀.contDiff).smul contDiff_const).add
      ((Real.contDiff_sin.comp p₀.contDiff).smul contDiff_const)
  have he00 : ⟪e₀, e₀⟫ = 1 := by rw [EuclideanSpace.inner_single_left, he0_apply 0]; simp
  have he11 : ⟪e₁, e₁⟫ = 1 := by rw [EuclideanSpace.inner_single_left, he1_apply 1]; simp
  have he01 : ⟪e₀, e₁⟫ = 0 := by rw [EuclideanSpace.inner_single_left, he1_apply 0]; simp
  have he10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact he01
  have hN_unit : ∀ x : EuclideanSpace ℝ (Fin 2), ‖N x‖ = 1 := fun x ↦ by
    have hsq : ‖N x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [N, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he11, he01, he10]
      nlinarith [Real.cos_sq_add_sin_sq (x 0)]
    nlinarith [norm_nonneg (N x)]
  let T₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ -Real.sin (x 0) • e₀ + Real.cos (x 0) • e₁
  have hfd_N : ∀ x, HasFDerivAt N (p₀.smulRight (T₀ x)) x := fun x ↦ by
    refine ((((Real.hasDerivAt_cos (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt).smul_const e₀).add
      (((Real.hasDerivAt_sin (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt).smul_const
        e₁)).congr_fderiv ?_
    ext v; simp [T₀, p₀, smul_add, smul_smul, mul_comm]
  have hH_eq : ∀ x, leafMeanCurvature N x = Real.sin (x 0) := fun x ↦ by
    rw [leafMeanCurvature_euclideanSpace (n := 1), divVec_def, (hfd_N x).fderiv, trace_smulRight,
      show p₀ (T₀ x) = -Real.sin (x 0) by simp [T₀, hp0_e0, hp0_e1], neg_neg, Nat.cast_one,
      div_one]
  have hH_ne : leafMeanCurvature N ((Real.pi / 2) • e₀) ≠ 0 := by
    rw [hH_eq, show (((Real.pi / 2) • e₀ : EuclideanSpace ℝ (Fin 2)) 0) = Real.pi / 2 by
      change p₀ ((Real.pi / 2) • e₀) = Real.pi / 2; rw [map_smul, hp0_e0, smul_eq_mul, mul_one],
      Real.sin_pi_div_two]
    exact one_ne_zero
  have hT_ne : normalCurvatureVec N 0 ≠ 0 := by
    rw [normalCurvatureVec_def, (hfd_N 0).fderiv, ContinuousLinearMap.smulRight_apply,
      show p₀ (N 0) = 1 by simp [N, hp0_e0], one_smul, show T₀ 0 = e₁ by simp [T₀]]
    intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [he1_apply 1] at h1; simp at h1
  have hT₀_cmd : ContDiff ℝ ∞ T₀ :=
    (((Real.contDiff_sin.comp p₀.contDiff).neg).smul contDiff_const).add
      ((Real.contDiff_cos.comp p₀.contDiff).smul contDiff_const)
  have hT₀_unit : ∀ x, ‖T₀ x‖ = 1 := fun x ↦ by
    have hsq : ‖T₀ x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [T₀, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he11, he01, he10]
      nlinarith [Real.sin_sq_add_cos_sq (x 0)]
    nlinarith [norm_nonneg (T₀ x)]
  have hNT₀ : ∀ x, ⟪N x, T₀ x⟫ = 0 := fun x ↦ by
    simp only [N, T₀, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he00, he11, he01, he10]; ring
  let D : Π x : EuclideanSpace ℝ (Fin 2),
      Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    fun x ↦ (Submodule.span ℝ {T₀ x} : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).map
      (NormedSpace.fromTangentSpace x).symm.toLinearMap
  have hmemD (x : EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      v ∈ D x ↔ ∃ c : ℝ, c • T₀ x = NormedSpace.fromTangentSpace x v := by
    simp only [D, Submodule.mem_map, Submodule.mem_span_singleton]
    refine ⟨fun ⟨_, ⟨c, rfl⟩, hw⟩ ↦
        ⟨c, by simpa using congrArg (NormedSpace.fromTangentSpace x) hw⟩,
      fun ⟨c, hc⟩ ↦ ⟨c • T₀ x, ⟨c, rfl⟩,
        (NormedSpace.fromTangentSpace x).injective (by simpa using hc)⟩⟩
  have hDN : ∀ x (v : EuclideanSpace ℝ (Fin 2)),
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ∈ D x ↔ ⟪N x, v⟫ = 0 := fun x v ↦ by
    refine (hmemD x (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)).trans ?_
    change (∃ c : ℝ, c • T₀ x = v) ↔ ⟪N x, v⟫ = 0
    refine ⟨fun ⟨c, hc⟩ ↦ by rw [← hc, real_inner_smul_right, hNT₀ x, mul_zero], fun hv ↦ ?_⟩
    refine ⟨⟪T₀ x, v⟫, ?_⟩
    have hNz : Real.cos (x 0) * v 0 + Real.sin (x 0) * v 1 = 0 := by
      rw [← hv]; simp only [N, inner_add_left, real_inner_smul_left]
      rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
    have hTz : ⟪T₀ x, v⟫ = -Real.sin (x 0) * v 0 + Real.cos (x 0) * v 1 := by
      simp only [T₀, inner_add_left, real_inner_smul_left]
      rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · rw [hTz]; simp [T₀, e₀, e₁, EuclideanSpace.single]
      linear_combination v 0 * Real.cos_sq_add_sin_sq (x 0) - Real.cos (x 0) * hNz
    · rw [hTz]; simp [T₀, e₀, e₁, EuclideanSpace.single]
      linear_combination v 1 * Real.cos_sq_add_sin_sq (x 0) - Real.sin (x 0) * hNz
  have hD_smooth : TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 D :=
    TauCeti.IsDistributionFrameOn.isContMDiffDistribution (D := D)
      (X := fun (_ : Fin 1) x ↦ (NormedSpace.fromTangentSpace x).symm (T₀ x))
      { contMDiffOn := fun _ ↦ (contMDiff_vectorSpace_iff_contDiff.2 hT₀_cmd).contMDiffOn
        linearIndependent := fun {x} _ ↦ linearIndependent_unique_iff.2 fun h0 ↦ by
          have h0' : T₀ x = 0 := by simpa using congrArg (NormedSpace.fromTangentSpace x) h0
          have := hT₀_unit x; rw [h0', norm_zero] at this; norm_num at this
        span_eq := fun {x} _ ↦ by
          rw [Set.range_const, ← Set.image_singleton]
          exact (Submodule.map_span (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap
            {T₀ x}).symm }
  let F : TauCeti.Foliation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2)) 1 :=
    { one_le := by simp, distribution := D
      isContMDiffDistribution := hD_smooth
      isInvolutiveDistribution := isInvolutiveDistribution_span_unit hT₀_cmd hT₀_unit }
  have hnot_cmc : ¬ IsCMCFoliation F N := fun hcmc ↦ by
    let x₁ : EuclideanSpace ℝ (Fin 2) := (Real.pi / 4) • e₀
    have hzero := (isLeafConstant_iff_forall_fderiv_eq_zero
      (contDiff_leafMeanCurvature (r := 1) (hN_cmd.of_le (by simp)))).1 hcmc x₁ (T₀ x₁)
      ((hDN x₁ (T₀ x₁)).2 (hNT₀ x₁))
    have hH_fd : HasFDerivAt (leafMeanCurvature N) (Real.cos (x₁ 0) • p₀) x₁ := by
      rw [show leafMeanCurvature N = fun y ↦ Real.sin (p₀ y) from funext hH_eq]
      exact (Real.hasDerivAt_sin (p₀ x₁)).comp_hasFDerivAt x₁ p₀.hasFDerivAt
    have hx₁ : x₁ 0 = Real.pi / 4 := by
      change p₀ ((Real.pi / 4) • e₀) = Real.pi / 4; rw [map_smul, hp0_e0, smul_eq_mul, mul_one]
    rw [hH_fd.fderiv, smul_apply, smul_eq_mul,
      show p₀ (T₀ x₁) = -Real.sin (Real.pi / 4) by simp [T₀, hp0_e0, hp0_e1, hx₁],
      hx₁, Real.cos_pi_div_four, Real.sin_pi_div_four] at hzero
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hN_cmd, hN_unit, hH_eq, hH_ne, hT_ne, F, hDN, hnot_cmc⟩

end Witnesses
end TauCeti.Manifold
end
