/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.Riemannian.ProductCurvature
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Scaling

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature and First Laplace–Beltrami Eigenfunctions of Complex Projective Space

Constant holomorphic sectional curvature $H \equiv 2$, Kähler–Einstein Ricci and scalar
curvature, and explicit first Laplace–Beltrami eigenfunctions on complex projective space
`ℙ ℂ (Fin (d + 1) → ℂ)` equipped with the global Fubini–Study Kähler metric from
`PaperLib.Geometry.Complex.ProjectiveSpace`:

1. **Constant holomorphic sectional curvature and Kähler–Einstein identities**
   (`\label{thm:cpn-curvature}`):
   `TauCeti.inner_curvatureTensor_fubiniStudy_J`, `TauCeti.sectionalCurvature_fubiniStudy_J`,
   `TauCeti.sectionalCurvature_rescale_fubiniStudy_J`, `TauCeti.ricciTensor_fubiniStudy`,
   `TauCeti.scalarCurvature_fubiniStudy`.
2. **Hermitian Rayleigh quotients and first Laplace–Beltrami eigenfunctions**
   (`\label{prop:cpn-eigenfunction}`):
   `TauCeti.hermitianRayleighQuotient`, `TauCeti.contMDiff_hermitianRayleighQuotient`,
   `TauCeti.laplaceBeltrami_hermitianRayleighQuotient`,
   `TauCeti.integral_hermitianRayleighQuotient_eq_zero`,
   `TauCeti.fubiniStudyEigenfunction`, `TauCeti.contMDiff_fubiniStudyEigenfunction`,
   `TauCeti.fubiniStudyEigenfunction_ne_zero`,
   `TauCeti.laplaceBeltrami_fubiniStudyEigenfunction`,
   `TauCeti.integral_fubiniStudyEigenfunction_eq_zero`, and concrete witnesses at `d = 1, 2`.

## Main declarations

- `TauCeti.inner_curvatureTensor_fubiniStudy_J`:
  `⟪R(v, J v)(J v), v⟫_ℝ = 2 * ‖v‖ ^ 4` on `ℙ ℂ (Fin (d + 1) → ℂ)`.
- `TauCeti.sectionalCurvature_fubiniStudy_J`: constant holomorphic sectional curvature `2` on
  `ℙ ℂ (Fin (d + 1) → ℂ)` for `v ≠ 0`.
- `TauCeti.sectionalCurvature_rescale_fubiniStudy_J`: rescaling by `c > 0` gives holomorphic
  sectional curvature `2 / c`.
- `TauCeti.ricciTensor_fubiniStudy`: Kähler–Einstein identity
  `Ric(u, v) = (d + 1) * ⟪u, v⟫_ℝ`.
- `TauCeti.scalarCurvature_fubiniStudy`: constant scalar curvature `2 * d * (d + 1)`.
- `TauCeti.hermitianRayleighQuotient`, `TauCeti.laplaceBeltrami_hermitianRayleighQuotient`,
  `TauCeti.integral_hermitianRayleighQuotient_eq_zero`: smooth Rayleigh quotient functions
  `f_A([Z]) = Re tr(A Π([Z]))` satisfying `Δ f_A = -2(d + 1) f_A + 2 ∑ j, Re(A j j)`.
- `TauCeti.fubiniStudyEigenfunction`, `TauCeti.fubiniStudyEigenfunction_ne_zero`,
  `TauCeti.laplaceBeltrami_fubiniStudyEigenfunction`,
  `TauCeti.integral_fubiniStudyEigenfunction_eq_zero`: canonical nonzero smooth mean-zero first
  eigenfunction solving `Δ f = -2(d + 1) f` for every `d ≥ 1`.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Finset Function MeasureTheory Module
open Projectivization Set Topology VectorField
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups TauCeti.ComplexManifold

namespace TauCeti
open SmoothAlmostComplexStructure

/-- `C^2` smoothness of the Fubini–Study Riemannian metric bundle on
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
instance instIsContMDiffRiemannianBundleTwoProjectivization (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 2 (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- `C^1` smoothness of the Fubini–Study Riemannian metric bundle on
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
instance instIsContMDiffRiemannianBundleOneProjectivization (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 1 (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- Continuity of the Fubini–Study Riemannian metric bundle on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
instance instIsContinuousRiemannianBundleProjectivization (d : ℕ) :
    IsContinuousRiemannianBundle (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Fin d → ℂ)) (n := (∞ : ℕ∞ω)) (F := Fin d → ℂ)
    (V := fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-! ### Part 1: Hermitian Rayleigh Quotients -/

/-- The **Hermitian Rayleigh quotient function** `f_A([Z]) = Re tr(A * hermitianProjector [Z])`
on `ℙ ℂ (Fin (d + 1) → ℂ)` associated with a `(d + 1) × (d + 1)` complex matrix `A`. -/
@[expose] def hermitianRayleighQuotient {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) : ℝ :=
  (A * Projectivization.hermitianProjector x).trace.re

/-- Definitional unfolding of `TauCeti.hermitianRayleighQuotient`. -/
theorem hermitianRayleighQuotient_def {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    hermitianRayleighQuotient A x = (A * Projectivization.hermitianProjector x).trace.re := rfl

/-- Evaluation of `hermitianRayleighQuotient A` on homogeneous coordinates `[v]`. -/
@[simp, grind =]
theorem hermitianRayleighQuotient_mk {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (v : Fin (d + 1) → ℂ) (hv : v ≠ 0) :
    hermitianRayleighQuotient A (Projectivization.mk ℂ v hv) =
      (A * rankOneHermitianProjector v).trace.re := by
  rw [hermitianRayleighQuotient_def, Projectivization.hermitianProjector_mk]

/-- Evaluation of `hermitianRayleighQuotient A` at `fubiniStudyBasepoint d` equals `(A 0 0).re`. -/
@[simp, grind =]
theorem hermitianRayleighQuotient_basepoint {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    hermitianRayleighQuotient A (fubiniStudyBasepoint d) = (A 0 0).re := by
  rw [fubiniStudyBasepoint_def, hermitianRayleighQuotient_mk]
  have hP : rankOneHermitianProjector (Pi.single (0 : Fin (d + 1)) (1 : ℂ)) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j
    rw [rankOneHermitianProjector_apply, Matrix.of_apply]
    have hdot : star (Pi.single (0 : Fin (d + 1)) (1 : ℂ)) ⬝ᵥ
        Pi.single (0 : Fin (d + 1)) (1 : ℂ) = 1 := by
      rw [dotProduct, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [hdot, div_one]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  rw [hP, Matrix.trace]
  have hdiag (i : Fin (d + 1)) :
      (A * Matrix.of fun a b : Fin (d + 1) ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0).diag i =
        if i = 0 then A 0 0 else 0 := by
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
    · by_cases hi : i = 0 <;> simp [hi]
    · intro k _ hk; simp [hk]
    · simp
  simp_rw [hdiag]; simp

/-- Unitary equivariance `f_A(U • x) = f_{U^* A U}(x)` of `hermitianRayleighQuotient`. -/
theorem hermitianRayleighQuotient_unitaryBiholomorph {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    hermitianRayleighQuotient A (unitaryBiholomorph d U x) =
      hermitianRayleighQuotient
        (star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * A *
          (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) x := by
  rw [hermitianRayleighQuotient_def, hermitianRayleighQuotient_def,
    unitaryBiholomorph_eq_units_smul, Projectivization.hermitianProjector_unitary_smul]
  congr 1
  calc (A * ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          Projectivization.hermitianProjector x *
          star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))).trace
      = ((A * ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          Projectivization.hermitianProjector x)) *
          star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          (A * ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          Projectivization.hermitianProjector x))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * A *
          (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          Projectivization.hermitianProjector x).trace := by
        simp only [Matrix.mul_assoc]

/-- Smoothness (`C^r`) of `hermitianRayleighQuotient A` on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem contMDiff_hermitianRayleighQuotient {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) r (hermitianRayleighQuotient A) := by
  let L : (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] ℝ :=
    ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
      Complex.reCLM.comp
        ((((A i k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (k, i))))
  have heq : hermitianRayleighQuotient A = L ∘ projectorFlat d := by
    funext x
    simp only [L, Function.comp_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, coe_restrictScalars', smul_apply, id_apply, proj_apply,
      projectorFlat_def, smul_eq_mul, hermitianRayleighQuotient_def, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [heq]
  exact L.contDiff.contMDiff.comp (contMDiff_projectorFlat d r)

/-! ### Part 2: Affine Chart Metric, Curvature, and Laplace–Beltrami Operator -/

section AffineChartCalculations

private abbrev instFiniteDimensionalRealFinComplex (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFiniteDimensionalRealFinComplex

private def affineChartZeroMap (d : ℕ) : (Fin d → ℂ) → ℙ ℂ (Fin (d + 1) → ℂ) :=
  (affineChart (K := ℂ) (0 : Fin (d + 1))).symm

private theorem isLocalDiffeomorph_affineChartZeroMap (d : ℕ) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (affineChartZeroMap d) :=
  isLocalDiffeomorph_affineChart_symm (d := d) 0

private def affineFSKahlerForm (d : ℕ) : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
  SmoothForm.mpullback (affineChartZeroMap d)
    ((isLocalDiffeomorph_affineChartZeroMap d).restrictScalars ℝ).contMDiff
    (fubiniStudyKahlerForm d)

private theorem isKahler_affineFSKahlerForm (d : ℕ) :
    (affineFSKahlerForm d).IsKahlerForm (Fin d → ℂ) :=
  (isKahler_fubiniStudyKahlerForm d).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_affineChartZeroMap d)

private def affineFSMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  (isKahler_affineFSKahlerForm d).toContMDiffRiemannianMetric

private abbrev instRiemannianBundleAffineFS (d : ℕ) :
    RiemannianBundle (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  ⟨(affineFSMetric d).toRiemannianMetric⟩

attribute [local instance 2000] instRiemannianBundleAffineFS

private theorem instIsContMDiffRiemannianBundleAffineFS (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  Bundle.instIsContMDiffRiemannianBundle (affineFSMetric d)

private theorem instIsContMDiffRiemannianBundleAffineFS_two (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 2 (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  let _ := instIsContMDiffRiemannianBundleAffineFS d
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

private theorem instIsContMDiffRiemannianBundleAffineFS_one (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) 1 (Fin d → ℂ)
      (fun z : Fin d → ℂ ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
  let _ := instIsContMDiffRiemannianBundleAffineFS d
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

attribute [local instance 2000] instIsContMDiffRiemannianBundleAffineFS
  instIsContMDiffRiemannianBundleAffineFS_two instIsContMDiffRiemannianBundleAffineFS_one

private theorem isLocalRiemannianIsometry_affineChartZeroMap (d : ℕ) :
    IsLocalRiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (affineChartZeroMap d) := by
  have hf := isLocalDiffeomorph_affineChartZeroMap d
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (affineChartZeroMap d) := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  exact
    { contMDiff := hfR.contMDiff
      isInvertible_mfderiv := fun z ↦ hfR.isInvertible_mfderiv (by simp) z
      inner_mfderiv := fun z u v ↦ by
        rw [fubiniStudy_inner_eq_eval₂_J]
        change _ = (affineFSMetric d).inner z u v
        rw [affineFSMetric, SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          affineFSKahlerForm, SmoothForm.eval₂_mpullback,
          (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute] }

private theorem affineFS_inner_eq {d : ℕ} (z : Fin d → ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    inner ℝ u v =
      fsMetric z (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z u)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z v) := by
  change (affineFSMetric d).inner z u v = _
  rw [affineFSMetric, SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
    affineFSKahlerForm]
  have heval := mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂ z u
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v)
  have hJ : NormedSpace.fromTangentSpace z (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
    ofComplexManifold_apply (E := Fin d → ℂ) z v
  change (SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
      (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d)).eval₂ z u
      (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z v) = _
  rw [heval, hJ, fsHerm_smul_right, Complex.conj_I, fsMetric_def]
  simp only [NormedSpace.fromTangentSpace, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im]
  ring

private def fsReProj {d : ℕ} (j : Fin d) : (Fin d → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)

private def fsImProj {d : ℕ} (j : Fin d) : (Fin d → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)

private def fsEuclidForm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((fsReProj j).smulRight (fsReProj j) + (fsImProj j).smulRight (fsImProj j))

private def fsProjReL {d : ℕ} (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((z j).re • fsReProj j + (z j).im • fsImProj j)

private def fsProjImL {d : ℕ} (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d, ((z j).re • fsImProj j - (z j).im • fsReProj j)

private def fsBilinForm (d : ℕ) (z : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (2 * (fsR2 z)⁻¹) • fsEuclidForm d -
    (2 * ((fsR2 z) ^ 2)⁻¹) •
      ((fsProjReL z).smulRight (fsProjReL z) + (fsProjImL z).smulRight (fsProjImL z))

private theorem fsBilinForm_apply {d : ℕ} (z u v : Fin d → ℂ) :
    fsBilinForm d z u v = fsMetric z u v := by
  have heuc : fsEuclidForm d u v = (fsHinner u v).re := by
    simp only [fsEuclidForm, fsReProj, fsImProj, fsHinner_def, sum_apply, add_apply,
      smul_apply, smulRight_apply, ContinuousLinearMap.comp_apply, proj_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpre (x : Fin d → ℂ) : fsProjReL z x = (fsHinner x z).re := by
    simp only [fsProjReL, fsReProj, fsImProj, fsHinner_def, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpim (x : Fin d → ℂ) : fsProjImL z x = (fsHinner x z).im := by
    simp only [fsProjImL, fsReProj, fsImProj, fsHinner_def, sum_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [fsBilinForm, sub_apply, smul_apply, add_apply, smulRight_apply, heuc, hpre, hpim,
    smul_eq_mul, fsMetric_def, fsHerm_def]
  rw [show fsHinner z v = conj (fsHinner v z) from (conj_fsHinner v z).symm,
    div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem fsR2_eq_sum_proj (d : ℕ) :
    fsR2 (d := d) = fun z : Fin d → ℂ ↦
      1 + ∑ j : Fin d, (fsReProj j z * fsReProj j z + fsImProj j z * fsImProj j z) := by
  funext z; rw [fsR2_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl

private theorem contDiff_fsR2 (d : ℕ) : ContDiff ℝ ∞ (fsR2 (d := d)) := by
  rw [fsR2_eq_sum_proj]
  exact contDiff_const.add (ContDiff.sum fun j _ ↦
    ((fsReProj j).contDiff.mul (fsReProj j).contDiff).add
      ((fsImProj j).contDiff.mul (fsImProj j).contDiff))

private theorem contDiff_fsBilinForm (d : ℕ) : ContDiff ℝ ∞ (fsBilinForm d) := by
  have hre : ContDiff ℝ ∞ (fsProjReL (d := d)) :=
    ContDiff.sum fun j _ ↦
      ((fsReProj j).contDiff.smul_const (fsReProj j)).add
        ((fsImProj j).contDiff.smul_const (fsImProj j))
  have him : ContDiff ℝ ∞ (fsProjImL (d := d)) :=
    ContDiff.sum fun j _ ↦
      ((fsReProj j).contDiff.smul_const (fsImProj j)).sub
        ((fsImProj j).contDiff.smul_const (fsReProj j))
  have hr1 : ContDiff ℝ ∞ fun z : Fin d → ℂ ↦ 2 * (fsR2 z)⁻¹ :=
    contDiff_const.mul ((contDiff_fsR2 d).inv fsR2_ne_zero)
  have hr2 : ContDiff ℝ ∞ fun z : Fin d → ℂ ↦ 2 * ((fsR2 z) ^ 2)⁻¹ :=
    contDiff_const.mul (((contDiff_fsR2 d).pow 2).inv fun z ↦ pow_ne_zero 2 (fsR2_ne_zero z))
  exact (hr1.smul_const (fsEuclidForm d)).sub
    (hr2.smul ((hre.smulRight hre).add (him.smulRight him)))

private def fsChristoffel {d : ℕ} (z u v : Fin d → ℂ) : Fin d → ℂ :=
  -((fsR2 z : ℂ)⁻¹) • (fsHinner u z • v + fsHinner v z • u)

private theorem fsChristoffel_symm {d : ℕ} (z u v : Fin d → ℂ) :
    fsChristoffel z u v = fsChristoffel z v u := by simp only [fsChristoffel, add_comm]

private theorem fsChristoffel_zero {d : ℕ} (u v : Fin d → ℂ) :
    fsChristoffel 0 u v = 0 := by simp [fsChristoffel]

private theorem hasFDerivAt_fsHinner_left {d : ℕ} (v z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner q v)
      (∑ j : Fin d, ((conj (v j) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) z := by
  have heq : (fun q : Fin d → ℂ ↦ fsHinner q v) = fun q ↦ ∑ j : Fin d, q j * conj (v j) :=
    funext fun q ↦ fsHinner_def q v
  rw [heq]
  exact HasFDerivAt.fun_sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.mul_const
      (conj (v j))).congr_fderiv (by ext y; simp [smul_eq_mul, mul_comm])

private theorem hasFDerivAt_fsHinner_right {d : ℕ} (u z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner u q)
      (∑ j : Fin d, ((u j • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j))) z := by
  have heq : (fun q : Fin d → ℂ ↦ fsHinner u q) = fun q ↦ ∑ j : Fin d, u j * conj (q j) :=
    funext fun q ↦ fsHinner_def u q
  rw [heq]
  exact HasFDerivAt.fun_sum fun j _ ↦
    (((Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)).hasFDerivAt).const_mul
      (u j)).congr_fderiv (by ext y; simp [smul_eq_mul])

private theorem fderiv_fsHinner_left_apply {d : ℕ} (v z w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner q v) z w = fsHinner w v := by
  rw [(hasFDerivAt_fsHinner_left v z).fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, coe_restrictScalars', smul_apply, id_apply,
    proj_apply, smul_eq_mul, fsHinner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem fderiv_fsHinner_right_apply {d : ℕ} (u z w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner u q) z w = fsHinner u w := by
  rw [(hasFDerivAt_fsHinner_right u z).fderiv]
  simp [fsHinner_def, smul_eq_mul]

private theorem hasFDerivAt_fsR2_complex {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ))
      (∑ j : Fin d,
        (z j • (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
          conj (z j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) z := by
  have hterm (j : Fin d) :
      HasFDerivAt (fun q : Fin d → ℂ ↦ q j * conj (q j))
        (z j • (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
          conj (z j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
    have pj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt (x := z)
    exact pj.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z pj)
  exact ((hasFDerivAt_const (1 : ℂ) z).add (HasFDerivAt.fun_sum fun j _ ↦ hterm j))
    |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp [fsR2_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    |>.congr_fderiv (zero_add _)

private theorem fderiv_fsR2_complex_apply {d : ℕ} (z w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z w = fsHinner w z + fsHinner z w := by
  rw [(hasFDerivAt_fsR2_complex z).fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, fsHinner_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem hasFDerivAt_fsR2_inv_complex {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹)
      ((-(fsR2 z : ℂ) ^ 2)⁻¹ •
        fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z) z := by
  have hne : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have hinv : HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((fsR2 z : ℂ) ^ 2)⁻¹) (fsR2 z : ℂ) := by
    simpa [neg_div, one_div] using hasDerivAt_inv hne
  have hcomp := (hinv.hasFDerivAt.restrictScalars ℝ).comp z
    ((hasFDerivAt_fsR2_complex z).congr_fderiv (hasFDerivAt_fsR2_complex z).fderiv.symm)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, coe_restrictScalars', toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem fderiv_fsR2_inv_complex_apply {d : ℕ} (z w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) z w =
      -((fsR2 z : ℂ) ^ 2)⁻¹ * (fsHinner w z + fsHinner z w) := by
  rw [(hasFDerivAt_fsR2_inv_complex z).fderiv]
  simp only [smul_apply, fderiv_fsR2_complex_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_fsR2_sq_inv_complex {d : ℕ} (z : Fin d → ℂ) :
    HasFDerivAt (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹)
      ((-2 * ((fsR2 z : ℂ) ^ 3)⁻¹) •
        fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z) z := by
  have hr : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have h1 := hasFDerivAt_fsR2_inv_complex z
  have hfun : (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹) =
      (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) * fun q ↦ (fsR2 q : ℂ)⁻¹ := by
    funext q; simp only [Pi.mul_apply, sq, mul_inv]
  rw [hfun]
  refine (h1.mul h1).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hr]; ring

private theorem fderiv_fsHerm_apply {d : ℕ} (z u v w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ fsHerm q u v) z w =
      fsHerm z (fsChristoffel z w u) v + fsHerm z u (fsChristoffel z w v) := by
  have hr : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  have h1 := (hasFDerivAt_fsR2_inv_complex z).differentiableAt.hasFDerivAt
  have h2 := (hasFDerivAt_fsR2_sq_inv_complex z).differentiableAt.hasFDerivAt
  have h3 := (hasFDerivAt_fsHinner_right u z).differentiableAt.hasFDerivAt
  have h4 := (hasFDerivAt_fsHinner_left v z).differentiableAt.hasFDerivAt
  have hr2_inv : fderiv ℝ (fun q : Fin d → ℂ ↦ ((fsR2 q : ℂ) ^ 2)⁻¹) z w =
      -2 * ((fsR2 z : ℂ) ^ 3)⁻¹ * (fsHinner w z + fsHinner z w) := by
    rw [(hasFDerivAt_fsR2_sq_inv_complex z).fderiv]
    simp only [smul_apply, fderiv_fsR2_complex_apply, smul_eq_mul]
  have hA : HasFDerivAt (fun q : Fin d → ℂ ↦ (2 * fsHinner u v) * (fsR2 q : ℂ)⁻¹)
      ((2 * fsHinner u v) • fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) z) z :=
    (h1.const_mul (2 * fsHinner u v)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul])
  have hB : HasFDerivAt
      (fun q : Fin d → ℂ ↦
        (((2 : ℂ) * ((fsR2 q : ℂ) ^ 2)⁻¹) * fsHinner u q) * fsHinner q v) _ z :=
    ((h2.const_mul (2 : ℂ)).mul h3).mul h4
  have hsub : HasFDerivAt (fun q : Fin d → ℂ ↦ fsHerm q u v) _ z :=
    (hA.sub hB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      simp only [Pi.sub_apply, fsHerm_def, div_eq_mul_inv]; ring)
  rw [hsub.fderiv, fsChristoffel, fsChristoffel, fsHerm_smul_left, fsHerm_add_left,
    fsHerm_smul_left, fsHerm_smul_left, fsHerm_smul_right, fsHerm_add_right, fsHerm_smul_right,
    fsHerm_smul_right]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
    fderiv_fsR2_inv_complex_apply, hr2_inv, fderiv_fsHinner_right_apply,
    fderiv_fsHinner_left_apply, map_neg, map_inv₀, Complex.conj_ofReal, conj_fsHinner, fsHerm_def]
  field_simp [hr]; ring

private theorem fderiv_fsBilinForm_apply {d : ℕ} (z w u v : Fin d → ℂ) :
    fderiv ℝ (fsBilinForm d) z w u v =
      fsMetric z (fsChristoffel z w u) v + fsMetric z u (fsChristoffel z w v) := by
  have hdiff : DifferentiableAt ℝ (fun q : Fin d → ℂ ↦ fsHerm q u v) z := by
    have hfun : (fun q : Fin d → ℂ ↦ fsHerm q u v) =
        fun q ↦ (2 * fsHinner u v) * (fsR2 q : ℂ)⁻¹ -
          ((2 : ℂ) * ((fsR2 q : ℂ) ^ 2)⁻¹ * fsHinner u q) * fsHinner q v := by
      funext q; simp only [fsHerm_def, div_eq_mul_inv]; ring
    rw [hfun]
    exact ((hasFDerivAt_fsR2_inv_complex z).differentiableAt.const_mul _).sub
      ((((hasFDerivAt_fsR2_sq_inv_complex z).differentiableAt.const_mul _).mul
        (hasFDerivAt_fsHinner_right u z).differentiableAt).mul
        (hasFDerivAt_fsHinner_left v z).differentiableAt)
  have h1 : fderiv ℝ (fsBilinForm d) z w u v = fderiv ℝ (fun q ↦ fsBilinForm d q u v) z w :=
    (TauCeti.fderiv_clm_apply_const_apply₂
      ((contDiff_fsBilinForm d).differentiable (by simp) z) u v w).symm
  have h2 : (fun q : Fin d → ℂ ↦ fsBilinForm d q u v) =
      Complex.reCLM ∘ fun q : Fin d → ℂ ↦ fsHerm q u v :=
    funext fun q ↦ fsBilinForm_apply q u v
  rw [h1, h2, fderiv_comp z Complex.reCLM.differentiableAt hdiff, Complex.reCLM.fderiv,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, fderiv_fsHerm_apply, Complex.add_re,
    fsMetric_def, fsMetric_def]

private theorem leviCivitaConnection_affineFS_eq_fderiv_add {d : ℕ} (z : Fin d → ℂ)
    (V : Π q : Fin d → ℂ, TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (hV : DifferentiableAt ℝ
      (fun q : Fin d → ℂ ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q (V q)) z)
    (u : Fin d → ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z
        (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) V z
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z).symm u)) =
      fderiv ℝ
          (fun q : Fin d → ℂ ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q (V q)) z u +
        fsChristoffel z u (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z (V z)) := by
  have hg (y : Fin d → ℂ) (a b : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) : inner ℝ a b =
      fsBilinForm d y (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y a)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y b) :=
    (affineFS_inner_eq y a b).trans (fsBilinForm_apply _ _ _).symm
  refine TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := Fin d → ℂ) (g := fsBilinForm d) (x := z) (V := V) hg hV u _ fun w ↦ ?_
  let v : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z (V z)
  change 2 * fsBilinForm d z (fsChristoffel z u v) w =
    fderiv ℝ (fsBilinForm d) z u v w + fderiv ℝ (fsBilinForm d) z v w u -
      fderiv ℝ (fsBilinForm d) z w u v
  rw [fsBilinForm_apply, fderiv_fsBilinForm_apply, fderiv_fsBilinForm_apply,
    fderiv_fsBilinForm_apply, fsChristoffel_symm z v u, fsChristoffel_symm z u w,
    fsChristoffel_symm z v w, fsMetric_symm z w (fsChristoffel z u v),
    fsMetric_symm z u (fsChristoffel z w v), fsMetric_symm z v (fsChristoffel z w u)]
  ring

private theorem leviCivitaConnection_affineFS_const_apply {d : ℕ} (z u v : Fin d → ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm v) z
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z).symm u)) =
      fsChristoffel z u v := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply, zero_apply, zero_add]
    using leviCivitaConnection_affineFS_eq_fderiv_add z
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm v)
      (differentiableAt_const v) u

private def fsConstVec {d : ℕ} (v : Fin d → ℂ) :
    Π q : Fin d → ℂ, TangentSpace 𝓘(ℝ, Fin d → ℂ) q :=
  fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm v

private theorem contMDiff_fsConstVec {d : ℕ} (v : Fin d → ℂ) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q : Fin d → ℂ ↦
        (⟨q, fsConstVec v q⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := fun _ : Fin d → ℂ ↦ v)).2
    contDiff_const

private theorem fderiv_fsChristoffel_zero {d : ℕ} (u v w : Fin d → ℂ) :
    fderiv ℝ (fun q : Fin d → ℂ ↦ fsChristoffel q v w) 0 u =
      -(fsHinner v u • w + fsHinner w u • v) := by
  have h1 : HasFDerivAt (fun q : Fin d → ℂ ↦ -((fsR2 q : ℂ)⁻¹))
      (-(fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)⁻¹) 0)) 0 :=
    (hasFDerivAt_fsR2_inv_complex 0).differentiableAt.hasFDerivAt.neg
  have h2 : HasFDerivAt (fun q : Fin d → ℂ ↦ fsHinner v q • w + fsHinner w q • v)
      ((fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner v q) 0).smulRight w +
        (fderiv ℝ (fun q : Fin d → ℂ ↦ fsHinner w q) 0).smulRight v) 0 :=
    ((hasFDerivAt_fsHinner_right v 0).differentiableAt.hasFDerivAt.smul_const w).add
      ((hasFDerivAt_fsHinner_right w 0).differentiableAt.hasFDerivAt.smul_const v)
  have hsmul : HasFDerivAt (fun q : Fin d → ℂ ↦ fsChristoffel q v w) _ 0 := h1.smul h2
  rw [hsmul.fderiv]
  simp only [add_apply, _root_.neg_apply, smulRight_apply, fderiv_fsHinner_right_apply,
    fsHinner_zero_right, fsR2_zero, Complex.ofReal_one, inv_one, zero_smul, add_zero, smul_zero,
    neg_smul, one_smul]

private theorem inner_fsJ_left_eq_im {d : ℕ} (z u v : Fin d → ℂ) :
    fsMetric z (Complex.I • u) v = -(fsHerm z u v).im := by
  rw [fsMetric_def, fsHerm_smul_left, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

private theorem complex_smul_eq_real_smul_add {d : ℕ} (c : ℂ) (u : Fin d → ℂ) :
    c • u = c.re • u + c.im • (Complex.I • u) := by
  conv_lhs => rw [(Complex.re_add_im c).symm]
  rw [add_smul, mul_smul]; rfl

private theorem curvatureTensor_affineFS_zero {d : ℕ}
    (u v w : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor 0 u v w =
      ((2 : ℝ)⁻¹ * inner ℝ v w) • u - ((2 : ℝ)⁻¹ * inner ℝ u w) • v +
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ v) w) • J₀ u -
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ u) w) • J₀ v -
        inner ℝ (J₀ u) v • J₀ w := by
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
  let a : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 u
  let b : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 v
  let c : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 w
  have ha : fsConstVec a 0 = u := ContinuousLinearEquiv.symm_apply_apply _ _
  have hb : fsConstVec b 0 = v := ContinuousLinearEquiv.symm_apply_apply _ _
  have hc : fsConstVec c 0 = w := ContinuousLinearEquiv.symm_apply_apply _ _
  have hbr : mlieBracket 𝓘(ℝ, Fin d → ℂ) (fsConstVec a) (fsConstVec b) 0 = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).injective
    rw [map_zero]; exact mlieBracket_const_model_space (F := Fin d → ℂ) a b 0
  have hcov (x y : Fin d → ℂ) :
      (fun q : Fin d → ℂ ↦
        leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
          (fsConstVec y) q (fsConstVec x q)) =
      fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsChristoffel q x y) := by
    funext q; apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact leviCivitaConnection_affineFS_const_apply q x y
  have hdiff (x y : Fin d → ℂ) :
      DifferentiableAt ℝ (fun q : Fin d → ℂ ↦ fsChristoffel q x y) 0 :=
    (hasFDerivAt_fsR2_inv_complex 0).differentiableAt.neg.smul
      (((hasFDerivAt_fsHinner_right x 0).differentiableAt.smul_const y).add
        ((hasFDerivAt_fsHinner_right y 0).differentiableAt.smul_const x))
  apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).injective
  rw [← ha, ← hb, ← hc,
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor_apply 0
      (contMDiff_fsConstVec a) (contMDiff_fsConstVec b) (contMDiff_fsConstVec c),
    CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hcov b c, hcov a c,
    map_sub]
  have h1 := leviCivitaConnection_affineFS_eq_fderiv_add (0 : Fin d → ℂ)
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsChristoffel q b c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hdiff b c) a
  have h2 := leviCivitaConnection_affineFS_eq_fderiv_add (0 : Fin d → ℂ)
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsChristoffel q a c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hdiff a c) b
  simp only [ContinuousLinearEquiv.apply_symm_apply, fsChristoffel_zero, add_zero] at h1 h2
  let va := fsConstVec a 0; let vb := fsConstVec b 0; let vc := fsConstVec c 0
  change tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsChristoffel q b c)) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm a)) -
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm (fsChristoffel q a c)) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm b)) =
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0
      (((2 : ℝ)⁻¹ * inner ℝ vb vc) • va - ((2 : ℝ)⁻¹ * inner ℝ va vc) • vb +
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ vb) vc) • J₀ va -
        ((2 : ℝ)⁻¹ * inner ℝ (J₀ va) vc) • J₀ vb -
        inner ℝ (J₀ va) vb • J₀ vc)
  rw [h1, h2, fderiv_fsChristoffel_zero, fderiv_fsChristoffel_zero]
  have hJ_cast (y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ y) =
        Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 y :=
    ofComplexManifold_apply (E := Fin d → ℂ) 0 y
  simp only [map_sub, map_add, map_smul, hJ_cast, affineFS_inner_eq, va, vb, vc, fsConstVec,
    ContinuousLinearEquiv.apply_symm_apply]
  have hcurv_eq : -((fsHinner b a • c + fsHinner c a • b)) -
      -((fsHinner a b • c + fsHinner c b • a)) =
      ((2 : ℂ)⁻¹ * fsHerm 0 c b) • a - ((2 : ℂ)⁻¹ * fsHerm 0 c a) • b +
        ((2 : ℂ)⁻¹ * (fsHerm 0 a b - fsHerm 0 b a)) • c := by
    simp only [fsHerm_zero]; ext j
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcurv_eq]
  have hrhs (x y : Fin d → ℂ) : ((2 : ℂ)⁻¹ * fsHerm 0 c x) • y =
      ((2 : ℝ)⁻¹ * fsMetric 0 x c) • y +
        ((2 : ℝ)⁻¹ * fsMetric 0 (Complex.I • x) c) • (Complex.I • y) := by
    rw [complex_smul_eq_real_smul_add, inner_fsJ_left_eq_im, fsMetric_def, ← conj_fsHerm 0 c x]
    congr 2 <;> simp
  have hrhs3 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - fsHerm 0 b a)) • c =
      -(fsMetric 0 (Complex.I • a) b • (Complex.I • c)) := by
    rw [complex_smul_eq_real_smul_add, inner_fsJ_left_eq_im, ← conj_fsHerm 0 a b]
    have hre0 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - conj (fsHerm 0 a b))).re = 0 := by simp
    have him0 : ((2 : ℂ)⁻¹ * (fsHerm 0 a b - conj (fsHerm 0 a b))).im = (fsHerm 0 a b).im := by
      simp [Complex.mul_im]; ring
    rw [hre0, zero_smul, zero_add, him0, neg_smul, _root_.neg_neg]
  rw [hrhs b a, hrhs a b, hrhs3]; ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  ring

private theorem finrank_tangentSpace_affineFS {d : ℕ} (z : Fin d → ℂ) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) = 2 * d := by
  change Module.finrank ℝ (Fin d → ℂ) = 2 * d
  rw [← Module.finrank_mul_finrank ℝ ℂ (Fin d → ℂ), Complex.finrank_real_complex,
    Module.finrank_fin_fun]

private theorem inner_ofComplexManifold_zero_skew {d : ℕ}
    (x y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    inner ℝ (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 x) y =
      -inner ℝ x (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 y) := by
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
  rw [affineFS_inner_eq, affineFS_inner_eq]
  have hx : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ x) =
      Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 x :=
    ofComplexManifold_apply (E := Fin d → ℂ) 0 x
  have hy : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ y) =
      Complex.I • tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 y :=
    ofComplexManifold_apply (E := Fin d → ℂ) 0 y
  change fsMetric 0 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ x)) _ =
    -fsMetric 0 _ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0 (J₀ y))
  rw [hx, hy, fsMetric_def, fsMetric_def, fsHerm_smul_left, fsHerm_smul_right, Complex.conj_I]
  simp [Complex.mul_re]

private theorem inner_curvatureTensor_affineFS_zero_J {d : ℕ}
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
    inner ℝ ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor 0
      v (J₀ v) (J₀ v)) v = 2 * ‖v‖ ^ 4 := by
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) (0 : Fin d → ℂ)
  have hJ_skew (x y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
      inner ℝ (J₀ x) y = -inner ℝ x (J₀ y) := inner_ofComplexManifold_zero_skew x y
  have hJ_sq (x : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) : J₀ (J₀ x) = -x :=
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).apply_apply 0 x
  have huv : inner ℝ v (J₀ v) = 0 := by
    have h := hJ_skew v v
    have hcomm : inner ℝ (J₀ v) v = inner ℝ v (J₀ v) := real_inner_comm v (J₀ v)
    linarith
  have hvv : inner ℝ (J₀ v) (J₀ v) = inner ℝ v v := by
    rw [hJ_skew, hJ_sq, inner_neg_right, _root_.neg_neg]
  change inner ℝ
    ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor
      0 v (J₀ v) (J₀ v)) v = 2 * ‖v‖ ^ 4
  rw [curvatureTensor_affineFS_zero v (J₀ v) (J₀ v)]
  change inner ℝ (((2 : ℝ)⁻¹ * inner ℝ (J₀ v) (J₀ v)) • v -
      ((2 : ℝ)⁻¹ * inner ℝ v (J₀ v)) • J₀ v +
      ((2 : ℝ)⁻¹ * inner ℝ (J₀ (J₀ v)) (J₀ v)) • J₀ v -
      ((2 : ℝ)⁻¹ * inner ℝ (J₀ v) (J₀ v)) • J₀ (J₀ v) -
      inner ℝ (J₀ v) (J₀ v) • J₀ (J₀ v)) v = _
  have hJv : inner ℝ (J₀ v) v = 0 := (real_inner_comm v (J₀ v)).trans huv
  rw [hJ_sq v, huv, hvv, inner_neg_left, huv, neg_zero]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_neg_left,
    real_inner_self_eq_norm_sq, hJv]
  ring

private theorem ricciTensor_affineFS_zero {d : ℕ}
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).ricciTensor 0 u v =
      ((d : ℝ) + 1) * inner ℝ u v := by
  let z₀ : Fin d → ℂ := 0
  let J₀ := ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) z₀
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z₀)
  rw [(leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
    (Fin d → ℂ)).ricciTensor_eq_sum_inner z₀ b u v]
  have hJ_skew (x y : TangentSpace 𝓘(ℝ, Fin d → ℂ) z₀) :
      inner ℝ (J₀ x) y = -inner ℝ x (J₀ y) := inner_ofComplexManifold_zero_skew x y
  have hJ_sq (x : TangentSpace 𝓘(ℝ, Fin d → ℂ) z₀) : J₀ (J₀ x) = -x :=
    (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).apply_apply z₀ x
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z₀))) :
      inner ℝ (b i)
        ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).curvatureTensor
          z₀ (b i) u v) =
        (2 : ℝ)⁻¹ * (inner ℝ u v * inner ℝ (b i) (b i)) -
          (2 : ℝ)⁻¹ * (inner ℝ (b i) v * inner ℝ (b i) u) +
          (3 / 2 : ℝ) * (inner ℝ (b i) (J₀ u) * inner ℝ (b i) (J₀ v)) := by
    rw [curvatureTensor_affineFS_zero (b i) u v]
    change inner ℝ (b i) (((2 : ℝ)⁻¹ * inner ℝ u v) • b i -
      ((2 : ℝ)⁻¹ * inner ℝ (b i) v) • u +
      ((2 : ℝ)⁻¹ * inner ℝ (J₀ u) v) • J₀ (b i) -
      ((2 : ℝ)⁻¹ * inner ℝ (J₀ (b i)) v) • J₀ u -
      inner ℝ (J₀ (b i)) u • J₀ v) = _
    have h1 : inner ℝ (b i) (J₀ (b i)) = 0 := by
      have h := hJ_skew (b i) (b i)
      have hcomm : inner ℝ (J₀ (b i)) (b i) = inner ℝ (b i) (J₀ (b i)) :=
        real_inner_comm (b i) (J₀ (b i))
      linarith
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h1, hJ_skew (b i) v,
      hJ_skew (b i) u]
    ring
  simp_rw [hterm]
  have hsum1 : ∑ i, inner ℝ u v * inner ℝ (b i) (b i) =
      (Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z₀) : ℝ) * inner ℝ u v := by
    simp [b.orthonormal.1]
  have hsum2 : ∑ i, inner ℝ (b i) v * inner ℝ (b i) u = inner ℝ u v := by
    simpa [mul_comm, real_inner_comm] using b.sum_inner_mul_inner u v
  have hsum3 : ∑ i, inner ℝ (b i) (J₀ u) * inner ℝ (b i) (J₀ v) = inner ℝ u v := by
    have hJJ : inner ℝ (J₀ u) (J₀ v) = inner ℝ u v := by
      rw [hJ_skew, hJ_sq, inner_neg_right, _root_.neg_neg]
    simpa [mul_comm, real_inner_comm, hJJ] using b.sum_inner_mul_inner (J₀ u) (J₀ v)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2,
    hsum3, finrank_tangentSpace_affineFS, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {u : N → ℝ} {x : M} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (f x)) :
    Manifold.laplaceBeltrami I (u ∘ f) x = Manifold.laplaceBeltrami J u (f x) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [Manifold.laplaceBeltrami_eq_sum_hessian I (u ∘ f) x b,
    Manifold.laplaceBeltrami_eq_sum_hessian J u (f x) (b.map e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, hf.hessian_comp hu]

private theorem hermitianRayleighQuotient_affineChartZero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian) (z : Fin d → ℂ) :
    hermitianRayleighQuotient A (affineChartZeroMap d z) =
      (fsR2 z)⁻¹ * ((A 0 0).re +
        2 * ∑ j : Fin d, (A 0 j.succ * z j).re +
        ∑ j : Fin d, ∑ k : Fin d, (conj (z j) * A j.succ k.succ * z k).re) := by
  change hermitianRayleighQuotient A ((affineChart (K := ℂ) 0).symm z) = _
  rw [affineChart_symm_apply, hermitianRayleighQuotient_mk]
  let Z : Fin (d + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) 0 1 z
  have hZ0 : Z 0 = 1 := Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 1 z
  have hZs (j : Fin d) : Z j.succ = z j := by
    simpa only [Fin.succAbove_zero] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 1 z j
  have hdot : star Z ⬝ᵥ Z = (fsR2 z : ℂ) := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Pi.star_apply, RCLike.star_def, hZ0, hZs, map_one, mul_one, Complex.conj_mul',
      ← Complex.ofReal_pow, fsR2_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  have htr : (A * rankOneHermitianProjector Z).trace =
      ((fsR2 z : ℂ)⁻¹) *
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), conj (Z a) * A a b * Z b := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, rankOneHermitianProjector_apply, hdot,
      div_eq_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [RCLike.star_def]; ring
  change (A * rankOneHermitianProjector Z).trace.re = _
  rw [htr, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  congr 1; rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, hZ0, hZs, map_one, one_mul, mul_one, Complex.add_re,
    Complex.re_sum, Finset.sum_add_distrib]
  have hsymm : ∑ j : Fin d, (conj (z j) * A j.succ 0).re =
      ∑ j : Fin d, (A 0 j.succ * z j).re := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hAj : A j.succ 0 = conj (A 0 j.succ) := by
      have h := congr_fun₂ hA.eq j.succ 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hAj, ← map_mul, Complex.conj_re, mul_comm]
  linarith [hsymm]

private theorem secondFDeriv_hermitianRayleighQuotient_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian) (v : Fin d → ℂ) :
    fderiv ℝ (fderiv ℝ (hermitianRayleighQuotient A ∘ affineChartZeroMap d)) 0 v v =
      2 * (∑ j : Fin d, ∑ k : Fin d, (conj (v j) * A j.succ k.succ * v k).re -
        (A 0 0).re * ∑ j : Fin d, ‖v j‖ ^ 2) := by
  let F : (Fin d → ℂ) → ℝ := hermitianRayleighQuotient A ∘ affineChartZeroMap d
  let L : (Fin d → ℂ) →L[ℝ] ℝ :=
    (2 : ℝ) • ∑ j : Fin d, Complex.reCLM.comp
      ((((A 0 j.succ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)))
  let B_entry (j k : Fin d) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j
    let pk := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) k
    let rj := Complex.reCLM.comp pj; let ij := Complex.imCLM.comp pj
    let rk := Complex.reCLM.comp pk; let ik := Complex.imCLM.comp pk
    let c := A j.succ k.succ
    c.re • (rj.smulRight rk + ij.smulRight ik) + c.im • (ij.smulRight rk - rj.smulRight ik)
  let B_quad : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    ∑ j : Fin d, ∑ k : Fin d, B_entry j k
  have hB_apply (u w : Fin d → ℂ) :
      B_quad u w = ∑ j : Fin d, ∑ k : Fin d, (conj (u j) * A j.succ k.succ * w k).re := by
    simp only [B_quad, B_entry, sum_apply, add_apply, sub_apply, smul_apply, smulRight_apply,
      ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  let N : (Fin d → ℂ) → ℝ := fun z ↦ (A 0 0).re + L z + B_quad z z
  have hF_eq : F = fun z ↦ (fsR2 z)⁻¹ * N z := by
    funext z
    change hermitianRayleighQuotient A (affineChartZeroMap d z) = _
    rw [hermitianRayleighQuotient_affineChartZero hA z]; congr 1
    simp only [N, L, hB_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, coe_restrictScalars', id_apply, proj_apply, smul_eq_mul]
  have hB_bilin (z : Fin d → ℂ) :
      HasFDerivAt (fun w : Fin d → ℂ ↦ B_quad w w) (B_quad z + B_quad.flip z) z := by
    have hb := B_quad.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) z)
      (hasFDerivAt_id (𝕜 := ℝ) z)
    exact hb.congr_fderiv (by ext y; simp)
  have hN_fderiv (z : Fin d → ℂ) :
      HasFDerivAt N (L + (B_quad z + B_quad.flip z)) z :=
    (((hasFDerivAt_const (A 0 0).re z).add L.hasFDerivAt).congr_fderiv (zero_add L)).add
      (hB_bilin z)
  let R_inv : (Fin d → ℂ) → ℝ := fun z ↦ (fsR2 z)⁻¹
  let dR2 : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] ℝ := fun z ↦ (2 : ℝ) • fsProjReL z
  have hdR2_zero : dR2 0 = 0 := by ext y; simp [dR2, fsProjReL]
  have hR2_fderiv (z : Fin d → ℂ) : HasFDerivAt (fsR2 (d := d)) (dR2 z) z := by
    rw [fsR2_eq_sum_proj]
    have hsum := (hasFDerivAt_const (1 : ℝ) z).add
      (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((fsReProj j).hasFDerivAt (x := z)).mul ((fsReProj j).hasFDerivAt (x := z))).add
          (((fsImProj j).hasFDerivAt (x := z)).mul ((fsImProj j).hasFDerivAt (x := z))))
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [dR2, fsProjReL, fsReProj, fsImProj, add_apply, zero_add, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR_inv_fderiv (z : Fin d → ℂ) :
      HasFDerivAt R_inv (-(((fsR2 z) ^ 2)⁻¹) • dR2 z) z := by
    have hi : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(((fsR2 z) ^ 2)⁻¹)) (fsR2 z) := by
      simpa [neg_div, one_div] using hasDerivAt_inv (fsR2_ne_zero z)
    refine (hi.hasFDerivAt.comp z (hR2_fderiv z)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    ring
  have hF_fderiv_eq : fderiv ℝ F =
      (fun z ↦ R_inv z • (L + (B_quad z + B_quad.flip z))) +
        fun z ↦ (N z * -(((fsR2 z) ^ 2)⁻¹)) • dR2 z := by
    funext z; rw [hF_eq]
    refine ((hR_inv_fderiv z).mul (hN_fderiv z)).fderiv.trans (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul]; ring
  change fderiv ℝ (fderiv ℝ F) 0 v v = _; rw [hF_fderiv_eq]
  have hd1 : HasFDerivAt
      (fun z : Fin d → ℂ ↦ R_inv z • (L + (B_quad z + B_quad.flip z)))
      ((-(1 : ℝ) • dR2 0).smulRight (L + (B_quad 0 + B_quad.flip 0)) +
        R_inv 0 • (B_quad + B_quad.flip)) 0 := by
    have hL_part : HasFDerivAt
        (fun z : Fin d → ℂ ↦ L + (B_quad z + B_quad.flip z))
        (B_quad + B_quad.flip) 0 :=
      ((hasFDerivAt_const L 0).add (B_quad.hasFDerivAt.add B_quad.flip.hasFDerivAt)).congr_fderiv
        (zero_add _)
    have hR0 : HasFDerivAt R_inv (-(1 : ℝ) • dR2 0) 0 := by
      simpa [fsR2_zero] using hR_inv_fderiv 0
    exact (hR0.smul hL_part).congr_fderiv (by ext y w; simp [add_comm])
  have hdR2_lin : HasFDerivAt dR2
      ((2 : ℝ) • ∑ j : Fin d,
        ((ContinuousLinearMap.smulRight (fsReProj j) (fsReProj j)) +
          (ContinuousLinearMap.smulRight (fsImProj j) (fsImProj j)))) 0 := by
    have hsum : dR2 = fun z : Fin d → ℂ ↦
        (2 : ℝ) • ∑ j : Fin d,
          (ContinuousLinearMap.smulRight (fsReProj j) (fsReProj j) z +
            ContinuousLinearMap.smulRight (fsImProj j) (fsImProj j) z) := by
      funext z; ext y
      simp only [dR2, fsProjReL, sum_apply, add_apply, smul_apply, smulRight_apply]; rfl
    rw [hsum]
    exact (HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.smulRight (fsReProj j) (fsReProj j)).hasFDerivAt.add
        (ContinuousLinearMap.smulRight (fsImProj j) (fsImProj j)).hasFDerivAt).const_smul (2 : ℝ)
  have hd2 : HasFDerivAt
      (fun z : Fin d → ℂ ↦ (N z * -(((fsR2 z) ^ 2)⁻¹)) • dR2 z)
      ((fderiv ℝ (fun z : Fin d → ℂ ↦ N z * -(((fsR2 z) ^ 2)⁻¹)) 0).smulRight (dR2 0) +
        (N 0 * -(((fsR2 (0 : Fin d → ℂ)) ^ 2)⁻¹)) •
          ((2 : ℝ) • ∑ j : Fin d,
            (ContinuousLinearMap.smulRight (fsReProj j) (fsReProj j) +
              ContinuousLinearMap.smulRight (fsImProj j) (fsImProj j)))) 0 := by
    have hsc : DifferentiableAt ℝ (fun z : Fin d → ℂ ↦ N z * -(((fsR2 z) ^ 2)⁻¹)) 0 := by
      have hsq : DifferentiableAt ℝ (fun z : Fin d → ℂ ↦ -(((fsR2 z) ^ 2)⁻¹)) 0 :=
        ((((contDiff_fsR2 d).differentiable (by simp) 0).pow 2).inv (by simp)).neg
      exact (hN_fderiv 0).differentiableAt.mul hsq
    exact (hsc.hasFDerivAt.smul hdR2_lin).congr_fderiv (by ext y w; simp [add_comm])
  rw [(hd1.add hd2).fderiv]
  have hR_inv0 : R_inv 0 = 1 := by simp [R_inv]
  have hN0 : N 0 = (A 0 0).re := by simp [N]
  have hv_norm : ∑ j : Fin d, (fsReProj j v * fsReProj j v + fsImProj j v * fsImProj j v) =
      ∑ j : Fin d, ‖v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  simp only [add_apply, _root_.neg_apply, smul_apply, smulRight_apply, flip_apply, sum_apply,
    hdR2_zero, neg_smul, smul_zero, zero_apply, zero_add, hR_inv0, one_smul, hN0, fsR2_zero,
    one_pow, inv_one, mul_neg, mul_one, hB_apply, smul_eq_mul, hv_norm]
  ring

private theorem laplaceBeltrami_affineFS_hermitianRayleighQuotient_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian) :
    Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℂ)
      (hermitianRayleighQuotient A ∘ affineChartZeroMap d) (0 : Fin d → ℂ) =
      -2 * ((d : ℝ) + 1) * (A 0 0).re + 2 * ∑ j : Fin (d + 1), (A j j).re := by
  let s : ℝ := ((2 : ℝ)⁻¹).sqrt
  have hs_sq : s * s = (2 : ℝ)⁻¹ := Real.mul_self_sqrt (by norm_num)
  have hs_pow : s ^ 2 = (2 : ℝ)⁻¹ := by rw [sq, hs_sq]
  let vec : Fin d × Fin 2 → Fin d → ℂ := fun p ↦
    if p.2 = 0 then Pi.single p.1 (s : ℂ) else Pi.single p.1 ((s : ℂ) * Complex.I)
  let frame : Fin d × Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ) :=
    fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm (vec p)
  have hvec_inner (p q : Fin d × Fin 2) :
      inner ℝ (frame p) (frame q) = if p = q then 1 else 0 := by
    rw [affineFS_inner_eq, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, fsMetric_zero, fsHinner_def]
    rcases p with ⟨j, a⟩; rcases q with ⟨k, b⟩
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single j]
      · fin_cases a <;> fin_cases b <;> simp [vec, Complex.mul_re, hs_sq]
      · intro m _ hm; fin_cases a <;> fin_cases b <;> simp [vec, hm]
      · simp
    · have hpq : (j, a) ≠ (k, b) := fun h ↦ hjk (Prod.mk.inj h).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      have hsum0 : ∑ m : Fin d, vec (j, a) m * conj (vec (k, b) m) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hmj : m = j
        · subst hmj; fin_cases a <;> fin_cases b <;> simp [vec, hjk]
        · fin_cases a <;> simp [vec, hmj]
      rw [hsum0, Complex.zero_re, mul_zero]
  have horth : Orthonormal ℝ frame := orthonormal_iff_ite.mpr hvec_inner
  have hcard : Fintype.card (Fin d × Fin 2) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_tangentSpace_affineFS,
      mul_comm]
  let b : OrthonormalBasis (Fin d × Fin 2) ℝ
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :=
    (basisOfLinearIndependentOfCardEqFinrank' frame
      horth.linearIndependent hcard).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using horth)
  have hb_apply (p : Fin d × Fin 2) : b p = frame p := by simp [b]
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, Fin d → ℂ) _ 0 b]
  let F : (Fin d → ℂ) → ℝ := hermitianRayleighQuotient A ∘ affineChartZeroMap d
  have hF_smooth : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp ((contMDiff_hermitianRayleighQuotient A ∞).comp
      ((isLocalDiffeomorph_affineChartZeroMap d).restrictScalars ℝ).contMDiff)
  have hhess (w : Fin d → ℂ) :
      Manifold.hessian 𝓘(ℝ, Fin d → ℂ) F 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm w)
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) 0).symm w) =
        fderiv ℝ (fderiv ℝ F) 0 w w := by
    have hg (y : Fin d → ℂ) (x₁ x₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
        inner ℝ x₁ x₂ =
          fsBilinForm d y (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y x₁)
            (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) y x₂) :=
      (affineFS_inner_eq y x₁ x₂).trans (fsBilinForm_apply _ _ _).symm
    have hlin := Manifold.hessian_model_space_eq_fderiv_sub_christoffelSecondKind
      (F := Fin d → ℂ) (g := fsBilinForm d) (x := 0) hg
      (hF_smooth.contDiffAt.of_le (by simp)) w w
    have hchr0 : Manifold.christoffelSecondKind (fsBilinForm d) 0 w w = 0 := by
      let Cw : Π q : Fin d → ℂ, TangentSpace 𝓘(ℝ, Fin d → ℂ) q :=
        fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) q).symm w
      have h1 := Manifold.leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind
        (F := Fin d → ℂ) (g := fsBilinForm d) (x := 0) (V := Cw)
        hg (differentiableAt_const w) w
      have h2 := leviCivitaConnection_affineFS_const_apply 0 w w
      have h0 : fderiv ℝ Cw 0 = 0 := fderiv_const_apply (x := (0 : Fin d → ℂ)) w
      rw [h0, zero_apply, zero_add, ContinuousLinearEquiv.apply_symm_apply] at h1
      simp only [fsChristoffel_zero] at h2
      exact h1.symm.trans h2
    rw [hchr0, map_zero, sub_zero] at hlin
    exact hlin
  have hterm (p : Fin d × Fin 2) :
      Manifold.hessian 𝓘(ℝ, Fin d → ℂ) F 0 (b p) (b p) =
        (A p.1.succ p.1.succ).re - (A 0 0).re := by
    rw [hb_apply, hhess (vec p), secondFDeriv_hermitianRayleighQuotient_zero hA (vec p)]
    rcases p with ⟨j, a⟩
    have hquad : ∑ l : Fin d, ∑ k : Fin d,
        (conj (vec (j, a) l) * A l.succ k.succ * vec (j, a) k).re =
        (2 : ℝ)⁻¹ * (A j.succ j.succ).re := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · suffices s * (A j.succ j.succ).re * s = (2 : ℝ)⁻¹ * (A j.succ j.succ).re by
            fin_cases a
            · simpa [vec, Complex.mul_re] using this
            · simpa [vec, Complex.mul_re, Complex.mul_im] using this
          calc s * (A j.succ j.succ).re * s = (s * s) * (A j.succ j.succ).re := by ring
            _ = (2 : ℝ)⁻¹ * (A j.succ j.succ).re := by rw [hs_sq]
        · intro k _ hkj; fin_cases a <;> simp [vec, hkj]
        · simp
      · intro l _ hlj
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        fin_cases a <;> simp [vec, hlj]
      · simp
    have hnsq : ∑ l : Fin d, ‖vec (j, a) l‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single j]
      · fin_cases a <;> simp [vec, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs_pow]
      · intro l _ hlj; fin_cases a <;> simp [vec, hlj]
      · simp
    rw [hquad, hnsq]; ring
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Fintype.sum_prod_type]
  have hpair (j : Fin d) :
      ∑ _ : Fin 2, ((A j.succ j.succ).re - (A 0 0).re) =
        2 * (A j.succ j.succ).re - 2 * (A 0 0).re := by
    rw [Fin.sum_univ_two]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hpair j, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr_split : ∑ j : Fin (d + 1), (A j j).re =
      (A 0 0).re + ∑ j : Fin d, (A j.succ j.succ).re :=
    Fin.sum_univ_succ fun j ↦ (A j j).re
  rw [htr_split]; ring

/-! ### Part 3: Global Curvature Identities on `ℂℙᵈ` -/

/-- **Holomorphic curvature numerator on $\mathbb{C}\mathbb{P}^d$**:
`⟪R(v, J v)(J v), v⟫_ℝ = 2 * ‖v‖ ^ 4` for every `x` and `v ∈ T_x ℂℙᵈ`. -/
theorem inner_curvatureTensor_fubiniStudy_J {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ))
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    let J := ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
    inner ℝ
      ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
        (ℙ ℂ (Fin (d + 1) → ℂ))).curvatureTensor x v (J x v) (J x v)) v =
      2 * ‖v‖ ^ 4 := by
  let J := ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
  obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
  let Φ := unitaryRiemannianIsometry d U
  have hΦ : ⇑Φ = ⇑(unitaryBiholomorph d U) := coe_unitaryRiemannianIsometry d U
  have hJ_U := PaperLib.Diffeomorph.isPseudoholomorphic_ofComplexManifold (unitaryBiholomorph d U)
  let ψ := affineChartZeroMap d
  have hψ_isom := isLocalRiemannianIsometry_affineChartZeroMap d
  have hψ_hol := isLocalDiffeomorph_affineChartZeroMap d
  have hJ_ψ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hψ_hol.contMDiff.mdifferentiable (by simp))
  have hψ0 : ψ 0 = fubiniStudyBasepoint d := affineChart_symm_zero_eq_basepoint d
  have hcomm_ψ := (isPseudoholomorphic_iff.mp hJ_ψ 0).mfderiv_apply_commute
  obtain ⟨v_base, rfl⟩ :=
    (Φ.isLocalRiemannianIsometry.isInvertible_mfderiv (fubiniStudyBasepoint d)).surjective v
  revert v_base; rw [← hψ0]; intro v_base
  obtain ⟨v₀, rfl⟩ := (hψ_isom.isInvertible_mfderiv 0).surjective v_base
  let w := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ 0 v₀
  let u := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) w
  have hJ1 : J (Φ (ψ 0)) u =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ 0
          (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 v₀)) := by
    have hcU : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) (J (ψ 0) w) =
        J (Φ (ψ 0)) u := by
      dsimp only [u]
      rw [hΦ]
      exact (isPseudoholomorphic_iff.mp hJ_U (ψ 0)).mfderiv_apply_commute w
    rw [← hcU, ← hcomm_ψ v₀]
  rw [← congrFun hΦ (ψ 0)]
  change inner ℝ
    ((leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).curvatureTensor
      (Φ (ψ 0)) u (J (Φ (ψ 0)) u) (J (Φ (ψ 0)) u)) u = 2 * ‖u‖ ^ 4
  rw [hJ1, Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv,
    hψ_isom.inner_curvatureTensor_mfderiv, inner_curvatureTensor_affineFS_zero_J]
  have hnorm1 : ‖u‖ ^ 2 = ‖v₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Φ.isLocalRiemannianIsometry.inner_mfderiv,
      hψ_isom.inner_mfderiv, real_inner_self_eq_norm_sq]
  calc (2 : ℝ) * ‖v₀‖ ^ 4
      = 2 * (‖v₀‖ ^ 2) ^ 2 := by ring
    _ = 2 * (‖u‖ ^ 2) ^ 2 := by rw [hnorm1]
    _ = 2 * ‖u‖ ^ 4 := by ring

/-- **Constant holomorphic sectional curvature $H \equiv 2$** on `ℙ ℂ (Fin (d + 1) → ℂ)`:
for every `x` and nonzero tangent vector `v ≠ 0`, `K(v, J v) = 2`. -/
theorem sectionalCurvature_fubiniStudy_J {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ))
    {v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x} (hv : v ≠ 0) :
    let J := ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) x v (J x v) = 2 := by
  let J := ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
  have hHerm := (isKahlerStructure_fubiniStudy d).1
  have horth : inner ℝ v (J x v) = 0 :=
    (real_inner_comm (J x v) v).trans (hHerm.inner_apply_self x v)
  have hnormJ : inner ℝ (J x v) (J x v) = ‖v‖ ^ 2 := by
    rw [hHerm x v v, real_inner_self_eq_norm_sq]
  change (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).sectionalCurvature _ x v (J x v) = 2
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    inner_curvatureTensor_fubiniStudy_J, horth, hnormJ, real_inner_self_eq_norm_sq]
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  field_simp [hv_pos.ne']; ring

/-- **Rescaled holomorphic sectional curvature $H_{c g_{\mathrm{FS}}} \equiv 2 / c$**:
rescaling `fubiniStudyMetric d` by any constant `c > 0` yields constant holomorphic sectional
curvature `2 / c`. -/
theorem sectionalCurvature_rescale_fubiniStudy_J {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x : ℙ ℂ (Fin (d + 1) → ℂ))
    {v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x} (hv : v ≠ 0) :
    let J := ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
    ((fubiniStudyMetric d).rescale
      (fun _ ↦ c) contMDiff_const fun _ ↦ hc).sectionalCurvature x v (J x v) = 2 / c := by
  dsimp only
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_rescale_const (fubiniStudyMetric d) hc,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
      (fubiniStudyMetric d) rfl,
    sectionalCurvature_fubiniStudy_J x hv, div_eq_inv_mul]

/-- **Kähler–Einstein identity on $\mathbb{C}\mathbb{P}^d$**:
`Ric_{g_FS}(u, v) = (d + 1) * ⟪u, v⟫_ℝ` for all `x` and `u, v ∈ T_x ℂℙᵈ`. -/
theorem ricciTensor_fubiniStudy {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).ricciTensor x u v =
      ((d : ℝ) + 1) * inner ℝ u v := by
  obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
  let Φ := unitaryRiemannianIsometry d U
  have hΦ : ⇑Φ = ⇑(unitaryBiholomorph d U) := coe_unitaryRiemannianIsometry d U
  let ψ := affineChartZeroMap d
  have hψ_isom := isLocalRiemannianIsometry_affineChartZeroMap d
  have hψ0 : ψ 0 = fubiniStudyBasepoint d := affineChart_symm_zero_eq_basepoint d
  obtain ⟨u_base, rfl⟩ :=
    (Φ.isLocalRiemannianIsometry.isInvertible_mfderiv (fubiniStudyBasepoint d)).surjective u
  obtain ⟨v_base, rfl⟩ :=
    (Φ.isLocalRiemannianIsometry.isInvertible_mfderiv (fubiniStudyBasepoint d)).surjective v
  revert u_base v_base; rw [← hψ0]; intro u_base v_base
  obtain ⟨u₀, rfl⟩ := (hψ_isom.isInvertible_mfderiv 0).surjective u_base
  obtain ⟨v₀, rfl⟩ := (hψ_isom.isInvertible_mfderiv 0).surjective v_base
  let wu := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ 0 u₀
  let wv := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ 0 v₀
  rw [← congrFun hΦ (ψ 0)]
  change (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).ricciTensor (Φ (ψ 0))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) wu)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) wv) =
    ((d : ℝ) + 1) * inner ℝ
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) wu)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (ψ 0) wv)
  rw [Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv, hψ_isom.ricciTensor_mfderiv,
    Φ.isLocalRiemannianIsometry.inner_mfderiv, hψ_isom.inner_mfderiv,
    ricciTensor_affineFS_zero]

/-- **Constant scalar curvature of $\mathbb{C}\mathbb{P}^d$**:
`Scal_{g_FS}(x) = 2 * d * (d + 1)` at every `x ∈ ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem scalarCurvature_fubiniStudy {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ))).scalarCurvature x =
      2 * (d : ℝ) * ((d : ℝ) + 1) := by
  have hric :
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)
        (ℙ ℂ (Fin (d + 1) → ℂ))).ricciTensor x =
      ((d : ℝ) + 1) • innerₗ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := by
    ext u v; exact ricciTensor_fubiniStudy x u v
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x) = 2 * d := by
    rw [finrank_tangentSpace (I := 𝓘(ℝ, Fin d → ℂ)),
      ← Module.finrank_mul_finrank ℝ ℂ (Fin d → ℂ),
      Complex.finrank_real_complex, Module.finrank_fin_fun]
  rw [CovariantDerivative.scalarCurvature_eq_of_ricciTensor_eq_smul_inner _ x ((d : ℝ) + 1) hric,
    hdim, Nat.cast_mul, Nat.cast_ofNat]

/-- **Laplace–Beltrami formula for Hermitian Rayleigh quotients on $\mathbb{C}\mathbb{P}^d$**:
for every Hermitian matrix `A`,
`Δ_{g_FS} f_A(x) = -2 * (d + 1) * f_A(x) + 2 * ∑ j, (A j j).re`. -/
theorem laplaceBeltrami_hermitianRayleighQuotient {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℂ) (hermitianRayleighQuotient A) x =
      -2 * ((d : ℝ) + 1) * hermitianRayleighQuotient A x +
        2 * ∑ j : Fin (d + 1), (A j j).re := by
  obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
  let Φ := unitaryRiemannianIsometry d U
  have hΦ : ⇑Φ = ⇑(unitaryBiholomorph d U) := coe_unitaryRiemannianIsometry d U
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * A *
      (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    dsimp [B]
    rw [star_mul, star_mul, star_star, hA.isSelfAdjoint.star_eq, Matrix.mul_assoc]
  have hcomp_U : hermitianRayleighQuotient A ∘ Φ = hermitianRayleighQuotient B :=
    funext fun y ↦ by
      rw [Function.comp_apply, congrFun hΦ y]
      exact hermitianRayleighQuotient_unitaryBiholomorph A U y
  have hlap_U := laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    Φ.isLocalRiemannianIsometry (x := fubiniStudyBasepoint d)
    ((contMDiff_hermitianRayleighQuotient A 2).contMDiffAt)
  rw [← congrFun hΦ (fubiniStudyBasepoint d)]
  change Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℂ) (hermitianRayleighQuotient A)
    (Φ (fubiniStudyBasepoint d)) = _
  rw [← hlap_U, hcomp_U]
  have hψ0 : affineChartZeroMap d 0 = fubiniStudyBasepoint d :=
    affineChart_symm_zero_eq_basepoint d
  have hlap_ψ := laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_affineChartZeroMap d) (x := (0 : Fin d → ℂ))
    ((contMDiff_hermitianRayleighQuotient B 2).contMDiffAt)
  rw [← hψ0, ← hlap_ψ, laplaceBeltrami_affineFS_hermitianRayleighQuotient_zero hB, hψ0,
    ← hermitianRayleighQuotient_basepoint B, ← hcomp_U]
  have htr_eq : ∑ j : Fin (d + 1), (B j j).re = ∑ j : Fin (d + 1), (A j j).re := by
    rw [← Complex.re_sum, ← Complex.re_sum]
    change B.trace.re = A.trace.re
    congr 1; dsimp [B]
    rw [Matrix.trace_mul_cycle, Unitary.mul_star_self_of_mem U.2, Matrix.one_mul]
  rw [htr_eq]; rfl

end AffineChartCalculations

/-! ### Part 4: Mean-Zero Property and Explicit First Eigenfunctions -/

section Eigenfunctions

/-- Every Hermitian matrix `A` with real trace `∑ j, (A j j).re = 0` gives a mean-zero
Rayleigh quotient `∫ x, f_A(x) dV_{g_FS} = 0` on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem integral_hermitianRayleighQuotient_eq_zero {d : ℕ}
    [MeasurableSpace (ℙ ℂ (Fin (d + 1) → ℂ))] [BorelSpace (ℙ ℂ (Fin (d + 1) → ℂ))]
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.IsHermitian)
    (htr : ∑ j : Fin (d + 1), (A j j).re = 0) :
    ∫ x, hermitianRayleighQuotient A x
      ∂riemannianVolume 𝓘(ℝ, Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) = 0 := by
  have hzero := Manifold.integral_laplaceBeltrami_eq_zero
    (contMDiff_hermitianRayleighQuotient A 2) (HasCompactSupport.of_compactSpace _)
  have heig (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
      Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℂ) (hermitianRayleighQuotient A) x =
        (-2 * ((d : ℝ) + 1)) * hermitianRayleighQuotient A x := by
    rw [laplaceBeltrami_hermitianRayleighQuotient hA x, htr, mul_zero, add_zero]
  simp_rw [heig] at hzero
  rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left fun h ↦
    by linarith [(by positivity : (0 : ℝ) < (d : ℝ) + 1)]

/-- Canonical diagonal matrix `diag(1, -1, 0, …, 0)` defining the explicit first Fubini–Study
eigenfunction on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
@[expose] def fubiniStudyEigenMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (d + 1) ↦
    if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0

/-- Definitional unfolding of `TauCeti.fubiniStudyEigenMatrix`. -/
theorem fubiniStudyEigenMatrix_def (d : ℕ) :
    fubiniStudyEigenMatrix d =
      Matrix.diagonal fun i : Fin (d + 1) ↦
        if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0 := rfl

theorem isHermitian_fubiniStudyEigenMatrix (d : ℕ) :
    (fubiniStudyEigenMatrix d).IsHermitian := by
  rw [fubiniStudyEigenMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  by_cases h0 : (i : ℕ) = 0
  · simp [h0, IsSelfAdjoint]
  · by_cases h1 : (i : ℕ) = 1 <;> simp [h0, h1, IsSelfAdjoint]

/-- Canonical explicit **first Laplace–Beltrami eigenfunction**
`fubiniStudyEigenfunction d ([Z]) = (|Z₀|² - |Z₁|²) / ‖Z‖²` (for `d ≥ 1`) on
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
@[expose] def fubiniStudyEigenfunction (d : ℕ) (x : ℙ ℂ (Fin (d + 1) → ℂ)) : ℝ :=
  hermitianRayleighQuotient (fubiniStudyEigenMatrix d) x

/-- Definitional unfolding of `TauCeti.fubiniStudyEigenfunction`. -/
theorem fubiniStudyEigenfunction_def (d : ℕ) (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    fubiniStudyEigenfunction d x = hermitianRayleighQuotient (fubiniStudyEigenMatrix d) x := rfl

/-- Function-level unfolding of `TauCeti.fubiniStudyEigenfunction`. -/
theorem fubiniStudyEigenfunction_eq (d : ℕ) :
    fubiniStudyEigenfunction d = hermitianRayleighQuotient (fubiniStudyEigenMatrix d) := rfl

/-- Smoothness (`C^r`) of `fubiniStudyEigenfunction d`. -/
theorem contMDiff_fubiniStudyEigenfunction (d : ℕ) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) r (fubiniStudyEigenfunction d) :=
  contMDiff_hermitianRayleighQuotient (fubiniStudyEigenMatrix d) r

/-- At `fubiniStudyBasepoint d = [1 : 0 : … : 0]`, `fubiniStudyEigenfunction d`
takes value `1`. -/
@[simp, grind =]
theorem fubiniStudyEigenfunction_basepoint (d : ℕ) :
    fubiniStudyEigenfunction d (fubiniStudyBasepoint d) = 1 := by
  rw [fubiniStudyEigenfunction_def, hermitianRayleighQuotient_basepoint,
    fubiniStudyEigenMatrix_def]
  simp

/-- Nonvanishing `fubiniStudyEigenfunction d ≠ 0` on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem fubiniStudyEigenfunction_ne_zero (d : ℕ) :
    fubiniStudyEigenfunction d ≠ 0 := by
  intro h0
  have hb := congrFun h0 (fubiniStudyBasepoint d)
  rw [fubiniStudyEigenfunction_basepoint] at hb
  exact one_ne_zero hb

private theorem sum_diag_re_fubiniStudyEigenMatrix {d : ℕ} (hd : 1 ≤ d) :
    ∑ j : Fin (d + 1), (fubiniStudyEigenMatrix d j j).re = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [fubiniStudyEigenMatrix_def]

/-- **Eigenvalue equation for `fubiniStudyEigenfunction d`** (`d ≥ 1`):
`Δ_{g_FS} (fubiniStudyEigenfunction d) x = -2 * (d + 1) * fubiniStudyEigenfunction d x`. -/
theorem laplaceBeltrami_fubiniStudyEigenfunction {d : ℕ} (hd : 1 ≤ d)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℂ) (fubiniStudyEigenfunction d) x =
      -2 * ((d : ℝ) + 1) * fubiniStudyEigenfunction d x := by
  rw [fubiniStudyEigenfunction_eq,
    laplaceBeltrami_hermitianRayleighQuotient (isHermitian_fubiniStudyEigenMatrix d),
    sum_diag_re_fubiniStudyEigenMatrix hd, mul_zero, add_zero]

/-- **Mean-zero property of `fubiniStudyEigenfunction d`** (`d ≥ 1`):
`∫ x, fubiniStudyEigenfunction d x dV_{g_FS} = 0`. -/
theorem integral_fubiniStudyEigenfunction_eq_zero {d : ℕ}
    [MeasurableSpace (ℙ ℂ (Fin (d + 1) → ℂ))]
    [BorelSpace (ℙ ℂ (Fin (d + 1) → ℂ))] (hd : 1 ≤ d) :
    ∫ x, fubiniStudyEigenfunction d x
      ∂riemannianVolume 𝓘(ℝ, Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) = 0 :=
  integral_hermitianRayleighQuotient_eq_zero (isHermitian_fubiniStudyEigenMatrix d)
    (sum_diag_re_fubiniStudyEigenMatrix hd)

/-! ### Part 5: Concrete Low-Dimensional Non-Vacuity Witnesses (`ℂℙ¹` and `ℂℙ²`) -/

/-- Concrete curvature and first-eigenfunction witness on the complex projective line
`ℙ ℂ (Fin 2 → ℂ) = ℂℙ¹` (`d = 1`): `Ric = 2 g_FS`, `Scal = 4`, `Δ f₁ = -4 f₁`,
mean zero, `f₁([e₀]) = 1`, and `f₁([e₁]) = -1`. -/
theorem fubiniStudy_cp1_witness :
    (∀ (x : ℙ ℂ (Fin 2 → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x),
      (leviCivitaConnection 𝓘(ℝ, Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).ricciTensor x u v =
        2 * inner ℝ u v) ∧
    (∀ x : ℙ ℂ (Fin 2 → ℂ),
      (leviCivitaConnection 𝓘(ℝ, Fin 1 → ℂ)
        (ℙ ℂ (Fin 2 → ℂ))).scalarCurvature x = 4) ∧
    fubiniStudyEigenfunction 1 (fubiniStudyBasepoint 1) = 1 ∧
    fubiniStudyEigenfunction 1 (Projectivization.mk ℂ (Pi.single 1 1) (by simp)) = -1 ∧
    (∀ x : ℙ ℂ (Fin 2 → ℂ),
      Manifold.laplaceBeltrami 𝓘(ℝ, Fin 1 → ℂ) (fubiniStudyEigenfunction 1) x =
        -4 * fubiniStudyEigenfunction 1 x) ∧
    (let _ : MeasurableSpace (ℙ ℂ (Fin 2 → ℂ)) := borel (ℙ ℂ (Fin 2 → ℂ))
      have _ : BorelSpace (ℙ ℂ (Fin 2 → ℂ)) := ⟨rfl⟩
      ∫ x, fubiniStudyEigenfunction 1 x
        ∂riemannianVolume 𝓘(ℝ, Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) = 0) := by
  refine ⟨fun x u v ↦ ?_, fun x ↦ ?_, fubiniStudyEigenfunction_basepoint 1, ?_,
    fun x ↦ ?_, ?_⟩
  · simpa only [Nat.cast_one, one_add_one_eq_two] using ricciTensor_fubiniStudy (d := 1) x u v
  · norm_num [scalarCurvature_fubiniStudy (d := 1) x]
  · rw [fubiniStudyEigenfunction_def, hermitianRayleighQuotient_mk, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, rankOneHermitianProjector_apply,
      dotProduct, fubiniStudyEigenMatrix_def]
  · have h := laplaceBeltrami_fubiniStudyEigenfunction (d := 1) le_rfl x
    norm_num at h ⊢; exact h
  · let _ : MeasurableSpace (ℙ ℂ (Fin 2 → ℂ)) := borel (ℙ ℂ (Fin 2 → ℂ))
    have _ : BorelSpace (ℙ ℂ (Fin 2 → ℂ)) := ⟨rfl⟩
    exact integral_fubiniStudyEigenfunction_eq_zero (d := 1) le_rfl

/-- Concrete curvature and first-eigenfunction witness on the complex projective plane
`ℙ ℂ (Fin 3 → ℂ) = ℂℙ²` (`d = 2`): `Ric = 3 g_FS`, `Scal = 12`,
and `Δ f₂ = -6 f₂`. -/
theorem fubiniStudy_cp2_witness :
    (∀ (x : ℙ ℂ (Fin 3 → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x),
      (leviCivitaConnection 𝓘(ℝ, Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).ricciTensor x u v =
        3 * inner ℝ u v) ∧
    (∀ x : ℙ ℂ (Fin 3 → ℂ),
      (leviCivitaConnection 𝓘(ℝ, Fin 2 → ℂ)
        (ℙ ℂ (Fin 3 → ℂ))).scalarCurvature x = 12) ∧
    fubiniStudyEigenfunction 2 ≠ 0 ∧
    (∀ x : ℙ ℂ (Fin 3 → ℂ),
      Manifold.laplaceBeltrami 𝓘(ℝ, Fin 2 → ℂ) (fubiniStudyEigenfunction 2) x =
        -6 * fubiniStudyEigenfunction 2 x) := by
  refine ⟨fun x u v ↦ ?_, fun x ↦ ?_, fubiniStudyEigenfunction_ne_zero 2, fun x ↦ ?_⟩
  · norm_num [ricciTensor_fubiniStudy (d := 2) x u v]
  · norm_num [scalarCurvature_fubiniStudy (d := 2) x]
  · have h := laplaceBeltrami_fubiniStudyEigenfunction (d := 2) (by omega) x
    norm_num at h ⊢; exact h

end Eigenfunctions
end TauCeti
end
end
