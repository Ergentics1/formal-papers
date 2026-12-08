/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.HermitianYangMills
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Holomorphic `∂bar` Operator, Chern Connections, and Hermitian–Einstein Metrics

Under standard Lean axioms, differential-geometric foundations for holomorphic vector bundles on
Kähler manifolds:
- Smooth real bundle restriction `contMDiffVectorBundle_restrictScalars_real` and the canonical
  holomorphic `(0, 1)`-operator `holomorphicDbar`.
- The pointwise Kähler Hermitian tangent inner product `kahlerTangentInnerProductSpace`,
  complexified curvature operator `curvatureComplexOp`, and Kähler-contracted curvature
  endomorphism `kahlerCurvatureEnd`.
- Chern connections (`IsBundleChernConnection`) and Hermitian–Einstein metrics
  (`IsHermitianEinsteinMetric`, `AdmitsHermitianEinsteinMetric`).

## Main declarations

- `TauCeti.contMDiffVectorBundle_restrictScalars_real`, `TauCeti.holomorphicDbar`,
  `TauCeti.kahlerTangentInnerProductSpace`, `TauCeti.kahlerTangent_finiteDimensional`,
  `TauCeti.curvatureComplexOp`, `TauCeti.kahlerCurvatureEnd`.
- `TauCeti.IsBundleChernConnection`, `TauCeti.isBundleChernConnection_of_real_metricCompatible`,
  `TauCeti.IsHermitianEinsteinMetric`, `TauCeti.AdmitsHermitianEinsteinMetric`.
-/

@[expose] public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

/-! ### Part 1: Canonical holomorphic `∂bar` operator and Hermitian–Einstein metrics -/

section Part1

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
/-- A holomorphic vector bundle (`ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)`) is smooth as a real
vector bundle over `𝓘(ℝ, E)`. -/
theorem contMDiffVectorBundle_restrictScalars_real [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] :
    ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) where
  contMDiffOn_coordChangeL e e' he he' := by
    have hℂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) ∞
        (fun b ↦ (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet) :=
      ContMDiffVectorBundle.contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := ∞) e e'
    have hℝ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞
        (fun b ↦ (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet) := by
      simpa using hℂ.restrictScalars ℝ
    let R : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) := LinearMap.mkContinuous
      { toFun := fun L : F →L[ℂ] F ↦ L.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1
      fun L ↦ by rw [one_mul]; exact opNorm_le_bound _ (norm_nonneg L) L.le_opNorm
    refine (R.contMDiff.comp_contMDiffOn hℝ).congr fun b hb ↦ ?_
    ext v
    change (e.coordChangeL ℝ e' b) v = (e.coordChangeL ℂ e' b) v
    rw [Trivialization.coordChangeL_apply e e' hb, Trivialization.coordChangeL_apply e e' hb]

/-- The canonical `(0, 1)`-Cauchy–Riemann operator `∂bar_V` of a holomorphic vector bundle `V`,
computed in the local holomorphic trivialization `trivializationAt F V x` via `zeroOnePart`. -/
def holomorphicDbar (s : Π y : M, V y) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart
    (((trivializationAt F V x).symmL ℂ x).restrictScalars ℝ |>.comp
      (mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x))

/-- Pointwise evaluation of `TauCeti.holomorphicDbar`. -/
@[simp, grind =]
theorem holomorphicDbar_apply (s : Π y : M, V y) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    holomorphicDbar E F V s x v =
      (2⁻¹ : ℝ) • ((trivializationAt F V x).symmL ℂ x
          (mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x v) +
        Complex.I • (trivializationAt F V x).symmL ℂ x
          (mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x
            (SmoothAlmostComplexStructure.ofComplexManifold E M x v))) := by
  rw [holomorphicDbar, SmoothAlmostComplexStructure.zeroOnePart_apply]; rfl

/-- `holomorphicDbar s x` is always a `(0, 1)`-form at `x`. -/
theorem isZeroOneForm_holomorphicDbar (s : Π y : M, V y) (x : M) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsZeroOneForm
      (holomorphicDbar E F V s x) :=
  (SmoothAlmostComplexStructure.ofComplexManifold E M).isZeroOneForm_zeroOnePart _

/-- `holomorphicDbar` vanishes at `x` on every section that is complex-differentiable at `x`. -/
theorem holomorphicDbar_eq_zero_of_mdifferentiableAt {s : Π y : M, V y} {x : M}
    (hs : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F))
      (fun y ↦ TotalSpace.mk' F y (s y)) x) : holomorphicDbar E F V s x = 0 := by
  have hf := (mdifferentiableAt_section (IB := 𝓘(ℂ, E)) (F := F) (E := V) (s := s) (b₀ := x)).mp hs
  rw [holomorphicDbar,
    ← (SmoothAlmostComplexStructure.ofComplexManifold E M).isOneZeroForm_iff_zeroOnePart_eq_zero,
    SmoothAlmostComplexStructure.isOneZeroForm_iff]
  intro v
  have hℂ : mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      Complex.I • mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x v := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    exact ((isPseudoholomorphicAt_ofComplexManifold_iff.mpr hf).mfderiv_apply_commute v).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _)
  simp only [comp_apply, coe_restrictScalars', hℂ, map_smul]

/-- `holomorphicDbar` vanishes identically on every globally holomorphic section of `V`. -/
theorem holomorphicDbar_eq_zero_of_contMDiff {s : Π y : M, V y}
    (hs : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y))) (x : M) :
    holomorphicDbar E F V s x = 0 :=
  holomorphicDbar_eq_zero_of_mdifferentiableAt E F V (hs.mdifferentiable (by simp) x)

/-- On the trivial bundle `Bundle.Trivial M F`, `holomorphicDbar` is the `(0, 1)`-part of the
trivial flat connection `CovariantDerivative.trivial`. -/
theorem holomorphicDbar_trivial (s : Π y : M, Bundle.Trivial M F y) (x : M) :
    holomorphicDbar E F (Bundle.Trivial M F) s x =
      (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart
        (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F s x) := by
  ext v
  simp only [holomorphicDbar_apply, SmoothAlmostComplexStructure.zeroOnePart_apply,
    CovariantDerivative.trivial_apply, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply, Trivial.symmL_trivialization, id_apply]

end Part1

section KahlerCurvatureEnd

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The complex inner product space structure on `TangentSpace 𝓘(ℝ, E) x` induced by a Kähler
form `σ` (`g_σ(u, v) = σ(u, J_M v)`), using the complex structure `ofComplexManifold E M x`. -/
@[implicit_reducible]
def kahlerTangentInnerProductSpace (hσ : σ.IsKahlerForm E) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let J := (SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x
  refine J.complexInnerProductSpace (AlmostComplexStructure.norm_apply fun u v ↦ ?_)
  change hσ.toContMDiffRiemannianMetric.inner x (J u) (J v) =
    hσ.toContMDiffRiemannianMetric.inner x u v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
    SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _

/-- Scalar multiplication by `Complex.I` in `kahlerTangentInnerProductSpace` is
`SmoothAlmostComplexStructure.ofComplexManifold E M x`. -/
theorem kahlerTangentInnerProductSpace_I_smul (hσ : σ.IsKahlerForm E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    Complex.I • v = SmoothAlmostComplexStructure.ofComplexManifold E M x v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  dsimp only
  rw [AlmostComplexStructure.complexInnerProductSpace_smul_def]; simp

/-- The real part of the Kähler Hermitian inner product on `TangentSpace 𝓘(ℝ, E) x` is `g_σ`. -/
theorem kahlerTangentInnerProductSpace_re_inner (hσ : σ.IsKahlerForm E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    (inner ℂ u v).re = hσ.toContMDiffRiemannianMetric.inner x u v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  dsimp only
  rw [AlmostComplexStructure.complexInnerProductSpace_inner]
  simp [Bundle.ContMDiffRiemannianMetric.inner_eq]

/-- Finite-dimensionality over `ℂ` of `TangentSpace 𝓘(ℝ, E) x` under
`kahlerTangentInnerProductSpace`. -/
theorem kahlerTangent_finiteDimensional (hσ : σ.IsKahlerForm E) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

section CurvatureComplex

variable [T2Space M] [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- The complex-linear part of the pointwise curvature tensor of a smooth connection `cov` at `x`,
valued in `V x →ₗ[ℂ] V x`. When `cov` is a complex connection, it agrees pointwise with
`cov.curvatureTensor x`. -/
def curvatureComplexOp (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] (V x →ₗ[ℂ] V x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let mk (u v : TangentSpace 𝓘(ℝ, E) x) : V x →ₗ[ℂ] V x :=
    { toFun := fun w ↦ (2⁻¹ : ℝ) • (cov.curvatureTensor x u v w -
        Complex.I • cov.curvatureTensor x u v (Complex.I • w))
      map_add' := fun _ _ ↦ by simp only [smul_add, map_add, smul_sub]; abel
      map_smul' := fun c w ↦ by
        dsimp only [RingHom.id_apply]
        have hc (z : V x) : c • z = c.re • z + c.im • (Complex.I • z) := by
          rw [← algebraMap_smul ℂ c.re z, ← algebraMap_smul ℂ c.im (Complex.I • z),
            smul_smul, ← add_smul, Complex.coe_algebraMap, Complex.re_add_im]
        have hI (z : V x) :
            (2⁻¹ : ℝ) • (cov.curvatureTensor x u v (Complex.I • z) -
              Complex.I • cov.curvatureTensor x u v (Complex.I • (Complex.I • z))) =
            Complex.I • ((2⁻¹ : ℝ) • (cov.curvatureTensor x u v z -
              Complex.I • cov.curvatureTensor x u v (Complex.I • z))) := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg, sub_neg_eq_add,
            smul_comm Complex.I (2⁻¹ : ℝ), smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
            sub_neg_eq_add, add_comm]
        rw [hc ((2⁻¹ : ℝ) • _), ← hI w]; conv_lhs => rw [hc w]
        simp only [smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, map_add,
          LinearMap.map_smul, smul_sub, smul_comm (2⁻¹ : ℝ) c.re, smul_comm (2⁻¹ : ℝ) c.im]; abel }
  exact LinearMap.mk₂ ℝ mk
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add, smul_add, smul_sub]; abel)
    (fun r _ _ ↦ LinearMap.ext fun _ ↦ by simp only [mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, map_smul, smul_comm Complex.I r, smul_comm (2⁻¹ : ℝ) r, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add, smul_add, smul_sub]; abel)
    (fun r _ _ ↦ LinearMap.ext fun _ ↦ by simp only [mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, map_smul, smul_comm Complex.I r, smul_comm (2⁻¹ : ℝ) r, smul_sub])

/-- `curvatureComplexOp cov x` is skew-symmetric in its two tangent-vector arguments. -/
theorem curvatureComplexOp_antisymm (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    curvatureComplexOp cov x v u = -curvatureComplexOp cov x u v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  ext w; change (2⁻¹ : ℝ) • (cov.curvatureTensor x v u w -
      Complex.I • cov.curvatureTensor x v u (Complex.I • w)) =
    -((2⁻¹ : ℝ) • (cov.curvatureTensor x u v w -
      Complex.I • cov.curvatureTensor x u v (Complex.I • w)))
  rw [cov.curvatureTensor_antisymm x v u]; simp only [LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
  rw [← smul_neg, neg_sub, sub_eq_add_neg, add_comm]

/-- On a complex connection, `curvatureComplexOp cov x` agrees pointwise with
`cov.curvatureTensor x`. -/
theorem curvatureComplexOp_apply_of_isComplexConnection
    [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsComplexConnection) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    curvatureComplexOp cov x u v w =
      (have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
       have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
       cov.curvatureTensor x u v w) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) F ∞ w
  have hIσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (Complex.I • σ)) :=
    (contMDiff_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (c := Complex.I)).smul_totalSpace hσ
  have hcurvI : cov.curvatureTensor x (X x) (Y x) (Complex.I • σ x) =
      Complex.I • cov.curvatureTensor x (X x) (Y x) (σ x) := by
    rw [show Complex.I • σ x = (Complex.I • σ) x from rfl,
      cov.curvatureTensor_apply x hX hY hIσ, cov.curvatureTensor_apply x hX hY hσ,
      curvatureOperator_apply, curvatureOperator_apply]
    have hcovZ (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
        (fun y ↦ cov (Complex.I • σ) y (Z y)) = Complex.I • (fun y ↦ cov σ y (Z y)) :=
      funext fun y ↦ by rw [hcov.complex_I_smul (hσ.mdifferentiable (by simp) y)]; rfl
    rw [hcovZ Y, hcovZ X,
      hcov.complex_I_smul ((cov.contMDiff_apply hY hσ).mdifferentiable (by simp) x),
      hcov.complex_I_smul ((cov.contMDiff_apply hX hσ).mdifferentiable (by simp) x),
      hcov.complex_I_smul (hσ.mdifferentiable (by simp) x)]
    simp only [smul_apply, smul_sub]
  change (2⁻¹ : ℝ) • (cov.curvatureTensor x (X x) (Y x) (σ x) -
    Complex.I • cov.curvatureTensor x (X x) (Y x) (Complex.I • σ x)) = _
  rw [hcurvI, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- The canonical pointwise Kähler-contracted curvature endomorphism
`i Λ_σ F_cov(x) : V x →ₗ[ℂ] V x`, computed via `LinearMap.kahlerContraction` on a `ℂ`-orthonormal
basis of `(TangentSpace 𝓘(ℝ, E) x, g_σ, J_M)`. -/
def kahlerCurvatureEnd (hσ : σ.IsKahlerForm E) (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] (x : M) : V x →ₗ[ℂ] V x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  LinearMap.kahlerContraction
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x).toLinearMap
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)) (curvatureComplexOp cov x)

/-- Defining equation for `kahlerCurvatureEnd`. -/
theorem kahlerCurvatureEnd_def (hσ : σ.IsKahlerForm E) (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    kahlerCurvatureEnd hσ cov x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
      LinearMap.kahlerContraction
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x).toLinearMap
        (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)) (curvatureComplexOp cov x) := rfl

/-- If the curvature tensor of `cov` vanishes at `x`, then `kahlerCurvatureEnd hσ cov x = 0`. -/
theorem kahlerCurvatureEnd_eq_zero_of_curvatureTensor_eq_zero (hσ : σ.IsKahlerForm E)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞] (x : M)
    (hcurv : ∀ (u v : TangentSpace 𝓘(ℝ, E) x) (w : V x),
      (have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
       have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
       cov.curvatureTensor x u v w) = 0) :
    kahlerCurvatureEnd hσ cov x = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  ext w
  rw [kahlerCurvatureEnd, LinearMap.kahlerContraction_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  change Complex.I • curvatureComplexOp cov x _ _ w = 0
  simp [curvatureComplexOp, hcurv]

/-- On a Kähler curve (`Module.finrank ℂ E = 1`), `kahlerCurvatureEnd` at `x` is evaluated by
`i • curvatureComplexOp cov x e₀ (J x e₀)` on any `g_σ`-unit tangent vector `e₀`. -/
theorem kahlerCurvatureEnd_eq_of_norm_one (hσ : σ.IsKahlerForm E)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (h1 : Module.finrank ℂ E = 1) (x : M) (e₀ : TangentSpace 𝓘(ℝ, E) x)
    (he₀ : hσ.toContMDiffRiemannianMetric.inner x e₀ e₀ = 1) :
    kahlerCurvatureEnd hσ cov x = Complex.I •
      curvatureComplexOp cov x e₀ (SmoothAlmostComplexStructure.ofComplexManifold E M x e₀) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have hfr : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = 1 := by
    have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ E :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).linearEquivAt ℝ x
        (mem_baseSet_trivializationAt E _ x)).finrank_eq
    have hmulT := Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
    have hmulE := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex] at hmulT hmulE; omega
  let b := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  let i0 : Fin (Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x)) := ⟨0, by omega⟩
  have hne : e₀ ≠ 0 := by intro h; rw [h, map_zero] at he₀; exact one_ne_zero he₀.symm
  have hspan : Submodule.span ℂ {e₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne, hfr])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : b i0 ∈ _)
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      have hre : (inner ℂ e₀ e₀).re = ‖e₀‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hre, kahlerTangentInnerProductSpace_re_inner hσ x, he₀]
    nlinarith [norm_nonneg e₀]
  have hnorm_c : c.re ^ 2 + c.im ^ 2 = 1 := by
    have h1' : ‖c‖ = 1 := by
      have := b.orthonormal.1 i0; rw [← hc, norm_smul, hnorm_e₀, mul_one] at this; exact this
    have hsq : ‖c‖ ^ 2 = 1 := by rw [h1', one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  let Jx := SmoothAlmostComplexStructure.ofComplexManifold E M x
  have hcs (z : ℂ) (v : TangentSpace 𝓘(ℝ, E) x) : z • v = z.re • v + z.im • Jx v := by
    rw [AlmostComplexStructure.complexInnerProductSpace_smul_def,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  have hb0 : b i0 = c.re • e₀ + c.im • Jx e₀ := by rw [← hc, hcs]
  have hJb0 : Jx (b i0) = (-c.im) • e₀ + c.re • Jx e₀ := by
    rw [show Jx (b i0) = Complex.I • b i0 from (kahlerTangentInnerProductSpace_I_smul hσ x _).symm,
      ← hc, smul_smul, hcs]
    simp [Complex.mul_re, Complex.mul_im]
  have hΩ_self (v : TangentSpace 𝓘(ℝ, E) x) : curvatureComplexOp cov x v v = 0 := by
    have h2 : (2 : ℝ) • curvatureComplexOp cov x v v = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (curvatureComplexOp_antisymm cov x v v)
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [kahlerCurvatureEnd, LinearMap.kahlerContraction_def]
  change ∑ α, Complex.I • curvatureComplexOp cov x (b α) (Jx (b α)) = _
  rw [Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj) (by simp)]; congr 1
  rw [hJb0, hb0]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, neg_smul, map_neg,
    hΩ_self, smul_zero, zero_add, add_zero, curvatureComplexOp_antisymm cov x e₀ (Jx e₀), smul_neg,
    neg_neg, smul_smul, ← add_smul, ← sq, add_comm (c.im ^ 2), hnorm_c, one_smul]; rfl

end CurvatureComplex

section ChernAndHE

variable [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]

variable (E F V) in
/-- A connection `cov` on a holomorphic vector bundle `V` with smooth Hermitian metric `(h, hI)`
is the **Chern connection** of `(V, h, hI)` if it is a complex connection, Hermitian-compatible
with `h.complexInnerProductSpace hI`, and its `(0, 1)`-part agrees with `holomorphicDbar E F V`
on differentiable sections. -/
def IsBundleChernConnection
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) : Prop :=
  cov.IsComplexConnection ∧
    (∀ ⦃x : M⦄ ⦃s t : Π y : M, V y⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x →
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        mvfderiv 𝓘(ℝ, E) (fun y ↦
          let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
          let _ := h.complexInnerProductSpace hI y
          inner ℂ (s y) (t y)) x v =
        (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
         let _ := h.complexInnerProductSpace hI x
         inner ℂ (cov s x v) (t x) + inner ℂ (s x) (cov t x v))) ∧
    ∀ ⦃s : Π y : M, V y⦄ ⦃x : M⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
      (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart (cov s x) =
        holomorphicDbar E F V s x

omit [FiniteDimensional ℂ E] in
/-- Definitional characterization of `TauCeti.IsBundleChernConnection`. -/
theorem isBundleChernConnection_iff
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} :
    IsBundleChernConnection E F V h hI cov ↔
      cov.IsComplexConnection ∧
        (∀ ⦃x : M⦄ ⦃s t : Π y : M, V y⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x →
          ∀ v : TangentSpace 𝓘(ℝ, E) x,
            mvfderiv 𝓘(ℝ, E) (fun y ↦
              let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
              let _ := h.complexInnerProductSpace hI y
              inner ℂ (s y) (t y)) x v =
            (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
             let _ := h.complexInnerProductSpace hI x
             inner ℂ (cov s x v) (t x) + inner ℂ (s x) (cov t x v))) ∧
        ∀ ⦃s : Π y : M, V y⦄ ⦃x : M⦄,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
          (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart (cov s x) =
            holomorphicDbar E F V s x := Iff.rfl

omit [FiniteDimensional ℂ E] in
/-- Every Chern connection is a complex connection. -/
theorem IsBundleChernConnection.isComplexConnection
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) : cov.IsComplexConnection := hC.1

omit [FiniteDimensional ℂ E] in
/-- The `(0, 1)`-part of a Chern connection agrees with `holomorphicDbar` on every differentiable
section. -/
theorem IsBundleChernConnection.zeroOnePart_eq_holomorphicDbar
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) {s : Π y : M, V y} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart (cov s x) =
      holomorphicDbar E F V s x := hC.2.2 hs

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Smoothness of the real inner product `y ↦ h.inner y (s y) (t y)` of two smooth local sections
of a smooth Riemannian vector bundle, without requiring a local `RiemannianBundle` instance. -/
theorem contMDiffOn_metric_inner (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    {U : Set M} {s t : Π y : M, V y}
    (hs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) U)
    (ht : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% t) U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ h.inner y (s y) (t y)) U := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle h
  simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using hs.inner_bundle ht

omit [FiniteDimensional ℂ E] in
/-- Explicit formula for the metric compatibility of a Chern connection in terms of the real
bundle metric `h.inner`, avoiding any local `RiemannianBundle` synthesis on concrete bundles. -/
theorem IsBundleChernConnection.mvfderiv_hermitianInner
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (h.inner y (s y) (t y) : ℂ) +
        Complex.I * (h.inner y (Complex.I • s y) (t y) : ℂ)) x v =
      ((h.inner x (cov s x v) (t x) : ℂ) +
        Complex.I * (h.inner x (Complex.I • cov s x v) (t x) : ℂ)) +
      ((h.inner x (s x) (cov t x v) : ℂ) +
        Complex.I * (h.inner x (Complex.I • s x) (cov t x v) : ℂ)) := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  have hfn : (fun y ↦ (h.inner y (s y) (t y) : ℂ) +
      Complex.I * (h.inner y (Complex.I • s y) (t y) : ℂ)) =
      fun y ↦ (let _ := h.complexInnerProductSpace hI y; inner ℂ (s y) (t y)) :=
    funext fun y ↦ (h.complexInnerProductSpace_inner hI y (s y) (t y)).symm
  rw [hfn, hC.2.1 hs ht v]
  dsimp only
  rw [h.complexInnerProductSpace_inner hI x, h.complexInnerProductSpace_inner hI x]

omit [FiniteDimensional ℂ E] in
/-- A complex connection is a Chern connection for `(h, hI)` if it is compatible with the real
metric `h.inner` and its `(0, 1)`-part agrees with `holomorphicDbar`. -/
theorem isBundleChernConnection_of_real_metricCompatible
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hℂ : cov.IsComplexConnection)
    (hreal : ∀ ⦃x : M⦄ ⦃s t : Π y : M, V y⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x →
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        mvfderiv 𝓘(ℝ, E) (fun y ↦ h.inner y (s y) (t y)) x v =
          h.inner x (cov s x v) (t x) + h.inner x (s x) (cov t x v))
    (hdbar : ∀ ⦃s : Π y : M, V y⦄ ⦃x : M⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
      (SmoothAlmostComplexStructure.ofComplexManifold E M).zeroOnePart (cov s x) =
        holomorphicDbar E F V s x) : IsBundleChernConnection E F V h hI cov := by
  refine ⟨hℂ, fun x s t hs ht v ↦ ?_, hdbar⟩
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle h
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hIs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (Complex.I • s)) x :=
    hs.const_smul_section Complex.I
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h.inner y (s y) (t y)) x := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V) hs ht
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h.inner y ((Complex.I • s) y) (t y)) x := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V) hIs ht
  have hf : (fun y ↦ let _ := h.complexInnerProductSpace hI y; inner ℂ (s y) (t y)) =
      (Complex.ofRealCLM ∘ fun y ↦ h.inner y (s y) (t y)) +
      (L ∘ fun y ↦ h.inner y ((Complex.I • s) y) (t y)) := funext fun y ↦ by
    change _ = (h.inner y (s y) (t y) : ℂ) + Complex.I • (h.inner y ((Complex.I • s) y) (t y) : ℂ)
    rw [h.complexInnerProductSpace_inner hI y, smul_eq_mul]; rfl
  rw [hf, mvfderiv_add (Complex.ofRealCLM.mdifferentiableAt.comp x h1)
    (L.mdifferentiableAt.comp x h2),
    add_apply, Complex.ofRealCLM.mvfderiv_comp_apply h1 v, L.mvfderiv_comp_apply h2 v]
  change (mvfderiv 𝓘(ℝ, E) (fun y ↦ h.inner y (s y) (t y)) x v : ℂ) +
      Complex.I * (mvfderiv 𝓘(ℝ, E) (fun y ↦ h.inner y ((Complex.I • s) y) (t y)) x v : ℂ) = _
  rw [hreal hs ht v, hreal hIs ht v, hℂ.complex_I_smul hs, smul_apply, Pi.smul_apply]
  dsimp only
  rw [h.complexInnerProductSpace_inner hI x (cov s x v) (t x),
    h.complexInnerProductSpace_inner hI x (s x) (cov t x v)]
  push_cast; ring

variable [T2Space M] [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- A smooth Hermitian metric `(h, hI)` on a holomorphic vector bundle `V` over `(M, σ)` is
**Hermitian–Einstein with factor `γ ∈ ℝ`** if there exists a smooth Chern connection `cov` for
`(V, h, hI, ∂bar_V)` satisfying `i Λ_σ F_cov(x) = γ • Id` at every `x : M`. -/
def IsHermitianEinsteinMetric (hσ : σ.IsKahlerForm E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (γ : ℝ) : Prop :=
  ∃ (cov : CovariantDerivative 𝓘(ℝ, E) F V) (_ : ContMDiffCovariantDerivative cov ∞),
    IsBundleChernConnection E F V h hI cov ∧
      ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id

/-- Characterization of `TauCeti.IsHermitianEinsteinMetric`. -/
@[simp, grind =]
theorem isHermitianEinsteinMetric_iff {hσ : σ.IsKahlerForm E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w} {γ : ℝ} :
    IsHermitianEinsteinMetric hσ h hI γ ↔
      ∃ (cov : CovariantDerivative 𝓘(ℝ, E) F V) (_ : ContMDiffCovariantDerivative cov ∞),
        IsBundleChernConnection E F V h hI cov ∧
          ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id := Iff.rfl

variable (F V) in
/-- A holomorphic vector bundle `V` over `(M, σ)` **admits a Hermitian–Einstein metric** if there
exist a smooth Hermitian metric `(h, hI)` on `V` and a constant `γ ∈ ℝ` satisfying
`IsHermitianEinsteinMetric hσ h hI γ`. -/
def AdmitsHermitianEinsteinMetric (hσ : σ.IsKahlerForm E) : Prop :=
  ∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (γ : ℝ), IsHermitianEinsteinMetric hσ h hI γ

/-- Characterization of `TauCeti.AdmitsHermitianEinsteinMetric`. -/
@[simp, grind =]
theorem admitsHermitianEinsteinMetric_iff {hσ : σ.IsKahlerForm E} :
    AdmitsHermitianEinsteinMetric F V hσ ↔
      ∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
        (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
        (γ : ℝ), IsHermitianEinsteinMetric hσ h hI γ := Iff.rfl

end ChernAndHE
end KahlerCurvatureEnd


end TauCeti
end
