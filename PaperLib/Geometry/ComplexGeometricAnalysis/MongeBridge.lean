/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Complex Monge–Ampère Manifold Bridges, Kähler Laplacian Identity, and `C⁰` Estimate

Pointwise bridges on a complex manifold connecting `realIDelDelBar` with `2 * manifoldLeviForm`,
top wedge powers with determinant ratios of Hermitian matrices, the coordinate-free Kähler
Hessian–`i∂∂̄` identity and Laplacian complex trace formula, plus (under standard Lean axioms)
uniqueness and the
sharp `C⁰` a priori estimate for `(σ + i∂∂̄ φ)^n = e^{lam • φ + F} σ^n` (`lam > 0`).

## Main declarations

* `TauCeti.MongeAmpere.leviMatrix`, `TauCeti.MongeAmpere.manifoldLeviMatrix`
* `TauCeti.MongeAmpere.realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm`,
  `TauCeti.MongeAmpere.realIDelDelBar_eval₂_I_eq_two_re_manifoldLeviForm`,
  `TauCeti.MongeAmpere.hermitianFormOfTwoForm_realIDelDelBar`,
  `TauCeti.MongeAmpere.twoFormMatrix_perturbedForm`
* `TauCeti.MongeAmpere.wedgePow_eq_det_div_det_smul`,
  `TauCeti.MongeAmpere.wedgePow_ne_zero_of_isKahler`,
  `TauCeti.MongeAmpere.mongeAmpere_eq_iff_det`
* `TauCeti.MongeAmpere.kahler_hessian_pair_eq_two_realIDelDelBar`,
  `TauCeti.MongeAmpere.laplaceBeltrami_eq_two_trace_inv_mul_two_levi`
* `TauCeti.MongeAmpere.neg_manifoldLeviMatrix_posSemidef_of_isLocalMax`,
  `TauCeti.MongeAmpere.mongeAmpere_sub_le_of_pos`,
  `TauCeti.MongeAmpere.mongeAmpere_unique_of_pos`,
  `TauCeti.MongeAmpere.mongeAmpere_c0_bound`.
-/

public section
noncomputable section

open Bundle Complex ContinuousAlternatingMap Filter Matrix Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section ManifoldBridges

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- View a smooth 2-form evaluated at `x` as an alternating map on the model space `E`, avoiding
semi-reducible mismatches with `TangentSpace 𝓘(ℝ, E) x` and `Bundle.Trivial M ℝ x`. -/
def smoothTwoFormAt (τ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : E [⋀^Fin 2]→L[ℝ] ℝ := τ.1 x

@[simp] theorem smoothTwoFormAt_apply (τ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v : Fin 2 → E) :
    smoothTwoFormAt τ x v = (τ.1 x) v := by
  rfl

@[simp] theorem smoothTwoFormAt_add (τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    smoothTwoFormAt (τ₁ + τ₂) x = smoothTwoFormAt τ₁ x + smoothTwoFormAt τ₂ x := by
  ext v; rfl

/-- The Hermitian Levi matrix `(leviForm u z (b i) (b j))` of `u : E → ℝ` in a `ℂ`-basis `b`. -/
def leviMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (u : E → ℝ) (z : E) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ leviForm u z (b i) (b j)

@[simp] theorem leviMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (u : E → ℝ) (z : E)
    (i j : Fin n) : leviMatrix b u z i j = leviForm u z (b i) (b j) := by
  simp [leviMatrix]

/-- The Hermitian manifold Levi matrix `(manifoldLeviForm E φ x (b i) (b j))` in a `ℂ`-basis `b`. -/
def manifoldLeviMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (φ : M → ℝ) (x : M) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ manifoldLeviForm E φ x (b i) (b j)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp] theorem manifoldLeviMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (φ : M → ℝ)
    (x : M) (i j : Fin n) : manifoldLeviMatrix b φ x i j = manifoldLeviForm E φ x (b i) (b j) := by
  simp [manifoldLeviMatrix]

/-- Extract pointwise `i`-invariance of a `J_M`-invariant 2-form on the model space `E`. -/
theorem invariant_coe_apply {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) (u v : E) :
    smoothTwoFormAt τ x ![Complex.I • u, Complex.I • v] = smoothTwoFormAt τ x ![u, v] := by
  let u' : TangentSpace 𝓘(ℝ, E) x := u
  let v' : TangentSpace 𝓘(ℝ, E) x := v
  have h := SmoothTwoForm.invariant_iff.mp hτ x u' v'
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  exact h

/-- Extract pointwise taming of a Kähler 2-form on the model space `E`. -/
theorem isKahler_tames_coe_apply [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x : M) {u : E} (hu : u ≠ 0) : 0 < smoothTwoFormAt σ x ![u, Complex.I • u] := by
  let u' : TangentSpace 𝓘(ℝ, E) x := u
  have h := SmoothTwoForm.tames_iff.mp hσ.tames x u' hu
  rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  exact h

/-- For a Kähler form `σ`, its Hermitian matrix `twoFormMatrix b (smoothTwoFormAt σ x)` is positive
definite. -/
theorem posDef_twoFormMatrix_of_isKahler [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) :
    (twoFormMatrix b (smoothTwoFormAt σ x)).PosDef :=
  (posDef_twoFormMatrix_iff b (invariant_coe_apply hσ.invariant x)).mpr
    fun _ hu ↦ isKahler_tames_coe_apply hσ x hu

/-- Continuous linear map `L ↦ -(1/2) • ofSubsingleton (L ∘ (I • id))` for computing
`d(realHalfDC φ)` without finite-dimensionality. -/
private def halfDCChartMap : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (-(2⁻¹ : ℝ)) •
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip (Complex.I • ContinuousLinearMap.id ℝ E)))

private theorem halfDCChartMap_apply (L : E →L[ℝ] ℝ) (y : Fin 1 → E) :
    halfDCChartMap L y = -(2⁻¹ : ℝ) * L (Complex.I • y 0) := by
  simp only [halfDCChartMap, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

/-- **Pointwise identification of `realIDelDelBar` with `2 * manifoldLeviForm` (imaginary part)**:
`(realIDelDelBar E φ).eval₂ x v w = 2 * (manifoldLeviForm E φ x v w).im`. -/
theorem realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : E) :
    smoothTwoFormAt (realIDelDelBar E φ) x ![v, w] = 2 * (manifoldLeviForm E φ x v w).im := by
  let u : E → ℝ := φ ∘ (chartAt E x).symm
  let z₀ : E := chartAt E x x
  have hu : ContDiffAt ℝ 2 u z₀ :=
    (φ.contMDiff.of_le (by simp) x).contDiffAt_comp_chartAt_symm
  have hin : RoughForm.inChartAt (realHalfDC E φ).1 x =ᶠ[𝓝 z₀]
      fun z ↦ halfDCChartMap (fderiv ℝ u z) := by
    have htarget : (chartAt E x).target ∈ 𝓝 z₀ :=
      (chartAt E x).open_target.mem_nhds (mem_chart_target E x)
    filter_upwards [htarget] with z hz
    ext y
    have hy : y = ![y 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hy, RoughForm.inChartAt_apply, halfDCChartMap_apply]
    simp only [Matrix.cons_val_zero]
    have hsymm_eq : ((extChartAt 𝓘(ℝ, E) x).symm : E → M) = (chartAt E x).symm := by
      funext p; simp [extChartAt]
    have hmf_eq : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z := by
      rw [hsymm_eq, modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    let y0 : TangentSpace 𝓘(ℝ, E) z := y 0
    have hfun : (fun i : Fin 1 ↦
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z
          (![y 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z y0] := by
      ext i; fin_cases i
      exact congrArg (fun L : E →L[ℝ] E ↦ L (y 0)) hmf_eq
    rw [hfun, hsymm_eq, realHalfDC_apply]
    have hdiff_c : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm z := by
      have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x).target := contMDiffOn_extChartAt_symm x
      have hz' : z ∈ (extChartAt 𝓘(ℂ, E) x).target := by simpa [extChartAt] using hz
      exact (h1.contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz')).mdifferentiableAt (by simp)
    have hp := isPseudoholomorphicAt_ofComplexManifold_iff.mpr hdiff_c
    rw [← isPseudoholomorphicWithinAt_univ,
      isPseudoholomorphicWithinAt_iff_isComplexLinearMap] at hp
    obtain ⟨uL, huL, hJL⟩ := hp
    rw [hasMFDerivWithinAt_univ] at huL
    have hdiff_r : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z :=
      huL.mdifferentiableAt
    let Iy0 : TangentSpace 𝓘(ℝ, E) z := Complex.I • y 0
    have hI_comm :
        (SmoothAlmostComplexStructure.ofComplexManifold E M) ((chartAt E x).symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z y0) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z Iy0 := by
      rw [huL.mfderiv]
      have hJ := (isComplexLinearMap_iff_apply _ _ _).mp hJL y0
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hJ
      change uL ((SmoothAlmostComplexStructure.ofComplexManifold E E) z y0) =
        (SmoothAlmostComplexStructure.ofComplexManifold E M) ((chartAt E x).symm z) (uL y0) at hJ
      rw [← hJ]
      congr 1
      exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) z (y 0)
    rw [hI_comm]
    have hchain : mvfderiv 𝓘(ℝ, E) φ ((chartAt E x).symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z Iy0) =
        fderiv ℝ u z (Complex.I • y 0) := by
      have h1 := mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) hdiff_r
      have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ) (φ ((chartAt E x).symm z)) ↦ L Iy0) h1
      rw [ContinuousLinearMap.comp_apply] at h2
      have h3 := congrArg (NormedSpace.fromTangentSpace (φ ((chartAt E x).symm z))) h2.symm
      rw [mvfderiv, ContinuousLinearMap.comp_apply]
      refine h3.trans ?_
      rw [mfderiv_eq_fderiv]
      simp only [u, Iy0]
      rfl
    rw [hchain]
  have hval : smoothTwoFormAt (realIDelDelBar E φ) x ![v, w] =
      extDeriv (fun z : E ↦ halfDCChartMap (fderiv ℝ u z)) z₀ ![v, w] := by
    rw [smoothTwoFormAt_apply, coe_realIDelDelBar, ← mextDerivWithin_univ,
      mextDerivWithin_def]
    simp only [extChartAt_coe, preimage_univ, modelWithCornersSelf_coe, range_id,
      inter_univ, extDerivWithin_univ]
    exact congrArg (fun α : E [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![v, w]) hin.extDeriv_eq
  rw [hval]
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder : HasFDerivAt (fun z ↦ halfDCChartMap (fderiv ℝ u z))
      (halfDCChartMap.comp (fderiv ℝ (fderiv ℝ u) z₀)) z₀ :=
    halfDCChartMap.hasFDerivAt.comp z₀ hfd.hasFDerivAt
  have heval_der (a : Fin 1 → E) :
      fderiv ℝ (fun z ↦ halfDCChartMap (fderiv ℝ u z) a) z₀ =
        (ContinuousAlternatingMap.apply ℝ E ℝ a).comp
          (halfDCChartMap.comp (fderiv ℝ (fderiv ℝ u) z₀)) :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ a).hasFDerivAt.comp z₀ hder).fderiv
  rw [extDeriv_apply hder.differentiableAt]
  change ∑ i : Fin 2, (-1) ^ (i : ℕ) •
      fderiv ℝ (fun z ↦ halfDCChartMap (fderiv ℝ u z) (i.removeNth ![v, w])) z₀ (![v, w] i) = _
  rw [Fin.sum_univ_two]
  have hrm0 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := by
    ext i; fin_cases i; rfl
  have hrm1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by
    ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, heval_der,
    ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
  rw [halfDCChartMap_apply, halfDCChartMap_apply]
  simp only [Matrix.cons_val_zero]
  have hsymm : fderiv ℝ (fderiv ℝ u) z₀ w (Complex.I • v) =
      fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • v) w :=
    hu.isSymmSndFDerivAt (by norm_num) w (Complex.I • v)
  rw [hsymm, im_manifoldLeviForm_apply, fderiv_fderiv_comp_chartAt_symm,
    fderiv_fderiv_comp_chartAt_symm]
  ring

/-- **Pointwise identification of `realIDelDelBar` with `2 * manifoldLeviForm` (real part)**:
`smoothTwoFormAt (realIDelDelBar E φ) x ![v, I • w] = 2 * (manifoldLeviForm E φ x v w).re`. -/
theorem realIDelDelBar_eval₂_I_eq_two_re_manifoldLeviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : E) :
    smoothTwoFormAt (realIDelDelBar E φ) x ![v, Complex.I • w] =
      2 * (manifoldLeviForm E φ x v w).re := by
  rw [realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm, map_smul, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

/-- Pointwise Hermitian form of `realIDelDelBar E φ` equals `2 * manifoldLeviForm E φ`. -/
theorem hermitianFormOfTwoForm_realIDelDelBar
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : E) :
    hermitianFormOfTwoForm (smoothTwoFormAt (realIDelDelBar E φ) x) v w =
      2 * manifoldLeviForm E φ x v w := by
  apply Complex.ext
  · rw [hermitianFormOfTwoForm_re]
    simpa using realIDelDelBar_eval₂_I_eq_two_re_manifoldLeviForm φ x v w
  · rw [hermitianFormOfTwoForm_im]
    simpa using realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm φ x v w

/-- Matrix decomposition of `σ.perturbedForm φ` in any `ℂ`-basis `b` of `E`:
`twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x) =
  twoFormMatrix b (smoothTwoFormAt σ x) + 2 • manifoldLeviMatrix b φ x`. -/
theorem twoFormMatrix_perturbedForm {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x) =
      twoFormMatrix b (smoothTwoFormAt σ x) + (2 : ℂ) • manifoldLeviMatrix b φ x := by
  ext i j
  rw [twoFormMatrix_apply, SmoothTwoForm.perturbedForm_def, smoothTwoFormAt_add,
    hermitianFormOfTwoForm_add, hermitianFormOfTwoForm_realIDelDelBar]
  simp [twoFormMatrix_apply]

/-- **Pointwise Monge–Ampère wedge-power formula on a complex manifold**:
for Kähler `σ`, any `J_M`-invariant 2-form `τ`, and any `ℂ`-basis `b` of `E`,
`(τ.wedgePow n).1 x = (det(M_τ) / det(M_σ)) • (σ.wedgePow n).1 x`. -/
theorem wedgePow_eq_det_div_det_smul [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) :
    (τ.wedgePow n).1 x =
      ((twoFormMatrix b (smoothTwoFormAt τ x)).det.re /
          (twoFormMatrix b (smoothTwoFormAt σ x)).det.re) •
        (σ.wedgePow n).1 x := by
  rw [SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
  exact wedgePow_eq_det_div_det_smul_linear b (invariant_coe_apply hσ.invariant x)
    (fun _ hu ↦ isKahler_tames_coe_apply hσ x hu) (invariant_coe_apply hτ x)

/-- For Kähler `σ` (`Module.finrank ℂ E = n`), the top wedge power `(σ.wedgePow n).1 x` is
nonzero at every point `x : M`. -/
theorem wedgePow_ne_zero_of_isKahler [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) :
    (σ.wedgePow n).1 x ≠ 0 := by
  have hA := posDef_twoFormMatrix_of_isKahler b hσ x
  let S := posDefInvSqrt hA
  have hSunit : IsUnit S := isUnit_posDefInvSqrt hA
  let e : Module.Basis (Fin n) ℂ E := basisOfUnitMatrix b hSunit
  have hH (i j : Fin n) :
      hermitianFormOfTwoForm (smoothTwoFormAt σ x) (e i) (e j) = if i = j then 1 else 0 := by
    rw [hermitianFormOfTwoForm_basisOfUnitMatrix b (invariant_coe_apply hσ.invariant x) hSunit,
      (isHermitian_posDefInvSqrt hA).eq, posDefInvSqrt_mul_self_mul hA, Matrix.one_apply]
  intro hzero
  have hval := wedgePow_apply_finProdFinEquiv (smoothTwoFormAt σ x) e.complexToReal
    (fun i j ↦ by
      have h1 := congrArg Complex.im (hH i j)
      rw [hermitianFormOfTwoForm_im] at h1
      by_cases hij : i = j <;> simpa [hij] using h1)
    (fun i j ↦ by
      have h1 := congrArg Complex.re (hH i j)
      rw [hermitianFormOfTwoForm_re] at h1
      by_cases hij : i = j <;> simpa [hij] using h1)
  have hzero' : (smoothTwoFormAt σ x).wedgePow n = 0 := by
    change (σ.1 x).wedgePow n = 0
    rw [← SmoothForm.wedgePow_apply]
    exact hzero
  rw [hzero'] at hval
  change (0 : ℝ) = (n.factorial : ℝ) at hval
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  linarith

/-- Pointwise equivalence between the global Monge–Ampère wedge-power equation and the scalar
determinant equation in any `ℂ`-basis `b` of `E`. -/
theorem mongeAmpere_eq_iff_det [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) ↔
      ∀ x : M,
        (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).det.re =
          G x * (twoFormMatrix b (smoothTwoFormAt σ x)).det.re := by
  constructor
  · intro h x
    have hx := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) ↦ α.1 x) h
    rw [wedgePow_eq_det_div_det_smul b hσ (hσ.invariant.perturbedForm φ) x,
      SmoothForm.coe_funSMulₗ] at hx
    have hcoeff :
        (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x)).det.re /
          (twoFormMatrix b (smoothTwoFormAt σ x)).det.re = G x :=
      smul_left_injective ℝ (wedgePow_ne_zero_of_isKahler b hσ x) hx
    have hpos : 0 < (twoFormMatrix b (smoothTwoFormAt σ x)).det.re :=
      det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler b hσ x)
    exact (div_eq_iff hpos.ne').mp hcoeff
  · intro h
    ext x v
    rw [wedgePow_eq_det_div_det_smul b hσ (hσ.invariant.perturbedForm φ) x,
      SmoothForm.coe_funSMulₗ, h x]
    have hpos : 0 < (twoFormMatrix b (smoothTwoFormAt σ x)).det.re :=
      det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler b hσ x)
    rw [mul_div_cancel_right₀ _ hpos.ne']

/-- **Coordinate-free Kähler Hessian–`i∂∂̄` pair identity**:
for any Kähler form `σ` on `M` and smooth `φ`,
`Hess_{g_σ} φ(u, u) + Hess_{g_σ} φ(J u, J u) = 2 * (realIDelDelBar E φ).eval₂ x u (J u)`. -/
theorem kahler_hessian_pair_eq_two_realIDelDelBar [FiniteDimensional ℂ E] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x u u +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (J x u) (J x u) =
      2 * (realIDelDelBar E φ).eval₂ x u (J x u) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun y v w ↦ by
    change hσ.toContMDiffRiemannianMetric.inner y _ _ = hσ.toContMDiffRiemannianMetric.inner y v w
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant y v _
  have hK : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
    have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun y v w ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hσ.toContMDiffRiemannianMetric.inner y _ w = σ.eval₂ y v w
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant y v w
    rwa [hfund]
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  let Y : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (X y)
  have hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Y) := J.contMDiff_apply (b := _root_.id) hX
  have hYx : Y x = J x u := by simp [Y, hXx]
  have hXmd := hX.mdifferentiable (by simp) x
  have hYmd := hY.mdifferentiable (by simp) x
  have hH1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
    (φ.contMDiff.of_le (by simp)).contMDiffAt X X hXmd
  have hH2 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
    (φ.contMDiff.of_le (by simp)).contMDiffAt Y Y hYmd
  rw [hXx] at hH1; rw [hYx] at hH2
  have hLC_J (v : TangentSpace 𝓘(ℝ, E) x) :
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) Y x v =
        J x ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) X x v) := by
    have h0 := hK.leviCivita_hom_eq_zero x v (X x)
    rw [CovariantDerivative.hom_apply _ _ (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp))
      hXmd v] at h0
    exact sub_eq_zero.mp h0
  have htor : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) Y x (X x) -
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) X x (Y x) =
        VectorField.mlieBracket 𝓘(ℝ, E) X Y x := by
    have ht := CovariantDerivative.torsion_apply
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) hXmd hYmd
    rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)] at ht
    exact sub_eq_zero.mp ht.symm
  have hdiv_lc : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) X x u +
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) Y x (J x u) =
        -J x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x) := by
    have hJt := congrArg (J.toEndomorphism x) htor
    rw [map_sub] at hJt
    change J x ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) Y x (X x)) -
      J x ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) X x (Y x)) =
      J x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x) at hJt
    rw [hLC_J, J.apply_apply, ← hLC_J, hXx, hYx] at hJt
    rw [← hJt]; abel
  have hd_one := SmoothForm.mextDeriv_apply_one (φ := realHalfDC E φ) hXmd hYmd
  rw [hXx, hYx] at hd_one
  have heval : (realIDelDelBar E φ).eval₂ x u (J x u) =
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![Y y]) x u -
        mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![X y]) x (J x u) -
        (realHalfDC E φ).1 x ![VectorField.mlieBracket 𝓘(ℝ, E) X Y x] := by
    simpa [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar] using hd_one
  have hYfn : (fun y ↦ (realHalfDC E φ).1 y ![Y y]) =
      fun y ↦ (2⁻¹ : ℝ) • mvfderiv 𝓘(ℝ, E) φ y (X y) := by
    funext y
    rw [realHalfDC_apply]
    change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ y (J y (J y (X y))) =
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ y (X y)
    rw [J.apply_apply, map_neg]
    ring
  have hXfn : (fun y ↦ (realHalfDC E φ).1 y ![X y]) =
      fun y ↦ (-(2⁻¹ : ℝ)) • mvfderiv 𝓘(ℝ, E) φ y (Y y) := by
    funext y
    rw [realHalfDC_apply]
    change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ y (J y (X y)) =
      (-(2⁻¹ : ℝ)) * mvfderiv 𝓘(ℝ, E) φ y (J y (X y))
    rfl
  have hmd_dφX : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (X y)) x :=
    ((φ.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX).mdifferentiableAt (by simp)
  have hmd_dφY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (Y y)) x :=
    ((φ.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hY).mdifferentiableAt (by simp)
  rw [hYfn, hXfn, mvfderiv_const_smul hmd_dφX, mvfderiv_const_smul hmd_dφY,
    realHalfDC_apply] at heval
  simp only [_root_.smul_apply, smul_eq_mul] at heval
  have hd_lc := congrArg (mvfderiv 𝓘(ℝ, E) φ x) hdiv_lc
  rw [map_add, map_neg] at hd_lc
  rw [hH1, hH2, heval]
  linarith

/-- **Kähler Laplacian–`i∂∂̄` complex trace identity**:
`Δ_{g_σ} φ(x) = 2 * Re tr_ℂ(M_σ(x)⁻¹ * (2 L_φ(x)))` in any `ℂ`-basis `b` of `E`. -/
theorem laplaceBeltrami_eq_two_trace_inv_mul_two_levi [FiniteDimensional ℂ E] [T2Space M] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x =
      2 * (((twoFormMatrix b (smoothTwoFormAt σ x))⁻¹ *
        ((2 : ℂ) • manifoldLeviMatrix b φ x)).trace).re := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : Subsingleton (TangentSpace 𝓘(ℝ, E) x) :=
      b.equivFun.toEquiv.subsingleton
    let b0 : OrthonormalBasis (Fin 0) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      (Module.Basis.mk (v := (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x))
        linearIndependent_empty_type (by
        intro v _
        rw [Subsingleton.elim v 0]
        exact Submodule.zero_mem _)).toOrthonormalBasis
        (by rw [orthonormal_iff_ite]; intro i; exact i.elim0)
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) φ x b0]
    simp [Matrix.trace]
  · have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    let A := twoFormMatrix b (smoothTwoFormAt σ x)
    have hA : A.PosDef := posDef_twoFormMatrix_of_isKahler b hσ x
    let S := posDefInvSqrt hA
    have hSherm : S.IsHermitian := isHermitian_posDefInvSqrt hA
    have hSunit : IsUnit S := isUnit_posDefInvSqrt hA
    let e : Module.Basis (Fin n) ℂ E := basisOfUnitMatrix b hSunit
    have hH_e (i j : Fin n) :
        hermitianFormOfTwoForm (smoothTwoFormAt σ x) (e i) (e j) = if i = j then 1 else 0 := by
      rw [hermitianFormOfTwoForm_basisOfUnitMatrix b (invariant_coe_apply hσ.invariant x) hSunit,
        hSherm.eq, posDefInvSqrt_mul_self_mul hA, Matrix.one_apply]
    let eT (i : Fin n) : TangentSpace 𝓘(ℝ, E) x := e i
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let vR : Fin n ⊕ Fin n → TangentSpace 𝓘(ℝ, E) x :=
      Sum.elim eT (fun i ↦ J x (eT i))
    have horth : Orthonormal ℝ vR := by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · change hσ.toContMDiffRiemannianMetric.inner x (eT i) (eT j) = _
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply]
        have hre := congrArg Complex.re (hH_e i j)
        rw [hermitianFormOfTwoForm_re, smoothTwoFormAt_apply] at hre
        by_cases hij : i = j <;>
          (simp only [hij, ↓reduceIte, Complex.one_re, Complex.zero_re, Sum.inl.injEq] at hre ⊢
           exact hre)
      · change hσ.toContMDiffRiemannianMetric.inner x (eT i) (J x (eT j)) = _
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_apply]
        have him := congrArg Complex.im (hH_e i j)
        rw [hermitianFormOfTwoForm_im, smoothTwoFormAt_apply] at him
        simp only [Sum.inl_ne_inr, ↓reduceIte, neg_eq_zero]
        by_cases hij : i = j <;>
          (simp only [hij, ↓reduceIte, Complex.one_im, Complex.zero_im] at him ⊢
           exact him)
      · change hσ.toContMDiffRiemannianMetric.inner x (J x (eT i)) (eT j) = _
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothTwoForm.invariant_iff.mp hσ.invariant x (eT i) (eT j),
          SmoothBundleForm.eval₂_apply]
        have him := congrArg Complex.im (hH_e i j)
        rw [hermitianFormOfTwoForm_im, smoothTwoFormAt_apply] at him
        simp only [Sum.inr_ne_inl, ↓reduceIte]
        by_cases hij : i = j <;>
          (simp only [hij, ↓reduceIte, Complex.one_im, Complex.zero_im] at him ⊢
           exact him)
      · change hσ.toContMDiffRiemannianMetric.inner x (J x (eT i)) (J x (eT j)) = _
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothTwoForm.invariant_iff.mp hσ.invariant x (eT i) (J x (eT j)),
          SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply]
        have hre := congrArg Complex.re (hH_e i j)
        rw [hermitianFormOfTwoForm_re, smoothTwoFormAt_apply] at hre
        by_cases hij : i = j <;>
          (simp only [hij, ↓reduceIte, Complex.one_re, Complex.zero_re, Sum.inr.injEq] at hre ⊢
           exact hre)
    have hfinR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := by
      have hC : Module.finrank ℂ E = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      exact (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hC)
    let bR : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      (basisOfOrthonormalOfCardEqFinrank horth (by simp [hfinR, two_mul])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hbR (k : Fin n ⊕ Fin n) : bR k = vR k := by
      dsimp only [bR]
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) φ x bR, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin n,
        TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (bR (Sum.inl i)) (bR (Sum.inl i)) +
          TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (bR (Sum.inr i)) (bR (Sum.inr i)) =
        2 * (realIDelDelBar E φ).eval₂ x (eT i) (J x (eT i)) := by
      intro i
      rw [hbR, hbR]
      exact kahler_hessian_pair_eq_two_realIDelDelBar hσ φ x (eT i)
    rw [Finset.sum_congr rfl fun i _ ↦ hpair i, ← Finset.mul_sum]
    congr 1
    let B : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ) • manifoldLeviMatrix b φ x
    have hB : B = twoFormMatrix b (smoothTwoFormAt (realIDelDelBar E φ) x) := by
      ext i j
      dsimp only [B]
      rw [Matrix.smul_apply, smul_eq_mul, manifoldLeviMatrix_apply, twoFormMatrix_apply,
        hermitianFormOfTwoForm_realIDelDelBar]
    have hdiag (i : Fin n) :
        (realIDelDelBar E φ).eval₂ x (eT i) (J x (eT i)) = ((Sᴴ * B * S) i i).re := by
      have h1 :
          hermitianFormOfTwoForm (smoothTwoFormAt (realIDelDelBar E φ) x) (e i) (e i) =
            (Sᴴ * B * S) i i := by
        rw [hermitianFormOfTwoForm_basisOfUnitMatrix b
          (invariant_coe_apply (invariant_realIDelDelBar φ) x) hSunit, ← hB]
      have hre := congrArg Complex.re h1
      rw [hermitianFormOfTwoForm_re, smoothTwoFormAt_apply] at hre
      rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply]
      exact hre
    have htr : (Sᴴ * B * S).trace = (A⁻¹ * B).trace := by
      rw [hSherm.eq, trace_mul_cycle, posDefInvSqrt_sq hA]
    rw [← htr, Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hdiag i

end ManifoldBridges

/-! ### standard Lean axioms Uniqueness and Sharp `C⁰` Estimate -/

section CZeroAndUniqueness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- At a local maximum of a smooth real function `ψ`, `-manifoldLeviMatrix b ψ x` is positive
semidefinite. -/
theorem neg_manifoldLeviMatrix_posSemidef_of_isLocalMax {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M} (hmax : IsLocalMax (ψ : M → ℝ) x) :
    (-manifoldLeviMatrix b ψ x).PosSemidef := by
  let u : E → ℝ := ψ ∘ (chartAt E x).symm
  let z₀ : E := chartAt E x x
  have hu : ContDiffAt ℝ 2 u z₀ :=
    (ψ.contMDiff.of_le (by simp) x).contDiffAt_comp_chartAt_symm
  have hmax' : IsLocalMax u z₀ := by
    have hm : IsLocalMax (ψ : M → ℝ) ((chartAt E x).symm z₀) := by
      simpa [z₀, (chartAt E x).left_inv (mem_chart_source E x)] using hmax
    exact hm.comp_continuous ((chartAt E x).continuousAt_symm (mem_chart_target E x))
  have hinv := invariant_coe_apply (invariant_realIDelDelBar ψ) x
  have hmat :
      manifoldLeviMatrix b ψ x =
        (2⁻¹ : ℂ) • twoFormMatrix b (smoothTwoFormAt (realIDelDelBar E ψ) x) := by
    ext i j
    rw [manifoldLeviMatrix_apply, Matrix.smul_apply, smul_eq_mul, twoFormMatrix_apply,
      hermitianFormOfTwoForm_realIDelDelBar]
    ring
  have hherm : (-manifoldLeviMatrix b ψ x).IsHermitian := by
    rw [hmat]
    unfold Matrix.IsHermitian
    rw [conjTranspose_neg, conjTranspose_smul, (isHermitian_twoFormMatrix b hinv).eq]
    have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    rw [h2]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun v ↦ ?_⟩
  let w : E := ∑ i, v i • b i
  have hval : star v ⬝ᵥ ((-manifoldLeviMatrix b ψ x) *ᵥ v) =
      -((2⁻¹ : ℂ) * hermitianFormOfTwoForm (smoothTwoFormAt (realIDelDelBar E ψ) x) w w) := by
    rw [hmat, neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_twoFormMatrix_mulVec b hinv]
  rw [hval, hermitianFormOfTwoForm_realIDelDelBar]
  have hdiag : manifoldLeviForm E ψ x w w =
      (((fderiv ℝ (fderiv ℝ u) z₀ w w +
        fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • w) (Complex.I • w)) / 4 : ℝ) : ℂ) := by
    simpa [u, z₀, fderiv_fderiv_comp_chartAt_symm] using
      manifoldLeviForm_apply_self (E := E) (ψ.contMDiff.of_le (by simp) x) w
  rw [show -((2⁻¹ : ℂ) * (2 * manifoldLeviForm E ψ x w w)) = -manifoldLeviForm E ψ x w w by ring,
    hdiag]
  have hu_diff : ∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have h1 : fderiv ℝ (fderiv ℝ u) z₀ w w ≤ 0 :=
    fderiv_fderiv_self_nonpos_of_isLocalMax hu_diff hmax' w
  have h2 : fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • w) (Complex.I • w) ≤ 0 :=
    fderiv_fderiv_self_nonpos_of_isLocalMax hu_diff hmax' (Complex.I • w)
  rw [show -(((fderiv ℝ (fderiv ℝ u) z₀ w w +
      fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • w) (Complex.I • w)) / 4 : ℝ) : ℂ) =
    ((-((fderiv ℝ (fderiv ℝ u) z₀ w w +
      fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • w) (Complex.I • w)) / 4) : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; linarith, (Complex.ofReal_im _).symm⟩

/-- **Maximum-principle `C⁰` comparison for positive-coefficient complex Monge–Ampère**:
if `φ₁, φ₂ ∈ σ.kahlerPotentials` solve `(σ_{φ_i})^n = G_i σ^n` with
`G_i x = exp(lam * φ_i x + F_i x)` and `lam > 0` on compact `M`, then `φ₁ x - φ₂ x ≤ C / lam`
whenever `∀ y, F₂ y - F₁ y ≤ C`. -/
theorem mongeAmpere_sub_le_of_pos [FiniteDimensional ℂ E] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {lam : ℝ} (hlam : 0 < lam)
    {φ₁ φ₂ G₁ G₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {F₁ F₂ : M → ℝ}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hG₁ : ∀ x : M, G₁ x = Real.exp (lam * φ₁ x + F₁ x))
    (hG₂ : ∀ x : M, G₂ x = Real.exp (lam * φ₂ x + F₂ x))
    (hMA₁ : (σ.perturbedForm φ₁).wedgePow n = SmoothForm.funSMulₗ G₁ (σ.wedgePow n))
    (hMA₂ : (σ.perturbedForm φ₂).wedgePow n = SmoothForm.funSMulₗ G₂ (σ.wedgePow n))
    {C : ℝ} (hF : ∀ x : M, F₂ x - F₁ x ≤ C) (x : M) :
    φ₁ x - φ₂ x ≤ C / lam := by
  let b : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
  let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ - φ₂
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩
    ψ.contMDiff.continuous.continuousOn
  have hmax : IsLocalMax (ψ : M → ℝ) x₀ := hx₀.isLocalMax Filter.univ_mem
  have hdet₁ := (mongeAmpere_eq_iff_det b hσ φ₁ G₁).mp hMA₁ x₀
  have hdet₂ := (mongeAmpere_eq_iff_det b hσ φ₂ G₂).mp hMA₂ x₀
  have hGpos := posDef_twoFormMatrix_of_isKahler b hσ x₀
  have hM1pos :=
    posDef_twoFormMatrix_of_isKahler b ((hσ.isKahler_perturbedForm_iff φ₁).mpr hφ₁) x₀
  have hM2pos :=
    posDef_twoFormMatrix_of_isKahler b ((hσ.isKahler_perturbedForm_iff φ₂).mpr hφ₂) x₀
  have hdiff : twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₂) x₀) -
      twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₁) x₀) =
      (2 : ℝ) • (-manifoldLeviMatrix b ψ x₀) := by
    rw [twoFormMatrix_perturbedForm, twoFormMatrix_perturbedForm]
    have hlin : manifoldLeviMatrix b φ₁ x₀ - manifoldLeviMatrix b φ₂ x₀ =
        manifoldLeviMatrix b ψ x₀ := by
      ext i j
      have hsub : (φ₁ : M → ℝ) = (φ₂ : M → ℝ) + (ψ : M → ℝ) := by
        funext y; change φ₁ y = φ₂ y + (φ₁ y - φ₂ y); ring
      have hadd := manifoldLeviForm_add (E := E) (x := x₀)
        (φ₂.contMDiff.of_le (by simp) x₀) (ψ.contMDiff.of_le (by simp) x₀)
      rw [← hsub] at hadd
      simp only [Matrix.sub_apply, manifoldLeviMatrix_apply, hadd, LinearMap.add_apply]
      ring
    ext i j
    have hij := congrFun (congrFun hlin i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Complex.real_smul] at hij ⊢
    push_cast
    linear_combination -(2 : ℂ) * hij
  have hpsd : (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₂) x₀) -
      twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₁) x₀)).PosSemidef := by
    rw [hdiff]
    exact (neg_manifoldLeviMatrix_posSemidef_of_isLocalMax b hmax).smul (by norm_num)
  have hdet_le : (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₁) x₀)).det.re ≤
      (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ₂) x₀)).det.re :=
    det_le_of_sub_posSemidef hM1pos hM2pos hpsd
  rw [hdet₁, hdet₂] at hdet_le
  have hexp_le : Real.exp (lam * φ₁ x₀ + F₁ x₀) ≤ Real.exp (lam * φ₂ x₀ + F₂ x₀) := by
    have h1 := le_of_mul_le_mul_right hdet_le (det_re_pos_of_posDef hGpos)
    rwa [hG₁ x₀, hG₂ x₀] at h1
  have harg_le : lam * φ₁ x₀ + F₁ x₀ ≤ lam * φ₂ x₀ + F₂ x₀ := Real.exp_le_exp.mp hexp_le
  have hx_le : φ₁ x - φ₂ x ≤ φ₁ x₀ - φ₂ x₀ := hx₀ (Set.mem_univ x)
  have hC : lam * (φ₁ x₀ - φ₂ x₀) ≤ C := by linarith [hF x₀]
  have hdiv : φ₁ x₀ - φ₂ x₀ ≤ C / lam := (le_div_iff₀' hlam).mpr hC
  linarith

/-- **Under standard Lean axioms, uniqueness** for the positive-coefficient complex Monge–Ampère
equation
`(σ + i∂∂̄ φ)^n = e^{lam • φ + F} σ^n` (`lam > 0`) on a compact complex manifold. -/
theorem mongeAmpere_unique_of_pos [FiniteDimensional ℂ E] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {lam : ℝ} (hlam : 0 < lam)
    {φ₁ φ₂ G₁ G₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {F : M → ℝ}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hG₁ : ∀ x : M, G₁ x = Real.exp (lam * φ₁ x + F x))
    (hG₂ : ∀ x : M, G₂ x = Real.exp (lam * φ₂ x + F x))
    (hMA₁ : (σ.perturbedForm φ₁).wedgePow n = SmoothForm.funSMulₗ G₁ (σ.wedgePow n))
    (hMA₂ : (σ.perturbedForm φ₂).wedgePow n = SmoothForm.funSMulₗ G₂ (σ.wedgePow n)) :
    φ₁ = φ₂ := by
  ext x
  have h1 := mongeAmpere_sub_le_of_pos hσ hn hlam hφ₁ hφ₂ hG₁ hG₂ hMA₁ hMA₂ (C := 0)
    (fun _ ↦ by simp) x
  have h2 := mongeAmpere_sub_le_of_pos hσ hn hlam hφ₂ hφ₁ hG₂ hG₁ hMA₂ hMA₁ (C := 0)
    (fun _ ↦ by simp) x
  rw [zero_div] at h1 h2
  linarith

/-- **Sharp `C⁰` a priori estimate** for the positive-coefficient complex Monge–Ampère equation:
if `|F x| ≤ M_F` for all `x` and `φ ∈ σ.kahlerPotentials` solves `(σ_φ)^n = e^{lam • φ + F} σ^n`,
then `|φ x| ≤ M_F / lam` for all `x`. -/
theorem mongeAmpere_c0_bound [FiniteDimensional ℂ E] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {lam M_F : ℝ} (hlam : 0 < lam)
    {φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {F : M → ℝ}
    (hφ : φ ∈ σ.kahlerPotentials)
    (hG : ∀ x : M, G x = Real.exp (lam * φ x + F x))
    (hMA : (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n))
    (hF : ∀ x : M, |F x| ≤ M_F) (x : M) :
    |φ x| ≤ M_F / lam := by
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ.kahlerPotentials :=
    hσ.zero_mem_kahlerPotentials
  let G0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const 1
  have hG0 : ∀ y : M, G0 y = Real.exp (lam * (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) y +
      (0 : M → ℝ) y) := by
    intro y; change (1 : ℝ) = Real.exp (lam * 0 + 0); simp
  have h0_MA : (σ.perturbedForm 0).wedgePow n = SmoothForm.funSMulₗ G0 (σ.wedgePow n) := by
    ext y v
    simp only [SmoothTwoForm.perturbedForm_zero, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change ((σ.wedgePow n).1 y) v = 1 * ((σ.wedgePow n).1 y) v
    rw [one_mul]
  have hup := mongeAmpere_sub_le_of_pos hσ hn hlam hφ h0_mem hG hG0 hMA h0_MA (C := M_F)
    (fun y ↦ by have := (abs_le.mp (hF y)).1; simp; linarith) x
  have hlo := mongeAmpere_sub_le_of_pos hσ hn hlam h0_mem hφ hG0 hG h0_MA hMA (C := M_F)
    (fun y ↦ by have := (abs_le.mp (hF y)).2; simp; linarith) x
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, sub_zero, zero_sub] at hup hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

end CZeroAndUniqueness

end TauCeti.MongeAmpere
