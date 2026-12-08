/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Kähler Unitary Diagonalization, Trace–Laplacian Identity, `∂∂̄`-Lemma, and Calabi Uniqueness

Under standard Lean axioms, global Kähler analysis on compact connected complex manifolds:

1. **Kähler volume and unitary frames**:
   `TauCeti.kahlerRiemannianBundle`, `TauCeti.isKahlerStructure_ofComplexManifold`,
   `TauCeti.kahler_volumeForm_eq_riemannianVolumeForm`,
   `TauCeti.integralTopForm_funSMul_volumeForm_eq_integral`,
   `TauCeti.integralTopForm_funSMul_wedgePow_eq_factorial_mul_integral`.
2. **Simultaneous unitary diagonalization**:
   `TauCeti.exists_unitaryBasis_isDiag` diagonalizes any `J`-invariant real `2`-form against a
   Kähler form `σ` in a positively oriented unitary orthonormal frame.
3. **Kähler trace and `i∂∂̄`–Laplacian identity**:
   `TauCeti.twoFormJBiLinear`, `TauCeti.kahlerTrace`, `TauCeti.contMDiff_kahlerTrace`,
   `TauCeti.topFormRatio_wedge_wedgePow_eq`, `TauCeti.realIDelDelBar_eval₂_J`,
   `TauCeti.kahlerTrace_realIDelDelBar`.
4. **Global real `(1, 1)` `∂∂̄`-lemma**:
   `TauCeti.exists_realIDelDelBar_eq_of_mem_exactForms`,
   `TauCeti.exists_sub_eq_realIDelDelBar_of_deRhamCohomology_eq`.
5. **Calabi uniqueness**:
   `TauCeti.eq_const_of_perturbedForm_wedgePow_eq`,
   `TauCeti.perturbedForm_eq_of_wedgePow_eq`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Finset MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

private lemma coe_reindex_interleave {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (b : OrthonormalBasis (Fin n × Fin 2) ℝ V) :
    ((b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))) : Fin (2 * n) → V)) =
      interleave b := by
  funext r
  simp only [OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, interleave_apply]

/-! ### Part 1: Kähler Riemannian structure, unitary frames, and volume form -/

section KahlerMetricFrame

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The `RiemannianBundle` instance on `TM` induced by a Kähler form `σ`. -/
@[implicit_reducible]
def kahlerRiemannianBundle (hσ : σ.IsKahlerForm E) :
    RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

/-- The canonical complex structure `ofComplexManifold E M` is a Kähler structure (`∇ J = 0`)
for the Kähler metric induced by `σ`. -/
theorem isKahlerStructure_ofComplexManifold (hσ : σ.IsKahlerForm E) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hHerm : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsRiemannianHermitian :=
    fun x u v ↦ by
      change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x u v
      simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _
  rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
  have hfund : (SmoothAlmostComplexStructure.ofComplexManifold E M).fundamentalTwoForm = σ :=
    SmoothBundleForm.ext_eval₂ fun x u v ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hσ.toContMDiffRiemannianMetric.inner x _ v = σ.eval₂ x u v
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  rwa [hfund]

private lemma finrank_complex_tangentSpace (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) :
    let _ := kahlerRiemannianBundle hσ
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
  let _ := kahlerRiemannianBundle hσ
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    simpa [Complex.finrank_real_complex] using
      Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
  have hR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := by
    change Module.finrank ℝ E = 2 * n
    exact (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  omega

/-- From a complex orthonormal basis `e : OrthonormalBasis (Fin n) ℂ T_x M`, construct the
corresponding real orthonormal basis `b : OrthonormalBasis (Fin n × Fin 2) ℝ T_x M` with
`b (i, 0) = e i` and `b (i, 1) = J_M (e i)`. -/
def realOrthonormalBasisOfUnitary (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (e : let _ := kahlerRiemannianBundle hσ
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x)) :
    let _ := kahlerRiemannianBundle hσ
    OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ := kahlerRiemannianBundle hσ
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let v : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x :=
    fun p ↦ if p.2 = 0 then e p.1 else J x (e p.1)
  have hb_re (i j : Fin n) : (inner ℂ (e i) (e j)).re = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
    · simp only [h, ↓reduceIte, e.orthonormal.2 h]; simp
  have hb_im (i j : Fin n) : (inner ℂ (e i) (Complex.I • e j)).re = 0 := by
    rw [inner_smul_right]
    by_cases h : i = j
    · subst h; rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
    · rw [e.orthonormal.2 h]; simp
  have hHerm (u w : TangentSpace 𝓘(ℝ, E) x) :
      hσ.toContMDiffRiemannianMetric.inner x (J x u) (J x w) =
        hσ.toContMDiffRiemannianMetric.inner x u w := by
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, c⟩
    fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, v, ↓reduceIte,
      one_ne_zero, Prod.mk.injEq, and_true, and_false, zero_ne_one]
    · change hσ.toContMDiffRiemannianMetric.inner x (e i) (e j) = _
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]
    · change hσ.toContMDiffRiemannianMetric.inner x (e i) (J x (e j)) = _
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
        ← kahlerTangentInnerProductSpace_I_smul hσ x, hb_im]
    · change hσ.toContMDiffRiemannianMetric.inner x (J x (e i)) (e j) = _
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
        ← kahlerTangentInnerProductSpace_I_smul hσ x, ← inner_conj_symm, Complex.conj_re, hb_im]
    · change hσ.toContMDiffRiemannianMetric.inner x (J x (e i)) (J x (e j)) = _
      rw [hHerm, ← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    change n * 2 = Module.finrank ℝ E
    rw [(_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn), mul_comm]
  let b0 := basisOfLinearIndependentOfCardEqFinrank' v horth.linearIndependent hcard
  exact b0.toOrthonormalBasis (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank'])

theorem realOrthonormalBasisOfUnitary_zero (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (e : let _ := kahlerRiemannianBundle hσ
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x)) (i : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    realOrthonormalBasisOfUnitary hσ hn x e (i, 0) = e i := by
  let _ := kahlerRiemannianBundle hσ
  dsimp only [realOrthonormalBasisOfUnitary]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  simp

theorem realOrthonormalBasisOfUnitary_one (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (e : let _ := kahlerRiemannianBundle hσ
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x)) (i : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    realOrthonormalBasisOfUnitary hσ hn x e (i, 1) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (e i) := by
  let _ := kahlerRiemannianBundle hσ
  dsimp only [realOrthonormalBasisOfUnitary]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  simp

/-- The Kähler form `σ` is diagonal with all eigenvalues `1` in any unitary real orthonormal
basis `realOrthonormalBasisOfUnitary hσ hn x e`. -/
theorem isDiagTwoForm_kahler_of_unitary (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (e : let _ := kahlerRiemannianBundle hσ
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x)) :
    let _ := kahlerRiemannianBundle hσ
    IsDiagTwoForm (realOrthonormalBasisOfUnitary hσ hn x e) (σ.1 x) (fun _ ↦ 1) := by
  let _ := kahlerRiemannianBundle hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set b := realOrthonormalBasisOfUnitary hσ hn x e
  have hb0 (i : Fin n) : b (i, 0) = e i := realOrthonormalBasisOfUnitary_zero hσ hn x e i
  have hb1 (i : Fin n) : b (i, 1) = J x (e i) := realOrthonormalBasisOfUnitary_one hσ hn x e i
  have hinner (u v : TangentSpace 𝓘(ℝ, E) x) : σ.1 x ![u, J x v] = inner ℝ u v := by
    rw [← SmoothBundleForm.eval₂_apply]
    exact (hσ.toContMDiffRiemannianMetric_inner x u v).symm
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have h00 (i j : Fin n) : σ.1 x ![b (i, 0), b (j, 0)] = 0 := by
    have hJ : -(J x (b (j, 1))) = b (j, 0) := by rw [hb1, hb0, J.apply_apply, neg_neg]
    have h1 : σ.1 x ![b (i, 0), b (j, 0)] = -σ.1 x ![b (i, 0), J x (b (j, 1))] := by
      rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, ← hJ]
      exact SmoothBundleForm.eval₂_neg_right σ x _ _
    rw [h1, hinner, horth (i, 0) (j, 1)]; simp
  refine ⟨h00, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hb1, hb1, ← SmoothBundleForm.eval₂_apply,
      SmoothTwoForm.invariant_iff.mp hσ.invariant x (e i) (e j), SmoothBundleForm.eval₂_apply,
      ← hb0, ← hb0]
    exact h00 i j
  · rw [hb1, ← hb0 j, hinner, horth (i, 0) (j, 0)]; simp

/-- The interleaved `2n`-tuple built from a unitary real orthonormal basis is positively oriented
for the canonical complex orientation of `M`. -/
theorem orientation_interleave_of_unitary (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (e : let _ := kahlerRiemannianBundle hσ
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x)) :
    let _ := kahlerRiemannianBundle hσ
    let b := realOrthonormalBasisOfUnitary hσ hn x e
    let bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
    bInt.toBasis.orientation =
      ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))).orientationAt x := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  set b := realOrthonormalBasisOfUnitary hσ hn x e
  set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
  have hcoe : (bInt.toBasis : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = interleave b := by
    rw [OrthonormalBasis.coe_toBasis]; exact coe_reindex_interleave b
  rw [← hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn,
    hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR bInt.toBasis, hcoe,
    SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgePow_apply_interleave_of_isDiag b (isDiagTwoForm_kahler_of_unitary hσ hn x e)]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [hfac]

/-- The symplectic volume form `σ^n / n!` of a Kähler form equals the Riemannian volume form of
its induced Kähler metric. -/
theorem kahler_volumeForm_eq_riemannianVolumeForm (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    let _ := kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    (σ.volumeForm n).1 =
      riemannianVolumeForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))) := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  funext x
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  let e : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex
      (finCongr (finrank_complex_tangentSpace hσ hn x))
  set b := realOrthonormalBasisOfUnitary hσ hn x e
  set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
  have hor : bInt.toBasis.orientation = o.orientationAt x :=
    orientation_interleave_of_unitary hσ hn x e
  have hval : (σ.volumeForm n).1 x bInt = riemannianVolumeForm o x bInt := by
    rw [riemannianVolumeForm_apply_orthonormal o x bInt hor, coe_reindex_interleave b,
      SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      wedgePow_apply_interleave_of_isDiag b (isDiagTwoForm_kahler_of_unitary hσ hn x e)]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [hfac]
  have h0 : ((σ.volumeForm n).1 x - riemannianVolumeForm o x) bInt.toBasis = 0 := by
    simp only [ContinuousAlternatingMap.sub_apply, OrthonormalBasis.coe_toBasis, hval, sub_self]
  exact sub_eq_zero.mp ((ContinuousAlternatingMap.map_basis_eq_zero_iff _ bInt.toBasis).mp h0)

/-- Integrating `f • (σ^n / n!)` as a top form on a compact Kähler manifold equals the Bochner
integral of `f` against `riemannianVolume`. -/
theorem integralTopForm_funSMul_volumeForm_eq_integral [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ f (σ.volumeForm n)).1 =
      ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hfun : (SmoothForm.funSMulₗ f (σ.volumeForm n)).1 =
      fun x ↦ f x • riemannianVolumeForm o x := by
    funext x
    rw [SmoothForm.coe_funSMulₗ]
    change f x • (σ.volumeForm n).1 x = f x • riemannianVolumeForm o x
    rw [kahler_volumeForm_eq_riemannianVolumeForm hσ hn]
  rw [hfun]
  exact integralTopForm_smul_riemannianVolumeForm_eq_integral o f.contMDiff.continuous

/-- Integrating `f • σ^n` as a top form on a compact Kähler manifold equals `n! * ∫ f dVol_g`. -/
theorem integralTopForm_funSMul_wedgePow_eq_factorial_mul_integral [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ f (σ.wedgePow n)).1 =
      (n.factorial : ℝ) * ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq : (SmoothForm.funSMulₗ f (σ.wedgePow n)).1 =
      (n.factorial : ℝ) • (SmoothForm.funSMulₗ f (σ.volumeForm n)).1 := by
    funext x
    simp only [SmoothForm.coe_funSMulₗ, Pi.smul_apply, SmoothTwoForm.volumeForm_apply,
      SmoothForm.wedgePow_apply]
    change f x • (σ.1 x).wedgePow n =
      (n.factorial : ℝ) • (f x • (n.factorial : ℝ)⁻¹ • (σ.1 x).wedgePow n)
    rw [smul_smul, smul_smul, mul_comm (n.factorial : ℝ), mul_assoc, mul_inv_cancel₀ hfac, mul_one]
  rw [heq, integralTopForm_smul, integralTopForm_funSMul_volumeForm_eq_integral hσ hn f]

end KahlerMetricFrame

/-! ### Part 2: Simultaneous unitary diagonalization of `J`-invariant two-forms -/

section UnitaryDiagonalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Simultaneous unitary diagonalization**: at every point `x` of a Kähler manifold `(M, σ)` of
complex dimension `n`, any `J_M`-invariant smooth real `2`-form `α` can be simultaneously
diagonalized with `σ` in a positively oriented unitary real orthonormal basis `b`. -/
theorem exists_unitaryBasis_isDiag (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) :
    let _ := kahlerRiemannianBundle hσ
    ∃ (b : OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)) (lam : Fin n → ℝ),
      (∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))) ∧
      IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1) ∧
      IsDiagTwoForm b.toBasis (α.1 x) lam ∧
      (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))).toBasis.orientation =
        ((complexManifoldOrientation E M).reindex
          (finCongr (congrArg (2 * ·) hn))).orientationAt x := by
  let _ := kahlerRiemannianBundle hσ
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hα_symm (u v : TangentSpace 𝓘(ℝ, E) x) : α.eval₂ x u (J x v) = α.eval₂ x v (J x u) := by
    have h1 : α.eval₂ x (J x u) (J x (J x v)) = α.eval₂ x u (J x v) :=
      SmoothTwoForm.invariant_iff.mp hα x u (J x v)
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap α x _ v] at h1
    linarith
  let toDualR := InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
  let φ : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := fun u ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ α.eval₂ x u (J x v)
        map_add' := fun v₁ v₂ ↦ by
          change α.eval₂ x u (J.toEndomorphism x (v₁ + v₂)) = _
          rw [map_add]; exact SmoothBundleForm.eval₂_add_right α x u _ _
        map_smul' := fun r v ↦ by
          simp only [RingHom.id_apply]
          change α.eval₂ x u (J.toEndomorphism x (r • v)) = _
          rw [map_smul]; exact SmoothBundleForm.eval₂_smul_right α x r u _ }
  let Tfun : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x := fun u ↦ toDualR.symm (φ u)
  have hT_inner (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ (Tfun u) v = α.eval₂ x u (J x v) := by
    change toDualR (toDualR.symm (φ u)) v = α.eval₂ x u (J x v)
    rw [toDualR.apply_symm_apply]; rfl
  have hT_add (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) : Tfun (u₁ + u₂) = Tfun u₁ + Tfun u₂ := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_add_left, hT_inner, hT_inner, hT_inner, SmoothBundleForm.eval₂_add_left]
  have hT_smulR (r : ℝ) (u : TangentSpace 𝓘(ℝ, E) x) : Tfun (r • u) = r • Tfun u := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [real_inner_smul_left, hT_inner, hT_inner, SmoothBundleForm.eval₂_smul_left, smul_eq_mul]
  have hT_J (u : TangentSpace 𝓘(ℝ, E) x) : Tfun (J x u) = J x (Tfun u) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [hT_inner, SmoothTwoForm.invariant_iff.mp hα x u v]
    have hJ : inner ℝ (J x (Tfun u)) v = -inner ℝ (Tfun u) (J x v) := by
      change hσ.toContMDiffRiemannianMetric.inner x (J x (Tfun u)) v =
        -hσ.toContMDiffRiemannianMetric.inner x (Tfun u) (J x v)
      rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner,
        SmoothTwoForm.invariant_iff.mp hσ.invariant x (Tfun u) v, J.apply_apply,
        SmoothBundleForm.eval₂_neg_right, neg_neg]
    rw [hJ, hT_inner, J.apply_apply, SmoothBundleForm.eval₂_neg_right, neg_neg]
  have hT_I (u : TangentSpace 𝓘(ℝ, E) x) : Tfun (Complex.I • u) = Complex.I • Tfun u := by
    rw [kahlerTangentInnerProductSpace_I_smul hσ x, kahlerTangentInnerProductSpace_I_smul hσ x]
    exact hT_J u
  let T : TangentSpace 𝓘(ℝ, E) x →ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x :=
    { toFun := Tfun
      map_add' := hT_add
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcoe (r : ℝ) (w : TangentSpace 𝓘(ℝ, E) x) : (r : ℂ) • w = r • w := by
          rw [← Complex.coe_algebraMap, algebraMap_smul]
        conv_lhs => rw [hc]
        conv_rhs => rw [hc]
        rw [add_smul, add_smul, mul_smul, mul_smul, hT_add, hcoe, hcoe, hcoe, hcoe,
          hT_smulR, hT_smulR, hT_I] }
  have hT_symm : T.IsSymmetric := by
    intro u v
    change inner ℂ (Tfun u) v = inner ℂ u (Tfun v)
    rw [AlmostComplexStructure.complexInnerProductSpace_inner,
      AlmostComplexStructure.complexInnerProductSpace_inner]
    have hre : inner ℝ (Tfun u) v = inner ℝ u (Tfun v) := by
      rw [hT_inner, real_inner_comm, hT_inner, hα_symm]
    have him : inner ℝ ((J.almostComplexStructureAt x).toLinearMap (Tfun u)) v =
        inner ℝ ((J.almostComplexStructureAt x).toLinearMap u) (Tfun v) := by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        ← hT_J, hT_inner, real_inner_comm, hT_inner, hα_symm]
    congr 1
    · exact congrArg Complex.ofReal hre
    · exact congrArg (Complex.I * Complex.ofReal ·) him
  have hnT : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n :=
    finrank_complex_tangentSpace hσ hn x
  let e : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) := hT_symm.eigenvectorBasis hnT
  let lam : Fin n → ℝ := hT_symm.eigenvalues hnT
  have heig (i : Fin n) : Tfun (e i) = lam i • e i := by
    have h := hT_symm.apply_eigenvectorBasis hnT i
    change Tfun (e i) = (lam i : ℂ) • e i at h
    rwa [← Complex.coe_algebraMap, algebraMap_smul] at h
  let b := realOrthonormalBasisOfUnitary hσ hn x e
  have hb0 (i : Fin n) : b (i, 0) = e i := realOrthonormalBasisOfUnitary_zero hσ hn x e i
  have hb1 (i : Fin n) : b (i, 1) = J x (e i) := realOrthonormalBasisOfUnitary_one hσ hn x e i
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hα00 (i j : Fin n) : α.1 x ![b (i, 0), b (j, 0)] = 0 := by
    have hJ : -(J x (b (j, 1))) = b (j, 0) := by rw [hb1, hb0, J.apply_apply, neg_neg]
    rw [← SmoothBundleForm.eval₂_apply, ← hJ, SmoothBundleForm.eval₂_neg_right, ← hT_inner,
      hb0 i, heig i, real_inner_smul_left, ← hb0 i, horth (i, 0) (j, 1)]
    simp
  refine ⟨b, lam, fun i ↦ by rw [hb0, hb1], isDiagTwoForm_kahler_of_unitary hσ hn x e,
    ⟨hα00, fun i j ↦ ?_, fun i j ↦ ?_⟩, orientation_interleave_of_unitary hσ hn x e⟩
  · simp only [OrthonormalBasis.coe_toBasis]
    rw [hb1, hb1, ← SmoothBundleForm.eval₂_apply,
      SmoothTwoForm.invariant_iff.mp hα x (e i) (e j), SmoothBundleForm.eval₂_apply,
      ← hb0, ← hb0]
    exact hα00 i j
  · simp only [OrthonormalBasis.coe_toBasis]
    rw [← SmoothBundleForm.eval₂_apply, hb1 j, ← hT_inner, hb0 i, heig i,
      real_inner_smul_left, ← hb0 i, ← hb0 j, horth (i, 0) (j, 0)]
    simp

end UnitaryDiagonalization

/-! ### Part 3: Kähler trace and the coordinate-free `i∂∂̄`–Laplacian identity -/

section KahlerTrace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The bilinear form `(u, v) ↦ α(u, J_M v)` associated to a smooth real `2`-form `α`. -/
def twoFormJBiLinear (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) where
  toFun u :=
    { toFun := fun v ↦ α.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v)
      map_add' := fun v₁ v₂ ↦ by
        change α.eval₂ x u
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x (v₁ + v₂)) = _
        rw [map_add]; exact SmoothBundleForm.eval₂_add_right α x u _ _
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        change α.eval₂ x u
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x (r • v)) = _
        rw [map_smul]; exact SmoothBundleForm.eval₂_smul_right α x r u _ }
  map_add' u₁ u₂ := by
    ext v; exact SmoothBundleForm.eval₂_add_left α x u₁ u₂ _
  map_smul' r u := by
    ext v; simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact SmoothBundleForm.eval₂_smul_left α x r u _

omit [FiniteDimensional ℂ E] in
@[simp]
theorem twoFormJBiLinear_apply (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    twoFormJBiLinear α x u v =
      α.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := rfl

/-- The Kähler trace `tr_σ α = (1/2) tr_{g_σ}(u, v ↦ α(u, J_M v))`.
On a unitary frame `(e_i, J e_i)`, this equals `∑_i α(e_i, J e_i)`. -/
def kahlerTrace (hσ : σ.IsKahlerForm E) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : ℝ :=
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  (2⁻¹ : ℝ) * bilinFormTrace (twoFormJBiLinear α x)

@[simp]
theorem kahlerTrace_zero (hσ : σ.IsKahlerForm E) (x : M) :
    kahlerTrace hσ (0 : SmoothTwoForm 𝓘(ℝ, E) M) x = 0 := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  have h0 : twoFormJBiLinear (0 : SmoothTwoForm 𝓘(ℝ, E) M) x = 0 := by
    ext u v; rw [twoFormJBiLinear_apply, SmoothBundleForm.eval₂_apply]; rfl
  simp [kahlerTrace, h0]

@[simp]
theorem kahlerTrace_add (hσ : σ.IsKahlerForm E) (α β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerTrace hσ (α + β) x = kahlerTrace hσ α x + kahlerTrace hσ β x := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  have hadd : twoFormJBiLinear (α + β) x = twoFormJBiLinear α x + twoFormJBiLinear β x := by
    ext u v
    simp only [LinearMap.add_apply, twoFormJBiLinear_apply]
    exact SmoothBundleForm.eval₂_add α β x u _
  simp only [kahlerTrace, hadd, map_add, mul_add]

@[simp]
theorem kahlerTrace_sub (hσ : σ.IsKahlerForm E) (α β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerTrace hσ (α - β) x = kahlerTrace hσ α x - kahlerTrace hσ β x := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  have hsub : twoFormJBiLinear (α - β) x = twoFormJBiLinear α x - twoFormJBiLinear β x := by
    ext u v
    simp only [LinearMap.sub_apply, twoFormJBiLinear_apply]
    rw [sub_eq_add_neg, SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_neg, ← sub_eq_add_neg]
  simp only [kahlerTrace, hsub, map_sub, mul_sub]

@[simp]
theorem kahlerTrace_smul (hσ : σ.IsKahlerForm E) (c : ℝ) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerTrace hσ (c • α) x = c * kahlerTrace hσ α x := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  have hsmul : twoFormJBiLinear (c • α) x = c • twoFormJBiLinear α x := by
    ext u v
    simp only [LinearMap.smul_apply, twoFormJBiLinear_apply]
    exact SmoothForm.eval₂_smul c α x u _
  simp only [kahlerTrace, hsmul, map_smul, smul_eq_mul]
  ring

/-- In any unitary real orthonormal basis `b` (`b (i, 1) = J_M (b (i, 0))`), the Kähler trace of
a `J_M`-invariant two-form `α` is `∑ i, α(b (i, 0), b (i, 1))`. -/
theorem kahlerTrace_eq_sum_unitary (hσ : σ.IsKahlerForm E) {n : ℕ}
    {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M)
    (b : let _ := kahlerRiemannianBundle hσ
      OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))) :
    kahlerTrace hσ α x = ∑ i : Fin n, α.eval₂ x (b (i, 0)) (b (i, 1)) := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [kahlerTrace, bilinFormTrace_eq_sum (twoFormJBiLinear α x) b, Fintype.sum_prod_type]
  have hpair (i : Fin n) :
      ∑ a : Fin 2, twoFormJBiLinear α x (b (i, a)) (b (i, a)) =
        2 * α.eval₂ x (b (i, 0)) (b (i, 1)) := by
    rw [Fin.sum_univ_two]
    simp only [twoFormJBiLinear_apply, ← hb i]
    have h1 : α.eval₂ x (J x (b (i, 0))) (J x (J x (b (i, 0)))) =
        α.eval₂ x (b (i, 0)) (J x (b (i, 0))) :=
      SmoothTwoForm.invariant_iff.mp hα x (b (i, 0)) (J x (b (i, 0)))
    rw [hb i, h1]; ring
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-- The Kähler trace `kahlerTrace hσ α : M → ℝ` of any smooth two-form `α` is `C^∞`. -/
theorem contMDiff_kahlerTrace (hσ : σ.IsKahlerForm E) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (kahlerTrace hσ α) := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hinf1 : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    simpa only [hinf1] using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  intro x₀
  have hmem : x₀ ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source E x₀
  have hnhds : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet ∈ 𝓝 x₀ :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds hmem
  have hframe (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y))
        x₀ :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓘(ℝ, E)) (n := ∞) x₀ i).contMDiffAt hnhds
  have hB_eval (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun y ↦ α.eval₂ y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y)
          (J y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ j y))) x₀ := by
    have hJframe : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y
          (J y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ j y))) x₀ :=
      J.toEndomorphism.contMDiff.contMDiffAt.clm_bundle_apply (hframe j)
    have hα_sec : ContMDiffAt 𝓘(ℝ, E)
        (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z [⋀^Fin 2]→L[ℝ] ℝ) y
          (α.toContMDiffSection y)) x₀ :=
      α.toContMDiffSection.contMDiff.contMDiffAt
    have happ := hα_sec.continuousAlternatingMap_bundle_apply
      (v := fun a : Fin 2 ↦ ![fun y ↦ Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y,
        fun y ↦ J y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ j y)] a)
      (fun a ↦ by
        fin_cases a
        · exact hframe i
        · exact hJframe)
    have hproj :=
      ((Bundle.contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, E)) (IB := 𝓘(ℝ, E)) (n := ∞)).mp happ).2
    refine hproj.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    dsimp only
    rw [SmoothBundleForm.eval₂_apply]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', SmoothForm.toContMDiffSection_apply,
      Bundle.Trivial.trivialization_apply]
    congr 1; funext a; fin_cases a <;> rfl
  have hsum_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y ↦ (2⁻¹ : ℝ) * ∑ i, ∑ j,
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀ y i j *
          α.eval₂ y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y)
            (J y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ j y))) x₀ := by
    refine contMDiffAt_const.mul (ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦ ?_)
    have hinv := (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry
      (I := 𝓘(ℝ, E)) (n := ∞) x₀ i j).contMDiffAt hnhds
    exact hinv.mul (hB_eval i j)
  refine hsum_sm.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) y
  let by_ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).basisAt (Module.finBasis ℝ E) hy
  have hby (i : Fin (Module.finrank ℝ E)) :
      by_ i = Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y := by
    rw [TauCeti.Manifold.basisAt_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  have hgram : Matrix.gram ℝ by_ = Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) x₀ y := by
    ext i j; simp [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hby]
  rw [kahlerTrace, bilinFormTrace_eq_sum_inv_gram (twoFormJBiLinear α y) by_, hgram]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Riemannian.Tensor.chartInvGramMatrix_def, twoFormJBiLinear_apply, hby, hby]

/-- Pointwise top-form ratio of `α ∧ σ^m` against the Kähler Riemannian volume form in complex
dimension `m + 1`: `topFormRatio o (α ∧ σ^m) x = m! * kahlerTrace hσ α x`. -/
theorem topFormRatio_wedge_wedgePow_eq (hσ : σ.IsKahlerForm E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) :
    let _ := kahlerRiemannianBundle hσ
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m))).1 x =
      (m.factorial : ℝ) * kahlerTrace hσ α x := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  dsimp only
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  obtain ⟨b, lam, hbJ, hσdiag, _, hor⟩ := exists_unitaryBasis_isDiag hσ hm hα x
  set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
  rw [topFormRatio_eq_apply_of_orthonormal o _ x bInt hor, coe_reindex_interleave b,
    SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, ← OrthonormalBasis.coe_toBasis,
    pairedWedge_wedgePow_apply_interleave_of_isDiag b.toBasis (α.1 x) hσdiag,
    kahlerTrace_eq_sum_unitary hσ hα x b hbJ]
  simp only [Finset.prod_const_one, mul_one, OrthonormalBasis.coe_toBasis,
    SmoothBundleForm.eval₂_apply]

/-- **Coordinate-free `i∂∂̄`–Hessian identity**: on a Kähler manifold `(M, σ)`, for every smooth
real function `φ`,
`(i∂∂̄ φ)(u, J_M v) = (1/2) (Hess_g φ(u, v) + Hess_g φ(J_M u, J_M v))`. -/
theorem realIDelDelBar_eval₂_J (hσ : σ.IsKahlerForm E) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    (realIDelDelBar E φ).eval₂ x u (J x v) =
      (2⁻¹ : ℝ) * (TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x u v +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (J x u) (J x v)) := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hK : J.IsKahlerStructure := isKahlerStructure_ofComplexManifold hσ
  let U : Π y : M, TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E u
  let V : Π y : M, TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E v
  have hUx : U x = u := FiberBundle.extend_apply_self E u
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% V) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  let JU : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (U y)
  let JV : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (V y)
  have hJmd := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hJU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% JU) x := hJmd.clm_bundle_apply hU
  have hJV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% JV) x := hJmd.clm_bundle_apply hV
  have hlevJ {W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% W) x)
      (w : TangentSpace 𝓘(ℝ, E) x) :
      leviCivitaConnection 𝓘(ℝ, E) M (fun y ↦ J y (W y)) x w =
        J x (leviCivitaConnection 𝓘(ℝ, E) M W x w) := by
    have h0 := hK.leviCivita_hom_eq_zero x w (W x)
    rw [(leviCivitaConnection 𝓘(ℝ, E) M).hom_apply (leviCivitaConnection 𝓘(ℝ, E) M)
      hJmd hW w] at h0
    exact sub_eq_zero.mp h0
  have hφ2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x := (φ.contMDiff.of_le (by simp)).contMDiffAt
  have h_ext : (realIDelDelBar E φ).eval₂ x (U x) (JV x) =
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![JV y]) x (U x) -
        mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![U y]) x (JV x) -
        (realHalfDC E φ).1 x ![VectorField.mlieBracket 𝓘(ℝ, E) U JV x] := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    exact SmoothForm.mextDeriv_apply_one hU hJV
  have h1_fun : (fun y ↦ (realHalfDC E φ).1 y ![JV y]) =
      (2⁻¹ : ℝ) • fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (V y) := by
    funext y
    rw [realHalfDC_apply, Pi.smul_apply, smul_eq_mul]
    change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ y (J y (J y (V y))) = _
    rw [J.apply_apply, map_neg]; ring
  have h2_fun : (fun y ↦ (realHalfDC E φ).1 y ![U y]) =
      (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (JU y) := by
    funext y; rw [realHalfDC_apply, Pi.smul_apply, smul_eq_mul]
  have htors := (leviCivitaConnection 𝓘(ℝ, E) M).torsion_apply hU hJV
  rw [torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)] at htors
  have hbrack : VectorField.mlieBracket 𝓘(ℝ, E) U JV x =
      leviCivitaConnection 𝓘(ℝ, E) M JV x (U x) - leviCivitaConnection 𝓘(ℝ, E) M U x (JV x) := by
    have h0 : leviCivitaConnection 𝓘(ℝ, E) M JV x (U x) -
        leviCivitaConnection 𝓘(ℝ, E) M U x (JV x) - VectorField.mlieBracket 𝓘(ℝ, E) U JV x = 0 := by
      simpa using htors.symm
    exact (sub_eq_zero.mp h0).symm
  have hJbrack : J x (VectorField.mlieBracket 𝓘(ℝ, E) U JV x) =
      -(leviCivitaConnection 𝓘(ℝ, E) M V x (U x)) -
        leviCivitaConnection 𝓘(ℝ, E) M JU x (JV x) := by
    rw [hbrack]
    change J.toEndomorphism x _ = _
    rw [map_sub]
    change J x (leviCivitaConnection 𝓘(ℝ, E) M JV x (U x)) -
      J x (leviCivitaConnection 𝓘(ℝ, E) M U x (JV x)) = _
    rw [hlevJ hV (U x), J.apply_apply, ← hlevJ hU (JV x)]
  have h3 : (realHalfDC E φ).1 x ![VectorField.mlieBracket 𝓘(ℝ, E) U JV x] =
      (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) φ x (leviCivitaConnection 𝓘(ℝ, E) M V x (U x)) +
        mvfderiv 𝓘(ℝ, E) φ x (leviCivitaConnection 𝓘(ℝ, E) M JU x (JV x))) := by
    rw [realHalfDC_apply, hJbrack, map_sub, map_neg]; ring
  rw [h1_fun, h2_fun, mvfderiv_const_smul_field, mvfderiv_const_smul_field,
    smul_apply, smul_apply, h3] at h_ext
  have hH1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hφ2 U V hV
  have hH2 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hφ2 JV JU hJU
  have hH2_symm := TauCeti.Manifold.hessian_symm x hφ2 (J x u) (J x v)
  have hJVx : JV x = J x v := by simp [JV, hVx]
  have hJUx : JU x = J x u := by simp [JU, hUx]
  rw [hUx, hVx] at hH1; rw [hJVx, hJUx] at hH2; rw [hUx, hJVx] at h_ext
  rw [h_ext, hH1, hH2_symm, hH2]
  simp only [smul_eq_mul]
  ring

/-- **Kähler trace of `i∂∂̄ φ` equals `(1/2) Δ_g φ`**: on any Kähler manifold `(M, σ)`,
`kahlerTrace hσ (realIDelDelBar E φ) x = (1/2) * laplaceBeltrami 𝓘(ℝ, E) φ x`. -/
theorem kahlerTrace_realIDelDelBar (hσ : σ.IsKahlerForm E) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    kahlerTrace hσ (realIDelDelBar E φ) x =
      (2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  set n := Module.finrank ℂ E
  let e : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex
      (finCongr (finrank_complex_tangentSpace hσ rfl x))
  set b := realOrthonormalBasisOfUnitary hσ rfl x e
  have hbJ (i : Fin n) :
      b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)) := by
    rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
  rw [kahlerTrace_eq_sum_unitary hσ (invariant_realIDelDelBar φ) x b hbJ,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) φ x b, Fintype.sum_prod_type]
  have hterm (i : Fin n) :
      (realIDelDelBar E φ).eval₂ x (b (i, 0)) (b (i, 1)) =
        (2⁻¹ : ℝ) * ∑ a : Fin 2, TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (b (i, a)) (b (i, a)) := by
    rw [Fin.sum_univ_two, hbJ i]
    exact realIDelDelBar_eval₂_J hσ φ x (b (i, 0)) (b (i, 0))
  simp_rw [hterm, ← Finset.mul_sum]

end KahlerTrace

/-! ### Part 4: Global real `(1, 1)` `∂∂̄`-lemma -/

section DDbarLemma

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma integralTopForm_eq_zero_of_exact_succ [CompactSpace M] [T2Space M] {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (k + 1))) {α : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)}
    (hα : α ∈ exactForms 𝓘(ℝ, E) M (k + 1)) :
    integralTopForm o α.1 = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hα
  obtain ⟨θ, rfl⟩ := hα
  rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (θ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

omit [FiniteDimensional ℂ E] in
private lemma eval₂_eq_zero_of_isDiag_zero {n : ℕ} {β : SmoothTwoForm 𝓘(ℝ, E) M} {x : M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)} {lam : Fin n → ℝ}
    (hβ : IsDiagTwoForm b (β.1 x) lam) (hlam : ∀ i, lam i = 0)
    (v w : TangentSpace 𝓘(ℝ, E) x) : β.eval₂ x v w = 0 := by
  have hB : ∀ p q : Fin n × Fin 2, β.eval₂ x (b p) (b q) = 0 := by
    rintro ⟨i, a⟩ ⟨j, c⟩
    fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [SmoothBundleForm.eval₂_apply]; exact hβ.1 i j
    · rw [SmoothBundleForm.eval₂_apply, hβ.2.2 i j]; simp [hlam]
    · rw [SmoothBundleForm.eval₂_swap, SmoothBundleForm.eval₂_apply, hβ.2.2 j i]; simp [hlam]
    · rw [SmoothBundleForm.eval₂_apply]; exact hβ.2.1 i j
  have hlin : (LinearMap.mk₂ ℝ (fun y z ↦ β.eval₂ x y z)
      (fun y₁ y₂ z ↦ SmoothBundleForm.eval₂_add_left β x y₁ y₂ z)
      (fun r y z ↦ SmoothBundleForm.eval₂_smul_left β x r y z)
      (fun y z₁ z₂ ↦ SmoothBundleForm.eval₂_add_right β x y z₁ z₂)
      (fun r y z ↦ SmoothBundleForm.eval₂_smul_right β x r y z)) = 0 :=
    b.ext fun p ↦ b.ext fun q ↦ hB p q
  exact LinearMap.congr_fun (LinearMap.congr_fun hlin v) w

/-- **Global real `(1, 1)` `∂∂̄`-lemma**: on a compact connected Hausdorff Kähler manifold `(M, σ)`,
every `d`-exact `J_M`-invariant smooth real `2`-form `α` equals `realIDelDelBar E u` for some
`u ∈ C^∞(M, ℝ)`. -/
theorem exists_realIDelDelBar_eq_of_mem_exactForms [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα_exact : α ∈ exactForms 𝓘(ℝ, E) M 2)
    (hα_inv : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, α = realIDelDelBar E u := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ E) with h0 | hpos
  · refine ⟨0, SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_⟩
    have hR0 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 0 := by
      change Module.finrank ℝ E = 0
      rw [_root_.finrank_real_of_complex E, h0, mul_zero]
    have hu0 : u = 0 := Subsingleton.elim (α := TangentSpace 𝓘(ℝ, E) x)
      (h := Module.finrank_zero_iff.mp hR0) u 0
    rw [hu0, SmoothBundleForm.eval₂_zero_left, map_zero, SmoothBundleForm.eval₂_zero_left]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℂ E = m + 1 := ⟨Module.finrank ℂ E - 1, by omega⟩
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
    have htop_exact : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m)) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) :=
      cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem hα_exact
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) m))
    have hint_zero : integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m))).1 = 0 :=
      integralTopForm_eq_zero_of_exact_succ (k := 2 * m + 1) o htop_exact
    rw [integralTopForm_eq_integral_topFormRatio o
      ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge α (σ.wedgePow m))).isSmoothForm.of_le bot_le)] at hint_zero
    have htr_pt (x : M) : topFormRatio o
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m))).1 x =
        (m.factorial : ℝ) * kahlerTrace hσ α x :=
      topFormRatio_wedge_wedgePow_eq hσ hm hα_inv x
    simp_rw [htr_pt] at hint_zero
    rw [integral_const_mul] at hint_zero
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have htr_int : ∫ x, kahlerTrace hσ α x ∂riemannianVolume 𝓘(ℝ, E) M = 0 :=
      (mul_eq_zero.mp hint_zero).resolve_left hfac_ne
    let f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
      ⟨fun x ↦ 2 * kahlerTrace hσ α x, contMDiff_const.mul (contMDiff_kahlerTrace hσ α)⟩
    have hf_int : ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
      change ∫ x, 2 * kahlerTrace hσ α x ∂riemannianVolume 𝓘(ℝ, E) M = 0
      rw [integral_const_mul, htr_int, mul_zero]
    obtain ⟨u, ⟨_, hu_pde⟩, _⟩ :=
      TauCeti.Manifold.existsUnique_smooth_laplaceBeltrami_eq (I := 𝓘(ℝ, E)) f hf_int
    let u' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, u.contMDiff⟩
    refine ⟨u', ?_⟩
    set β : SmoothTwoForm 𝓘(ℝ, E) M := α - realIDelDelBar E u'
    have hβ_inv : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
      hα_inv.add (invariant_realIDelDelBar u').neg
    have hβ_exact : β ∈ exactForms 𝓘(ℝ, E) M 2 :=
      Submodule.sub_mem _ hα_exact (realIDelDelBar_mem_exactForms u')
    have hβ_tr (x : M) : kahlerTrace hσ β x = 0 := by
      rw [kahlerTrace_sub, kahlerTrace_realIDelDelBar hσ u' x]
      have hux : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u' x = 2 * kahlerTrace hσ α x :=
        hu_pde x
      rw [hux]; ring
    suffices hβ0 : β = 0 by exact sub_eq_zero.mp hβ0
    cases m with
    | zero =>
      refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
      obtain ⟨b, lam, hbJ, _, hβdiag, _⟩ := exists_unitaryBasis_isDiag hσ hm hβ_inv x
      have hlam0 : ∀ i : Fin 1, lam i = 0 := fun i ↦ by
        fin_cases i
        have ht := hβ_tr x
        rw [kahlerTrace_eq_sum_unitary hσ hβ_inv x b hbJ, Fin.sum_univ_one,
          SmoothBundleForm.eval₂_apply] at ht
        have h0 := hβdiag.2.2 0 0
        simp only [↓reduceIte, OrthonormalBasis.coe_toBasis] at h0
        rwa [h0] at ht
      rw [eval₂_eq_zero_of_isDiag_zero hβdiag hlam0 v w, SmoothBundleForm.eval₂_apply]; rfl
    | succ d =>
      let Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (d + 2)) :=
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 + 2 * d) = 2 * (d + 2))
          (SmoothForm.wedge β (SmoothForm.wedge β (σ.wedgePow d)))
      have hβ_closed : β ∈ closedForms 𝓘(ℝ, E) M 2 :=
        exactForms_le_closedForms 𝓘(ℝ, E) 2 hβ_exact
      have hσd_closed : σ.wedgePow d ∈ closedForms 𝓘(ℝ, E) M (2 * d) :=
        SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) d
      have hΩ_exact : Ω ∈ exactForms 𝓘(ℝ, E) M (2 * (d + 2)) :=
        cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem hβ_exact
          (SmoothForm.wedge_mem_closedForms hβ_closed hσd_closed))
      have hintΩ : integralTopForm o Ω.1 = 0 :=
        integralTopForm_eq_zero_of_exact_succ (k := 2 * (d + 1) + 1) o hΩ_exact
      rw [integralTopForm_eq_integral_topFormRatio o (Ω.isSmoothForm.of_le bot_le)] at hintΩ
      have hdiag_val (x : M)
          (b : OrthonormalBasis (Fin (d + 2) × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
          (lam : Fin (d + 2) → ℝ)
          (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
          (hσd : IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1))
          (hβd : IsDiagTwoForm b.toBasis (β.1 x) lam)
          (hor : (b.reindex (finProdFinEquiv.trans
            (finCongr (Nat.mul_comm (d + 2) 2)))).toBasis.orientation = o.orientationAt x) :
          topFormRatio o Ω.1 x = -(d.factorial : ℝ) * ∑ i : Fin (d + 2), lam i ^ 2 := by
        set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (d + 2) 2)))
        have hsum0 : ∑ i : Fin (d + 2), lam i = 0 := by
          have ht := hβ_tr x
          rw [kahlerTrace_eq_sum_unitary hσ hβ_inv x b hbJ] at ht
          have hlam_i (i : Fin (d + 2)) : β.eval₂ x (b (i, 0)) (b (i, 1)) = lam i := by
            rw [SmoothBundleForm.eval₂_apply]
            have h := hβd.2.2 i i
            simp only [↓reduceIte, OrthonormalBasis.coe_toBasis] at h; exact h
          simpa only [hlam_i] using ht
        rw [topFormRatio_eq_apply_of_orthonormal o Ω.1 x bInt hor, coe_reindex_interleave b]
        simp only [Ω, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
          RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply]
        rw [← OrthonormalBasis.coe_toBasis,
          pairedWedge_self_wedgePow_apply_interleave_of_isDiag b.toBasis hβd hσd, hsum0]
        ring
      have hratio_neg (x : M) : 0 ≤ -topFormRatio o Ω.1 x := by
        obtain ⟨b, lam, hbJ, hσd, hβd, hor⟩ := exists_unitaryBasis_isDiag hσ hm hβ_inv x
        rw [hdiag_val x b lam hbJ hσd hβd hor, neg_mul, neg_neg]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hcont : Continuous (fun x ↦ -topFormRatio o Ω.1 x) :=
        (continuous_topFormRatio o (Ω.isSmoothForm.of_le bot_le)).neg
      have hint_neg : ∫ x, (-topFormRatio o Ω.1 x) ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
        rw [integral_neg, hintΩ, neg_zero]
      have hae := (integral_eq_zero_iff_of_nonneg hratio_neg
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_neg
      have hall : ∀ x : M, topFormRatio o Ω.1 x = 0 := fun x ↦
        neg_eq_zero.mp (congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x)
      refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
      obtain ⟨b, lam, hbJ, hσd, hβd, hor⟩ := exists_unitaryBasis_isDiag hσ hm hβ_inv x
      have hval := hall x
      rw [hdiag_val x b lam hbJ hσd hβd hor] at hval
      have hsq0 : ∑ i : Fin (d + 2), lam i ^ 2 = 0 := by
        have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        exact (mul_eq_zero.mp hval).resolve_left (neg_ne_zero.mpr hfac)
      have hlam0 (i : Fin (d + 2)) : lam i = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (lam j))).mp
          hsq0 i (Finset.mem_univ i))
      rw [eval₂_eq_zero_of_isDiag_zero hβd hlam0 v w, SmoothBundleForm.eval₂_apply]; rfl

/-- Two closed `J_M`-invariant real `2`-forms in the same degree-`2` de Rham cohomology class on a
compact connected Hausdorff Kähler manifold differ by `realIDelDelBar E u` for some smooth `u`. -/
theorem exists_sub_eq_realIDelDelBar_of_deRhamCohomology_eq [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hσ : σ.IsKahlerForm E) {α₁ α₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h₁_closed : α₁.IsClosed) (h₂_closed : α₂.IsClosed)
    (h₁_inv : α₁.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (h₂_inv : α₂.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hclass : deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨α₁, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp h₁_closed)⟩ =
      deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨α₂, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp h₂_closed)⟩) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, α₁ - α₂ = realIDelDelBar E u := by
  have hexact : α₁ - α₂ ∈ exactForms 𝓘(ℝ, E) M 2 := by
    let c₁ : closedForms 𝓘(ℝ, E) M 2 :=
      ⟨α₁, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp h₁_closed)⟩
    let c₂ : closedForms 𝓘(ℝ, E) M 2 :=
      ⟨α₂, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp h₂_closed)⟩
    change (c₁ - c₂).1 ∈ exactForms 𝓘(ℝ, E) M 2
    rw [← deRhamCohomology.mk_eq_zero_iff (I := 𝓘(ℝ, E)) (k := 2) (c₁ - c₂)]
    rw [map_sub, hclass, sub_self]
  exact exists_realIDelDelBar_eq_of_mem_exactForms hσ hexact (h₁_inv.add h₂_inv.neg)

end DDbarLemma

/-! ### Part 5: Calabi uniqueness -/

section CalabiUniqueness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [FiniteDimensional ℂ E] in
private lemma wedge_cast_left_apply {a a' b : ℕ} (h : a = a')
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) (β : SmoothForm 𝓘(ℝ, E) M ℝ b) (x : M)
    (v : Fin (a' + b) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h α) β).1 x v =
      (SmoothForm.wedge α β).1 x (v ∘ Fin.cast (congrArg (· + b) h)) := by
  subst h; rfl

omit [FiniteDimensional ℂ E] in
private lemma wedge_cast_right_apply {a b b' : ℕ} (h : b = b')
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) (β : SmoothForm 𝓘(ℝ, E) M ℝ b) (x : M)
    (v : Fin (a + b') → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge α (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h β)).1 x v =
      (SmoothForm.wedge α β).1 x (v ∘ Fin.cast (congrArg (a + ·) h)) := by
  subst h; rfl

omit [FiniteDimensional ℂ E] in
private lemma wedgePow_cast {a b : ℕ} (h : a = b) (τ : SmoothTwoForm 𝓘(ℝ, E) M) :
    τ.wedgePow b = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (congrArg (2 * ·) h) (τ.wedgePow a) := by
  subst h; rfl

private lemma pairedWedge_castAlt_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b b' c : ℕ} (hb : b = b') (hc1 : a + b' = c) (hc2 : a + b = c)
    (α : V [⋀^Fin a]→L[ℝ] ℝ) (β : V [⋀^Fin b]→L[ℝ] ℝ) (v : Fin c → V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (castAlt hb β) (v ∘ Fin.cast hc1) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β (v ∘ Fin.cast hc2) := by
  subst hb; rfl

omit [FiniteDimensional ℂ E] in
private lemma mvfderiv_eq_zero_of_beta_sum_eq_zero
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    {m : ℕ} {x : M} {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (b : OrthonormalBasis (Fin (m + 1) × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hbJ : ∀ i, b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)))
    (hβ_pair : ∀ u : TangentSpace 𝓘(ℝ, E) x,
      β.1 x ![u, SmoothAlmostComplexStructure.ofComplexManifold E M x u] =
        (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) φ x u ^ 2 +
          mvfderiv 𝓘(ℝ, E) φ x
            (SmoothAlmostComplexStructure.ofComplexManifold E M x u) ^ 2))
    (hsum_zero : ∑ i : Fin (m + 1), β.1 x ![b (i, 0), b (i, 1)] = 0) :
    ∀ u : TangentSpace 𝓘(ℝ, E) x, mvfderiv 𝓘(ℝ, E) φ x u = 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hb_vanish (p : Fin (m + 1) × Fin 2) : mvfderiv 𝓘(ℝ, E) φ x (b p) = 0 := by
    rcases p with ⟨i, a⟩
    have hbi : β.1 x ![b (i, 0), b (i, 1)] = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
        rw [hbJ j, hβ_pair]; positivity)).mp hsum_zero i (Finset.mem_univ i)
    rw [hbJ i, hβ_pair] at hbi
    have hsq : mvfderiv 𝓘(ℝ, E) φ x (b (i, 0)) ^ 2 +
        mvfderiv 𝓘(ℝ, E) φ x (J x (b (i, 0))) ^ 2 = 0 := by linarith
    have ha0 : mvfderiv 𝓘(ℝ, E) φ x (b (i, 0)) = 0 :=
      sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x (b (i, 0))),
          sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x (J x (b (i, 0))))])
    have ha1 : mvfderiv 𝓘(ℝ, E) φ x (J x (b (i, 0))) = 0 :=
      sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x (b (i, 0))),
          sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x (J x (b (i, 0))))])
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact ha0
    · rw [hbJ i]; exact ha1
  intro u
  rw [← b.toBasis.sum_repr u, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_smul, OrthonormalBasis.coe_toBasis, hb_vanish p, smul_zero]

omit [FiniteDimensional ℂ E] in
private lemma wedgePow_sub_eq_sum_wedge {τ₁ τ₀ : SmoothTwoForm 𝓘(ℝ, E) M} (m : ℕ) :
    τ₁.wedgePow (m + 1) - τ₀.wedgePow (m + 1) =
      ∑ k : Fin (m + 1),
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
          (SmoothForm.wedge (τ₁ - τ₀)
            (SmoothForm.wedge (τ₁.wedgePow k.1) (τ₀.wedgePow (m - k.1)))) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    ext x v
    simp only [SmoothForm.cast_apply, Submodule.coe_sub, Pi.sub_apply, SmoothForm.coe_wedge,
      RoughForm.wedge_def, RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply]
    have h1 : (τ₁.1 x).wedgePow 1 = τ₁.1 x := by
      have h := congrArg (fun f : SmoothTwoForm 𝓘(ℝ, E) M ↦ f.1 x) τ₁.wedgePow_one_twoForm
      simpa only [SmoothForm.wedgePow_apply] using h
    have h0 : (τ₀.1 x).wedgePow 1 = τ₀.1 x := by
      have h := congrArg (fun f : SmoothTwoForm 𝓘(ℝ, E) M ↦ f.1 x) τ₀.wedgePow_one_twoForm
      simpa only [SmoothForm.wedgePow_apply] using h
    have : IsEmpty (Fin (2 * 0 + 2 * 0)) := Fin.isEmpty
    have hw0 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((τ₁.1 x).wedgePow 0) ((τ₀.1 x).wedgePow 0) =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x)
          (ι := Fin (2 * 0 + 2 * 0)) (1 : ℝ) := by
      ext w; rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]; simp
    rw [h1, h0]
    change (τ₁.1 x - τ₀.1 x) v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (τ₁.1 x - τ₀.1 x)
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((τ₁.1 x).wedgePow 0) ((τ₀.1 x).wedgePow 0))
        (v ∘ Fin.cast (by omega : 2 + (2 * 0 + 2 * 0) = 2 * (0 + 1)))
    rw [hw0, ContinuousAlternatingMap.pairedWedge_apply_zero_right]; simp
  | succ m ih =>
    have hsplit : τ₁.wedgePow (m + 2) - τ₀.wedgePow (m + 2) =
        SmoothForm.wedge (τ₁.wedgePow (m + 1) - τ₀.wedgePow (m + 1)) τ₀ +
          SmoothForm.wedge (τ₁.wedgePow (m + 1)) (τ₁ - τ₀) := by
      rw [τ₁.wedgePow_succ (m + 1), τ₀.wedgePow_succ (m + 1), map_sub, LinearMap.sub_apply,
        map_sub]; abel
    rw [hsplit, ih, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext x v
      rw [SmoothForm.cast_apply, wedge_cast_left_apply, SmoothForm.wedge_assoc_apply]
      have hpow : τ₀.wedgePow (m + 1 - k.1) =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * (m - k.1) + 2 = 2 * (m + 1 - k.1))
            (SmoothForm.wedge (τ₀.wedgePow (m - k.1)) τ₀) := by
        rw [wedgePow_cast (by omega : (m - k.1) + 1 = m + 1 - k.1) τ₀,
          τ₀.wedgePow_succ (m - k.1)]
      have hinner : SmoothForm.wedge (SmoothForm.wedge (τ₁.wedgePow k.1)
          (τ₀.wedgePow (m - k.1))) τ₀ =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * k.1 + 2 * (m + 1 - k.1) = 2 * k.1 + 2 * (m - k.1) + 2)
            (SmoothForm.wedge (τ₁.wedgePow k.1) (τ₀.wedgePow (m + 1 - k.1))) := by
        ext y w
        rw [SmoothForm.wedge_assoc_apply, SmoothForm.cast_apply, hpow, wedge_cast_right_apply]
        congr 1
      rw [hinner, wedge_cast_right_apply]
      congr 1
    · ext x v
      simp only [Fin.val_last, SmoothForm.cast_apply]
      have hcomm := SmoothForm.wedge_comm (τ₁.wedgePow (m + 1)) (τ₁ - τ₀) x v
      have hev : (-1 : ℝ) ^ (2 * (m + 1) * 2) = 1 := Even.neg_one_pow ⟨2 * (m + 1), by ring⟩
      rw [hev, one_smul] at hcomm
      have h0 : SmoothForm.wedge (τ₁.wedgePow (m + 1)) (τ₀.wedgePow (m + 1 - (m + 1))) =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * (m + 1) = 2 * (m + 1) + 2 * (m + 1 - (m + 1)))
            (τ₁.wedgePow (m + 1)) := by
        rw [wedgePow_cast (by omega : 0 = m + 1 - (m + 1)) τ₀]
        ext y w
        rw [SmoothForm.cast_apply, wedge_cast_right_apply, SmoothForm.coe_wedge,
          RoughForm.wedge_def, RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply,
          ContinuousAlternatingMap.pairedWedge_apply_zero_right]
        simp
      rw [hcomm, h0, wedge_cast_right_apply]
      congr 1

/-- **Calabi uniqueness (potential form)**: on a compact connected Hausdorff Kähler manifold
`(M, σ)` of complex dimension `n`, if `τ = σ + i∂∂̄ φ` is Kähler and `τ^n = σ^n`, then `φ` is
constant on `M`. -/
theorem eq_const_of_perturbedForm_wedgePow_eq [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ : (σ.perturbedForm φ).IsKahlerForm E)
    (heq : (σ.perturbedForm φ).wedgePow n = σ.wedgePow n) :
    ∃ c : ℝ, ∀ x : M, φ x = c := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  suffices hclosed : SmoothForm.ofFunction φ ∈ closedForms 𝓘(ℝ, E) M 0 by
    have hlc := (mem_closedForms_zero_iff 𝓘(ℝ, E) (SmoothForm.ofFunction φ)).mp hclosed
    have hlc' : IsLocallyConstant (fun x ↦ φ x) := by
      simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hlc
    obtain ⟨c, hc⟩ := hlc'.exists_eq_const
    exact ⟨c, fun x ↦ congrFun hc x⟩
  rw [mem_closedForms]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · ext x v
    have hR0 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 0 := by
      change Module.finrank ℝ E = 0
      rw [_root_.finrank_real_of_complex E, hn, mul_zero]
    have hv0 : v 0 = 0 := Subsingleton.elim (α := TangentSpace 𝓘(ℝ, E) x)
      (h := Module.finrank_zero_iff.mp hR0) (v 0) 0
    rw [SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, hv0, map_zero]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    set τ := σ.perturbedForm φ
    let β : SmoothTwoForm 𝓘(ℝ, E) M :=
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) (realHalfDC E φ)
    let Θ (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k.1 + 2 * (m - k.1)) :=
      SmoothForm.wedge (τ.wedgePow k.1) (σ.wedgePow (m - k.1))
    let term (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
        (SmoothForm.wedge β (Θ k))
    have hΘ_closed (k : Fin (m + 1)) : Θ k ∈ closedForms 𝓘(ℝ, E) M (2 * k.1 + 2 * (m - k.1)) :=
      SmoothForm.wedge_mem_closedForms
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) τ).mpr (τ.isClosed_def.mp hτ.isClosed)) k.1)
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (m - k.1))
    have hstokes (k : Fin (m + 1)) :
        term k + LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
            (SmoothForm.wedge (SmoothForm.funSMulₗ φ (τ - σ)) (Θ k)) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
      rw [← map_add, ← LinearMap.add_apply, ← map_add]
      have hsub : τ - σ = realIDelDelBar E φ := σ.perturbedForm_sub_self φ
      rw [hsub, ← funSMul_realHalfDC_mextDeriv φ φ]
      exact cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem
        (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩) (hΘ_closed k))
    have hsum_exact : ∑ k : Fin (m + 1), term k ∈ exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
      have hsum_all : ∑ k : Fin (m + 1),
          (term k + LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
            (SmoothForm.wedge (SmoothForm.funSMulₗ φ (τ - σ)) (Θ k))) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) :=
        Submodule.sum_mem _ fun k _ ↦ hstokes k
      have hrest : ∑ k : Fin (m + 1),
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
            (SmoothForm.wedge (SmoothForm.funSMulₗ φ (τ - σ)) (Θ k)) = 0 := by
        have hpull (k : Fin (m + 1)) :
            LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
              (SmoothForm.wedge (SmoothForm.funSMulₗ φ (τ - σ)) (Θ k)) =
            SmoothForm.funSMulₗ φ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1))
              (SmoothForm.wedge (τ - σ) (Θ k))) := by
          ext x v
          simp only [SmoothForm.cast_apply, SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ,
            RoughForm.wedge_def, RoughForm.wedgeWith_apply',
            ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply]
        simp_rw [hpull]
        rw [← map_sum, ← wedgePow_sub_eq_sum_wedge m, heq, sub_self, map_zero]
      rw [Finset.sum_add_distrib, hrest, add_zero] at hsum_all
      exact hsum_all
    have hsum_int : ∫ x, ∑ k : Fin (m + 1), topFormRatio o (term k).1 x
        ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
      have h0 := integralTopForm_eq_zero_of_exact_succ (k := 2 * m + 1) o hsum_exact
      rw [integralTopForm_eq_integral_topFormRatio o
        ((∑ k : Fin (m + 1), term k).isSmoothForm.of_le bot_le)] at h0
      have hlin (x : M) : topFormRatio o (∑ k : Fin (m + 1), term k).1 x =
          ∑ k : Fin (m + 1), topFormRatio o (term k).1 x := by
        let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
        let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) :=
          kahlerTangent_finiteDimensional hσ x
        let e : OrthonormalBasis (Fin (m + 1)) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
          (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex
            (finCongr (finrank_complex_tangentSpace hσ hn x))
        set b := realOrthonormalBasisOfUnitary hσ hn x e
        set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
        have hor := orientation_interleave_of_unitary hσ hn x e
        rw [topFormRatio_eq_apply_of_orthonormal o _ x bInt hor]
        simp_rw [topFormRatio_eq_apply_of_orthonormal o _ x bInt hor]
        simp [Finset.sum_apply]
      simpa only [hlin] using h0
    have hβ_pair (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
        β.1 x ![u, SmoothAlmostComplexStructure.ofComplexManifold E M x u] =
          (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) φ x u ^ 2 +
            mvfderiv 𝓘(ℝ, E) φ x
              (SmoothAlmostComplexStructure.ofComplexManifold E M x u) ^ 2) := by
      let J := SmoothAlmostComplexStructure.ofComplexManifold E M
      change (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))
        (realHalfDC E φ)).1 x ![u, J x u] = _
      rw [SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, mextDerivₗ_apply,
        SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg]
      simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
      ring
    have hterm_nonneg (k : Fin (m + 1)) (x : M) : 0 ≤ topFormRatio o (term k).1 x := by
      obtain ⟨b, lam, hbJ, hσdiag, hτdiag, hor⟩ := exists_unitaryBasis_isDiag hσ hn hτ.invariant x
      set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
      have hlam_nonneg (i : Fin (m + 1)) : 0 ≤ lam i := by
        have hpos_i := SmoothTwoForm.tames_iff.mp hτ.tames x (b (i, 0)) (b.orthonormal.ne_zero _)
        have h := hτdiag.2.2 i i
        simp only [↓reduceIte, OrthonormalBasis.coe_toBasis] at h
        rw [← hbJ i, SmoothBundleForm.eval₂_apply] at hpos_i
        linarith
      have hβ_nonneg (i : Fin (m + 1)) : 0 ≤ β.1 x ![b (i, 0), b (i, 1)] := by
        rw [hbJ i, hβ_pair]; positivity
      let e : Fin (k.1 + (m - k.1) + 1) ≃ Fin (m + 1) := finCongr (by omega)
      let b' : Module.Basis (Fin (k.1 + (m - k.1) + 1) × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
        b.toBasis.reindex (Equiv.prodCongr e.symm (Equiv.refl (Fin 2)))
      have hβ' (i : Fin (k.1 + (m - k.1) + 1)) : 0 ≤ β.1 x ![b' (i, 0), b' (i, 1)] := by
        simpa [b', e] using hβ_nonneg (e i)
      have hτ' : IsDiagTwoForm b' (τ.1 x) (fun i ↦ lam (e i)) := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
        · simpa [b', e] using hτdiag.1 (e i) (e j)
        · simpa [b', e] using hτdiag.2.1 (e i) (e j)
        · have hinj : e i = e j ↔ i = j := e.apply_eq_iff_eq
          simpa [b', e, hinj] using hτdiag.2.2 (e i) (e j)
      have hσ' : IsDiagTwoForm b' (σ.1 x) (fun _ ↦ 1) := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
        · simpa [b', e] using hσdiag.1 (e i) (e j)
        · simpa [b', e] using hσdiag.2.1 (e i) (e j)
        · have hinj : e i = e j ↔ i = j := e.apply_eq_iff_eq
          simpa [b', e, hinj] using hσdiag.2.2 (e i) (e j)
      rw [topFormRatio_eq_apply_of_orthonormal o (term k).1 x bInt hor, coe_reindex_interleave b]
      simp only [term, Θ, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
        RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply]
      have hcast_eq :
          interleave b ∘ Fin.cast (by omega : 2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (m + 1)) =
          interleave b' ∘ Fin.cast (by omega :
            2 + (2 * k.1 + 2 * (m - k.1)) = 2 * (k.1 + (m - k.1) + 1)) := by
        funext r
        simp only [Function.comp_apply, interleave_apply, b', e, Module.Basis.reindex_apply,
          Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
          OrthonormalBasis.coe_toBasis]
        congr 1
      rw [hcast_eq]
      exact pairedWedge_wedgePow_wedgePow_nonneg_of_isDiag b' hβ' hτ'
        (fun i ↦ hlam_nonneg (e i)) hσ' (fun _ ↦ zero_le_one)
    have hcont_sum : Continuous (fun x ↦ ∑ k : Fin (m + 1), topFormRatio o (term k).1 x) := by
      have hfin : ∀ s : Finset (Fin (m + 1)),
          Continuous (fun x ↦ ∑ k ∈ s, topFormRatio o (term k).1 x) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s ha ih =>
          refine Continuous.congr ?_ (fun x ↦ (Finset.sum_cons ha).symm)
          exact (continuous_topFormRatio o ((term a).isSmoothForm.of_le bot_le)).add ih
      exact hfin Finset.univ
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg k x)
      (hcont_sum.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsum_int
    have hall := congrFun ((hcont_sum.ae_eq_iff_eq _ continuous_zero).mp hae)
    have hterm0 (x : M) : topFormRatio o (term 0).1 x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nonneg k x)).mp (hall x) 0
        (Finset.mem_univ 0)
    ext x v
    have hgrad0 : ∀ u : TangentSpace 𝓘(ℝ, E) x, mvfderiv 𝓘(ℝ, E) φ x u = 0 := by
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
      let e : OrthonormalBasis (Fin (m + 1)) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
        (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex
          (finCongr (finrank_complex_tangentSpace hσ hn x))
      set b := realOrthonormalBasisOfUnitary hσ hn x e
      set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
      have hbJ (i : Fin (m + 1)) :
          b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)) := by
        rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
      have ht0 := hterm0 x
      rw [topFormRatio_eq_apply_of_orthonormal o (term 0).1 x bInt
        (orientation_interleave_of_unitary hσ hn x e), coe_reindex_interleave b] at ht0
      dsimp only [term] at ht0
      rw [SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
        RoughForm.wedgeWith_apply'] at ht0
      have hΘ0 : (Θ 0).1 x = ContinuousAlternatingMap.pairedWedge
          (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          ((τ.1 x).wedgePow 0) ((σ.1 x).wedgePow m) := by
        dsimp only [Θ]
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
        rfl
      rw [hΘ0] at ht0
      have h0left : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((τ.1 x).wedgePow 0) ((σ.1 x).wedgePow m) =
          castAlt (by omega : 2 * m = 2 * 0 + 2 * m) ((σ.1 x).wedgePow m) := by
        ext w; rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]; simp
      change ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β.1 x)
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((τ.1 x).wedgePow 0) ((σ.1 x).wedgePow m))
          (interleave b ∘ Fin.cast (by omega : 2 + (2 * 0 + 2 * m) = 2 * (m + 1))) = 0 at ht0
      rw [h0left, pairedWedge_castAlt_right (by omega : 2 * m = 2 * 0 + 2 * m)
        (by omega : 2 + (2 * 0 + 2 * m) = 2 * (m + 1))
        (by omega : 2 + 2 * m = 2 * (m + 1))] at ht0
      rw [← OrthonormalBasis.coe_toBasis,
        pairedWedge_wedgePow_apply_interleave_of_isDiag b.toBasis (β.1 x)
          (isDiagTwoForm_kahler_of_unitary hσ hn x e)] at ht0
      simp only [Finset.prod_const_one, mul_one, OrthonormalBasis.coe_toBasis] at ht0
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsum_zero : ∑ i : Fin (m + 1), β.1 x ![b (i, 0), b (i, 1)] = 0 :=
        (mul_eq_zero.mp ht0).resolve_left hfac_ne
      exact mvfderiv_eq_zero_of_beta_sum_eq_zero b hbJ (hβ_pair x) hsum_zero
    rw [SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, hgrad0 (v 0)]; rfl

/-- **Calabi uniqueness (two-form version)**: if two Kähler forms in the same `i∂∂̄`-perturbation
class have the same Monge–Ampère top form `τ^n = σ^n` on a compact connected Hausdorff complex
manifold, then `τ = σ`. -/
theorem perturbedForm_eq_of_wedgePow_eq [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ : (σ.perturbedForm φ).IsKahlerForm E)
    (heq : (σ.perturbedForm φ).wedgePow n = σ.wedgePow n) :
    σ.perturbedForm φ = σ := by
  obtain ⟨c, hc⟩ := eq_const_of_perturbedForm_wedgePow_eq hσ hn hτ heq
  have hφ : φ = ContMDiffMap.const c := by ext x; exact hc x
  rw [hφ, SmoothTwoForm.perturbedForm_const]

end CalabiUniqueness

end TauCeti
end
