/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerRicci.Einstein
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.AubinEnergy
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.TotalCurvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Complex-Curve Curvature Obstructions and Canonical Compact Kähler–Einstein Models

Complex-curve conformal curvature sign obstructions and canonical compact Kähler–Einstein models
(under standard Lean axioms) on the flat Gaussian complex torus `ℂ / (ℤ + ℤ i)`
(`PaperLib.Geometry.Complex.GaussianComplexTorus`) and the complex projective line `OnePoint ℂ` in
`PaperLib.Geometry.Complex.KahlerRicci.Models`.

## Main definitions

- `PaperLib.Geometry.Complex.gaussianLattice`: the Gaussian integer lattice `ℤ + ℤ i ⊆ ℂ`.
- `PaperLib.Geometry.Complex.GaussianComplexTorus`: the flat compact complex 1-torus
  `ℂ / (ℤ + ℤ i)`.
- `PaperLib.Geometry.Complex.gaussianTorusKahlerForm`: canonical flat Kähler form on
  `GaussianComplexTorus`.

## Main results

- `PaperLib.Geometry.Complex.exists_rescale_eq_of_finrank_eq_one`,
  `PaperLib.Geometry.Complex.integral_scalarCurvature_eq_of_finrank_eq_one`,
  `PaperLib.Geometry.Complex.mul_riemannianTotalVolume_eq_of_isKahlerEinstein_of_finrank_eq_one`,
  `PaperLib.Geometry.Complex.sign_eq_of_isKahlerEinstein_of_finrank_eq_one`: conformal equivalence,
  total scalar curvature invariance, and Kähler–Einstein constant sign obstructions on complex
  curves.
- `PaperLib.Geometry.Complex.mpullback_gaussianTorusKahlerForm`,
  `PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm`,
  `PaperLib.Geometry.Complex.isRicciFlat_gaussianTorusKahlerForm`,
  `PaperLib.Geometry.Complex.isKahlerEinstein_gaussianTorusKahlerForm_zero`,
  `PaperLib.Geometry.Complex.firstChernClass_gaussianTorusKahlerForm_eq_zero`,
  `PaperLib.Geometry.Complex.not_isKahlerEinstein_gaussianComplexTorus_of_ne_zero`: Ricci-flatness
  and Kähler–Einstein sign obstruction on `GaussianComplexTorus`.
- `PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano`,
  `PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_fubiniStudyForm`,
  `PaperLib.Geometry.Complex.OnePoint.not_isKahlerEinstein_of_nonpos`,
  `PaperLib.Geometry.Complex.OnePoint.not_isRicciFlat_of_isKahler`,
  `PaperLib.Geometry.Complex.OnePoint.ricciClass_fubiniStudyForm_ne_zero`,
  `PaperLib.Geometry.Complex.OnePoint.firstChernClass_fubiniStudyForm_ne_zero`: canonical Fano
  Kähler–Einstein models and nonvanishing Chern class on `OnePoint ℂ`.

## References

- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*,
  John Wiley & Sons, 1994, doi:10.1002/9781118032527.
- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) **10**,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-74311-8.
- G. Tian, *Canonical Metrics in Kähler Geometry*, Lectures in Mathematics ETH Zürich,
  Birkhäuser, Basel, 2000, doi:10.1007/978-3-0348-8389-4.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*, Graduate Studies in Mathematics
  **152**, American Mathematical Society, Providence, RI, 2014, doi:10.1090/gsm/152.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex

/-! ### Part 1: Conformal curvature sign obstructions on complex curves -/

section ComplexCurveObstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma eval₂_neg_J_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x (-(SmoothAlmostComplexStructure.ofComplexManifold E M x u)) v =
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
  rw [SmoothBundleForm.eval₂_neg_left, h1]

private lemma inner_smul_of_isKahler (hσ : σ₁.IsKahlerForm E) (x : M) (v₀ : E) (c₁ c₂ : ℂ) :
    hσ.toContMDiffRiemannianMetric.inner x (c₁ • v₀ : E) (c₂ • v₀ : E) =
      (c₁.re * c₂.re + c₁.im * c₂.im) * hσ.toContMDiffRiemannianMetric.inner x v₀ v₀ := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let g := hσ.toContMDiffRiemannianMetric; let v₀' : TangentSpace 𝓘(ℝ, E) x := v₀
  have hdec (c : ℂ) : (c • v₀ : TangentSpace 𝓘(ℝ, E) x) = c.re • v₀' + c.im • J x v₀' := by
    rw [show J x v₀' = (Complex.I • v₀ : TangentSpace 𝓘(ℝ, E) x) from
      SmoothAlmostComplexStructure.ofComplexManifold_apply x v₀]
    change c • v₀ = c.re • v₀ + c.im • (Complex.I • v₀)
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have hp : g.inner x v₀' (J x v₀') = 0 := by
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, J.apply_apply,
      SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_self, neg_zero]
  have hp' : g.inner x (J x v₀') v₀' = 0 := by rw [g.symm, hp]
  have hJJ : g.inner x (J x v₀') (J x v₀') = g.inner x v₀' v₀' := by
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x v₀' (J x v₀')
  change g.inner x (c₁ • v₀ : TangentSpace 𝓘(ℝ, E) x) (c₂ • v₀ : TangentSpace 𝓘(ℝ, E) x) = _
  rw [hdec c₁, hdec c₂]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hp, hp', hJJ]; ring

/-- On a complex 1-manifold, any two Kähler metrics are smoothly conformally equivalent. -/
theorem exists_rescale_eq_of_finrank_eq_one (hE : Module.finrank ℂ E = 1)
    (hσ₁ : σ₁.IsKahlerForm E) (hσ₂ : σ₂.IsKahlerForm E) :
    ∃ (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      hσ₂.toContMDiffRiemannianMetric =
        hσ₁.toContMDiffRiemannianMetric.rescale f hf hf_pos := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let g₁ := hσ₁.toContMDiffRiemannianMetric; let g₂ := hσ₂.toContMDiffRiemannianMetric
  let f : M → ℝ := fun x ↦ g₂.inner x e₀ e₀ / g₁.inner x e₀ e₀
  have hratio (x : M) {v₀ : E} (hv₀ : v₀ ≠ 0) (u w : E) :
      g₂.inner x u w = (g₂.inner x v₀ v₀ / g₁.inner x v₀ v₀) * g₁.inner x u w := by
    have htop : (ℂ ∙ v₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₀).trans hE.symm)
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top (x := u))
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top (x := w))
    have hpos : g₁.inner x v₀ v₀ ≠ 0 := (g₁.pos x v₀ hv₀).ne'
    change hσ₂.toContMDiffRiemannianMetric.inner x (c₁ • v₀ : E) (c₂ • v₀ : E) = _
    rw [inner_smul_of_isKahler hσ₂]; change _ = _ * hσ₁.toContMDiffRiemannianMetric.inner x _ _
    rw [inner_smul_of_isKahler hσ₁]; dsimp only [g₁, g₂] at hpos ⊢; field_simp
  have hf_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := fun x₀ ↦ by
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let X : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ T.symm y e₀
    have hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X) x₀ := by
      simpa only [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := 𝓘(ℝ, E)) (x := x₀) e₀]
        using FiberBundle.contMDiffAt_extend (I := 𝓘(ℝ, E)) (k := ∞)
          (V := TangentSpace 𝓘(ℝ, E)) (x := x₀) E e₀
    have hsm {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
          (fun y ↦ hτ.toContMDiffRiemannianMetric.inner y (X y) (X y)) x₀ := by
      refine ((Bundle.contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, E)) (IB := 𝓘(ℝ, E)) (n := ∞)).mp
        ((((τ.flatComp (-J).toEndomorphism).contMDiff x₀).clm_bundle_apply hX).clm_bundle_apply
          hX)).2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      change hτ.toContMDiffRiemannianMetric.inner y (X y) (X y) =
        (τ.flatComp (-J).toEndomorphism) y (X y) (X y)
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, SmoothTwoForm.flatComp_apply,
        ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
        SmoothAlmostComplexStructure.neg_toEndomorphism]
      exact (eval₂_neg_J_left hτ y (X y) (X y)).symm
    have hXne {y : M} (hy : y ∈ T.baseSet) : (X y : E) ≠ 0 := by
      rw [show X y = (T.continuousLinearEquivAt ℝ y hy).symm e₀ from
        congrFun (T.continuousLinearEquivAt_symm_apply (R := ℝ) y hy).symm e₀]
      exact mt (T.continuousLinearEquivAt ℝ y hy).symm.map_eq_zero_iff.mp he₀
    have hinv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t⁻¹) (g₁.inner x₀ (X x₀) (X x₀)) :=
      (contDiffAt_inv ℝ (g₁.pos x₀ (X x₀)
        (hXne (FiberBundle.mem_baseSet_trivializationAt' x₀))).ne').contMDiffAt
    refine ((hsm hσ₂).mul (hinv.comp x₀ (hsm hσ₁))).congr_of_eventuallyEq ?_
    filter_upwards [T.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
    change g₂.inner y e₀ e₀ / g₁.inner y e₀ e₀ =
      g₂.inner y (X y) (X y) * (g₁.inner y (X y) (X y))⁻¹
    rw [hratio y (hXne hy) e₀ e₀, mul_div_cancel_right₀ _ (g₁.pos y e₀ he₀).ne', div_eq_mul_inv]
  refine ⟨f, hf_smooth, fun x ↦ div_pos (g₂.pos x e₀ he₀) (g₁.pos x e₀ he₀), ?_⟩
  ext x u w; rw [Bundle.ContMDiffRiemannianMetric.rescale_inner]; exact hratio x he₀ u w

/-- On a compact Hausdorff complex 1-manifold, the total scalar curvature `∫ Scal dV` is
independent of the choice of Kähler form. -/
theorem integral_scalarCurvature_eq_of_finrank_eq_one [CompactSpace M] [T2Space M]
    (hE : Module.finrank ℂ E = 1) (hσ₁ : σ₁.IsKahlerForm E) (hσ₂ : σ₂.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    ∫ x, hσ₂.toContMDiffRiemannianMetric.scalarCurvature x.ofWithMetric
        ∂riemannianVolume 𝓘(ℝ, E) (WithMetric hσ₂.toContMDiffRiemannianMetric) =
      ∫ x, hσ₁.toContMDiffRiemannianMetric.scalarCurvature x.ofWithMetric
        ∂riemannianVolume 𝓘(ℝ, E) (WithMetric hσ₁.toContMDiffRiemannianMetric) := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hE2 : Module.finrank ℝ E = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, hE, Complex.finrank_real_complex, mul_one]
  obtain ⟨f, hf, hf_pos, heq⟩ := exists_rescale_eq_of_finrank_eq_one hE hσ₁ hσ₂
  rw [heq]; exact hσ₁.toContMDiffRiemannianMetric.integral_scalarCurvature_rescale_of_finrank_eq_two
    hE2 hf hf_pos

/-- On a compact Hausdorff complex 1-manifold, `lam * Vol(M, g_σ)` is the same for any two
Kähler–Einstein metrics. -/
theorem mul_riemannianTotalVolume_eq_of_isKahlerEinstein_of_finrank_eq_one [CompactSpace M]
    [T2Space M] (hE : Module.finrank ℂ E = 1) {hσ₁ : σ₁.IsKahlerForm E} {hσ₂ : σ₂.IsKahlerForm E}
    {lam₁ lam₂ : ℝ} (hKE₁ : IsKahlerEinstein hσ₁ lam₁) (hKE₂ : IsKahlerEinstein hσ₂ lam₂) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    lam₁ * riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ₁.toContMDiffRiemannianMetric) =
      lam₂ * riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ₂.toContMDiffRiemannianMetric) := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hE2 : Module.finrank ℝ E = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, hE, Complex.finrank_real_complex, mul_one]
  have hint := integral_scalarCurvature_eq_of_finrank_eq_one hE hσ₁ hσ₂
  simp only [hKE₁.scalarCurvature_eq, hKE₂.scalarCurvature_eq, hE2, Nat.cast_ofNat,
    integral_const, smul_eq_mul, ← riemannianTotalVolume_def] at hint; linarith

/-- **Conformal sign obstruction on complex curves**: on a compact nonempty Hausdorff complex
1-manifold, all Kähler–Einstein constants have the same sign. -/
theorem sign_eq_of_isKahlerEinstein_of_finrank_eq_one [CompactSpace M] [Nonempty M] [T2Space M]
    (hE : Module.finrank ℂ E = 1) {hσ₁ : σ₁.IsKahlerForm E} {hσ₂ : σ₂.IsKahlerForm E}
    {lam₁ lam₂ : ℝ} (hKE₁ : IsKahlerEinstein hσ₁ lam₁) (hKE₂ : IsKahlerEinstein hσ₂ lam₂) :
    (0 < lam₁ → 0 < lam₂) ∧ (lam₁ = 0 → lam₂ = 0) ∧ (lam₁ < 0 → lam₂ < 0) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : Nonempty (WithMetric hσ₁.toContMDiffRiemannianMetric) := (WithMetric.equiv _).nonempty
  have : Nonempty (WithMetric hσ₂.toContMDiffRiemannianMetric) := (WithMetric.equiv _).nonempty
  have hv₁ : 0 < riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ₁.toContMDiffRiemannianMetric) :=
    riemannianTotalVolume_pos
  have hv₂ : 0 < riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ₂.toContMDiffRiemannianMetric) :=
    riemannianTotalVolume_pos
  have heq := mul_riemannianTotalVolume_eq_of_isKahlerEinstein_of_finrank_eq_one hE hKE₁ hKE₂
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

end ComplexCurveObstruction

/-! ### Part 2: Flat Gaussian complex torus `ℂ / (ℤ + ℤ i)` -/

section GaussianTorus

/-- The Gaussian integer lattice `ℤ + ℤ i ⊆ ℂ`. -/
def gaussianLattice : Submodule ℤ ℂ := Submodule.span ℤ {(1 : ℂ), Complex.I}

private lemma gaussianLattice_eq_span_range_basisOneI :
    gaussianLattice = Submodule.span ℤ (Set.range Complex.basisOneI) := by
  rw [gaussianLattice]; congr 1; ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    eq_comm]

/-- `gaussianLattice` is a discrete subgroup of `ℂ`. -/
instance instDiscreteTopologyGaussianLattice : DiscreteTopology gaussianLattice := by
  rw [gaussianLattice_eq_span_range_basisOneI]; infer_instance

/-- `gaussianLattice` is a full-rank `ℤ`-lattice in `ℂ`. -/
instance instIsZLatticeGaussianLattice : IsZLattice ℝ gaussianLattice :=
  ⟨by rw [gaussianLattice_eq_span_range_basisOneI]; exact IsZLattice.span_top⟩

/-- The flat compact complex 1-torus `ℂ / (ℤ + ℤ i)`. -/
abbrev GaussianComplexTorus := AddAction.orbitRel.Quotient gaussianLattice ℂ

private abbrev qTorus : ℂ → GaussianComplexTorus :=
  Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)

private lemma complexPlaneMetric_inner (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    isKahler_complexPlaneKahlerForm.toContMDiffRiemannianMetric.inner z u v = ⟪u, v⟫ := by
  let u' : ℂ := u; let v' : ℂ := v
  trans (u'.re * (Complex.I * v').im - u'.im * (Complex.I * v').re)
  · rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      show SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v =
        (Complex.I • v' : TangentSpace 𝓘(ℝ, ℂ) z) from
          SmoothAlmostComplexStructure.ofComplexManifold_apply z v']
    exact complexPlaneKahlerForm_eval₂ z u' (Complex.I * v')
  · change _ = ⟪u', v'⟫
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]; ring

private lemma exists_gaussianTorusKahlerForm :
    ∃ β : SmoothTwoForm 𝓘(ℝ, ℂ) GaussianComplexTorus,
      SmoothForm.mpullback qTorus
        ((TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
          (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ).contMDiff β = complexPlaneKahlerForm := by
  have hqR := (TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
    (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ
  refine (hqR.exists_smoothForm_mpullback_eq_iff Quotient.mk_surjective
    (σ := fun (a : gaussianLattice) (z : ℂ) ↦ a +ᵥ z)
    (fun a ↦ (contDiff_const.add contDiff_id).contMDiff)
    (fun a ↦ funext fun z ↦ Quotient.sound ⟨a, rfl⟩)
    (fun x y hxy ↦ Or.inr (by obtain ⟨a, rfl⟩ := Quotient.exact hxy; exact ⟨-a, by simp⟩))).mpr
    fun a ↦ SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  have ha (w : TangentSpace 𝓘(ℝ, ℂ) z) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z w = w :=
    DFunLike.congr_fun (((hasFDerivAt_id z).const_add (a : ℂ)).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z (ContinuousLinearMap.id ℝ ℂ)).mfderiv w
  rw [SmoothForm.eval₂_mpullback, ha u, ha v]
  exact (complexPlaneKahlerForm_eval₂ (a +ᵥ z) (u : ℂ) (v : ℂ)).trans
    (complexPlaneKahlerForm_eval₂ z (u : ℂ) (v : ℂ)).symm

/-- The canonical flat Kähler form on `GaussianComplexTorus`, descended from
`complexPlaneKahlerForm` on `ℂ`. -/
def gaussianTorusKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ) GaussianComplexTorus :=
  Classical.choose exists_gaussianTorusKahlerForm

/-- Pullback of `gaussianTorusKahlerForm` along the quotient map `ℂ → GaussianComplexTorus`. -/
theorem mpullback_gaussianTorusKahlerForm :
    SmoothForm.mpullback (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ))
      ((TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
        (I := 𝓘(ℂ, ℂ)) (n := ∞)).restrictScalars ℝ).contMDiff gaussianTorusKahlerForm =
      complexPlaneKahlerForm :=
  Classical.choose_spec exists_gaussianTorusKahlerForm

/-- `gaussianTorusKahlerForm` is a Kähler form on `GaussianComplexTorus`. -/
theorem isKahler_gaussianTorusKahlerForm : gaussianTorusKahlerForm.IsKahlerForm ℂ := by
  have hqℂ : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ qTorus := TauCeti.isLocalDiffeomorph_addQuotientMk
  rw [← hqℂ.isKahler_mpullback_iff Quotient.mk_surjective, mpullback_gaussianTorusKahlerForm]
  exact isKahler_complexPlaneKahlerForm

/-- The flat Kähler form on `GaussianComplexTorus` is Ricci-flat. -/
theorem isRicciFlat_gaussianTorusKahlerForm : IsRicciFlat isKahler_gaussianTorusKahlerForm := by
  rw [isRicciFlat_iff, SmoothTwoForm.IsKahler.ricciForm_eq_zero_iff_ricciTensor_eq_zero]
  have hqℂ : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ qTorus := TauCeti.isLocalDiffeomorph_addQuotientMk
  have hqR := hqℂ.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hqℂ.contMDiff.mdifferentiable (by simp))
  let g := isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) qTorus :=
    { contMDiff := hqR.contMDiff
      isInvertible_mfderiv := fun z ↦ hqR.isInvertible_mfderiv (by simp) z
      inner_mfderiv := fun z u v ↦ by
        change g.inner (qTorus z) _ _ = ⟪u, v⟫
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          ← (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute v,
          ← SmoothForm.eval₂_mpullback _ hqR.contMDiff,
          mpullback_gaussianTorusKahlerForm,
          ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner
              isKahler_complexPlaneKahlerForm, complexPlaneMetric_inner] }
  intro x; obtain ⟨z, rfl⟩ := Quotient.mk_surjective x; ext u v
  obtain ⟨u₀, rfl⟩ := (hqR.isInvertible_mfderiv (by simp) z).surjective u
  obtain ⟨v₀, rfl⟩ := (hqR.isInvertible_mfderiv (by simp) z).surjective v
  rw [SmoothTwoForm.IsKahler.ricciTensor_eq_leviCivitaConnection]
  have hric := hisom.ricciTensor_mfderiv z u₀ v₀
  rwa [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space z,
    LinearMap.zero_apply, LinearMap.zero_apply] at hric

/-- `gaussianTorusKahlerForm` is Kähler–Einstein with constant `0`. -/
theorem isKahlerEinstein_gaussianTorusKahlerForm_zero :
    IsKahlerEinstein isKahler_gaussianTorusKahlerForm 0 :=
  (isRicciFlat_iff_isKahlerEinstein_zero _).mp isRicciFlat_gaussianTorusKahlerForm

/-- The first Chern class of `GaussianComplexTorus` vanishes in de Rham cohomology. -/
@[simp]
theorem firstChernClass_gaussianTorusKahlerForm_eq_zero :
    isKahler_gaussianTorusKahlerForm.firstChernClass = 0 :=
  isRicciFlat_gaussianTorusKahlerForm.firstChernClass_eq_zero

/-- No Kähler form on `GaussianComplexTorus` is Kähler–Einstein with nonzero Einstein constant. -/
theorem not_isKahlerEinstein_gaussianComplexTorus_of_ne_zero
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) GaussianComplexTorus} (hσ : σ.IsKahlerForm ℂ) {lam : ℝ}
    (hlam : lam ≠ 0) : ¬ IsKahlerEinstein hσ lam := fun hKE ↦
  hlam ((sign_eq_of_isKahlerEinstein_of_finrank_eq_one
    (Module.finrank_self ℂ) isKahlerEinstein_gaussianTorusKahlerForm_zero hKE).2.1 rfl)

end GaussianTorus

/-! ### Part 3: Canonical Fano Kähler–Einstein model on `OnePoint ℂ` -/

section OnePointModel

/-- The rescaled Fubini–Study form `4π • ω_FS` on `OnePoint ℂ` is canonical Fano Kähler–Einstein
with Einstein constant `1`. -/
theorem OnePoint.isKahlerEinstein_canonicalFano :
    IsKahlerEinstein (_root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos
      (by positivity : (0 : ℝ) < 4 * Real.pi)) 1 := by
  let hσ := _root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos
    (by positivity : (0 : ℝ) < 4 * Real.pi)
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : _root_.OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : _root_.OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : Metric.sphere (0 : E₃) 1 := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by
    rw [mem_sphere_zero_iff_norm]; exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0⟩
  let Φ := _root_.OnePoint.diffeomorphSphere v
    (TauCeti.complexIsometryOrthogonalSpanSingleton (ne_zero_of_mem_unit_sphere v))
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) (𝓡 2) Φ :=
    { contMDiff := Φ.contMDiff.of_le le_top
      isInvertible_mfderiv := fun y ↦ Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y a b ↦ by
        let a' : ℂ := a; let b' : ℂ := b
        change ⟪mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y a', mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y b'⟫ = g.inner y a' b'
        rw [_root_.OnePoint.inner_mfderiv_diffeomorphSphere,
          SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, SmoothForm.eval₂_smul,
          smul_eq_mul, show SmoothAlmostComplexStructure.ofComplexManifold ℂ
              (_root_.OnePoint ℂ) y b' =
            (Complex.I * b' : TangentSpace 𝓘(ℝ, ℂ) y) from
              SmoothAlmostComplexStructure.ofComplexManifold_apply y b'] }
  rw [isKahlerEinstein_iff_ricciTensor_eq]
  intro x a b; rw [SmoothTwoForm.IsKahler.ricciTensor_eq_leviCivitaConnection]
  have hric := hisom.ricciTensor_mfderiv x a b
  rw [TauCeti.ricciTensor_sphere, hisom.inner_mfderiv, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
    at hric
  exact hric.symm

/-- The Fubini–Study Kähler form on `OnePoint ℂ` is Kähler–Einstein with constant `4π`. -/
theorem OnePoint.isKahlerEinstein_fubiniStudyForm :
    IsKahlerEinstein _root_.OnePoint.isKahler_fubiniStudyForm (4 * Real.pi) := by
  have h := OnePoint.isKahlerEinstein_canonicalFano
  rw [show (1 : ℝ) = (4 * Real.pi)⁻¹ * (4 * Real.pi) by field_simp] at h
  exact (isKahlerEinstein_smul_of_pos _root_.OnePoint.isKahler_fubiniStudyForm
    (by positivity) (4 * Real.pi)).mp h

/-- No Kähler form on `OnePoint ℂ` is Kähler–Einstein with nonpositive Einstein constant. -/
theorem OnePoint.not_isKahlerEinstein_of_nonpos
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ)}
    (hσ : σ.IsKahlerForm ℂ) {lam : ℝ} (hlam : lam ≤ 0) : ¬ IsKahlerEinstein hσ lam := fun hKE ↦
  not_lt_of_ge hlam ((sign_eq_of_isKahlerEinstein_of_finrank_eq_one
    (Module.finrank_self ℂ) OnePoint.isKahlerEinstein_fubiniStudyForm hKE).1 (by positivity))

/-- No Kähler form on `OnePoint ℂ` is Ricci-flat. -/
theorem OnePoint.not_isRicciFlat_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ)}
    (hσ : σ.IsKahlerForm ℂ) : ¬ IsRicciFlat hσ := fun hRF ↦
  OnePoint.not_isKahlerEinstein_of_nonpos hσ le_rfl
    ((isRicciFlat_iff_isKahlerEinstein_zero hσ).mp hRF)

/-- The Ricci cohomology class of `OnePoint.fubiniStudyForm` is nonzero in `H²_dR(OnePoint ℂ)`. -/
theorem OnePoint.ricciClass_fubiniStudyForm_ne_zero :
    _root_.OnePoint.isKahler_fubiniStudyForm.ricciClass ≠ 0 := by
  intro h0
  rw [SmoothTwoForm.IsKahler.ricciClass_def, deRhamCohomology.mk_eq_zero_iff,
    exactForms_succ, LinearMap.mem_range] at h0
  obtain ⟨α, hα⟩ := h0
  let o := (complexManifoldOrientation ℂ (_root_.OnePoint ℂ)).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
  have hstokes :
      integralTopForm o _root_.OnePoint.isKahler_fubiniStudyForm.ricciForm.1 = 0 := by
    rw [(congrArg (fun η : SmoothForm 𝓘(ℝ, ℂ) (_root_.OnePoint ℂ) ℝ 2 ↦ η.1) hα).symm.trans
      (mextDerivₗ_apply 𝓘(ℝ, ℂ) 1 α)]
    exact integralTopForm_mextDeriv_eq_zero o (α.isSmoothForm.of_le (by simp))
      (IsClosed.isCompact (isClosed_tsupport _))
  have hpos :
      0 < integralTopForm o _root_.OnePoint.isKahler_fubiniStudyForm.ricciForm.1 := by
    rw [(isKahlerEinstein_iff _ _).mp OnePoint.isKahlerEinstein_fubiniStudyForm,
      SmoothForm.smul_toRoughForm, integralTopForm_smul]
    have hvol := _root_.OnePoint.mongeAmpereTotalVolume_fubiniStudyForm_pos.1
    rw [SmoothTwoForm.mongeAmpereTotalVolume_def, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, SmoothForm.wedgePow_one_twoForm] at hvol
    exact mul_pos (by positivity) hvol
  linarith

/-- The first Chern class of `OnePoint ℂ` represented by `OnePoint.fubiniStudyForm` is nonzero. -/
theorem OnePoint.firstChernClass_fubiniStudyForm_ne_zero :
    _root_.OnePoint.isKahler_fubiniStudyForm.firstChernClass ≠ 0 := by
  rw [SmoothTwoForm.IsKahler.firstChernClass_def]
  exact smul_ne_zero (inv_ne_zero (by positivity)) OnePoint.ricciClass_fubiniStudyForm_ne_zero

end OnePointModel

end PaperLib.Geometry.Complex

end
