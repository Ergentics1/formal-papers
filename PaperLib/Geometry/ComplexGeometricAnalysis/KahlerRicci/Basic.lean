/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Kähler–Ricci Forms

standard Lean axioms Kähler–Ricci geometry on real and complex manifolds: the smooth Riemannian
metric and
`WithMetric` Kähler bridge induced by a Kähler form, curvature and Ricci `J`-invariance, the closed
`J`-invariant Ricci form via the second Bianchi identity, Ricci and first Chern de Rham classes,
and biholomorphic naturality.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric`,
  `TauCeti.SmoothTwoForm.IsKahler.withMetricComplexStructure`,
  `TauCeti.SmoothTwoForm.IsKahler.isKahlerStructure_withMetricComplexStructure`.
- `TauCeti.SmoothAlmostComplexStructure.IsKahlerStructure.ricciForm`,
  `TauCeti.SmoothAlmostComplexStructure.IsKahlerStructure.isClosed_ricciForm`.
- `TauCeti.SmoothTwoForm.IsKahler.ricciTensor`, `TauCeti.SmoothTwoForm.IsKahler.ricciForm`,
  `TauCeti.SmoothTwoForm.IsKahler.ricciClass`, `TauCeti.SmoothTwoForm.IsKahler.firstChernClass`,
  `TauCeti.SmoothTwoForm.IsKahler.ricciForm_mpullback`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Kähler metric and `WithMetric` bridge -/

namespace SmoothTwoForm.IsKahler

section MetricBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma eval₂_neg_J_left (hσ : σ.IsKahlerForm E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x (-(SmoothAlmostComplexStructure.ofComplexManifold E M x u)) v =
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
  rw [SmoothBundleForm.eval₂_neg_left, h1]

private lemma eval₂_apply_J_symm (hσ : σ.IsKahlerForm E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x u) := by
  rw [← eval₂_neg_J_left hσ x u v, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_swap σ x v _]

/-- The smooth Riemannian metric `g_σ(u, v) = σ(u, J_M v)` induced by a Kähler form `σ` on a
finite-dimensional complex manifold `M`. -/
def toContMDiffRiemannianMetric (hσ : σ.IsKahlerForm E) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (σ.flatComp (-J).toEndomorphism) ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x u v ↦ ?_, fun x v hv ↦ ?_⟩)
  · simp only [SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.flat_apply, SmoothAlmostComplexStructure.neg_toEndomorphism]
    change σ.eval₂ x (-(J x u)) v = σ.eval₂ x (-(J x v)) u
    rw [eval₂_neg_J_left hσ, eval₂_neg_J_left hσ, eval₂_apply_J_symm hσ]
  · simp only [SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.flat_apply, SmoothAlmostComplexStructure.neg_toEndomorphism]
    change 0 < σ.eval₂ x (-(J x v)) v
    rw [eval₂_neg_J_left hσ]; exact SmoothTwoForm.tames_iff.mp hσ.tames x v hv

/-- Pointwise inner product of the Kähler metric: `g_σ(u, v) = σ(u, J_M v)`. -/
@[simp]
theorem toContMDiffRiemannianMetric_inner (hσ : σ.IsKahlerForm E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v =
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  dsimp only [toContMDiffRiemannianMetric]
  rw [Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
    SmoothAlmostComplexStructure.neg_toEndomorphism]
  exact eval₂_neg_J_left hσ x u v

/-- Scaling a Kähler form by `c > 0` rescales its Riemannian metric by the constant `c`. -/
theorem toContMDiffRiemannianMetric_smul_of_pos (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 < c) :
    (hσ.smul_of_pos hc).toContMDiffRiemannianMetric =
      hσ.toContMDiffRiemannianMetric.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc := by
  ext x u v
  rw [toContMDiffRiemannianMetric_inner, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    toContMDiffRiemannianMetric_inner, SmoothForm.eval₂_smul, smul_eq_mul]

/-- The canonical complex structure of `M` pulled back to
`WithMetric hσ.toContMDiffRiemannianMetric`. -/
def withMetricComplexStructure (hσ : σ.IsKahlerForm E) :
    SmoothAlmostComplexStructure 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  (SmoothAlmostComplexStructure.ofComplexManifold E M).pullback
    (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞)

/-- The differential of `WithMetric.ofWithMetric` intertwines `withMetricComplexStructure` with
`ofComplexManifold E M`. -/
theorem mfderiv_ofWithMetric_withMetricComplexStructure (hσ : σ.IsKahlerForm E)
    (x : WithMetric hσ.toContMDiffRiemannianMetric) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (hσ.withMetricComplexStructure x v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x.ofWithMetric
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h := (SmoothAlmostComplexStructure.ofComplexManifold E M).mfderiv_pullback_apply
    (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞) x v
  rwa [WithMetric.coe_diffeomorph] at h

private lemma withMetricComplexStructure_toWithMetric (hσ : σ.IsKahlerForm E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.withMetricComplexStructure (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  have h := hσ.mfderiv_ofWithMetric_withMetricComplexStructure
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
  rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_apply] at h
  conv_rhs => rw [WithMetric.mfderiv_toWithMetric_apply]
  exact h

/-- On `WithMetric hσ.toContMDiffRiemannianMetric`, `withMetricComplexStructure` is
Riemannian-Hermitian. -/
theorem isRiemannianHermitian_withMetricComplexStructure (hσ : σ.IsKahlerForm E) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    hσ.withMetricComplexStructure.IsRiemannianHermitian := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  intro x u v
  rw [WithMetric.inner_def, WithMetric.inner_def, toContMDiffRiemannianMetric_inner,
    toContMDiffRiemannianMetric_inner, mfderiv_ofWithMetric_withMetricComplexStructure,
    mfderiv_ofWithMetric_withMetricComplexStructure]
  exact SmoothTwoForm.invariant_iff.mp hσ.invariant x.ofWithMetric _ _

/-- The fundamental two-form of `withMetricComplexStructure` is the pullback of `σ` along
`WithMetric.diffeomorph`. -/
theorem fundamentalTwoForm_withMetricComplexStructure (hσ : σ.IsKahlerForm E) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    hσ.withMetricComplexStructure.fundamentalTwoForm =
      SmoothForm.mpullback (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞)
        (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞).contMDiff σ := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [hσ.isRiemannianHermitian_withMetricComplexStructure.fundamentalTwoForm_eval₂_eq,
    WithMetric.inner_def, toContMDiffRiemannianMetric_inner,
    mfderiv_ofWithMetric_withMetricComplexStructure, SmoothForm.eval₂_mpullback,
    WithMetric.coe_diffeomorph]
  exact SmoothTwoForm.invariant_iff.mp hσ.invariant x.ofWithMetric _ _

/-- On `WithMetric hσ.toContMDiffRiemannianMetric`, `withMetricComplexStructure` is a Kähler
structure (`∇ J = 0`). -/
theorem isKahlerStructure_withMetricComplexStructure (hσ : σ.IsKahlerForm E) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    hσ.withMetricComplexStructure.IsKahlerStructure := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero]
  refine ⟨hσ.isRiemannianHermitian_withMetricComplexStructure, ?_,
    SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero
      (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞)
      SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩
  rw [hσ.fundamentalTwoForm_withMetricComplexStructure]; exact hσ.isClosed.mpullback _ _

end MetricBridge
end SmoothTwoForm.IsKahler

/-! ### Part 2: Ricci form of a Kähler structure (real-manifold & complex-manifold) -/

namespace SmoothAlmostComplexStructure.IsKahlerStructure

section RealManifoldRicci

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}

omit [T2Space M] in
private lemma leviCivita_apply_J (hJ : J.IsKahlerStructure) {W : Π y : M, TangentSpace I y}
    {x : M} (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ J y (W y)) x v = J x (leviCivitaConnection I M W x v) := by
  have h0 := hJ.leviCivita_hom_eq_zero x v (W x)
  rw [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)) hW v] at h0
  exact sub_eq_zero.mp h0

omit [T2Space M] in
private def fiberLinearIsometryEquiv (hJ : J.IsKahlerStructure) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x where
  toLinearEquiv :=
    { toFun := fun v ↦ J x v, map_add' := (J.toEndomorphism x).map_add
      map_smul' := (J.toEndomorphism x).map_smul, invFun := fun v ↦ -(J x v)
      left_inv := fun v ↦ by simp only [J.apply_apply, _root_.neg_neg]
      right_inv := fun v ↦ by
        change J.toEndomorphism x (-(J.toEndomorphism x v)) = v
        rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
  norm_map' := hJ.isRiemannianHermitian.norm_apply x

/-- On a Kähler manifold, `R(u, v)(J w) = J(R(u, v) w)`. -/
theorem curvatureTensor_apply_right (hJ : J.IsKahlerStructure) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (J x w) =
      J x ((leviCivitaConnection I M).curvatureTensor x u v w) := by
  let cov := leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hJW : CMDiff ∞ (T% (fun y ↦ J y (W y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hW
  have hcovW {A : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) :
      CMDiff ∞ (T% (fun y ↦ cov W y (A y))) :=
    CovariantDerivative.contMDiff_apply cov hA (by simpa using hW)
  have hcovJW (A : Π y : M, TangentSpace I y) :
      (fun y ↦ cov (fun z ↦ J z (W z)) y (A y)) = fun y ↦ J y (cov W y (A y)) :=
    funext fun y ↦ leviCivita_apply_J hJ (hW.mdifferentiableAt (by simp)) (A y)
  rw [cov.curvatureTensor_apply x hU hV hJW, cov.curvatureTensor_apply x hU hV hW,
    curvatureOperator_apply, curvatureOperator_apply, hcovJW V, hcovJW U,
    leviCivita_apply_J hJ ((hcovW hV).mdifferentiableAt (by simp)),
    leviCivita_apply_J hJ ((hcovW hU).mdifferentiableAt (by simp)),
    leviCivita_apply_J hJ (hW.mdifferentiableAt (by simp))]
  change _ = J.toEndomorphism x _; simp only [map_sub]; rfl

/-- On a Kähler manifold, the Ricci tensor is `J`-invariant: `Ric(J u, J v) = Ric(u, v)`. -/
theorem ricciTensor_apply_apply (hJ : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (J x u) (J x v) =
      (leviCivitaConnection I M).ricciTensor x u v := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bJ := b.map (fiberLinearIsometryEquiv hJ x)
  rw [cov.ricciTensor_eq_sum_inner x bJ (J x u) (J x v), cov.ricciTensor_eq_sum_inner x b u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show bJ i = J x (b i) from rfl, hJ.curvatureTensor_apply_right,
    hJ.isRiemannianHermitian.inner_apply, real_inner_comm _ (b i),
    hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion,
    hJ.curvatureTensor_apply_right, hJ.isRiemannianHermitian.inner_apply,
    hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion, real_inner_comm]

/-- On a Kähler manifold, `Ric(J u, v) = -Ric(u, J v)`. -/
theorem ricciTensor_apply_left (hJ : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (J x u) v =
      -(leviCivitaConnection I M).ricciTensor x u (J x v) := by
  have h := hJ.ricciTensor_apply_apply x u (J x v); rw [J.apply_apply, map_neg] at h; linarith

/-- On a Kähler manifold, `(u, v) ↦ Ric(J u, v)` is skew-symmetric. -/
theorem ricciTensor_apply_left_swap (hJ : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (J x v) u =
      -(leviCivitaConnection I M).ricciTensor x (J x u) v := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  rw [IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion,
    hJ.ricciTensor_apply_left, _root_.neg_neg]

private def ricciRoughForm (hJ : J.IsKahlerStructure) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (leviCivitaConnection I M).ricciTensor x (J x (v 0)) (v 1)
  map_update_add' := fun v i a b ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0)]
      change (leviCivitaConnection I M).ricciTensor x (J.toEndomorphism x (a + b)) (v 1) = _
      simp only [map_add, LinearMap.add_apply]
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), map_add]
  map_update_smul' := fun v i c a ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0)]
      change (leviCivitaConnection I M).ricciTensor x (J.toEndomorphism x (c • a)) (v 1) = _
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), map_smul, RingHom.id_apply]
  map_eq_zero_of_eq' := fun v {i j} hv hij ↦ by
    have h01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [h01]; linarith [hJ.ricciTensor_apply_left_swap x (v 1) (v 1)]
  cont := ((((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap.comp
    (J.toEndomorphism x)).continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

private lemma isSmoothForm_ricciRoughForm (hJ : J.IsKahlerStructure) :
    IsSmoothForm I ∞ (ricciRoughForm hJ) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  let T := trivializationAt E (TangentSpace I) x
  have hext (u : E) : CMDiffAt ∞ (T% (fun y ↦ T.symm y u : Π y : M, TangentSpace I y)) x := by
    simpa only [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) u] using
      FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x) E u
  refine ((leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
    ((J.toEndomorphism.contMDiff x).clm_bundle_apply (hext (v 0)))
    (hext (v 1))).congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  change (leviCivitaConnection I M).ricciTensor y (J y (T.symmL ℝ y (v 0))) (T.symmL ℝ y (v 1)) = _
  rw [T.symmL_apply (R := ℝ) hy, T.symmL_apply (R := ℝ) hy]

/-- The **Ricci two-form** `ρ_J(u, v) = Ric(J u, v)` of a Kähler structure `J` on `(M, g)`. -/
def ricciForm (hJ : J.IsKahlerStructure) : SmoothTwoForm I M :=
  ⟨ricciRoughForm hJ, (isSmoothForm_ricciRoughForm hJ).mem_smoothBundleForms⟩

/-- Pointwise evaluation of the Ricci form: `ρ_J(u, v) = Ric(J u, v)`. -/
theorem ricciForm_eval₂ (hJ : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    hJ.ricciForm.eval₂ x u v = (leviCivitaConnection I M).ricciTensor x (J x u) v := by
  rw [SmoothBundleForm.eval₂_apply]; rfl

/-- The Ricci form of a Kähler structure is `J`-invariant. -/
theorem invariant_ricciForm (hJ : J.IsKahlerStructure) : hJ.ricciForm.Invariant J :=
  SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
    rw [hJ.ricciForm_eval₂, hJ.ricciForm_eval₂, hJ.ricciTensor_apply_apply]

private lemma derivCurvatureTensor_apply_right (hJ : J.IsKahlerStructure) (x : M)
    (w u v z : TangentSpace I x) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x w u v (J x z) =
      J x ((leviCivitaConnection I M).derivCurvatureTensor
        (leviCivitaConnection I M) x w u v z) := by
  let cov := leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hJZ : CMDiff ∞ (T% (fun y ↦ J y (Z y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hZ
  have hRJZ : cov.curvatureOperator U V (fun y ↦ J y (Z y)) =
      fun y ↦ J y (cov.curvatureOperator U V Z y) := funext fun y ↦ by
    rw [← cov.curvatureTensor_apply y hU hV hJZ, ← cov.curvatureTensor_apply y hU hV hZ,
      hJ.curvatureTensor_apply_right]
  rw [cov.derivCurvatureTensor_apply cov x w hU hV hJZ,
    cov.derivCurvatureTensor_apply cov x w hU hV hZ, hRJZ,
    leviCivita_apply_J hJ ((cov.contMDiff_curvatureOperator hU hV hZ).mdifferentiableAt (by simp)),
    leviCivita_apply_J hJ (hZ.mdifferentiableAt (by simp)),
    hJ.curvatureTensor_apply_right, hJ.curvatureTensor_apply_right, hJ.curvatureTensor_apply_right]
  change _ = J.toEndomorphism x _; simp only [map_sub]; rfl

private lemma derivRicciTensor_apply_right (hJ : J.IsKahlerStructure) (x : M)
    (v w u : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x v (J x w) u =
      -(leviCivitaConnection I M).derivRicciTensor x (J x v) w u := by
  let cov := leviCivitaConnection I M
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hVd := hV.mdifferentiableAt (x := x) (by simp)
  have hWd := hW.mdifferentiableAt (x := x) (by simp)
  have hfun : (fun y ↦ cov.ricciTensor y (V y) (J y (W y))) =
      -(fun y ↦ cov.ricciTensor y (J y (V y)) (W y)) := funext fun y ↦ by
    change cov.ricciTensor y (V y) (J y (W y)) = -(cov.ricciTensor y (J y (V y)) (W y))
    rw [hJ.ricciTensor_apply_left, _root_.neg_neg]
  rw [cov.derivRicciTensor_apply hVd (J.mdifferentiableAt_apply hWd) u,
    cov.derivRicciTensor_apply (J.mdifferentiableAt_apply hVd) hWd u, hfun, mvfderiv_neg,
    show (-(d% fun y ↦ cov.ricciTensor y (J y (V y)) (W y)) x) u =
      -((d% fun y ↦ cov.ricciTensor y (J y (V y)) (W y)) x u) from rfl,
    leviCivita_apply_J hJ hWd u, leviCivita_apply_J hJ hVd u,
    hJ.ricciTensor_apply_left, hJ.ricciTensor_apply_left]; ring

private lemma sum_inner_derivCurvatureTensor_apply_J (hJ : J.IsKahlerStructure) (x : M)
    (u v w : TangentSpace I x) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ∑ i, ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x u v w (b i),
        J x (b i)⟫ =
      -2 * (leviCivitaConnection I M).derivRicciTensor x (J x v) w u := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bJ := b.map (fiberLinearIsometryEquiv hJ x)
  have hswap (i) : ⟪cov.derivCurvatureTensor cov x u v w (b i), J x (b i)⟫ =
      -⟪cov.derivCurvatureTensor cov x u (J x (b i)) v (b i), w⟫ -
        ⟪cov.derivCurvatureTensor cov x u v (b i) (J x (b i)), w⟫ := by
    rw [hLC.isMetricCompatible.inner_derivCurvatureTensor_swap_pairs hLC.torsion]
    have h1 : cov.derivCurvatureTensor cov x u (b i) (J x (b i)) v =
        -(cov.derivCurvatureTensor cov x u (J x (b i)) v (b i) +
          cov.derivCurvatureTensor cov x u v (b i) (J x (b i))) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using
        cov.derivCurvatureTensor_cyclic_last_eq_zero hLC.torsion x u (b i) (J x (b i)) v)
    rw [h1, inner_neg_left, inner_add_left]; ring
  have hterm1 (i) : -⟪cov.derivCurvatureTensor cov x u (J x (b i)) v (b i), w⟫ =
      ⟪bJ i, cov.derivCurvatureTensor cov x u (bJ i) v (J x w)⟫ := by
    have hbi : b i = -(J x (bJ i)) := by
      change b i = -(J x (J x (b i))); rw [J.apply_apply, _root_.neg_neg]
    rw [show J x (b i) = bJ i from rfl]; conv_lhs => rw [hbi]
    rw [map_neg, inner_neg_left, _root_.neg_neg, hJ.derivCurvatureTensor_apply_right,
      hJ.isRiemannianHermitian.inner_apply_left,
      hLC.isMetricCompatible.inner_derivCurvatureTensor_eq_neg, _root_.neg_neg]
  have hterm2 (i) : -⟪cov.derivCurvatureTensor cov x u v (b i) (J x (b i)), w⟫ =
      ⟪b i, cov.derivCurvatureTensor cov x u (b i) v (J x w)⟫ := by
    rw [hJ.derivCurvatureTensor_apply_right, hJ.isRiemannianHermitian.inner_apply_left,
      _root_.neg_neg, cov.derivCurvatureTensor_antisymm cov x u v (b i), LinearMap.neg_apply,
      inner_neg_left, hLC.isMetricCompatible.inner_derivCurvatureTensor_eq_neg, _root_.neg_neg]
  change ∑ i, ⟪cov.derivCurvatureTensor cov x u v w (b i), J x (b i)⟫ = _
  simp_rw [hswap, sub_eq_add_neg, Finset.sum_add_distrib, hterm1, hterm2]
  rw [cov.sum_inner_derivCurvatureTensor_eq_derivRicciTensor x bJ v (J x w) u,
    cov.sum_inner_derivCurvatureTensor_eq_derivRicciTensor x b v (J x w) u,
    derivRicciTensor_apply_right hJ]; ring

private lemma mextDeriv_ricciForm_eq (hJ : J.IsKahlerStructure) (x : M)
    (u v w : TangentSpace I x) :
    mextDeriv hJ.ricciForm.1 x ![u, v, w] =
      (leviCivitaConnection I M).derivRicciTensor x (J x v) w u +
        (leviCivitaConnection I M).derivRicciTensor x (J x w) u v +
        (leviCivitaConnection I M).derivRicciTensor x (J x u) v w := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hUd := hU.mdifferentiableAt (x := x) (by simp)
  have hVd := hV.mdifferentiableAt (x := x) (by simp)
  have hWd := hW.mdifferentiableAt (x := x) (by simp)
  have hd := mextDeriv_apply_two (hJ.ricciForm.mdifferentiableAt x) hUd hVd hWd
  have he (A B : Π y : M, TangentSpace I y) :
      (fun y ↦ hJ.ricciForm.1 y ![A y, B y]) = fun y ↦ cov.ricciTensor y (J y (A y)) (B y) :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply hJ.ricciForm y (A y) (B y)).symm.trans
      (hJ.ricciForm_eval₂ y (A y) (B y))
  rw [he, he, he, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hJ.ricciForm_eval₂, hJ.ricciForm_eval₂, hJ.ricciForm_eval₂,
    ← cov.torsion_eq_zero_iff.mp hLC.torsion hUd hVd,
    ← cov.torsion_eq_zero_iff.mp hLC.torsion hUd hWd,
    ← cov.torsion_eq_zero_iff.mp hLC.torsion hVd hWd] at hd
  have hWU : (fun y ↦ cov.ricciTensor y (J y (W y)) (U y)) =
      -(fun y ↦ cov.ricciTensor y (J y (U y)) (W y)) := funext fun y ↦
    hJ.ricciTensor_apply_left_swap y (U y) (W y)
  rw [hd, cov.derivRicciTensor_apply (J.mdifferentiableAt_apply hVd) hWd (U x),
    cov.derivRicciTensor_apply (J.mdifferentiableAt_apply hWd) hUd (V x),
    cov.derivRicciTensor_apply (J.mdifferentiableAt_apply hUd) hVd (W x), hWU, mvfderiv_neg,
    show (-(d% fun y ↦ cov.ricciTensor y (J y (U y)) (W y)) x) (V x) =
      -((d% fun y ↦ cov.ricciTensor y (J y (U y)) (W y)) x (V x)) from rfl,
    leviCivita_apply_J hJ hVd (U x), leviCivita_apply_J hJ hWd (V x),
    leviCivita_apply_J hJ hUd (W x)]
  have hsub (a b c : TangentSpace I x) :
      cov.ricciTensor x (J x (a - b)) c =
        cov.ricciTensor x (J x a) c - cov.ricciTensor x (J x b) c := by
    change cov.ricciTensor x (J.toEndomorphism x (a - b)) c = _
    rw [map_sub, map_sub, LinearMap.sub_apply]
  have hsw := hJ.ricciTensor_apply_left_swap x
  rw [hsub, hsub, hsub]
  linarith [hsw (cov U x (V x)) (W x), hsw (cov V x (U x)) (W x), hsw (cov U x (W x)) (V x),
    hsw (cov W x (U x)) (V x), hsw (cov V x (W x)) (U x), hsw (cov W x (V x)) (U x)]

/-- **Closedness of the Ricci form**: on any Kähler manifold, `dρ_J = 0` (standard Lean axioms,
via the second
Bianchi identity). -/
theorem isClosed_ricciForm (hJ : J.IsKahlerStructure) : hJ.ricciForm.IsClosed := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  refine (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mpr fun x ↦ ?_
  ext v
  have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm
  rw [hv, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcyc : ∑ i, (⟪cov.derivCurvatureTensor cov x (v 0) (v 1) (v 2) (b i), J x (b i)⟫ +
      ⟪cov.derivCurvatureTensor cov x (v 1) (v 2) (v 0) (b i), J x (b i)⟫ +
      ⟪cov.derivCurvatureTensor cov x (v 2) (v 0) (v 1) (b i), J x (b i)⟫) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← inner_add_left, ← inner_add_left]
    have hB := congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ L (b i))
      (cov.derivCurvatureTensor_cyclic_eq_zero cov hLC.torsion x (v 0) (v 1) (v 2))
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at hB; rw [hB, inner_zero_left]
  simp only [Finset.sum_add_distrib] at hcyc
  rw [mextDeriv_ricciForm_eq hJ]
  linarith [sum_inner_derivCurvatureTensor_apply_J hJ x (v 0) (v 1) (v 2),
    sum_inner_derivCurvatureTensor_apply_J hJ x (v 1) (v 2) (v 0),
    sum_inner_derivCurvatureTensor_apply_J hJ x (v 2) (v 0) (v 1)]

end RealManifoldRicci
end SmoothAlmostComplexStructure.IsKahlerStructure

namespace SmoothTwoForm.IsKahler

section ComplexManifoldRicci

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma t2Space_withMetric (hσ : σ.IsKahlerForm E) :
    T2Space (WithMetric hσ.toContMDiffRiemannianMetric) :=
  (WithMetric.homeomorph hσ.toContMDiffRiemannianMetric).isEmbedding.t2Space

/-- The Ricci tensor of a Kähler form `σ` on a Hausdorff complex manifold `M`. -/
def ricciTensor (hσ : σ.IsKahlerForm E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric hσ.toContMDiffRiemannianMetric) := t2Space_withMetric hσ
  (leviCivitaConnection 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)).ricciTensor
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)

/-- The Ricci form `ρ_σ` of a Kähler form `σ` on a Hausdorff complex manifold `M`. -/
def ricciForm (hσ : σ.IsKahlerForm E) : SmoothTwoForm 𝓘(ℝ, E) M :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric hσ.toContMDiffRiemannianMetric) := t2Space_withMetric hσ
  SmoothForm.mpullback (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞).symm
    (WithMetric.diffeomorph hσ.toContMDiffRiemannianMetric ∞).symm.contMDiff
    hσ.isKahlerStructure_withMetricComplexStructure.ricciForm

/-- Evaluation of `hσ.ricciForm`: `ρ_σ(u, v) = Ric_σ(J_M u, v)`. -/
theorem ricciForm_eval₂ (hσ : σ.IsKahlerForm E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.ricciForm.eval₂ x u v =
      hσ.ricciTensor x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric hσ.toContMDiffRiemannianMetric) := t2Space_withMetric hσ
  rw [ricciForm, SmoothForm.eval₂_mpullback,
    WithMetric.coe_diffeomorph_symm (g := hσ.toContMDiffRiemannianMetric) ∞,
    hσ.isKahlerStructure_withMetricComplexStructure.ricciForm_eval₂,
    withMetricComplexStructure_toWithMetric,
    WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply]; rfl

/-- `hσ.ricciTensor` agrees with the Ricci tensor of `hσ.toContMDiffRiemannianMetric` on `M`. -/
theorem ricciTensor_eq_leviCivitaConnection (hσ : σ.IsKahlerForm E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.ricciTensor x u v =
      (have : FiniteDimensional ℝ E := .trans ℝ ℂ E
       let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
         ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
         Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
       (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v) := by
  let g := hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric g) := t2Space_withMetric hσ
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E)
      (WithMetric.ofWithMetric : WithMetric g → M) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [← WithMetric.coe_diffeomorph (g := g) ∞]
        exact (WithMetric.diffeomorph g ∞).isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y a b ↦ by rw [WithMetric.inner_def]; rfl }
  have h := hisom.ricciTensor_mfderiv (WithMetric.toWithMetric g x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x v)
  rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply] at h
  exact h.symm

/-- The Ricci tensor of a Kähler form is symmetric. -/
theorem ricciTensor_comm (hσ : σ.IsKahlerForm E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.ricciTensor x u v = hσ.ricciTensor x v u := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric hσ.toContMDiffRiemannianMetric) := t2Space_withMetric hσ
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)
    (M := WithMetric hσ.toContMDiffRiemannianMetric)
  exact IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion _ u v

/-- The Ricci tensor of a Kähler form is `J_M`-invariant. -/
theorem ricciTensor_apply_apply (hσ : σ.IsKahlerForm E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.ricciTensor x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      hσ.ricciTensor x u v := by
  let g := hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric g) := t2Space_withMetric hσ
  have h := hσ.isKahlerStructure_withMetricComplexStructure.ricciTensor_apply_apply
    (WithMetric.toWithMetric g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x v)
  rwa [withMetricComplexStructure_toWithMetric, withMetricComplexStructure_toWithMetric,
    WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply,
    WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply] at h

/-- The Ricci form of any Kähler form is `d`-closed. -/
theorem isClosed_ricciForm (hσ : σ.IsKahlerForm E) : hσ.ricciForm.IsClosed := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : T2Space (WithMetric hσ.toContMDiffRiemannianMetric) := t2Space_withMetric hσ
  exact hσ.isKahlerStructure_withMetricComplexStructure.isClosed_ricciForm.mpullback _ _

/-- The Ricci form of any Kähler form is `J_M`-invariant. -/
theorem invariant_ricciForm (hσ : σ.IsKahlerForm E) :
    hσ.ricciForm.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
    rw [hσ.ricciForm_eval₂, hσ.ricciForm_eval₂, hσ.ricciTensor_apply_apply]

/-- Constant positive rescaling of a Kähler form leaves its Ricci form unchanged. -/
theorem ricciForm_smul_of_pos (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 < c) :
    (hσ.smul_of_pos hc).ricciForm = hσ.ricciForm := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [ricciForm_eval₂, ricciForm_eval₂, ricciTensor_eq_leviCivitaConnection,
    ricciTensor_eq_leviCivitaConnection]
  generalize hg : (hσ.smul_of_pos hc).toContMDiffRiemannianMetric = g₂
  rw [hσ.toContMDiffRiemannianMetric_smul_of_pos hc] at hg; subst hg
  exact congrArg (fun B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ ↦
      B (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v)
    (hσ.toContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const hc x)

/-- The Ricci form vanishes if and only if the Ricci tensor vanishes everywhere. -/
theorem ricciForm_eq_zero_iff_ricciTensor_eq_zero (hσ : σ.IsKahlerForm E) :
    hσ.ricciForm = 0 ↔ ∀ x, hσ.ricciTensor x = 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine ⟨fun h0 x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_,
    fun h0 ↦ SmoothBundleForm.ext_eval₂ fun x u v ↦ by
      rw [hσ.ricciForm_eval₂, h0 x, LinearMap.zero_apply, LinearMap.zero_apply,
        SmoothBundleForm.eval₂_apply]; rfl⟩
  have hJu := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.eval₂ x (-(J x u)) v) h0
  rw [hσ.ricciForm_eval₂, SmoothBundleForm.eval₂_apply,
    show J x (-(J x u)) = u by
      change J.toEndomorphism x (-(J.toEndomorphism x u)) = u
      rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg]] at hJu
  change hσ.ricciTensor x u v = 0 at hJu; simpa only [LinearMap.zero_apply] using hJu

/-- The degree-`2` de Rham cohomology class `[ρ_σ] ∈ H²_dR(M, ℝ)` of the Ricci form. -/
def ricciClass (hσ : σ.IsKahlerForm E) : deRhamCohomology 𝓘(ℝ, E) M 2 :=
  deRhamCohomology.mk 𝓘(ℝ, E) 2
    ⟨hσ.ricciForm, (mem_closedForms 𝓘(ℝ, E) _).mpr
      ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm)⟩

/-- Definitional unfolding of `IsKahler.ricciClass`. -/
theorem ricciClass_def (hσ : σ.IsKahlerForm E) :
    hσ.ricciClass = deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨hσ.ricciForm, (mem_closedForms 𝓘(ℝ, E) _).mpr
        ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm)⟩ := (rfl)

/-- The **first Chern class** `c₁(M) = (2π)⁻¹ [ρ_σ] ∈ H²_dR(M, ℝ)` represented by a Kähler form. -/
def firstChernClass (hσ : σ.IsKahlerForm E) : deRhamCohomology 𝓘(ℝ, E) M 2 :=
  (2 * Real.pi)⁻¹ • hσ.ricciClass

/-- Definitional unfolding of `IsKahler.firstChernClass`. -/
theorem firstChernClass_def (hσ : σ.IsKahlerForm E) :
    hσ.firstChernClass = (2 * Real.pi)⁻¹ • hσ.ricciClass := (rfl)

/-- **Biholomorphic naturality of the Ricci form**: pulling back a Kähler form along a
biholomorphism pulls back its Ricci form. -/
theorem ricciForm_mpullback {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    [T2Space N] {τ : SmoothTwoForm 𝓘(ℝ, E') N} (hτ : τ.IsKahlerForm E')
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    (hτ.mpullback_diffeomorph Φ).ricciForm =
      SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff hτ.ricciForm := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; have : FiniteDimensional ℝ E' := .trans ℝ ℂ E'
  have hΦR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Φ := Φ.isLocalDiffeomorph.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.contMDiff.mdifferentiable (by simp))
  let g₁ := (hτ.mpullback_diffeomorph Φ).toContMDiffRiemannianMetric
  let g₂ := hτ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₁
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) := ⟨g₂.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) :=
    Bundle.instIsContMDiffRiemannianBundle g₂
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E') Φ :=
    { contMDiff := hΦR.contMDiff
      isInvertible_mfderiv := fun y ↦ hΦR.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y u v ↦ by
        change g₂.inner (Φ y) _ _ = g₁.inner y u v
        rw [toContMDiffRiemannianMetric_inner, toContMDiffRiemannianMetric_inner,
          SmoothForm.eval₂_mpullback, (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute] }
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [ricciForm_eval₂, SmoothForm.eval₂_mpullback, hτ.ricciForm_eval₂,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute u,
    ricciTensor_eq_leviCivitaConnection, ricciTensor_eq_leviCivitaConnection]
  exact (hisom.ricciTensor_mfderiv x _ v).symm

end ComplexManifoldRicci

end SmoothTwoForm.IsKahler

end TauCeti

end
