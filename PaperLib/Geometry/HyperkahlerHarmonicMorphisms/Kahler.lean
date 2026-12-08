/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Real-Manifold Kähler Structures, Covariant Identities, and Complex-Manifold Bridge

Intrinsic real-manifold Riemannian-Hermitian and Kähler structures on smooth Riemannian manifolds:
fundamental differential two-forms, covariant derivative skew-symmetries, the cyclic exterior
derivative identity, the fundamental Nijenhuis--exterior Kähler identity, equivalence of `∇ J = 0`
with `dω_J = 0 ∧ N_J = 0`, naturality of the Nijenhuis tensor under diffeomorphisms, and the bridge
to `SmoothTwoForm.IsKahlerForm` on complex manifolds.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian`: orthogonality
  `⟪J x u, J x v⟫ = ⟪u, v⟫` of a smooth almost complex structure with respect to a Riemannian
  bundle metric.
* `TauCeti.SmoothAlmostComplexStructure.fundamentalTwoForm`: the smooth differential two-form
  `ω_J` of a smooth almost complex structure, satisfying `ω_J(u, v) = ⟪J x u, v⟫` and
  `ω_J.Compatible J` whenever `J` is Riemannian-Hermitian.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_covariant` and
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_apply`: torsion-free covariant formula
  and diffeomorphism naturality for the Nijenhuis tensor.
* `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian.mextDeriv_fundamentalTwoForm_eq` and
  `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian.two_mul_inner_hom_eq`: cyclic
  exterior-derivative identity and fundamental Kähler identity.
* `TauCeti.SmoothAlmostComplexStructure.IsKahlerStructure`,
  `TauCeti.SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero`, and
  `TauCeti.SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff`: real-manifold
  Kähler structures (`IsRiemannianHermitian` and `∇ J = 0`), equivalence with `ω_J.IsClosed ∧
  J.nijenhuis = 0`, and complex-manifold bridge.
* `TauCeti.SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold`: identification of
  `ofComplexManifold E E` with multiplication by `Complex.I` under `NormedSpace.fromTangentSpace`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothAlmostComplexStructure

section Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost complex structure `J` on `(M, g)` is **Riemannian-Hermitian** (orthogonal) if
`⟪J x u, J x v⟫ = ⟪u, v⟫` for every `x : M` and `u, v : TangentSpace I x`. -/
@[expose] def IsRiemannianHermitian (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫

@[grind =] theorem isRiemannianHermitian_iff {J : SmoothAlmostComplexStructure I M} :
    J.IsRiemannianHermitian ↔ ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫ :=
  Iff.rfl

/-- Negating a Riemannian-Hermitian almost complex structure preserves orthogonality. -/
theorem IsRiemannianHermitian.neg {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) : (-J).IsRiemannianHermitian := fun x u v ↦ by
  rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right, _root_.neg_neg, hJ x u v]

namespace IsRiemannianHermitian
variable {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
include hJ

/-- Fiberwise orthogonality `⟪J x u, J x v⟫ = ⟪u, v⟫`. -/
theorem inner_apply (x : M) (u v : TangentSpace I x) : ⟪J x u, J x v⟫ = ⟪u, v⟫ := hJ x u v

/-- Fiberwise norm preservation `‖J x u‖ = ‖u‖`. -/
theorem norm_apply (x : M) (u : TangentSpace I x) : ‖J x u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hJ x u u]

/-- Fiberwise skew-adjointness `⟪J x u, v⟫ = -⟪u, J x v⟫`. -/
theorem inner_apply_left (x : M) (u v : TangentSpace I x) : ⟪J x u, v⟫ = -⟪u, J x v⟫ := by
  have h := hJ x u (J x v); rw [J.apply_apply, inner_neg_right] at h; linarith

/-- Symmetric skew-adjointness `⟪u, J x v⟫ = -⟪J x u, v⟫`. -/
theorem inner_apply_right (x : M) (u v : TangentSpace I x) : ⟪u, J x v⟫ = -⟪J x u, v⟫ := by
  linarith [hJ.inner_apply_left x u v]

/-- Every tangent vector `u` is orthogonal to `J x u`: `⟪J x u, u⟫ = 0`. -/
theorem inner_apply_self (x : M) (u : TangentSpace I x) : ⟪J x u, u⟫ = 0 := by
  linarith [hJ.inner_apply_left x u u, real_inner_comm u (J x u)]
end IsRiemannianHermitian
end Metric

section CovariantGeneral
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Anticommutation of `∇_u J` with `J`: `(∇_u J)(J_x v) = -J_x ((∇_u J) v)`. -/
theorem hom_apply_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (x : M) (u v : TangentSpace I x) :
    cov.hom cov J.toEndomorphism x u (J x v) = -J x (cov.hom cov J.toEndomorphism x u v) := by
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  let V := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hV0 : V x = v := extend_apply_self E v
  have hJJV : (fun y ↦ J.toEndomorphism y (J y (V y))) = (fun _ : M ↦ (-1 : ℝ)) • V := by
    ext y; simp [J.apply_apply y (V y)]
  have h1 := cov.hom_apply cov hJm (J.mdifferentiableAt_apply hV) u
  have h2 := cov.hom_apply cov hJm hV u
  rw [hV0] at h1 h2
  have hneg : cov (fun y ↦ J.toEndomorphism y (J y (V y))) x u = -cov V x u := by
    have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M ↦ (-1 : ℝ)) x :=
      (contMDiffAt_const (c := (-1 : ℝ))).mdifferentiableAt (n := ∞) (by simp)
    rw [hJJV, cov.isCovariantDerivativeOnUniv.leibniz hV hc]; simp [mvfderiv_const]
  have hJJ : J.toEndomorphism x (J.toEndomorphism x (cov V x u)) = -cov V x u :=
    J.apply_apply x (cov V x u)
  change _ = -(J.toEndomorphism x _)
  rw [h1, h2, hneg, map_sub, hJJ]; abel

/-- `J_x ((∇_u J) v) = -(∇_u J)(J_x v)`. -/
theorem apply_hom_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (x : M) (u v : TangentSpace I x) :
    J x (cov.hom cov J.toEndomorphism x u v) = -cov.hom cov J.toEndomorphism x u (J x v) := by
  rw [J.hom_apply_apply cov x u v, _root_.neg_neg]

/-- Torsion-free covariant expression for the Nijenhuis tensor:
`N_J(v, w) = (∇_{J v} J) w - (∇_{J w} J) v + J ((∇_w J) v - (∇_v J) w)`. -/
theorem nijenhuis_eq_covariant
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (htors : cov.torsion = 0)
    (J : SmoothAlmostComplexStructure I M) (x : M) (v w : TangentSpace I x) :
    J.nijenhuis x v w = cov.hom cov J.toEndomorphism x (J x v) w -
      cov.hom cov J.toEndomorphism x (J x w) v +
      J x (cov.hom cov J.toEndomorphism x w v - cov.hom cov J.toEndomorphism x v w) := by
  let V := extend E v; let W := extend E w
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hVx : V x = v := extend_apply_self E v
  have hWx : W x = w := extend_apply_self E w
  have hN := J.nijenhuis_apply hV hW
  rw [← cov.torsion_eq_zero_iff.mp htors (J.mdifferentiableAt_apply hV)
      (J.mdifferentiableAt_apply hW), ← cov.torsion_eq_zero_iff.mp htors hV hW,
    ← cov.torsion_eq_zero_iff.mp htors (J.mdifferentiableAt_apply hV) hW,
    ← cov.torsion_eq_zero_iff.mp htors hV (J.mdifferentiableAt_apply hW)] at hN
  have hh1 := cov.hom_apply cov hJm hW (J x v)
  have hh2 := cov.hom_apply cov hJm hV (J x w)
  have hh3 := cov.hom_apply cov hJm hV w
  have hh4 := cov.hom_apply cov hJm hW v
  have hJw (a : TangentSpace I x) : J x a = J.toEndomorphism x a := rfl
  have hJJ1 : J.toEndomorphism x (J.toEndomorphism x (cov W x v)) = -cov W x v :=
    J.apply_apply x (cov W x v)
  have hJJ2 : J.toEndomorphism x (J.toEndomorphism x (cov V x w)) = -cov V x w :=
    J.apply_apply x (cov V x w)
  simp only [hVx, hWx, hJw] at hN hh1 hh2 hh3 hh4 ⊢
  rw [hN, hh1, hh2, hh3, hh4]
  simp only [map_sub, hJJ1, hJJ2]; abel

/-- Naturality of the Nijenhuis tensor under a smooth diffeomorphism `h : M ≃ₘ⟮I, I'⟯ N`:
`dh_x ((J.pullback h).nijenhuis x v w) = J.nijenhuis (h x) (dh_x v) (dh_x w)`. -/
theorem nijenhuis_pullback_apply {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)
    (x : M) (v w : TangentSpace I x) :
    mfderiv I I' h x ((J.pullback h).nijenhuis x v w) =
      J.nijenhuis (h x) (mfderiv I I' h x v) (mfderiv I I' h x w) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let V' := extend E' (mfderiv I I' h x v); let W' := extend E' (mfderiv I I' h x w)
  have hV'c : CMDiffAt ∞ (T% V') (h x) := contMDiffAt_extend I' E' _
  have hW'c : CMDiffAt ∞ (T% W') (h x) := contMDiffAt_extend I' E' _
  have hV' : MDiffAt (T% V') (h x) := hV'c.mdifferentiableAt (by simp)
  have hW' : MDiffAt (T% W') (h x) := hW'c.mdifferentiableAt (by simp)
  let V := VectorField.mpullback I I' h V'; let W := VectorField.mpullback I I' h W'
  have hinv := h.isInvertible_mfderiv (n := ∞) (x := x) (by simp)
  have hV := (hV'c.mpullback_vectorField_preimage (h.contMDiff x) hinv le_rfl).mdifferentiableAt
    (by simp)
  have hW := (hW'c.mpullback_vectorField_preimage (h.contMDiff x) hinv le_rfl).mdifferentiableAt
    (by simp)
  have hVx : V x = v := by
    change (mfderiv I I' h x).inverse (extend E' (mfderiv I I' h x v) (h x)) = v
    rw [extend_apply_self, hinv.inverse_apply_self]
  have hWx : W x = w := by
    change (mfderiv I I' h x).inverse (extend E' (mfderiv I I' h x w) (h x)) = w
    rw [extend_apply_self, hinv.inverse_apply_self]
  have hJpull {U' : Π z : N, TangentSpace I' z} :
      (fun y ↦ (J.pullback h) y (VectorField.mpullback I I' h U' y)) =
        VectorField.mpullback I I' h (fun z ↦ J z (U' z)) := funext fun y ↦ by
    have hinvy := h.isInvertible_mfderiv (n := ∞) (x := y) (by simp)
    apply hinvy.injective
    rw [mfderiv_pullback_apply, VectorField.mpullback_apply, VectorField.mpullback_apply,
      hinvy.self_apply_inverse, hinvy.self_apply_inverse]
  have hN1 := (J.pullback h).nijenhuis_apply hV hW
  have hN2 := J.nijenhuis_apply hV' hW'
  rw [← hVx, ← hWx, hN1, hJpull, hJpull,
    ← VectorField.mpullback_mlieBracket (J.mdifferentiableAt_apply hV')
      (J.mdifferentiableAt_apply hW') (h.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket hV' hW' (h.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket (J.mdifferentiableAt_apply hV') hW'
      (h.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket hV' (J.mdifferentiableAt_apply hW')
      (h.contMDiff x) (n := ∞) (by simp)]
  simp only [map_sub, mfderiv_pullback_apply, VectorField.mpullback_apply, hinv.self_apply_inverse]
  have hV'x : V' (h x) = mfderiv I I' h x v := extend_apply_self E' _
  have hW'x : W' (h x) = mfderiv I I' h x w := extend_apply_self E' _
  rw [hVx, hWx, ← hV'x, ← hW'x, hN2]

/-- Pulling back an integrable smooth almost complex structure along a diffeomorphism preserves
integrability (`nijenhuis = 0`). -/
theorem nijenhuis_pullback_eq_zero {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : M ≃ₘ⟮I, I'⟯ N) {J : SmoothAlmostComplexStructure I' N}
    (hJ : J.nijenhuis = 0) : (J.pullback h).nijenhuis = 0 := by
  ext x v w
  apply (h.isInvertible_mfderiv (n := ∞) (x := x) (by simp)).injective
  rw [J.nijenhuis_pullback_apply h x v w, hJ]; simp
end CovariantGeneral

section FundamentalTwoForm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of the antisymmetrized two-form `(u, v) ↦ (⟪J x u, v⟫ - ⟪J x v, u⟫) / 2`. -/
theorem isSmoothForm_fundamentalRoughForm (J : SmoothAlmostComplexStructure I M) :
    IsSmoothForm I ∞ (fun x : M ↦
      (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ (TangentSpace I x) ℝ
        ((innerSL ℝ (E := TangentSpace I x)).comp (J.toEndomorphism x))) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  have hext (u : E) : CMDiffAt ∞
      (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
        Π y : M, TangentSpace I y)) x := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) u] at h
  have hinner (u w : E) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ⟪J y ((trivializationAt E (TangentSpace I) x).symm y u),
        (trivializationAt E (TangentSpace I) x).symm y w⟫) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      ((J.toEndomorphism.contMDiff x).clm_bundle_apply (hext u)) (hext w)
  refine (contMDiffAt_const (c := (2⁻¹ : ℝ)).mul
    ((hinner (v 0) (v 1)).sub (hinner (v 1) (v 0)))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  simp [(trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy]

/-- The **fundamental two-form** `ω_J` of `J` on `(M, g)`, antisymmetrizing `(u, v) ↦ ⟪J x u, v⟫`;
when `J` is Riemannian-Hermitian, `ω_J(u, v) = ⟪J x u, v⟫`. -/
@[expose] def fundamentalTwoForm (J : SmoothAlmostComplexStructure I M) : SmoothTwoForm I M :=
  ⟨fun x ↦ (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ (TangentSpace I x) ℝ
      ((innerSL ℝ (E := TangentSpace I x)).comp (J.toEndomorphism x)),
    (isSmoothForm_fundamentalRoughForm J).mem_smoothBundleForms⟩

/-- General ordered-pair evaluation: `ω_J(u, v) = 2⁻¹ * (⟪J x u, v⟫ - ⟪J x v, u⟫)`. -/
theorem fundamentalTwoForm_eval₂ (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v : TangentSpace I x) :
    J.fundamentalTwoForm.eval₂ x u v = 2⁻¹ * (⟪J x u, v⟫ - ⟪J x v, u⟫) := by
  rw [SmoothBundleForm.eval₂_apply]
  change ((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ (TangentSpace I x) ℝ
    ((innerSL ℝ (E := TangentSpace I x)).comp (J.toEndomorphism x))) ![u, v] = _
  simp [ContinuousAlternatingMap.alternatizeBilinCLM_apply]

@[simp] theorem fundamentalTwoForm_neg (J : SmoothAlmostComplexStructure I M) :
    (-J).fundamentalTwoForm = -J.fundamentalTwoForm :=
  SmoothBundleForm.ext_eval₂ fun x u v ↦ by
    rw [SmoothBundleForm.eval₂_neg, fundamentalTwoForm_eval₂, fundamentalTwoForm_eval₂,
      neg_apply, neg_apply, inner_neg_left, inner_neg_left]; ring

namespace IsRiemannianHermitian
variable {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
include hJ

/-- For a Riemannian-Hermitian structure `J`, `ω_J(u, v) = ⟪J x u, v⟫`. -/
theorem fundamentalTwoForm_eval₂_eq (x : M) (u v : TangentSpace I x) :
    J.fundamentalTwoForm.eval₂ x u v = ⟪J x u, v⟫ := by
  rw [J.fundamentalTwoForm_eval₂, hJ.inner_apply_left x v u, real_inner_comm v (J x u)]; ring

/-- Evaluating `ω_J(u, J x v)` recovers the Riemannian inner product `⟪u, v⟫`. -/
theorem fundamentalTwoForm_eval₂_apply_right (x : M) (u v : TangentSpace I x) :
    J.fundamentalTwoForm.eval₂ x u (J x v) = ⟪u, v⟫ := by
  rw [hJ.fundamentalTwoForm_eval₂_eq, hJ.inner_apply]

/-- The fundamental two-form `ω_J` of a Riemannian-Hermitian structure `J` is compatible with `J`.
-/
theorem compatible_fundamentalTwoForm : J.fundamentalTwoForm.Compatible J :=
  SmoothTwoForm.compatible_of_inner_eq fun x u v ↦
    (hJ.fundamentalTwoForm_eval₂_apply_right x u v).symm

/-- The fundamental two-form `ω_J` of a Riemannian-Hermitian structure `J` is `J`-invariant. -/
theorem invariant_fundamentalTwoForm : J.fundamentalTwoForm.Invariant J :=
  hJ.compatible_fundamentalTwoForm.invariant

/-- The fundamental two-form `ω_J` of a Riemannian-Hermitian structure `J` tames `J`. -/
theorem tames_fundamentalTwoForm : J.fundamentalTwoForm.Tames J :=
  hJ.compatible_fundamentalTwoForm.tames

/-- The fundamental two-form `ω_J` of a Riemannian-Hermitian structure `J` is nondegenerate. -/
theorem isNondegenerate_fundamentalTwoForm : J.fundamentalTwoForm.IsNondegenerate :=
  hJ.compatible_fundamentalTwoForm.isNondegenerate
end IsRiemannianHermitian

/-! ### Real-manifold Kähler structures and covariant derivative identities -/

/-- A smooth almost complex structure `J` on `(M, g)` is a **Kähler structure** if `J` is
Riemannian-Hermitian and parallel with respect to the Levi-Civita connection (`∇ J = 0`). -/
@[expose] def IsKahlerStructure (J : SmoothAlmostComplexStructure I M) : Prop :=
  J.IsRiemannianHermitian ∧
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v = 0

@[grind =] theorem isKahlerStructure_iff {J : SmoothAlmostComplexStructure I M} :
    J.IsKahlerStructure ↔ J.IsRiemannianHermitian ∧ ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v = 0 :=
  Iff.rfl

/-- Every Kähler structure is Riemannian-Hermitian. -/
theorem IsKahlerStructure.isRiemannianHermitian {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) : J.IsRiemannianHermitian := hJ.1

/-- The Levi-Civita covariant derivative of a Kähler structure `J` vanishes identically. -/
theorem IsKahlerStructure.leviCivita_hom_eq_zero {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v = 0 :=
  hJ.2 x u v

/-- Skew-adjointness of `∇_u J` for a metric-compatible connection:
`⟪(∇_u J) v, w⟫ = -⟪v, (∇_u J) w⟫`. -/
theorem IsRiemannianHermitian.inner_hom_left
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    ⟪cov.hom cov J.toEndomorphism x u v, w⟫ = -⟪v, cov.hom cov J.toEndomorphism x u w⟫ := by
  let U := extend E u; let V := extend E v; let W := extend E w
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h1 := hcov.mvfderiv_inner_eq U (J.mdifferentiableAt_apply hV) hW
  have h2 := hcov.mvfderiv_inner_eq U hV (J.mdifferentiableAt_apply hW)
  have hfn : (fun y ↦ ⟪J y (V y), W y⟫) = -fun y ↦ ⟪V y, J y (W y)⟫ :=
    funext fun y ↦ hJ.inner_apply_left y (V y) (W y)
  have hd : mvfderiv I (fun y ↦ ⟪J y (V y), W y⟫) x (U x) =
      -mvfderiv I (fun y ↦ ⟪V y, J y (W y)⟫) x (U x) := by
    rw [hfn, mvfderiv_neg, FunLike.coe_neg, Pi.neg_apply]
  have hhV := cov.hom_apply cov hJm hV (U x)
  have hhW := cov.hom_apply cov hJm hW (U x)
  have hUx : U x = u := extend_apply_self E u
  have hVx : V x = v := extend_apply_self E v
  have hWx : W x = w := extend_apply_self E w
  rw [← hUx, ← hVx, ← hWx, hhV, hhW, inner_sub_left, inner_sub_right]
  have hs1 := hJ.inner_apply_left x (cov V x (U x)) (W x)
  have hs2 := hJ.inner_apply_right x (V x) (cov W x (U x))
  change _ = _ at hs1 hs2; linarith

/-- **Cyclic exterior-derivative identity** for `ω_J` under any Levi-Civita connection `cov`:
`dω_J(u, v, w) = ⟪(∇_u J) v, w⟫ + ⟪(∇_v J) w, u⟫ + ⟪(∇_w J) u, v⟫`. -/
theorem IsRiemannianHermitian.mextDeriv_fundamentalTwoForm_eq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : cov.IsLeviCivitaConnection I)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] =
      ⟪cov.hom cov J.toEndomorphism x u v, w⟫ +
        ⟪cov.hom cov J.toEndomorphism x v w, u⟫ +
        ⟪cov.hom cov J.toEndomorphism x w u, v⟫ := by
  let U := extend E u; let V := extend E v; let W := extend E w
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hd := mextDeriv_apply_two (J.fundamentalTwoForm.mdifferentiableAt x) hU hV hW
  have he (A B : Π y : M, TangentSpace I y) :
      (fun y ↦ J.fundamentalTwoForm.1 y ![A y, B y]) = fun y ↦ ⟪J y (A y), B y⟫ :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply J.fundamentalTwoForm y (A y) (B y)).symm.trans
      (hJ.fundamentalTwoForm_eval₂_eq y (A y) (B y))
  rw [he, he, he, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hJ.fundamentalTwoForm_eval₂_eq,
    hJ.fundamentalTwoForm_eval₂_eq, hJ.fundamentalTwoForm_eval₂_eq] at hd
  have hm1 := hcov.isMetricCompatible.mvfderiv_inner_eq U (J.mdifferentiableAt_apply hV) hW
  have hm2 := hcov.isMetricCompatible.mvfderiv_inner_eq V (J.mdifferentiableAt_apply hU) hW
  have hm3 := hcov.isMetricCompatible.mvfderiv_inner_eq W (J.mdifferentiableAt_apply hU) hV
  rw [← cov.torsion_eq_zero_iff.mp hcov.torsion hU hV,
    ← cov.torsion_eq_zero_iff.mp hcov.torsion hU hW,
    ← cov.torsion_eq_zero_iff.mp hcov.torsion hV hW] at hd
  have hhUV := cov.hom_apply cov hJm hV (U x)
  have hhWU := cov.hom_apply cov hJm hU (W x)
  have hhVU := cov.hom_apply cov hJm hU (V x)
  have hUx : U x = u := extend_apply_self E u
  have hVx : V x = v := extend_apply_self E v
  have hWx : W x = w := extend_apply_self E w
  rw [← hUx, ← hVx, ← hWx, hd, hm1, hm2, hm3,
    hJ.inner_hom_left hcov.isMetricCompatible x (V x) (W x) (U x), hhUV, hhWU, hhVU]
  have hJw (a : TangentSpace I x) : J x a = J.toEndomorphism x a := rfl
  simp only [hJw, map_sub, inner_sub_left, inner_sub_right]
  have hc1 := hJ.inner_apply_left x (cov V x (U x)) (W x)
  have hc2 := hJ.inner_apply_left x (cov U x (V x)) (W x)
  have hc3 := hJ.inner_apply_left x (cov U x (W x)) (V x)
  have hc4 := hJ.inner_apply_left x (cov W x (U x)) (V x)
  have hc5 := hJ.inner_apply_left x (cov W x (V x)) (U x)
  have hc6 := hJ.inner_apply_left x (cov V x (W x)) (U x)
  have hr1 := real_inner_comm (cov V x (U x)) (J.toEndomorphism x (W x))
  have hr2 := real_inner_comm (cov U x (V x)) (J.toEndomorphism x (W x))
  have hr3 := real_inner_comm (cov U x (W x)) (J.toEndomorphism x (V x))
  have hr4 := real_inner_comm (cov W x (U x)) (J.toEndomorphism x (V x))
  have hr5 := real_inner_comm (cov W x (V x)) (J.toEndomorphism x (U x))
  have hr6 := real_inner_comm (cov V x (W x)) (J.toEndomorphism x (U x))
  have hr7 := real_inner_comm (W x) (cov (fun y ↦ J.toEndomorphism y (U y)) x (V x))
  have hr8 := real_inner_comm (W x) (J.toEndomorphism x (cov U x (V x)))
  simp only [hJw] at hc1 hc2 hc3 hc4 hc5 hc6 hm1 hm2 hm3; linarith

/-- **Fundamental Kähler identity** for a Riemannian-Hermitian structure `J` and Levi-Civita `cov`:
`2 * ⟪(∇_u J) v, w⟫ = dω_J(u, v, w) - dω_J(u, J_x v, J_x w) - ⟪J_x (N_J(v, w)), u⟫`. -/
theorem IsRiemannianHermitian.two_mul_inner_hom_eq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : cov.IsLeviCivitaConnection I)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    2 * ⟪cov.hom cov J.toEndomorphism x u v, w⟫ =
      mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] -
        mextDeriv J.fundamentalTwoForm.1 x ![u, J x v, J x w] - ⟪J x (J.nijenhuis x v w), u⟫ := by
  have hd1 := hJ.mextDeriv_fundamentalTwoForm_eq hcov x u v w
  have hd2 := hJ.mextDeriv_fundamentalTwoForm_eq hcov x u (J x v) (J x w)
  have hN := J.nijenhuis_eq_covariant hcov.torsion x v w
  have hJN : J x (J.nijenhuis x v w) = -cov.hom cov J.toEndomorphism x (J x v) (J x w) +
      cov.hom cov J.toEndomorphism x (J x w) (J x v) -
      cov.hom cov J.toEndomorphism x w v + cov.hom cov J.toEndomorphism x v w := by
    have hmap_add (a b : TangentSpace I x) : J x (a + b) = J x a + J x b :=
      (J.toEndomorphism x).map_add a b
    have hmap_sub (a b : TangentSpace I x) : J x (a - b) = J x a - J x b :=
      (J.toEndomorphism x).map_sub a b
    rw [hN, hmap_add, hmap_sub, J.apply_apply, J.apply_hom_apply, J.apply_hom_apply]; abel
  have hs1 : ⟪cov.hom cov J.toEndomorphism x u (J x v), J x w⟫ =
      -⟪cov.hom cov J.toEndomorphism x u v, w⟫ := by
    rw [J.hom_apply_apply cov x u v, inner_neg_left, hJ.inner_apply]
  have hs2 : ⟪cov.hom cov J.toEndomorphism x (J x w) u, J x v⟫ =
      -⟪cov.hom cov J.toEndomorphism x (J x w) (J x v), u⟫ := by
    rw [hJ.inner_hom_left hcov.isMetricCompatible x (J x w) u (J x v), real_inner_comm]
  have hs3 : ⟪cov.hom cov J.toEndomorphism x w u, v⟫ =
      -⟪cov.hom cov J.toEndomorphism x w v, u⟫ := by
    rw [hJ.inner_hom_left hcov.isMetricCompatible x w u v, real_inner_comm]
  rw [hd1, hd2, hJN, hs1, hs2, hs3, inner_add_left, inner_sub_left, inner_add_left,
    inner_neg_left]; ring

/-- Specialization of the Kähler covariant-derivative identity to the canonical Levi-Civita
connection `leviCivitaConnection I M`. -/
theorem IsRiemannianHermitian.two_mul_inner_leviCivita_hom_eq
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    2 * ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u v, w⟫ =
      mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] -
        mextDeriv J.fundamentalTwoForm.1 x ![u, J x v, J x w] - ⟪J x (J.nijenhuis x v w), u⟫ :=
  hJ.two_mul_inner_hom_eq (isLeviCivitaConnection_leviCivitaConnection I) x u v w

/-- **Real-manifold Kähler equivalence**: a Riemannian-Hermitian structure `J` is Kähler (`∇ J = 0`)
if and only if `dω_J = 0` and `N_J = 0`. -/
theorem IsRiemannianHermitian.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) :
    J.IsKahlerStructure ↔ J.fundamentalTwoForm.IsClosed ∧ J.nijenhuis = 0 := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  constructor
  · rintro ⟨_, hpar⟩
    refine ⟨(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mpr fun x ↦ ?_, ?_⟩
    · ext v
      have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm
      rw [hv, hJ.mextDeriv_fundamentalTwoForm_eq hLC, hpar, hpar, hpar]; simp
    · ext x v w
      rw [J.nijenhuis_eq_covariant hLC.torsion, hpar, hpar, hpar, hpar]
      simp [(J.toEndomorphism x).map_zero]
  · rintro ⟨hclosed, hN⟩
    refine ⟨hJ, fun x u v ↦ ext_inner_right ℝ fun w ↦ ?_⟩
    have hid := hJ.two_mul_inner_leviCivita_hom_eq x u v w
    rw [(SmoothForm.isClosed_def _).mp hclosed, hN] at hid
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply,
      (J.toEndomorphism x).map_zero, inner_zero_left, sub_zero] at hid ⊢
    linarith

/-- Unconditional Kähler equivalence: `J.IsKahlerStructure ↔ J.IsRiemannianHermitian ∧
J.fundamentalTwoForm.IsClosed ∧ J.nijenhuis = 0`. -/
theorem isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero
    (J : SmoothAlmostComplexStructure I M) :
    J.IsKahlerStructure ↔
      J.IsRiemannianHermitian ∧ J.fundamentalTwoForm.IsClosed ∧ J.nijenhuis = 0 :=
  ⟨fun hK ↦ ⟨hK.1, (hK.1.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mp hK⟩,
    fun ⟨hJ, hc, hN⟩ ↦ (hJ.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr ⟨hc, hN⟩⟩

/-- The fundamental two-form `ω_J` of a Kähler structure `J` is closed. -/
theorem IsKahlerStructure.isClosed_fundamentalTwoForm {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : J.fundamentalTwoForm.IsClosed :=
  ((hK.1.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mp hK).1

/-- Every Kähler structure `J` has vanishing Nijenhuis tensor (`N_J = 0`). -/
theorem IsKahlerStructure.nijenhuis_eq_zero {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : J.nijenhuis = 0 :=
  ((hK.1.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mp hK).2

/-- The fundamental two-form `ω_J` of a Kähler structure `J` is symplectic. -/
theorem IsKahlerStructure.isSymplectic_fundamentalTwoForm {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : J.fundamentalTwoForm.IsSymplectic :=
  ⟨hK.isClosed_fundamentalTwoForm, hK.1.isNondegenerate_fundamentalTwoForm⟩

/-- Negating a Kähler structure gives a Kähler structure. -/
theorem IsKahlerStructure.neg {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : (-J).IsKahlerStructure :=
  (hK.1.neg.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr
    ⟨J.fundamentalTwoForm_neg.symm ▸ hK.isClosed_fundamentalTwoForm.neg,
      J.nijenhuis_neg.trans hK.nijenhuis_eq_zero⟩
end FundamentalTwoForm

section ComplexManifoldBridge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Complex-manifold Kähler bridge**: when `ofComplexManifold E M` is Riemannian-Hermitian, it is
a Kähler structure (`∇ J_ℂ = 0`) iff its fundamental two-form is `SmoothTwoForm.IsKahlerForm E`. -/
theorem isKahlerStructure_ofComplexManifold_iff
    (hHerm : (ofComplexManifold E M).IsRiemannianHermitian) :
    (ofComplexManifold E M).IsKahlerStructure ↔
      (ofComplexManifold E M).fundamentalTwoForm.IsKahlerForm E := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [hHerm.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero, SmoothTwoForm.isKahlerForm_iff]
  exact ⟨fun ⟨hc, _⟩ ↦ ⟨hc, hHerm.compatible_fundamentalTwoForm⟩,
    fun ⟨hc, _⟩ ↦ ⟨hc, nijenhuis_ofComplexManifold⟩⟩
end ComplexManifoldBridge

section ComplexModelSpace

/-- On a complex normed space `E` viewed as a real manifold, `ofComplexManifold E E` acts by
scalar multiplication by `Complex.I` under `NormedSpace.fromTangentSpace`. -/
theorem fromTangentSpace_ofComplexManifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : E) (v : TangentSpace 𝓘(ℝ, E) z) :
    NormedSpace.fromTangentSpace z (ofComplexManifold E E z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  (NormedSpace.fromTangentSpace_apply z _).trans (ofComplexManifold_apply (E := E) (M := E) z v)

end ComplexModelSpace
end SmoothAlmostComplexStructure
end TauCeti
end
