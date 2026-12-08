/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Local Kähler Curvature, Ricci–Volume Identity, and Wirtinger Laplacian

standard Lean axioms Kähler curvature and Laplacian formulas in local holomorphic coordinates:

1. **Local Kähler connection, curvature tensor, and Ricci formula**:
   `TauCeti.kahlerChristoffel`, `TauCeti.kahlerChristoffel_eq_inv_hermMat_mul_wirtDel`,
   `TauCeti.curvatureTensor_stdReVec_stdReVec`,
   `TauCeti.curvatureTensor_stdReVec_stdImVec`,
   `TauCeti.wirtDelBar_kahlerChristoffel_eq`, and
   `TauCeti.ricciForm_eq_neg_realIDelDelBar_log_det`.
2. **Global Ricci–Volume Identity and local Laplacian–Wirtinger identity**:
   `TauCeti.SmoothTwoForm.IsKahler.ricciForm_sub_eq_neg_realIDelDelBar`,
   `TauCeti.laplaceBeltrami_eq_four_mul_sum_inv_hermMat`, and
   `TauCeti.laplaceBeltrami_comp_holomorphic`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Finset Matrix Module Set
open TopologicalSpace VectorField
open scoped ComplexOrder ContDiff InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Elementwise Topology TauCeti.ComplexManifold

namespace TauCeti

/-- Smooth Riemannian bundle instance induced by a Kähler form `σ` on `U ⊆ Fin n → ℂ`. -/
theorem kahlerSmoothRiemannianBundle {n : ℕ} {U : Opens (Fin n → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hσ : σ.IsKahlerForm (Fin n → ℂ)) :
    let _ := kahlerRiemannianBundle hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun y : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) y) :=
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

/-- A smooth tangent vector field on an open subset `U ⊆ Fin n → ℂ` is smooth as a function
`U → Fin n → ℂ`. -/
theorem contMDiff_tangentSection_toFun {n : ℕ} {U : Opens (Fin n → ℂ)}
    {W : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y}
    (hW : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun y : U ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U))) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (fun y : U ↦ (W y : Fin n → ℂ)) := by
  have htm : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun y : U ↦ (⟨y.1, W y⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ))) := by
    refine (((contMDiff_subtype_val (U := U)).contMDiff_tangentMap (n := ∞)
      (by simp)).comp hW).congr fun y ↦ ?_
    simp only [Function.comp_apply, tangentMap, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  intro z
  have hz := (Bundle.contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, Fin n → ℂ))
    (IB := 𝓘(ℝ, Fin n → ℂ)) (n := ∞)).mp (htm z)
  refine hz.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp; rfl

private def toVec {n : ℕ} {U : Opens (Fin n → ℂ)} {z : U}
    (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) : Fin n → ℂ := v

private lemma toVec_J {n : ℕ} {U : Opens (Fin n → ℂ)} (z : U)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
    toVec (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z v) =
      Complex.I • toVec v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U) z (toVec v)

private lemma ofComplexManifold_square {n : ℕ} {U : Opens (Fin n → ℂ)}
    (z : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
    SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z v) = -v := by
  change toVec _ = -(toVec v)
  rw [toVec_J, toVec_J, smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma ofComplexManifold_constVF {n : ℕ} {U : Opens (Fin n → ℂ)}
    (z : U) (v : Fin n → ℂ) :
    ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U).toEndomorphism z)
      (constVF v z) = constVF (Complex.I • v) z :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U) z v

private lemma ofComplexManifold_constVF_stdReVec {n : ℕ} {U : Opens (Fin n → ℂ)}
    (z : U) (c : Fin n) :
    SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (constVF (stdReVec c) z) =
      constVF (stdImVec c) z :=
  (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U)
    z (stdReVec c)).trans (I_smul_stdReVec c)

private lemma ofComplexManifold_constVF_stdImVec {n : ℕ} {U : Opens (Fin n → ℂ)}
    (z : U) (c : Fin n) :
    SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (constVF (stdImVec c) z) =
      -(constVF (stdReVec c) z) := by
  rw [← ofComplexManifold_constVF_stdReVec z c]
  exact ofComplexManifold_square z _

private lemma constVF_stdImVec {n : ℕ} {U : Opens (Fin n → ℂ)} (c : Fin n) :
    constVF (U := U) (stdImVec c) =
      fun y : U ↦ SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U y
        (constVF (stdReVec c) y) :=
  funext fun y ↦ (ofComplexManifold_constVF_stdReVec y c).symm

private def stdRealBasisTS {n : ℕ} {U : Opens (Fin n → ℂ)} (z : U) :
    Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
  stdRealBasis n

/-! ### Part 4: Local Kähler Levi-Civita connection, curvature tensor, and Ricci formula -/

section LocalKahlerCurvature

variable {n : ℕ} {U : Opens (Fin n → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}

/-- Christoffel vector `Γ(c, b)(z) = ∇_{e_c} (constVF e_b) (z)` in holomorphic coordinates. -/
def kahlerChristoffel (hσ : σ.IsKahlerForm (Fin n → ℂ)) (c b : Fin n) (z : U) : Fin n → ℂ :=
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U (constVF (stdReVec b)) z (constVF (stdReVec c) z)

private lemma leviCivita_apply_J (hσ : σ.IsKahlerForm (Fin n → ℂ))
    {W : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y} {z : U}
    (hW : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent
      (fun y : U ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)) z)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
        (fun y ↦ SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U y (W y)) z v =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z
        (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U W z v) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U
  have hK := isKahlerStructure_ofComplexManifold hσ
  have h0 := hK.leviCivita_hom_eq_zero z v (W z)
  rw [(leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).hom_apply
    (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := z) (by simp)) hW v] at h0
  exact sub_eq_zero.mp h0

/-- Symmetry of the coordinate Christoffel vectors: `Γ(c, b) = Γ(b, c)`. -/
theorem kahlerChristoffel_comm (hσ : σ.IsKahlerForm (Fin n → ℂ)) (c b : Fin n) (z : U) :
    kahlerChristoffel hσ c b z = kahlerChristoffel hσ b c z := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  have ht := (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).torsion_apply
    ((contMDiff_constVF (U := U) (stdReVec c) z).mdifferentiableAt (by simp))
    ((contMDiff_constVF (U := U) (stdReVec b) z).mdifferentiableAt (by simp))
  rw [torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, Fin n → ℂ), mlieBracket_constVF, sub_zero] at ht
  change (0 : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = _ at ht
  exact sub_eq_zero.mp ht.symm

private lemma leviCivita_constVF_im_left (hσ : σ.IsKahlerForm (Fin n → ℂ)) (c b : Fin n) (z : U) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U (constVF (stdReVec b)) z (constVF (stdImVec c) z) =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z
        (constVF (kahlerChristoffel hσ c b z) z) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  have ht := (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).torsion_apply
    ((contMDiff_constVF (U := U) (stdImVec c) z).mdifferentiableAt (by simp))
    ((contMDiff_constVF (U := U) (stdReVec b) z).mdifferentiableAt (by simp))
  rw [torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, Fin n → ℂ), mlieBracket_constVF, sub_zero] at ht
  have h1 : leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U (constVF (stdReVec b)) z
        (constVF (stdImVec c) z) =
      leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U (constVF (stdImVec c)) z
        (constVF (stdReVec b) z) :=
    sub_eq_zero.mp ht.symm
  rw [h1, constVF_stdImVec c,
    leviCivita_apply_J hσ ((contMDiff_constVF _ z).mdifferentiableAt (by simp))]
  exact congrArg (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z)
    (kahlerChristoffel_comm hσ b c z)

private lemma leviCivita_constVF_im_both (hσ : σ.IsKahlerForm (Fin n → ℂ)) (c b : Fin n) (z : U) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U (constVF (stdImVec b)) z (constVF (stdImVec c) z) =
      -(constVF (kahlerChristoffel hσ c b z) z) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  rw [constVF_stdImVec b,
    leviCivita_apply_J hσ ((contMDiff_constVF _ z).mdifferentiableAt (by simp)),
    leviCivita_constVF_im_left hσ c b z]
  exact ofComplexManifold_square z _

/-- **Kähler `∂̄`-operator cancellation**: for any smooth vector field `W` on `U`,
`∇_{e_a} W + J(∇_{i e_a} W) = 2 ∂_{ā} W` (all Christoffel terms cancel identically). -/
theorem leviCivita_add_I_smul_im_eq_two_wirtDelBar (hσ : σ.IsKahlerForm (Fin n → ℂ))
    {W : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y}
    (hW : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun y : U ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)))
    (a : Fin n) (z : U) (k : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U W z (constVF (stdReVec a) z) +
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z
        (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U W z (constVF (stdImVec a) z))) k =
      2 * wirtDelBar (fun w ↦ extZero W w k) z.1 a := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  let cov := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
  have hW_fn : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (fun y : U ↦ (W y : Fin n → ℂ)) :=
    contMDiff_tangentSection_toFun hW
  let projC (r : Fin n) : (Fin n → ℂ) →L[ℝ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).toContinuousLinearMap.restrictScalars ℝ
  -- Expand `W` in the constant coordinate frame `{e_r, i e_r}`.
  have hWr (r : Fin n) : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (fun y : U ↦ (W y r).re) :=
    (Complex.reCLM.contDiff.contMDiff.comp (projC r).contDiff.contMDiff).comp hW_fn
  have hWi (r : Fin n) : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (fun y : U ↦ (W y r).im) :=
    (Complex.imCLM.contDiff.contMDiff.comp (projC r).contDiff.contMDiff).comp hW_fn
  have hW_eq : W = ∑ r : Fin n, fun y : U ↦
      ((W y r).re • constVF (stdReVec r) y + (W y r).im • constVF (stdImVec r) y) := by
    funext y
    rw [Finset.sum_apply]
    change toVec (W y) = _
    ext j
    change (W y j) = (∑ r : Fin n,
      ((W y r).re • stdReVec r + (W y r).im • stdImVec r)) j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.add_apply, Pi.smul_apply, stdReVec_apply, stdImVec_apply,
        ↓reduceIte, Complex.real_smul, mul_one, Complex.re_add_im]
    · intro r _ hrj
      simp only [Pi.add_apply, Pi.smul_apply, stdReVec_apply, stdImVec_apply,
        hrj.symm, ↓reduceIte, smul_zero, add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hterm_md (r : Fin n) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent
        (fun y : U ↦ (⟨y, (W y r).re • constVF (stdReVec r) y +
          (W y r).im • constVF (stdImVec r) y⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)) z :=
    ((((hWr r).smul_section (contMDiff_constVF _)).add_section
      ((hWi r).smul_section (contMDiff_constVF _))) z).mdifferentiableAt (by simp)
  have hcov_apply (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      toVec (cov W z v) = ∑ r : Fin n,
        (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z v • stdReVec r +
         (W z r).re • toVec (cov (constVF (stdReVec r)) z v) +
         (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z v • stdImVec r +
         (W z r).im • toVec (cov (constVF (stdImVec r)) z v))) := by
    have hcov_ts : cov W z v = ∑ r : Fin n,
        (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z v • constVF (stdReVec r) z +
         (W z r).re • cov (constVF (stdReVec r)) z v +
         (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z v • constVF (stdImVec r) z +
         (W z r).im • cov (constVF (stdImVec r)) z v)) := by
      conv_lhs => rw [hW_eq]
      rw [TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv
        (mem_univ z) (fun r _ ↦ hterm_md r), FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hadd_r := cov.isCovariantDerivativeOnUniv.add
        ((((hWr r).smul_section (contMDiff_constVF (stdReVec r))) z).mdifferentiableAt (by simp))
        ((((hWi r).smul_section (contMDiff_constVF (stdImVec r))) z).mdifferentiableAt (by simp))
        (mem_univ z)
      have hadd_v : cov (fun y : U ↦ (W y r).re • constVF (stdReVec r) y +
            (W y r).im • constVF (stdImVec r) y) z v =
          cov ((fun y : U ↦ (W y r).re) • constVF (stdReVec r)) z v +
          cov ((fun y : U ↦ (W y r).im) • constVF (stdImVec r)) z v :=
        congrArg (fun L ↦ L v) hadd_r
      rw [hadd_v,
        cov.covariantDerivative_smul_section_apply
          ((hWr r z).mdifferentiableAt (by simp))
          ((contMDiff_constVF (stdReVec r) z).mdifferentiableAt (by simp)),
        cov.covariantDerivative_smul_section_apply
          ((hWi r z).mdifferentiableAt (by simp))
          ((contMDiff_constVF (stdImVec r) z).mdifferentiableAt (by simp))]
      abel
    exact congrArg toVec hcov_ts
  change (toVec (cov W z (constVF (stdReVec a) z)) +
      toVec (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z
        (cov W z (constVF (stdImVec a) z)))) k = _
  rw [toVec_J, hcov_apply (constVF (stdReVec a) z), hcov_apply (constVF (stdImVec a) z)]
  have h_im_re (r : Fin n) :
      toVec (cov (constVF (stdImVec r)) z (constVF (stdReVec a) z)) =
        Complex.I • kahlerChristoffel hσ a r z := by
    rw [constVF_stdImVec r,
      leviCivita_apply_J hσ ((contMDiff_constVF _ z).mdifferentiableAt (by simp)), toVec_J]
    rfl
  have h_re_im (r : Fin n) :
      toVec (cov (constVF (stdReVec r)) z (constVF (stdImVec a) z)) =
        Complex.I • kahlerChristoffel hσ a r z := by
    rw [leviCivita_constVF_im_left hσ a r z, toVec_J]
    rfl
  have h_im_im (r : Fin n) :
      toVec (cov (constVF (stdImVec r)) z (constVF (stdImVec a) z)) =
        -(kahlerChristoffel hσ a r z) := by
    rw [leviCivita_constVF_im_both hσ a r z]
    rfl
  have h_re_re (r : Fin n) :
      toVec (cov (constVF (stdReVec r)) z (constVF (stdReVec a) z)) =
        kahlerChristoffel hσ a r z := rfl
  simp only [h_re_re, h_im_re, h_re_im, h_im_im, Finset.smul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hcancel (r : Fin n) :
      (((W z r).re : ℂ) * kahlerChristoffel hσ a r z k +
        ((W z r).im : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k)) +
      Complex.I * (((W z r).re : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k) +
        ((W z r).im : ℂ) * (-kahlerChristoffel hσ a r z k)) = 0 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((W z r).re : ℂ) * kahlerChristoffel hσ a r z k * hI2
  have hsum_eq :
      ∑ r : Fin n,
        (((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdReVec a) z) : ℂ) *
            stdReVec r k +
          ((W z r).re : ℂ) * kahlerChristoffel hσ a r z k +
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdReVec a) z) : ℂ) *
            stdImVec r k +
          ((W z r).im : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k))) +
        Complex.I *
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdImVec a) z) : ℂ) *
            stdReVec r k +
          ((W z r).re : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k) +
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdImVec a) z) : ℂ) *
            stdImVec r k +
          ((W z r).im : ℂ) * (-kahlerChristoffel hσ a r z k)))) =
      ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).re) z (constVF (stdReVec a) z) : ℂ) +
        Complex.I *
          (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).im) z (constVF (stdReVec a) z) : ℂ)) +
      Complex.I *
        ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).re) z (constVF (stdImVec a) z) : ℂ) +
        Complex.I *
          (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).im) z (constVF (stdImVec a) z) : ℂ)) := by
    have hsplit (r : Fin n) :
        (((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdReVec a) z) : ℂ) *
            stdReVec r k +
          ((W z r).re : ℂ) * kahlerChristoffel hσ a r z k +
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdReVec a) z) : ℂ) *
            stdImVec r k +
          ((W z r).im : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k))) +
        Complex.I *
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdImVec a) z) : ℂ) *
            stdReVec r k +
          ((W z r).re : ℂ) * (Complex.I * kahlerChristoffel hσ a r z k) +
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdImVec a) z) : ℂ) *
            stdImVec r k +
          ((W z r).im : ℂ) * (-kahlerChristoffel hσ a r z k)))) =
        if k = r then
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdReVec a) z) : ℂ) +
            Complex.I *
              (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdReVec a) z) : ℂ)) +
          Complex.I *
            ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).re) z (constVF (stdImVec a) z) : ℂ) +
            Complex.I *
              (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y r).im) z (constVF (stdImVec a) z) : ℂ))
        else 0 := by
      have hc := hcancel r
      by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte, stdReVec_apply, stdImVec_apply]
        linear_combination hc
      · simp only [hkr, ↓reduceIte, stdReVec_apply, stdImVec_apply, mul_zero, zero_add]
        linear_combination hc
    simp only [hsplit, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_eq]
  have hWk_diff : DifferentiableAt ℝ (fun w ↦ extZero W w k) z.1 := by
    have hcd := contDiffAt_extZero_of_contMDiffAt (k := 1)
      (((projC k).contDiff.contMDiff.comp hW_fn).of_le (by simp) z)
    refine (hcd.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    have h1 : extZero (F := Fin n → ℂ) (fun y : U ↦ toVec (W y)) w = toVec (W ⟨w, hw⟩) :=
      extZero_of_mem _ hw
    have h2 : extZero (F := ℂ) (⇑(projC k) ∘ fun y : U ↦ W y) w = W ⟨w, hw⟩ k :=
      extZero_of_mem _ hw
    rw [h2]
    exact congrArg (fun u : Fin n → ℂ ↦ u k) h1
  have hpair_d (v : Fin n → ℂ) :
      (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).re) z (constVF v z) : ℂ) +
        Complex.I * (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun y : U ↦ (W y k).im) z (constVF v z) : ℂ) =
      fderiv ℝ (fun w ↦ extZero W w k) z.1 v := by
    have hre_m := mvfderiv_eq_fderiv_extZero ((hWr k z).mdifferentiableAt (by simp)) v
    have him_m := mvfderiv_eq_fderiv_extZero ((hWi k z).mdifferentiableAt (by simp)) v
    rw [constVF_apply, hre_m, him_m]
    have hre_ev : extZero (fun y : U ↦ (W y k).re) =ᶠ[nhds z.1]
        fun w ↦ (extZero W w k).re := by
      filter_upwards [U.isOpen.mem_nhds z.2] with w hw
      have h1 : extZero (F := Fin n → ℂ) (fun y : U ↦ toVec (W y)) w = toVec (W ⟨w, hw⟩) :=
        extZero_of_mem _ hw
      rw [extZero_of_mem _ hw]
      exact congrArg (fun u : Fin n → ℂ ↦ (u k).re) h1.symm
    have him_ev : extZero (fun y : U ↦ (W y k).im) =ᶠ[nhds z.1]
        fun w ↦ (extZero W w k).im := by
      filter_upwards [U.isOpen.mem_nhds z.2] with w hw
      have h1 : extZero (F := Fin n → ℂ) (fun y : U ↦ toVec (W y)) w = toVec (W ⟨w, hw⟩) :=
        extZero_of_mem _ hw
      rw [extZero_of_mem _ hw]
      exact congrArg (fun u : Fin n → ℂ ↦ (u k).im) h1.symm
    rw [hre_ev.fderiv_eq, him_ev.fderiv_eq]
    have hre_f := congrArg (fun L ↦ L v)
      (Complex.reCLM.hasFDerivAt.comp z.1 hWk_diff.hasFDerivAt).fderiv
    have him_f := congrArg (fun L ↦ L v)
      (Complex.imCLM.hasFDerivAt.comp z.1 hWk_diff.hasFDerivAt).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply] at hre_f him_f
    rw [hre_f, him_f, mul_comm Complex.I, Complex.re_add_im]
  rw [hpair_d (stdReVec a), hpair_d (stdImVec a), wirtDelBar_def]
  simp only [smul_eq_mul]
  ring

/-- **Kähler Christoffel matrix formula**:
`Γ(c, b)_k = ((H_σ)⁻¹ * ∂_c H_σ)_{k, b}`. -/
theorem kahlerChristoffel_eq_inv_hermMat_mul_wirtDel (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (c b : Fin n) (z : U) :
    kahlerChristoffel hσ c b z =
      (hermMat σ z)⁻¹ *ᵥ (fun a ↦ wirtDel (fun w ↦ extZero (hermMat σ) w a b) z.1 c) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  have hpos : (hermMat σ z).PosDef := hermMat_posDef hσ z
  have hunit : IsUnit (hermMat σ z).det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  suffices hmul : hermMat σ z *ᵥ kahlerChristoffel hσ c b z =
      fun a ↦ wirtDel (fun w ↦ extZero (hermMat σ) w a b) z.1 c by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  funext a
  have hmc := isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) (M := U)
  let cov := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U
  have hJ_re (r : Fin n) (y : U) : J y (constVF (stdReVec r) y) = constVF (stdImVec r) y :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U)
      y (stdReVec r)).trans (I_smul_stdReVec r)
  have hre_deriv (v : Fin n → ℂ) :
      mvfderiv 𝓘(ℝ, Fin n → ℂ)
          (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y)) z
          (constVF v z) =
        σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdImVec b) z) +
        σ.eval₂ z (constVF (stdReVec a) z)
          (J z (cov (constVF (stdReVec b)) z (constVF v z))) := by
    have hfun : (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y)) =
        fun y : U ↦ inner ℝ (constVF (U := U) (stdReVec a) y) (constVF (stdReVec b) y) := by
      funext y
      change _ = hσ.toContMDiffRiemannianMetric.inner y
        (constVF (stdReVec a) y) (constVF (stdReVec b) y)
      rw [hσ.toContMDiffRiemannianMetric_inner, hJ_re b y]
    rw [hfun]
    have h1 := hmc.mvfderiv_inner_eq (constVF v)
      ((contMDiff_constVF (U := U) (stdReVec a) z).mdifferentiableAt (by simp))
      ((contMDiff_constVF (U := U) (stdReVec b) z).mdifferentiableAt (by simp))
    rw [h1]
    change hσ.toContMDiffRiemannianMetric.inner z _ _ +
        hσ.toContMDiffRiemannianMetric.inner z _ _ = _
    rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner, hJ_re b z]
  have him_deriv (v : Fin n → ℂ) :
      mvfderiv 𝓘(ℝ, Fin n → ℂ)
          (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y)) z
          (constVF v z) =
        σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdReVec b) z) +
        σ.eval₂ z (constVF (stdReVec a) z) (cov (constVF (stdReVec b)) z (constVF v z)) := by
    have hfun : (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y)) =
        fun y : U ↦ inner ℝ (constVF (U := U) (stdImVec a) y) (constVF (stdReVec b) y) := by
      funext y
      change _ = hσ.toContMDiffRiemannianMetric.inner y
        (constVF (stdImVec a) y) (constVF (stdReVec b) y)
      rw [hσ.toContMDiffRiemannianMetric_inner, ← hJ_re a y]
      exact (SmoothTwoForm.invariant_iff.mp hσ.invariant y
        (constVF (stdReVec a) y) (constVF (stdReVec b) y)).symm
    rw [hfun]
    have h1 := hmc.mvfderiv_inner_eq (constVF v)
      ((contMDiff_constVF (U := U) (stdImVec a) z).mdifferentiableAt (by simp))
      ((contMDiff_constVF (U := U) (stdReVec b) z).mdifferentiableAt (by simp))
    rw [h1]
    change hσ.toContMDiffRiemannianMetric.inner z _ _ +
        hσ.toContMDiffRiemannianMetric.inner z _ _ = _
    rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner, hJ_re b z,
      constVF_stdImVec a]
    dsimp only
    rw [leviCivita_apply_J hσ ((contMDiff_constVF _ z).mdifferentiableAt (by simp))]
    have hinv1 := SmoothTwoForm.invariant_iff.mp hσ.invariant z
      (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdReVec b) z)
    have hinv2 := SmoothTwoForm.invariant_iff.mp hσ.invariant z
      (constVF (stdReVec a) z) (cov (constVF (stdReVec b)) z (constVF v z))
    rw [hJ_re b z] at hinv1
    rw [hinv1, hinv2]
  -- Combine real and imaginary parts into `fderiv ℝ (extZero H a b)`.
  have hH_deriv (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ extZero (hermMat σ) w a b) z.1 v =
        ((σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdImVec b) z) : ℂ) +
          Complex.I * (σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z))
            (constVF (stdReVec b) z) : ℂ)) +
        ((σ.eval₂ z (constVF (stdReVec a) z)
            (J z (cov (constVF (stdReVec b)) z (constVF v z))) : ℂ) +
          Complex.I * (σ.eval₂ z (constVF (stdReVec a) z)
            (cov (constVF (stdReVec b)) z (constVF v z)) : ℂ)) := by
    have hmd1 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞
        (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y)) :=
      SmoothForm.contMDiff_apply σ (contMDiff_constVF _) (contMDiff_constVF _)
    have hmd2 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞
        (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y)) :=
      SmoothForm.contMDiff_apply σ (contMDiff_constVF _) (contMDiff_constVF _)
    have hd1 : DifferentiableAt ℝ
        (extZero (F := ℝ) (fun y : U ↦
          σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y))) z.1 :=
      (contDiffAt_extZero_of_contMDiffAt (hmd1 z)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (extZero (F := ℝ) (fun y : U ↦
          σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y))) z.1 :=
      (contDiffAt_extZero_of_contMDiffAt (hmd2 z)).differentiableAt (by simp)
    have h_ev : (fun w ↦ extZero (hermMat σ) w a b) =ᶠ[nhds z.1]
        (⇑Complex.ofRealCLM ∘ extZero (F := ℝ) (fun y : U ↦
            σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y))) +
          fun w ↦ Complex.I * (⇑Complex.ofRealCLM ∘ extZero (F := ℝ) (fun y : U ↦
            σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y))) w :=
      Filter.mem_of_superset (U.isOpen.mem_nhds z.2) fun w hw ↦ by
        simp [extZero_of_mem _ hw, hermMat_apply, constVF_apply]
    have hfd := ((Complex.ofRealCLM.hasFDerivAt.comp z.1 hd1.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z.1 hd2.hasFDerivAt).const_mul Complex.I)).fderiv
    rw [h_ev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul,
      ← mvfderiv_eq_fderiv_extZero ((hmd1 z).mdifferentiableAt (by simp)),
      ← mvfderiv_eq_fderiv_extZero ((hmd2 z).mdifferentiableAt (by simp))]
    have hre' : mvfderiv 𝓘(ℝ, Fin n → ℂ)
        (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdImVec b) y)) z v =
        σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdImVec b) z) +
        σ.eval₂ z (constVF (stdReVec a) z)
          (J z (cov (constVF (stdReVec b)) z (constVF v z))) := by
      have h := hre_deriv v
      conv_lhs at h => rw [constVF_apply]
      exact h
    have him' : mvfderiv 𝓘(ℝ, Fin n → ℂ)
        (fun y : U ↦ σ.eval₂ y (constVF (stdReVec a) y) (constVF (stdReVec b) y)) z v =
        σ.eval₂ z (cov (constVF (stdReVec a)) z (constVF v z)) (constVF (stdReVec b) z) +
        σ.eval₂ z (constVF (stdReVec a) z) (cov (constVF (stdReVec b)) z (constVF v z)) := by
      have h := him_deriv v
      conv_lhs at h => rw [constVF_apply]
      exact h
    rw [hre', him', Complex.ofReal_add, Complex.ofReal_add]
    ring
  rw [wirtDel_def, hH_deriv (stdReVec c), hH_deriv (stdImVec c),
    leviCivita_constVF_im_left hσ c a z, leviCivita_constVF_im_left hσ c b z]
  have h2 : σ.eval₂ z (J z (constVF (kahlerChristoffel hσ c a z) z)) (constVF (stdImVec b) z) =
      σ.eval₂ z (constVF (kahlerChristoffel hσ c a z) z) (constVF (stdReVec b) z) := by
    have h := SmoothTwoForm.invariant_iff.mp hσ.invariant z
      (constVF (kahlerChristoffel hσ c a z) z) (constVF (stdReVec b) z)
    rwa [hJ_re b z] at h
  have h1' : σ.eval₂ z (J z (constVF (kahlerChristoffel hσ c a z) z)) (constVF (stdReVec b) z) =
      -(σ.eval₂ z (constVF (kahlerChristoffel hσ c a z) z) (constVF (stdImVec b) z)) := by
    have h := SmoothTwoForm.invariant_iff.mp hσ.invariant z
      (constVF (kahlerChristoffel hσ c a z) z) (constVF (stdImVec b) z)
    have hJb : J z (constVF (stdImVec b) z) = -(constVF (stdReVec b) z) := by
      rw [← hJ_re b z]; exact ofComplexManifold_square z _
    rw [hJb, SmoothBundleForm.eval₂_neg_right] at h
    linarith
  have hJJ_b : J z (J z (constVF (kahlerChristoffel hσ c b z) z)) =
      -(constVF (kahlerChristoffel hσ c b z) z) := ofComplexManifold_square z _
  rw [hJJ_b, SmoothBundleForm.eval₂_neg_right, h2, h1']
  have hre_a : cov (constVF (stdReVec a)) z (constVF (stdReVec c) z) =
      constVF (kahlerChristoffel hσ c a z) z := rfl
  have hre_b : cov (constVF (stdReVec b)) z (constVF (stdReVec c) z) =
      constVF (kahlerChristoffel hσ c b z) z := rfl
  rw [hre_a, hre_b]
  have hdot := dotProduct_star_hermMat_mulVec hσ.invariant z (stdReVec a)
    (kahlerChristoffel hσ c b z)
  have hdot' : star (stdReVec a) ⬝ᵥ (hermMat σ z *ᵥ kahlerChristoffel hσ c b z) =
      (σ.eval₂ z (constVF (stdReVec a) z)
          (J z (constVF (kahlerChristoffel hσ c b z) z)) : ℂ) +
        Complex.I * (σ.eval₂ z (constVF (stdReVec a) z)
          (constVF (kahlerChristoffel hσ c b z) z) : ℂ) := by
    dsimp only [J]
    rw [ofComplexManifold_constVF, constVF_apply, constVF_apply, constVF_apply, hdot]
  rw [← dotProduct_star_stdReVec a (hermMat σ z *ᵥ kahlerChristoffel hσ c b z), hdot']
  simp only [Complex.ofReal_neg, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  change _ = (2⁻¹ : ℂ) * _
  linear_combination (2⁻¹ : ℂ) *
    ((σ.eval₂ z (constVF (stdReVec a) z) (J z (constVF (kahlerChristoffel hσ c b z) z)) : ℂ) -
     (σ.eval₂ z (constVF (kahlerChristoffel hσ c a z) z) (constVF (stdImVec b) z) : ℂ)) *
    hI2

private lemma contMDiff_kahlerChristoffel (hσ : σ.IsKahlerForm (Fin n → ℂ)) (c b : Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun z : U ↦
        (⟨z, kahlerChristoffel hσ c b z⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  exact (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).contMDiff_apply (contMDiff_constVF (stdReVec c))
    (contMDiff_constVF (stdReVec b))

/-- On a Kähler manifold, `R(J u, J v) w = R(u, v) w`. -/
theorem curvatureTensor_apply_J_J {E' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace M'] [ChartedSpace E' M'] [T2Space M'] [IsManifold 𝓘(ℝ, E') ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, E') x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun x : M' ↦ TangentSpace 𝓘(ℝ, E') x)]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E') M'} (hJ : J.IsKahlerStructure)
    (x : M') (u v w : TangentSpace 𝓘(ℝ, E') x) :
    (leviCivitaConnection 𝓘(ℝ, E') M').curvatureTensor x (J x u) (J x v) w =
      (leviCivitaConnection 𝓘(ℝ, E') M').curvatureTensor x u v w := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E') (M := M')
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion,
    hJ.curvatureTensor_apply_right, hJ.isRiemannianHermitian.inner_apply,
    ← hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion]

/-- Local Kähler curvature formula on `(e_a, e_b)`:
`(R(e_a, e_b) e_c)_k = ∂_{ā} Γ(b, c)_k - ∂_{b̄} Γ(a, c)_k`. -/
theorem curvatureTensor_stdReVec_stdReVec (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (a b c : Fin n) (z : U) (k : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    ((leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).curvatureTensor z
        (constVF (stdReVec a) z) (constVF (stdReVec b) z) (constVF (stdReVec c) z)) k =
      wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ b c) w k) z.1 a -
        wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ a c) w k) z.1 b := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  let cov := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U
  have hK := isKahlerStructure_ofComplexManifold hσ
  have hJJ := curvatureTensor_apply_J_J hK z (constVF (stdReVec a) z)
    (constVF (stdReVec b) z) (constVF (stdReVec c) z)
  rw [ofComplexManifold_constVF_stdReVec z a, ofComplexManifold_constVF_stdReVec z b] at hJJ
  let Gbc : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y := fun y ↦ kahlerChristoffel hσ b c y
  let Gac : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y := fun y ↦ kahlerChristoffel hσ a c y
  have h1 : cov.curvatureTensor z (constVF (stdReVec a) z) (constVF (stdReVec b) z)
        (constVF (stdReVec c) z) =
      cov Gbc z (constVF (stdReVec a) z) - cov Gac z (constVF (stdReVec b) z) := by
    have hc := cov.curvatureTensor_apply z (contMDiff_constVF (stdReVec a))
      (contMDiff_constVF (stdReVec b)) (contMDiff_constVF (stdReVec c))
    rw [curvatureOperator_apply, mlieBracket_constVF, map_zero, sub_zero] at hc
    exact hc
  have h2 : cov.curvatureTensor z (constVF (stdImVec a) z) (constVF (stdImVec b) z)
        (constVF (stdReVec c) z) =
      J z (cov Gbc z (constVF (stdImVec a) z)) -
        J z (cov Gac z (constVF (stdImVec b) z)) := by
    have hc := cov.curvatureTensor_apply z (contMDiff_constVF (stdImVec a))
      (contMDiff_constVF (stdImVec b)) (contMDiff_constVF (stdReVec c))
    rw [curvatureOperator_apply, mlieBracket_constVF, map_zero, sub_zero] at hc
    have hbc : (fun y : U ↦ cov (constVF (stdReVec c)) y (constVF (stdImVec b) y)) =
        fun y : U ↦ J y (Gbc y) :=
      funext fun y ↦ leviCivita_constVF_im_left hσ b c y
    have hac : (fun y : U ↦ cov (constVF (stdReVec c)) y (constVF (stdImVec a) y)) =
        fun y : U ↦ J y (Gac y) :=
      funext fun y ↦ leviCivita_constVF_im_left hσ a c y
    rw [hbc, hac,
      leviCivita_apply_J hσ
        ((contMDiff_kahlerChristoffel hσ b c z).mdifferentiableAt (by simp)),
      leviCivita_apply_J hσ
        ((contMDiff_kahlerChristoffel hσ a c z).mdifferentiableAt (by simp))]
      at hc
    exact hc
  have hadd : (2 : ℂ) * (cov.curvatureTensor z (constVF (stdReVec a) z) (constVF (stdReVec b) z)
        (constVF (stdReVec c) z)) k =
      ((cov Gbc z (constVF (stdReVec a) z) + J z (cov Gbc z (constVF (stdImVec a) z))) k) -
      ((cov Gac z (constVF (stdReVec b) z) + J z (cov Gac z (constVF (stdImVec b) z))) k) := by
    have h1k := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z ↦ (toVec v) k) h1
    have h2k := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z ↦ (toVec v) k) (hJJ.symm.trans h2)
    change (toVec _) k = (toVec _) k - (toVec _) k at h1k
    change (toVec _) k = (toVec _) k - (toVec _) k at h2k
    change (2 : ℂ) * (toVec _) k = ((toVec _) k + (toVec _) k) - ((toVec _) k + (toVec _) k)
    linear_combination h1k + h2k
  rw [leviCivita_add_I_smul_im_eq_two_wirtDelBar hσ (contMDiff_kahlerChristoffel hσ b c) a z k,
    leviCivita_add_I_smul_im_eq_two_wirtDelBar hσ (contMDiff_kahlerChristoffel hσ a c) b z k]
    at hadd
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hadd)

/-- Local Kähler curvature formula on `(e_a, i e_b)`:
`(R(e_a, i e_b) e_c)_k = i * (∂_{ā} Γ(b, c)_k + ∂_{b̄} Γ(a, c)_k)`. -/
theorem curvatureTensor_stdReVec_stdImVec (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (a b c : Fin n) (z : U) (k : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    ((leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).curvatureTensor z
        (constVF (stdReVec a) z) (constVF (stdImVec b) z) (constVF (stdReVec c) z)) k =
      Complex.I * (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ b c) w k) z.1 a +
        wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ a c) w k) z.1 b) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  let cov := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U
  have hK := isKahlerStructure_ofComplexManifold hσ
  have hJneg : cov.curvatureTensor z (constVF (stdImVec a) z) (constVF (stdReVec b) z)
        (constVF (stdReVec c) z) =
      -(cov.curvatureTensor z (constVF (stdReVec a) z) (constVF (stdImVec b) z)
        (constVF (stdReVec c) z)) := by
    have hJJ := curvatureTensor_apply_J_J hK z (constVF (stdReVec a) z)
      (constVF (stdImVec b) z) (constVF (stdReVec c) z)
    rw [ofComplexManifold_constVF_stdReVec z a, ofComplexManifold_constVF_stdImVec z b,
      map_neg, LinearMap.neg_apply] at hJJ
    exact neg_eq_iff_eq_neg.mp hJJ
  let Gbc : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y := fun y ↦ kahlerChristoffel hσ b c y
  let Gac : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) y := fun y ↦ kahlerChristoffel hσ a c y
  have h1 : cov.curvatureTensor z (constVF (stdReVec a) z) (constVF (stdImVec b) z)
        (constVF (stdReVec c) z) =
      J z (cov Gbc z (constVF (stdReVec a) z)) - cov Gac z (constVF (stdImVec b) z) := by
    have hc := cov.curvatureTensor_apply z (contMDiff_constVF (stdReVec a))
      (contMDiff_constVF (stdImVec b)) (contMDiff_constVF (stdReVec c))
    rw [curvatureOperator_apply, mlieBracket_constVF, map_zero, sub_zero] at hc
    have hbc : (fun y : U ↦ cov (constVF (stdReVec c)) y (constVF (stdImVec b) y)) =
        fun y : U ↦ J y (Gbc y) :=
      funext fun y ↦ leviCivita_constVF_im_left hσ b c y
    rw [hbc,
      leviCivita_apply_J hσ
        ((contMDiff_kahlerChristoffel hσ b c z).mdifferentiableAt (by simp))]
      at hc
    exact hc
  have h2 : cov.curvatureTensor z (constVF (stdImVec a) z) (constVF (stdReVec b) z)
        (constVF (stdReVec c) z) =
      cov Gbc z (constVF (stdImVec a) z) - J z (cov Gac z (constVF (stdReVec b) z)) := by
    have hc := cov.curvatureTensor_apply z (contMDiff_constVF (stdImVec a))
      (contMDiff_constVF (stdReVec b)) (contMDiff_constVF (stdReVec c))
    rw [curvatureOperator_apply, mlieBracket_constVF, map_zero, sub_zero] at hc
    have hac : (fun y : U ↦ cov (constVF (stdReVec c)) y (constVF (stdImVec a) y)) =
        fun y : U ↦ J y (Gac y) :=
      funext fun y ↦ leviCivita_constVF_im_left hσ a c y
    rw [hac,
      leviCivita_apply_J hσ
        ((contMDiff_kahlerChristoffel hσ a c z).mdifferentiableAt (by simp))]
      at hc
    exact hc
  have hsub : (2 : ℂ) * (cov.curvatureTensor z (constVF (stdReVec a) z) (constVF (stdImVec b) z)
        (constVF (stdReVec c) z)) k =
      Complex.I * ((cov Gbc z (constVF (stdReVec a) z) +
        J z (cov Gbc z (constVF (stdImVec a) z))) k) +
      Complex.I * ((cov Gac z (constVF (stdReVec b) z) +
        J z (cov Gac z (constVF (stdImVec b) z))) k) := by
    have h1k := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z ↦ (toVec v) k) h1
    have h2k := congrArg (fun v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z ↦ (toVec v) k)
      (hJneg.symm.trans h2)
    have hJ_coord (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) : (toVec (J z w)) k =
        Complex.I * (toVec w) k := by
      rw [toVec_J]; rfl
    change (toVec _) k = (toVec (J z _)) k - (toVec _) k at h1k
    change -((toVec _) k) = (toVec _) k - (toVec (J z _)) k at h2k
    change (2 : ℂ) * (toVec _) k =
      Complex.I * ((toVec _) k + (toVec (J z _)) k) +
      Complex.I * ((toVec _) k + (toVec (J z _)) k)
    simp only [hJ_coord] at h1k h2k ⊢
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination h1k - h2k -
      (toVec (cov Gbc z (constVF (stdImVec a) z)) k) * hI2 -
      (toVec (cov Gac z (constVF (stdImVec b) z)) k) * hI2
  rw [leviCivita_add_I_smul_im_eq_two_wirtDelBar hσ (contMDiff_kahlerChristoffel hσ b c) a z k,
    leviCivita_add_I_smul_im_eq_two_wirtDelBar hσ (contMDiff_kahlerChristoffel hσ a c) b z k]
    at hsub
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hsub)

/-- Direct recovery of `∂_{ā} Γ(b, c)_k` from the Riemannian curvature tensor:
`∂_{ā} Γ(b, c)_k = (1/2) ((R(e_a, e_b) e_c)_k - i (R(e_a, i e_b) e_c)_k)`. -/
theorem wirtDelBar_kahlerChristoffel_eq (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (a b c : Fin n) (z : U) (k : Fin n) :
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerSmoothRiemannianBundle hσ
    wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ b c) w k) z.1 a =
      (2⁻¹ : ℂ) * (((leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).curvatureTensor z
          (constVF (stdReVec a) z) (constVF (stdReVec b) z) (constVF (stdReVec c) z)) k -
        Complex.I * ((leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U).curvatureTensor z
          (constVF (stdReVec a) z) (constVF (stdImVec b) z) (constVF (stdReVec c) z)) k) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  dsimp only
  rw [curvatureTensor_stdReVec_stdReVec hσ a b c z k,
    curvatureTensor_stdReVec_stdImVec hσ a b c z k]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2⁻¹ : ℂ) *
    (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ b c) w k) z.1 a +
     wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ a c) w k) z.1 b) * hI2

/-- Smooth function `z ↦ log (det H_σ(z)).re` on `U ⊆ Fin n → ℂ`. -/
def logDetHermMat (hσ : σ.IsKahlerForm (Fin n → ℂ)) : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.log (hermMat σ z).det.re, by
    have hdet : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (fun z : U ↦ (hermMat σ z).det.re) := by
      intro z
      have hH : ContDiffAt ℝ ∞ (extZero (hermMat σ)) z.1 := contDiffAt_extZero_hermMat σ z
      have hdet_cd : ContDiffAt ℝ ∞ (fun w ↦ (extZero (hermMat σ) w).det.re) z.1 := by
        have hpoly : ContDiffAt ℝ ∞ (fun w ↦ (extZero (hermMat σ) w).det) z.1 := by
          have hleib : (fun w ↦ (extZero (hermMat σ) w).det) =
              fun w ↦ ∑ p : Equiv.Perm (Fin n),
                (Equiv.Perm.sign p : ℂ) * ∏ i : Fin n, extZero (hermMat σ) w (p i) i := by
            ext w; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [hleib]
          refine ContDiffAt.sum fun p _ ↦ ContDiffAt.mul contDiffAt_const
            (contDiffAt_prod fun i _ ↦ ?_)
          let P0 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
            (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i |>.comp
              (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ)
                (p i))).toContinuousLinearMap
          exact (P0.restrictScalars ℝ).contDiff.contDiffAt.comp z.1 hH
        exact Complex.reCLM.contDiff.contDiffAt.comp z.1 hpoly
      have hcomp := (contMDiffAt_iff_contDiffAt.mpr hdet_cd).comp z
        contMDiff_subtype_val.contMDiffAt
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp)
    intro z
    exact (Real.contDiffAt_log.mpr
      (RCLike.pos_iff.mp (hermMat_posDef hσ z).det_pos).1.ne').contMDiffAt.comp z (hdet z)⟩

@[simp] theorem logDetHermMat_apply (hσ : σ.IsKahlerForm (Fin n → ℂ)) (z : U) :
    logDetHermMat hσ z = Real.log (hermMat σ z).det.re := rfl

/-- **Local Kähler Ricci formula**: on any open subset `U ⊆ Fin n → ℂ`,
`ρ_σ = -i∂∂̄ (log det H_σ)`. -/
theorem ricciForm_eq_neg_realIDelDelBar_log_det (hσ : σ.IsKahlerForm (Fin n → ℂ)) :
    hσ.ricciForm = -(realIDelDelBar (Fin n → ℂ) (logDetHermMat hσ)) := by
  let logDet := logDetHermMat hσ
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  refine eval₂_eq_of_hermMat_eq hσ.invariant_ricciForm
    (invariant_realIDelDelBar logDet).neg ?_ u v
  ext a b
  rw [hermMat_neg, Matrix.neg_apply, hermMat_realIDelDelBar logDet z a b]
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerSmoothRiemannianBundle hσ
  let cov := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) U
  have hK := isKahlerStructure_ofComplexManifold hσ
  -- Express `hermMat hσ.ricciForm z a b = Ric(e_a, e_b) + i Ric(i e_a, e_b)`.
  have hric_mat : hermMat hσ.ricciForm z a b =
      (cov.ricciTensor z (constVF (stdReVec a) z) (constVF (stdReVec b) z) : ℂ) +
        Complex.I * (cov.ricciTensor z (constVF (stdImVec a) z) (constVF (stdReVec b) z) : ℂ) := by
    change (hσ.ricciForm.eval₂ z (constVF (stdReVec a) z) (constVF (stdImVec b) z) : ℂ) +
        Complex.I * (hσ.ricciForm.eval₂ z (constVF (stdReVec a) z) (constVF (stdReVec b) z) : ℂ) = _
    rw [hσ.ricciForm_eval₂, hσ.ricciForm_eval₂, ofComplexManifold_constVF_stdReVec z a,
      hσ.ricciTensor_eq_leviCivitaConnection, hσ.ricciTensor_eq_leviCivitaConnection]
    have hinv : cov.ricciTensor z (constVF (stdReVec a) z) (constVF (stdReVec b) z) =
        cov.ricciTensor z (constVF (stdImVec a) z) (constVF (stdImVec b) z) := by
      have h := (hK.ricciTensor_apply_apply z (constVF (stdReVec a) z)
        (constVF (stdReVec b) z)).symm
      rwa [ofComplexManifold_constVF_stdReVec z a, ofComplexManifold_constVF_stdReVec z b] at h
    rw [hinv]
  rw [hric_mat]
  -- Evaluate `Ric(e_a, e_b)` and `Ric(i e_a, e_b)` in `stdRealBasisTS z`.
  have hB0 (k : Fin n) : stdRealBasisTS z (k, 0) = constVF (stdReVec k) z := stdRealBasis_zero k
  have hB1 (k : Fin n) : stdRealBasisTS z (k, 1) = constVF (stdImVec k) z := stdRealBasis_one k
  have hBr0 (k : Fin n) (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      (stdRealBasisTS z).repr w (k, 0) = (toVec w k).re := stdRealBasis_repr_zero (toVec w) k
  have hBr1 (k : Fin n) (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      (stdRealBasisTS z).repr w (k, 1) = (toVec w k).im := stdRealBasis_repr_one (toVec w) k
  have hric_re : cov.ricciTensor z (constVF (stdReVec a) z) (constVF (stdReVec b) z) =
      -2 * ∑ k : Fin n, (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).re := by
    rw [cov.ricciTensor_eq_sum z (stdRealBasisTS z), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, hB0, hB1, hBr0, hBr1]
    have hJneg : cov.curvatureTensor z (constVF (stdImVec k) z) (constVF (stdReVec a) z)
          (constVF (stdReVec b) z) =
        -(cov.curvatureTensor z (constVF (stdReVec k) z) (constVF (stdImVec a) z)
          (constVF (stdReVec b) z)) := by
      have hJJ := curvatureTensor_apply_J_J hK z (constVF (stdReVec k) z)
        (constVF (stdImVec a) z) (constVF (stdReVec b) z)
      rw [ofComplexManifold_constVF_stdReVec z k, ofComplexManifold_constVF_stdImVec z a,
        map_neg, LinearMap.neg_apply] at hJJ
      exact neg_eq_iff_eq_neg.mp hJJ
    rw [hJneg]
    change ((cov.curvatureTensor z (constVF (stdReVec k) z) (constVF (stdReVec a) z)
        (constVF (stdReVec b) z)) k).re +
      (-((cov.curvatureTensor z (constVF (stdReVec k) z) (constVF (stdImVec a) z)
        (constVF (stdReVec b) z)) k)).im = _
    rw [Complex.neg_im, curvatureTensor_stdReVec_stdReVec hσ k a b z k,
      curvatureTensor_stdReVec_stdImVec hσ k a b z k,
      Complex.sub_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
    ring
  have hric_im : cov.ricciTensor z (constVF (stdImVec a) z) (constVF (stdReVec b) z) =
      -2 * ∑ k : Fin n, (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).im := by
    rw [cov.ricciTensor_eq_sum z (stdRealBasisTS z), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, hB0, hB1, hBr0, hBr1]
    have hJJ := curvatureTensor_apply_J_J hK z (constVF (stdReVec k) z)
      (constVF (stdReVec a) z) (constVF (stdReVec b) z)
    rw [ofComplexManifold_constVF_stdReVec z k, ofComplexManifold_constVF_stdReVec z a] at hJJ
    rw [hJJ]
    change ((cov.curvatureTensor z (constVF (stdReVec k) z) (constVF (stdImVec a) z)
        (constVF (stdReVec b) z)) k).re +
      ((cov.curvatureTensor z (constVF (stdReVec k) z) (constVF (stdReVec a) z)
        (constVF (stdReVec b) z)) k).im = _
    rw [curvatureTensor_stdReVec_stdImVec hσ k a b z k,
      curvatureTensor_stdReVec_stdReVec hσ k a b z k,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_im]
    ring
  rw [hric_re, hric_im]
  have hsum_combine :
      ((-2 * ∑ k : Fin n, (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).re :
          ℝ) : ℂ) +
      Complex.I *
        ((-2 * ∑ k : Fin n, (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).im :
          ℝ) : ℂ) =
      -(2 * ∑ k : Fin n, wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum]
    rw [show Complex.I * (-2 * ∑ k : Fin n,
        ((wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).im : ℂ)) =
        -2 * ∑ k : Fin n, (Complex.I *
          ((wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).im : ℂ)) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hreim : ∑ k : Fin n,
        (((wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).re : ℂ) +
          Complex.I *
            ((wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a).im : ℂ)) =
        ∑ k : Fin n, wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a :=
      Finset.sum_congr rfl fun k _ ↦ by
        simpa [mul_comm] using
          Complex.re_add_im (wirtDelBar (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 a)
    rw [hreim]; ring
  rw [hsum_combine]
  -- Identify `∑ k, ∂_{ā} Γ(k, b)_k` with `∂_{ā} ∂_b (log det H_σ)`.
  have hdiff_G (k : Fin n) :
      DifferentiableAt ℝ (fun w ↦ extZero (kahlerChristoffel hσ k b) w k) z.1 := by
    let projC : (Fin n → ℂ) →L[ℝ] ℂ :=
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).toContinuousLinearMap.restrictScalars ℝ
    have hG_fn := contMDiff_tangentSection_toFun (contMDiff_kahlerChristoffel hσ k b)
    have hcd := contDiffAt_extZero_of_contMDiffAt (k := 1)
      ((projC.contDiff.contMDiff.comp hG_fn).of_le (by simp) z)
    exact (hcd.differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.mem_of_superset (U.isOpen.mem_nhds z.2) fun w hw ↦ by
        simp [extZero_of_mem _ hw, projC])
  rw [← wirtDelBar_sum Finset.univ (fun k _ ↦ hdiff_G k) a]
  congr 1; congr 1
  refine wirtDelBar_congr_of_eventuallyEq ?_ a
  filter_upwards [U.isOpen.mem_nhds z.2] with w hw
  let y : U := ⟨w, hw⟩
  have hH_cd : ContDiffAt ℝ 1 (extZero (hermMat σ)) w :=
    (contDiffAt_extZero_hermMat σ y).of_le (by simp)
  have hH_diff : DifferentiableAt ℝ (extZero (hermMat σ)) w := hH_cd.differentiableAt one_ne_zero
  have hpos_y : (hermMat σ y).PosDef := hermMat_posDef hσ y
  have hH_eq : extZero (hermMat σ) w = hermMat σ y := extZero_coe _ y
  have hdet_ne : (extZero (hermMat σ) w).det ≠ 0 := by rw [hH_eq]; exact hpos_y.det_pos.ne'
  have hdet_real : (extZero (hermMat σ) w).det = ((extZero (hermMat σ) w).det.re : ℂ) := by
    rw [hH_eq]
    exact Complex.ext rfl (RCLike.pos_iff.mp hpos_y.det_pos).2
  have hdet_pos : 0 < (extZero (hermMat σ) w).det.re := by
    rw [hH_eq]
    exact (RCLike.pos_iff.mp hpos_y.det_pos).1
  have hdet_ev : (fun u ↦ (extZero (F := ℝ) (logDet : U → ℝ) u : ℂ)) =ᶠ[nhds w]
      fun u ↦ (Real.log (extZero (hermMat σ) u).det.re : ℂ) :=
    Filter.mem_of_superset (U.isOpen.mem_nhds hw) fun u hu ↦ by
      simp [extZero_of_mem _ hu, logDet]
  have hdet_re_diff : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat σ) u).det.re) w := by
    have hpoly : ContDiffAt ℝ 1 (fun u ↦ (extZero (hermMat σ) u).det) w := by
      have hleib : (fun u ↦ (extZero (hermMat σ) u).det) =
          fun u ↦ ∑ p : Equiv.Perm (Fin n),
            (Equiv.Perm.sign p : ℂ) * ∏ i : Fin n, extZero (hermMat σ) u (p i) i := by
        ext u; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hleib]
      refine ContDiffAt.sum fun p _ ↦ ContDiffAt.mul contDiffAt_const
        (contDiffAt_prod fun i _ ↦ ?_)
      let P0 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i |>.comp
          (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ) (p i))).toContinuousLinearMap
      exact (P0.restrictScalars ℝ).contDiff.contDiffAt.comp w hH_cd
    exact Complex.reCLM.differentiableAt.comp w (hpoly.differentiableAt one_ne_zero)
  have hdet_ev2 : (fun u ↦ ((extZero (hermMat σ) u).det.re : ℂ)) =ᶠ[nhds w]
      fun u ↦ (extZero (hermMat σ) u).det := by
    filter_upwards [U.isOpen.mem_nhds hw] with u hu
    let yu : U := ⟨u, hu⟩
    rw [show extZero (hermMat σ) u = hermMat σ yu from extZero_coe _ yu]
    exact Complex.ext rfl (by simpa using (RCLike.pos_iff.mp (hermMat_posDef hσ yu).det_pos).2.symm)
  rw [wirtDel_congr_of_eventuallyEq hdet_ev b, wirtDel_ofReal_log hdet_re_diff hdet_pos b,
    wirtDel_congr_of_eventuallyEq hdet_ev2 b,
    wirtDel_det_eq_det_mul_trace hH_diff hdet_ne b,
    ← hdet_real, ← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul, hH_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show extZero (kahlerChristoffel hσ k b) w = kahlerChristoffel hσ k b y from extZero_coe _ y,
    kahlerChristoffel_comm hσ k b y, kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσ b k y]
  simp only [Matrix.mulVec, dotProduct]
  rfl

end LocalKahlerCurvature

/-! ### Part 5: Global Ricci–Volume Identity and local Laplacian–Wirtinger identity -/

section GlobalRicciAndLaplacian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Global Ricci–Volume Identity**: if two Kähler forms `σ, τ` on a Hausdorff complex manifold
`M` of complex dimension `n` satisfy `τ^n = e^F σ^n` for `F ∈ C^∞(M, ℝ)`, then
`ρ_τ - ρ_σ = -i∂∂̄ F`. -/
theorem SmoothTwoForm.IsKahler.ricciForm_sub_eq_neg_realIDelDelBar [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hvol : ∀ x : M, (τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x) :
    hτ.ricciForm - hσ.ricciForm = -(realIDelDelBar E F) := by
  refine SmoothBundleForm.ext_eval₂ fun x₀ u v ↦ ?_
  obtain ⟨U, z₀, ψ, _, hψ0, hψ⟩ := exists_holomorphicChart (M := M) hn x₀
  have hψR : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ ψ := hψ.restrictScalars ℝ
  obtain ⟨u₀, hu₀⟩ := (hψR.isInvertible_mfderiv (by simp) z₀).surjective (hψ0 ▸ u)
  obtain ⟨v₀, hv₀⟩ := (hψR.isInvertible_mfderiv (by simp) z₀).surjective (hψ0 ▸ v)
  let σU : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U := SmoothForm.mpullback ψ hψR.contMDiff σ
  let τU : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U := SmoothForm.mpullback ψ hψR.contMDiff τ
  have hσU : σU.IsKahlerForm (Fin n → ℂ) := hσ.mpullback_of_isLocalDiffeomorph hψ
  have hτU : τU.IsKahlerForm (Fin n → ℂ) := hτ.mpullback_of_isLocalDiffeomorph hψ
  let FU : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ := F.comp ⟨ψ, hψR.contMDiff⟩
  -- Pull back `hτ.ricciForm - hσ.ricciForm` and `-realIDelDelBar E F` along `ψ`.
  have hric_sub :
      SmoothForm.mpullback ψ hψR.contMDiff (hτ.ricciForm - hσ.ricciForm) =
        hτU.ricciForm - hσU.ricciForm := by
    rw [map_sub, hτ.ricciForm_mpullback_of_isLocalDiffeomorph hψ,
      hσ.ricciForm_mpullback_of_isLocalDiffeomorph hψ]
  have hdd_pull :
      SmoothForm.mpullback ψ hψR.contMDiff (-(realIDelDelBar E F)) =
        -(realIDelDelBar (Fin n → ℂ) FU) := by
    rw [map_neg, mpullback_realIDelDelBar hψ.contMDiff F]
  -- On `U`, both `hτU.ricciForm` and `hσU.ricciForm` are `-i∂∂̄ (log det H)`.
  have hlog_eq : ∀ z : U,
      Real.log (hermMat τU z).det.re - Real.log (hermMat σU z).det.re = FU z := fun z ↦ by
    have hdet_σ : 0 < (hermMat σU z).det.re := (RCLike.pos_iff.mp (hermMat_posDef hσU z).det_pos).1
    let ivTS : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) z :=
      fun i ↦ constVF (interleaveStd n i) z
    have hwp := congrArg (fun α : SmoothForm 𝓘(ℝ, Fin n → ℂ) U ℝ (2 * n) ↦ α.1 z ivTS)
      (mpullback_wedgePow ψ hψR.contMDiff τ n)
    have hwp' := congrArg (fun α : SmoothForm 𝓘(ℝ, Fin n → ℂ) U ℝ (2 * n) ↦ α.1 z ivTS)
      (mpullback_wedgePow ψ hψR.contMDiff σ n)
    change _ = (τU.wedgePow n).1 z (interleaveStd n) at hwp
    change _ = (σU.wedgePow n).1 z (interleaveStd n) at hwp'
    rw [wedgePow_interleaveStd_eq_factorial_mul_det_re hτU.invariant z] at hwp
    rw [wedgePow_interleaveStd_eq_factorial_mul_det_re hσU.invariant z] at hwp'
    have hvol_z : (SmoothForm.mpullback ψ hψR.contMDiff (τ.wedgePow n)).1 z ivTS =
        Real.exp (FU z) *
          (SmoothForm.mpullback ψ hψR.contMDiff (σ.wedgePow n)).1 z ivTS := by
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
        TauCeti.mpullback_apply, hvol (ψ z), ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rfl
    rw [hwp, hwp'] at hvol_z
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdet_eq : (hermMat τU z).det.re = Real.exp (FU z) * (hermMat σU z).det.re :=
      mul_left_cancel₀ hfac (by linarith)
    rw [hdet_eq, Real.log_mul (Real.exp_pos _).ne' hdet_σ.ne', Real.log_exp, add_sub_cancel_right]
  have hU_eq : hτU.ricciForm - hσU.ricciForm = -(realIDelDelBar (Fin n → ℂ) FU) := by
    rw [ricciForm_eq_neg_realIDelDelBar_log_det hτU,
      ricciForm_eq_neg_realIDelDelBar_log_det hσU]
    have hsub : logDetHermMat hτU - logDetHermMat hσU = FU := by
      ext z; exact hlog_eq z
    rw [← hsub, map_sub]
    abel
  have hpt := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U ↦ α.eval₂ z₀ u₀ v₀)
    (hric_sub.trans (hU_eq.trans hdd_pull.symm))
  simp only [SmoothForm.eval₂_mpullback, hu₀, hv₀] at hpt
  subst hψ0
  exact hpt

/-- **Local Laplacian–Wirtinger identity**: on `U ⊆ Fin n → ℂ` with Kähler form `τ`,
`Δ_τ f(z) = 4 Re ∑_{a, b} (H_τ(z))⁻¹_{b a} ∂_{ā} ∂_b f(z)`. -/
theorem laplaceBeltrami_eq_four_mul_sum_inv_hermMat {n : ℕ} {U : Opens (Fin n → ℂ)}
    {τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hτ : τ.IsKahlerForm (Fin n → ℂ))
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) :
    let _ := kahlerRiemannianBundle hτ
    let _ := kahlerSmoothRiemannianBundle hτ
    have : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 U := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) f z =
      4 * (∑ a : Fin n, ∑ b : Fin n,
        (hermMat τ z)⁻¹ b a *
          wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (f : U → ℝ) u : ℂ)) w b)
            z.1 a).re := by
  let _ := kahlerRiemannianBundle hτ
  let _ := kahlerSmoothRiemannianBundle hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℂ) 1 (Fin n → ℂ)
      (fun y : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 U := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  have htr := kahlerTrace_realIDelDelBar hτ f z
  have hH : (hermMat τ z).IsHermitian := hermMat_isHermitian hτ.invariant z
  have hpos : (hermMat τ z).PosDef := hermMat_posDef hτ z
  let lam := hH.eigenvalues
  have hlam_pos (j : Fin n) : 0 < lam j := hpos.eigenvalues_pos j
  -- Build a `g_τ`-orthonormal unitary basis `v_j = (lam j)^(-1/2) * u_j`.
  let vCoord (j : Fin n) : Fin n → ℂ :=
    ((Real.sqrt (lam j))⁻¹ : ℝ) • (hH.eigenvectorBasis j : Fin n → ℂ)
  let vVec (j : Fin n) : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := constVF (vCoord j) z
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    kahlerTangentInnerProductSpace hτ z
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    kahlerTangent_finiteDimensional hτ z
  have hv_ortho : Orthonormal ℂ vVec := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [AlmostComplexStructure.complexInnerProductSpace_inner,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    change ((hτ.toContMDiffRiemannianMetric.inner z (vVec j) (vVec k) : ℂ) +
      Complex.I * (hτ.toContMDiffRiemannianMetric.inner z
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (vVec j)) (vVec k) : ℂ)) = _
    rw [hτ.toContMDiffRiemannianMetric_inner, hτ.toContMDiffRiemannianMetric_inner]
    have hinv := SmoothTwoForm.invariant_iff.mp hτ.invariant z (vVec j) (vVec k)
    rw [hinv]
    have hdot := dotProduct_star_hermMat_mulVec hτ.invariant z (vCoord j) (vCoord k)
    have hdot' :
        (τ.eval₂ z (vVec j)
            (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (vVec k)) : ℂ) +
          Complex.I * (τ.eval₂ z (vVec j) (vVec k) : ℂ) =
        star (vCoord j) ⬝ᵥ (hermMat τ z *ᵥ vCoord k) := by
      dsimp only [vVec]
      rw [ofComplexManifold_constVF, constVF_apply, constVF_apply, constVF_apply, hdot]
    rw [hdot']
    simp only [vCoord, Complex.real_smul, star_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, hH.mulVec_eigenvectorBasis k, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one, star_trivial, lam]
      have hsq : (Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ) =
          (hH.eigenvalues j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
      have hne : (Real.sqrt (hH.eigenvalues j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos j)).ne'
      rw [← hsq]
      simp only [Complex.ofReal_inv]
      field_simp [hne]
    · simp [hjk]
  let e : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_ortho (by
      have hfin : Module.finrank ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = n := by
        have h1 : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
        have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = 2 * n := by
          change Module.finrank ℝ (Fin n → ℂ) = 2 * n
          rw [_root_.finrank_real_of_complex, h1]
        have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
          AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
        have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = 2 * n := by
          rw [← h2]; simpa [Complex.finrank_real_complex] using
            Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z)
        omega
      have hli := hv_ortho.linearIndependent
      have htop : Submodule.span ℂ (Set.range vVec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let b := realOrthonormalBasisOfUnitary hτ (Module.finrank_fin_fun ℂ) z e
  have hbJ (j : Fin n) :
      b (j, 1) = SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (b (j, 0)) := by
    rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
  have htr_sum := kahlerTrace_eq_sum_unitary hτ (invariant_realIDelDelBar f) z b hbJ
  have htr_re : kahlerTrace hτ (realIDelDelBar (Fin n → ℂ) f) z =
      (((hermMat τ z)⁻¹ * hermMat (realIDelDelBar (Fin n → ℂ) f) z).trace).re := by
    rw [htr_sum]
    have he_val (j : Fin n) : b (j, 0) = vVec j := by
      rw [realOrthonormalBasisOfUnitary_zero]
      exact congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hv_ortho _) j
    have hterm (j : Fin n) :
        (realIDelDelBar (Fin n → ℂ) f).eval₂ z (b (j, 0)) (b (j, 1)) =
          (star (vCoord j) ⬝ᵥ (hermMat (realIDelDelBar (Fin n → ℂ) f) z *ᵥ vCoord j)).re := by
      have h0 : (realIDelDelBar (Fin n → ℂ) f).eval₂ z (vVec j) (vVec j) = 0 :=
        SmoothBundleForm.eval₂_self _ z _
      have hdot := dotProduct_star_hermMat_mulVec (invariant_realIDelDelBar f) z
        (vCoord j) (vCoord j)
      have hdot' : star (vCoord j) ⬝ᵥ (hermMat (realIDelDelBar (Fin n → ℂ) f) z *ᵥ vCoord j) =
          ((realIDelDelBar (Fin n → ℂ) f).eval₂ z (vVec j)
              (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (vVec j)) : ℂ) +
            Complex.I * ((realIDelDelBar (Fin n → ℂ) f).eval₂ z (vVec j) (vVec j) : ℂ) := by
        dsimp only [vVec]
        rw [ofComplexManifold_constVF, constVF_apply, constVF_apply]
        exact hdot
      rw [hbJ j, he_val j, hdot', h0, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]
    simp_rw [hterm, ← Complex.re_sum]
    congr 1
    -- Express `(hermMat τ z)⁻¹ = U * diag(lam⁻¹) * Uᴴ` so `trace(H⁻¹ A) = ∑ j, v_jᴴ A v_j`.
    have hinv_eq : (hermMat τ z)⁻¹ =
        (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hmul : (hermMat τ z) *
          ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : ℂ)) *
            star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
        conv_lhs => enter [1]; rw [hspec]
        simp only [Matrix.mul_assoc,
          ← Matrix.mul_assoc (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)),
          Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul]
        rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        have hdiag1 : Matrix.diagonal (fun j : Fin n ↦ (RCLike.ofReal ∘ lam) j * ((lam j)⁻¹ : ℂ)) =
            (1 : Matrix (Fin n) (Fin n) ℂ) := by
          rw [← Matrix.diagonal_one]
          congr 1; funext j
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam_pos j).ne')
        rw [hdiag1, Matrix.one_mul, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
      exact Matrix.inv_eq_right_inv hmul
    rw [hinv_eq, Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ((Real.sqrt (lam j) : ℂ)⁻¹) * ((Real.sqrt (lam j) : ℂ)⁻¹) = ((lam j : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
    have hstar : star ((Real.sqrt (lam j) : ℂ)⁻¹) = (Real.sqrt (lam j) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    simp only [vCoord, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
      star_mul', Complex.ofReal_inv, hstar, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    linear_combination
      (star ((hH.eigenvectorBasis j : Fin n → ℂ) a) *
        hermMat (realIDelDelBar (Fin n → ℂ) f) z a c *
        (hH.eigenvectorBasis j : Fin n → ℂ) c) * hsq
  rw [htr_re] at htr
  have htr_expand :
      ((hermMat τ z)⁻¹ * hermMat (realIDelDelBar (Fin n → ℂ) f) z).trace =
        2 * ∑ a : Fin n, ∑ b : Fin n,
          (hermMat τ z)⁻¹ b a *
            wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (f : U → ℝ) u : ℂ)) w b)
              z.1 a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermMat_realIDelDelBar]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr_expand, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul] at htr
  linarith

/-- Pulling back a Kähler form `τ` and function `f` along a local biholomorphism preserves
`laplaceBeltrami`. -/
theorem laplaceBeltrami_comp_holomorphic {E' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {τ : SmoothTwoForm 𝓘(ℝ, E') N} (hτ : τ.IsKahlerForm E')
    {ψ : M → N} (hψ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ ψ)
    (f : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    let hτM := hτ.mpullback_of_isLocalDiffeomorph hψ
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : FiniteDimensional ℝ E' := .trans ℝ ℂ E'
    let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let _ : IsManifold 𝓘(ℝ, E') 2 N := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    (let _ := kahlerRiemannianBundle hτM
     let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
       Bundle.instIsContMDiffRiemannianBundle hτM.toContMDiffRiemannianMetric
     TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (f.comp ⟨ψ, (hψ.restrictScalars ℝ).contMDiff⟩) x) =
    (let _ := kahlerRiemannianBundle hτ
     let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) :=
       Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
     TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E') f (ψ x)) := by
  let hτM := hτ.mpullback_of_isLocalDiffeomorph hψ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : FiniteDimensional ℝ E' := .trans ℝ ℂ E'
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E') 2 N := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  have hψR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ := hψ.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hψ.contMDiff.mdifferentiable (by simp))
  have h1 := kahlerTrace_realIDelDelBar hτM (f.comp ⟨ψ, hψR.contMDiff⟩) x
  have h2 := kahlerTrace_realIDelDelBar hτ f (ψ x)
  dsimp only at h1 h2
  suffices htr :
      (let _ := kahlerRiemannianBundle hτM
       kahlerTrace hτM (realIDelDelBar E (f.comp ⟨ψ, hψR.contMDiff⟩)) x) =
      (let _ := kahlerRiemannianBundle hτ
       kahlerTrace hτ (realIDelDelBar E' f) (ψ x)) by
    dsimp only at htr; linarith
  dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := kahlerRiemannianBundle hτM
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) := kahlerRiemannianBundle hτ
  obtain ⟨A, hA⟩ := hψR.isInvertible_mfderiv (by simp) x
  let eIso : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E') (ψ x) :=
    LinearEquiv.isometryOfInner A.toLinearEquiv fun u v ↦ by
      have hAu : A u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x u := by rw [← hA]; rfl
      have hAv : A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x v := by rw [← hA]; rfl
      change hτ.toContMDiffRiemannianMetric.inner (ψ x) (A u) (A v) =
        hτM.toContMDiffRiemannianMetric.inner x u v
      rw [hAu, hAv, hτ.toContMDiffRiemannianMetric_inner, hτM.toContMDiffRiemannianMetric_inner,
        SmoothForm.eval₂_mpullback, (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute]
  have heIso_apply (u : TangentSpace 𝓘(ℝ, E) x) :
      eIso u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x u := by
    change A u = _; rw [← hA]; rfl
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hτM x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hτM x
  let eU : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr (by
      have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
        AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
      have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
          Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        simpa [Complex.finrank_real_complex] using
          Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
      have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * Module.finrank ℂ E := by
        change Module.finrank ℝ E = _
        rw [_root_.finrank_real_of_complex]
      omega))
  let b := realOrthonormalBasisOfUnitary hτM rfl x eU
  let b' := b.map eIso
  have hbJ (i : Fin (Module.finrank ℂ E)) :
      b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)) := by
    rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
  have hb'J (i : Fin (Module.finrank ℂ E)) :
      b' (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E' N (ψ x) (b' (i, 0)) := by
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hbJ i, heIso_apply, heIso_apply,
      (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute]
  rw [← mpullback_realIDelDelBar hψ.contMDiff f,
    kahlerTrace_eq_sum_unitary hτM (invariant_realIDelDelBar _ |> fun h ↦ by
      rw [← mpullback_realIDelDelBar hψ.contMDiff f] at h; exact h) x b hbJ,
    kahlerTrace_eq_sum_unitary hτ (invariant_realIDelDelBar f) (ψ x) b' hb'J]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothForm.eval₂_mpullback, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply,
    heIso_apply, heIso_apply]

end GlobalRicciAndLaplacian

end TauCeti

end
