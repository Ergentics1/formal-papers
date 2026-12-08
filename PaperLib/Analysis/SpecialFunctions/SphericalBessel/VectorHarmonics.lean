module

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Vector Spherical Harmonics and $H^{-1/2}(\mathrm{Div}; \partial B_2)$ Spectral Norms

This module develops spherical surface differential operators ($\mathrm{Grad}_{\mathbb{S}^2}$,
$\mathrm{Div}_{\mathbb{S}^2}$, $\Delta_{\mathbb{S}^2}$, $\partial_\varphi$), genuine spherical
harmonic modes `Electromagnetism.IsAngularHarmonic`, vector spherical harmonics $(U_n^m, V_n^m)$
and radial harmonic vectors $Y_n^m \hat{x}$ on $\mathbb{R}^3 \setminus \{0\}$ built on
`Electromagnetism.Vec3R`, `Electromagnetism.Vec3C`, `Electromagnetism.unitRadialNormal`,
`Electromagnetism.hermitianDot`, `Electromagnetism.complexVecNormSq`, and
`Electromagnetism.tangentialTrace`, together with the Parseval $H^{-1/2}(\mathrm{Div})$ spectral
norm and its equivalence to the surface-divergence Sobolev graph norm.

## Main declarations

* Spherical surface differential operators: `Electromagnetism.surfaceGrad`,
  `Electromagnetism.surfaceDiv`, `Electromagnetism.laplaceBeltrami`,
  `Electromagnetism.azimuthalDeriv`, `Electromagnetism.dot_unitRadialNormal_surfaceGrad`,
  `Electromagnetism.surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero`,
  `Electromagnetism.surfaceDiv_surfaceGrad_eq_laplaceBeltrami`.
* Spherical harmonic modes, solid-harmonic bridge, and witnesses:
  `Electromagnetism.AngularHarmonic`, `Electromagnetism.IsAngularHarmonic`,
  `Electromagnetism.isAngularHarmonic_of_solidHarmonic`,
  `Electromagnetism.IsAngularHarmonic.div3DC_grad3DC_solidLift`,
  `Electromagnetism.IsAngularHarmonic.degree_eq_of_eval_eq`,
  `Electromagnetism.IsAngularHarmonic.order_eq_of_eval_eq`,
  `Electromagnetism.sectorialAngularHarmonic`,
  `Electromagnetism.isAngularHarmonic_sectorial`, `Electromagnetism.exists_isAngularHarmonic`,
  `Electromagnetism.exists_not_isAngularHarmonic`.
* Vector spherical harmonics, pointwise geometry, and surface divergence:
  `Electromagnetism.degreeFactor`, `Electromagnetism.vectorHarmonicU`,
  `Electromagnetism.vectorHarmonicV`, `Electromagnetism.radialHarmonicVec`,
  `Electromagnetism.dot_unitRadialNormal_vectorHarmonicU`,
  `Electromagnetism.dot_unitRadialNormal_vectorHarmonicV`,
  `Electromagnetism.dot_vectorHarmonicU_vectorHarmonicV`,
  `Electromagnetism.cross_unitRadialNormal_vectorHarmonicU`,
  `Electromagnetism.cross_unitRadialNormal_vectorHarmonicV`,
  `Electromagnetism.cross_unitRadialNormal_radialHarmonicVec`,
  `Electromagnetism.tangentialTrace_vectorHarmonicU`,
  `Electromagnetism.tangentialTrace_vectorHarmonicV`,
  `Electromagnetism.tangentialTrace_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicU_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicV_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicV_eq_neg_cross`,
  `Electromagnetism.complexVecNormSq_vectorHarmonicV`,
  `Electromagnetism.complexVecNormSq_radialHarmonicVec`,
  `Electromagnetism.vectorHarmonicU_smul_pos`, `Electromagnetism.vectorHarmonicV_smul_pos`,
  `Electromagnetism.radialHarmonicVec_smul_pos`,
  `Electromagnetism.surfaceDiv_vectorHarmonicU`, `Electromagnetism.div3DC_vectorHarmonicV`,
  `Electromagnetism.surfaceDiv_vectorHarmonicV`, `Electromagnetism.surfaceDiv_vectorHarmonic_combo`.
* Azimuthal index range and Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ spectral norm:
  `Electromagnetism.azimuthalRange`, `Electromagnetism.order_mem_azimuthalRange`,
  `Electromagnetism.hMinusHalfDivModeNormSq`, `Electromagnetism.hMinusHalfDivFinsetNormSq`,
  `Electromagnetism.hMinusHalfDivNormSq`,
  `Electromagnetism.hMinusHalfDivFinsetNormSq_le_of_mode_le`,
  `Electromagnetism.summable_hMinusHalfDivModeNormSq_of_mode_le`,
  `Electromagnetism.hMinusHalfDivNormSq_le_of_mode_le`,
  `Electromagnetism.sobolevDegreeWeight`, `Electromagnetism.hMinusHalfDivGraphModeNormSq`,
  `Electromagnetism.hMinusHalfDivGraphFinsetNormSq`, `Electromagnetism.hMinusHalfDivGraphNormSq`,
  `Electromagnetism.hMinusHalfDivGraphModeNormSq_bounds`,
  `Electromagnetism.hMinusHalfDivGraphNormSq_bounds`.
-/

@[expose] public section

namespace Electromagnetism

open Filter Matrix
open scoped Topology

/-! ### Spherical Surface Differential Operators on $\mathbb{R}^3 \setminus \{0\}$ -/

section SurfaceDifferentialOperators

/-- Spherical surface gradient
$\mathrm{Grad}_{\mathbb{S}^2} f(x) = \|x\|_2 \bigl(\nabla f(x) - (\hat{x} \cdot \nabla f(x))
\hat{x}\bigr)$ on $\mathbb{R}^3 \setminus \{0\}$. For positively $0$-homogeneous $C^1$ fields,
$\hat{x} \cdot \nabla f(x) = 0$ and $\mathrm{Grad}_{\mathbb{S}^2} f(x) = \|x\|_2 \nabla f(x)$. -/
noncomputable def surfaceGrad (f : Vec3R → ℂ) (x : Vec3R) : Vec3C :=
  (euclidNormR x : ℂ) •
    (grad3DC f x -
      (realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x) •
        realToComplexVec (unitRadialNormal x))

lemma surfaceGrad_def (f : Vec3R → ℂ) (x : Vec3R) :
    surfaceGrad f x =
      (euclidNormR x : ℂ) •
        (grad3DC f x -
          (realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x) •
            realToComplexVec (unitRadialNormal x)) := rfl

/-- Spherical surface divergence $\mathrm{Div}_{\mathbb{S}^2} F(x) = \|x\|_2 \, (\nabla \cdot F)(x)$
on $\mathbb{R}^3 \setminus \{0\}$ (exact on positively $0$-homogeneous tangential $C^1$ fields). -/
noncomputable def surfaceDiv (F : Vec3R → Vec3C) (x : Vec3R) : ℂ :=
  (euclidNormR x : ℂ) * div3DC F x

lemma surfaceDiv_def (F : Vec3R → Vec3C) (x : Vec3R) :
    surfaceDiv F x = (euclidNormR x : ℂ) * div3DC F x := rfl

/-- Spherical Laplace--Beltrami operator
$\Delta_{\mathbb{S}^2} f(x) = \|x\|_2^2 \, (\nabla \cdot \nabla f)(x)$ on
$\mathbb{R}^3 \setminus \{0\}$ (exact on positively $0$-homogeneous $C^2$ fields, where it
coincides with $\mathrm{Div}_{\mathbb{S}^2}(\mathrm{Grad}_{\mathbb{S}^2} f)$). -/
noncomputable def laplaceBeltrami (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  (normSqR x : ℂ) * div3DC (grad3DC f) x

lemma laplaceBeltrami_def (f : Vec3R → ℂ) (x : Vec3R) :
    laplaceBeltrami f x = (normSqR x : ℂ) * div3DC (grad3DC f) x := rfl

/-- Azimuthal angular derivative
$\partial_\varphi f(x) = x_0 \partial_1 f(x) - x_1 \partial_0 f(x)$ in Cartesian coordinates. -/
noncomputable def azimuthalDeriv (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  (x 0 : ℂ) * partialDerivC 1 f x - (x 1 : ℂ) * partialDerivC 0 f x

lemma azimuthalDeriv_def (f : Vec3R → ℂ) (x : Vec3R) :
    azimuthalDeriv f x = (x 0 : ℂ) * partialDerivC 1 f x - (x 1 : ℂ) * partialDerivC 0 f x := rfl

private lemma fderiv_apply_eq_dot_grad3DC (f : Vec3R → ℂ) (x v : Vec3R) :
    fderiv ℝ f x v = realToComplexVec v ⬝ᵥ grad3DC f x := by
  have hv : v = ∑ i : Fin 3, v i • stdBasisR i := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasisR_apply, Fin.sum_univ_three]
    fin_cases j <;> simp
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Complex.real_smul, dotProduct, realToComplexVec_apply, grad3DC_apply,
    partialDerivC_def]

private lemma contDiff_coordR (i : Fin 3) : ContDiff ℝ ⊤ (fun y : Vec3R ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiff_coordC (i : Fin 3) : ContDiff ℝ ⊤ (fun y : Vec3R ↦ (y i : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_coordR i)

private lemma partialDerivC_coordC (i j : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if j = i then 1 else 0 := by
  let L : Vec3R →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
  have hL : (fun y : Vec3R ↦ (y j : ℂ)) = fun y ↦ L y := rfl
  rw [partialDerivC_def, hL, L.hasFDerivAt.fderiv]
  by_cases h : j = i <;> simp [L, stdBasisR_apply, h]

private lemma differentiableAt_realToComplexVec (x : Vec3R) :
    DifferentiableAt ℝ realToComplexVec x :=
  differentiableAt_pi.mpr fun i ↦ (contDiff_coordC i).differentiable (by simp) x

private lemma div3DC_realToComplexVec (x : Vec3R) : div3DC realToComplexVec x = 3 := by
  rw [div3DC_def, Fin.sum_univ_three]
  simp only [realToComplexVec_apply, partialDerivC_coordC, ↓reduceIte]; norm_num

private lemma contDiff_normSqR : ContDiff ℝ ⊤ normSqR := by
  rw [show normSqR = fun y : Vec3R ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 from funext normSqR_eq_sum_sq]
  exact (((contDiff_coordR 0).pow 2).add ((contDiff_coordR 1).pow 2)).add
    ((contDiff_coordR 2).pow 2)

private lemma hasFDerivAt_normSqR (x : Vec3R) :
    HasFDerivAt normSqR
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) x := by
  have hsq (i : Fin 3) :
      HasFDerivAt (fun y : Vec3R ↦ y i ^ 2)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x := by
    simpa [mul_comm] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.pow 2)
  rw [show normSqR = fun y : Vec3R ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 from funext normSqR_eq_sum_sq]
  exact ((hsq 0).add (hsq 1)).add (hsq 2)

private lemma contDiffAt_euclidNormR {x : Vec3R} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ euclidNormR x :=
  contDiff_normSqR.contDiffAt.sqrt (normSqR_pos hx).ne'

private lemma contDiffAt_euclidNormR_ofReal {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_euclidNormR hx)

private lemma contDiffAt_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ unitRadialNormal x :=
  ((contDiffAt_euclidNormR hx).inv (euclidNormR_pos hx).ne').smul contDiff_id.contDiffAt

private lemma hasFDerivAt_euclidNormR {x : Vec3R} (hx : x ≠ 0) :
    HasFDerivAt euclidNormR
      ((1 / (2 * euclidNormR x)) •
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
          (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)) x :=
  (hasFDerivAt_normSqR x).sqrt (normSqR_pos hx).ne'

private lemma partialDerivC_euclidNormR {x : Vec3R} (hx : x ≠ 0) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x = (unitRadialNormal x i : ℂ) := by
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_euclidNormR hx)
  have hfun : (fun y : Vec3R ↦ (euclidNormR y : ℂ)) = Complex.ofRealCLM ∘ euclidNormR := rfl
  rw [partialDerivC_def, hfun, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, stdBasisR_apply,
    unitRadialNormal_def, smul_eq_mul]
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  fin_cases i <;> simp <;> field_simp [hr]

private lemma grad3DC_euclidNormR {x : Vec3R} (hx : x ≠ 0) :
    grad3DC (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x = realToComplexVec (unitRadialNormal x) := by
  ext i; exact partialDerivC_euclidNormR hx i

private lemma partialDerivC_euclidNormR_pow (k : ℕ) {x : Vec3R} (hx : x ≠ 0) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ k) x =
      (k : ℂ) * (euclidNormR x : ℂ) ^ k * ((normSqR x : ℂ))⁻¹ * (x i : ℂ) := by
  have hr : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  have hsq : (normSqR x : ℂ) = (euclidNormR x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, euclidNormR_sq]
  have hd : DifferentiableAt ℝ (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x :=
    (contDiffAt_euclidNormR_ofReal hx).differentiableAt (by simp)
  rw [partialDerivC_def, (hd.hasFDerivAt.pow k).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← partialDerivC_def,
    partialDerivC_euclidNormR hx, unitRadialNormal_def, Complex.ofReal_mul, Complex.ofReal_inv]
  rcases k with _ | k
  · simp
  · rw [hsq, pow_succ]; push_cast; field_simp [hr]; ring

private lemma partialDerivC_inv_euclidNormR_pow (k : ℕ) {x : Vec3R} (hx : x ≠ 0) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ k)⁻¹) x =
      -(k : ℂ) * ((euclidNormR x : ℂ) ^ k)⁻¹ * ((normSqR x : ℂ))⁻¹ * (x i : ℂ) := by
  have hr : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  have hrk : (euclidNormR x : ℂ) ^ k ≠ 0 := pow_ne_zero k hr
  have hd : DifferentiableAt ℝ (fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ k) x :=
    ((contDiffAt_euclidNormR_ofReal hx).pow k).differentiableAt (by simp)
  have hinv := (hasDerivAt_inv hrk).comp_hasFDerivAt x hd.hasFDerivAt
  have hfun : (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ k)⁻¹) =
      Inv.inv ∘ fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ k := rfl
  rw [partialDerivC_def, hfun, hinv.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← partialDerivC_def,
    partialDerivC_euclidNormR_pow k hx]
  field_simp [hrk]

private lemma div3DC_smul_field {φ : Vec3R → ℂ} {u : Vec3R → Vec3C} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    div3DC (fun y ↦ φ y • u y) x = grad3DC φ x ⬝ᵥ u x + φ x * div3DC u x := by
  rw [div3DC_def, div3DC_def, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).differentiableAt.comp x hu
  simpa only [Pi.smul_apply, smul_eq_mul, grad3DC_apply] using partialDerivC_smul_field hφ hui i

private lemma div3DC_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[𝓝 x] v) :
    div3DC u x = div3DC v x := by
  rw [div3DC_def, div3DC_def]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_congr_nhds (huv.mono fun _ hy ↦ congr_fun hy i) i

private lemma contDiffAt_grad3DC {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (grad3DC f) x :=
  contDiffAt_pi.mpr fun i ↦
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).contDiff.contDiffAt.comp x
      (hf.fderiv_right (m := 1) le_rfl)

private lemma differentiableAt_grad3DC {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (grad3DC f) x :=
  (contDiffAt_grad3DC hf).differentiableAt one_ne_zero

private lemma hasDerivAt_ofReal_pow (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ k) (k : ℂ) 1 := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 1 :=
    (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).congr_deriv (by simp)
  exact (h.pow k).congr_deriv (by simp)

private lemma hasDerivAt_inv_ofReal_sq :
    HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2)⁻¹) (-2 : ℂ) 1 := by
  convert (hasDerivAt_ofReal_pow 2).inv (by norm_num : ((1 : ℝ) : ℂ) ^ 2 ≠ 0) using 1
  norm_num

private lemma dot_grad3DC_eq_of_scaling {f : Vec3R → ℂ} {g : ℝ → ℂ} {g' : ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' 1)
    (hscale : ∀ c : ℝ, 0 < c → f (c • x) = g c * f x) :
    realToComplexVec x ⬝ᵥ grad3DC f x = g' * f x := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hf1 : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by simpa [one_smul] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (t • x)) (fderiv ℝ f x x) 1 :=
    hf1.comp_hasDerivAt 1 hγ
  have hev : (fun t : ℝ ↦ g t * f x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ f (t • x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using (hscale t ht).symm
  rw [← fderiv_apply_eq_dot_grad3DC,
    (hcomp.congr_of_eventuallyEq hev).unique (hg.mul_const (f x))]

/-- Euler's identity for positively $0$-homogeneous $C^1$ scalar fields: $x \cdot \nabla f(x) = 0$.
-/
theorem dot_grad3DC_eq_zero_of_homog_zero {f : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hhom : ∀ c : ℝ, 0 < c → f (c • x) = f x) :
    realToComplexVec x ⬝ᵥ grad3DC f x = 0 := by
  simpa using dot_grad3DC_eq_of_scaling (g := fun _ ↦ (1 : ℂ)) (g' := 0) hf
    (hasDerivAt_const 1 (1 : ℂ)) (fun c hc ↦ by simp [hhom c hc])

/-- Pointwise tangentiality $\hat{x} \cdot \mathrm{Grad}_{\mathbb{S}^2} f(x) = 0$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem dot_unitRadialNormal_surfaceGrad (f : Vec3R → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ surfaceGrad f x = 0 := by
  have hunit : realToComplexVec (unitRadialNormal x) ⬝ᵥ
      realToComplexVec (unitRadialNormal x) = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
      Complex.ofReal_one]
  rw [surfaceGrad_def, dotProduct_smul, dotProduct_sub, dotProduct_smul, hunit]
  simp

/-- For positively $0$-homogeneous $C^1$ scalar fields, the spherical surface gradient simplifies
to $\mathrm{Grad}_{\mathbb{S}^2} f(x) = \|x\|_2 \nabla f(x)$. -/
theorem surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero {f : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hhom : ∀ c : ℝ, 0 < c → f (c • x) = f x) :
    surfaceGrad f x = (euclidNormR x : ℂ) • grad3DC f x := by
  have hdot : realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x = 0 := by
    rw [unitRadialNormal_def, realToComplexVec_smul, smul_dotProduct,
      dot_grad3DC_eq_zero_of_homog_zero hf hhom, smul_zero]
  rw [surfaceGrad_def, hdot, zero_smul, sub_zero]

/-- Local agreement of `surfaceDiv` on vector fields equal on a neighborhood. -/
theorem surfaceDiv_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[𝓝 x] v) :
    surfaceDiv u x = surfaceDiv v x := by
  rw [surfaceDiv_def, surfaceDiv_def, div3DC_congr_nhds huv]

/-- Additivity of `surfaceDiv` for differentiable vector fields. -/
theorem surfaceDiv_add {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceDiv (fun y ↦ u y + v y) x = surfaceDiv u x + surfaceDiv v x := by
  rw [surfaceDiv_def, surfaceDiv_def, surfaceDiv_def, div3DC_add hu hv, mul_add]

/-- Complex scalar homogeneity of `surfaceDiv` for differentiable vector fields. -/
theorem surfaceDiv_smul (c : ℂ) {u : Vec3R → Vec3C} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    surfaceDiv (fun y ↦ c • u y) x = c * surfaceDiv u x := by
  rw [surfaceDiv_def, surfaceDiv_def, div3DC_smul c hu]; ring

/-- Identity $\mathrm{Div}_{\mathbb{S}^2}(\mathrm{Grad}_{\mathbb{S}^2} f)(x) =
\Delta_{\mathbb{S}^2} f(x)$ for positively $0$-homogeneous $C^2$ scalar fields on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem surfaceDiv_surfaceGrad_eq_laplaceBeltrami {f : Vec3R → ℂ} {x : Vec3R} (hx : x ≠ 0)
    (hf : ContDiffOn ℝ 2 f {y : Vec3R | y ≠ 0})
    (hhom : ∀ c : ℝ, 0 < c → ∀ y : Vec3R, f (c • y) = f y) :
    surfaceDiv (surfaceGrad f) x = laplaceBeltrami f x := by
  have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_ne.mem_nhds hx)
  have hev : surfaceGrad f =ᶠ[𝓝 x] fun y ↦ (euclidNormR y : ℂ) • grad3DC f y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero
      ((hf.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by simp)) (fun c hc ↦ hhom c hc y)
  rw [surfaceDiv_congr_nhds hev, surfaceDiv_def,
    div3DC_smul_field ((contDiffAt_euclidNormR_ofReal hx).differentiableAt (by simp))
      (differentiableAt_grad3DC hf_at),
    grad3DC_euclidNormR hx]
  have hdot : realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x = 0 := by
    rw [unitRadialNormal_def, realToComplexVec_smul, smul_dotProduct,
      dot_grad3DC_eq_zero_of_homog_zero (hf_at.differentiableAt (by simp))
        (fun c hc ↦ hhom c hc x),
      smul_zero]
  rw [hdot, zero_add, ← mul_assoc, ← sq, ← Complex.ofReal_pow, euclidNormR_sq, laplaceBeltrami_def]

end SurfaceDifferentialOperators

/-! ### Angular Harmonic Modes and Concrete Sectorial Witnesses -/

section AngularHarmonics

/-- Bundled spherical harmonic mode data $(n, m, Y_n^m, \mathrm{Grad}\, Y_n^m)$ specified by its
degree, azimuthal order, scalar angular evaluation, and surface gradient on $\mathbb{R}^3$.
Admissibility as a genuine spherical harmonic mode is certified by `IsAngularHarmonic`. -/
@[ext]
structure AngularHarmonic where
  /-- Spherical harmonic degree $n$. -/
  degree : ℕ
  /-- Azimuthal order $m$. -/
  order : ℤ
  /-- Scalar spherical harmonic profile $Y_n^m(\hat{x})$. -/
  eval : Vec3R → ℂ
  /-- Tangential surface gradient $\mathrm{Grad}\, Y_n^m(\hat{x})$. -/
  surfGrad : Vec3R → Vec3C

/-- Predicate characterizing a genuine spherical harmonic mode
$(n, m, Y_n^m, \mathrm{Grad}\, Y_n^m)$ on $\mathbb{R}^3 \setminus \{0\}$:
1. degree $n \ge 1$ and azimuthal order $|m| \le n$;
2. $C^2$ regularity of `eval` on $\mathbb{R}^3 \setminus \{0\}$;
3. positive radial zero-homogeneity of `eval` and `surfGrad`;
4. exact surface-gradient link `M.surfGrad x = surfaceGrad M.eval x` for $x \ne 0$;
5. Laplace--Beltrami eigenfunction equation $\Delta_{\mathbb{S}^2} Y = -n(n+1)\, Y$ for $x \ne 0$;
6. azimuthal eigenfunction equation $\partial_\varphi Y = i m\, Y$ for $x \ne 0$;
7. non-triviality: `M.eval` does not vanish identically on $\mathbb{R}^3 \setminus \{0\}$. -/
def IsAngularHarmonic (M : AngularHarmonic) : Prop :=
  1 ≤ M.degree ∧ M.order.natAbs ≤ M.degree ∧
  ContDiffOn ℝ 2 M.eval {x : Vec3R | x ≠ 0} ∧
  (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
    M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x) ∧
  (∀ x : Vec3R, x ≠ 0 → M.surfGrad x = surfaceGrad M.eval x) ∧
  (∀ x : Vec3R, x ≠ 0 →
    laplaceBeltrami M.eval x = -((M.degree : ℂ) * ((M.degree : ℂ) + 1)) * M.eval x) ∧
  (∀ x : Vec3R, x ≠ 0 → azimuthalDeriv M.eval x = Complex.I * (M.order : ℂ) * M.eval x) ∧
  (∃ x : Vec3R, x ≠ 0 ∧ M.eval x ≠ 0)

lemma isAngularHarmonic_def (M : AngularHarmonic) :
    IsAngularHarmonic M ↔
      1 ≤ M.degree ∧ M.order.natAbs ≤ M.degree ∧
      ContDiffOn ℝ 2 M.eval {x : Vec3R | x ≠ 0} ∧
      (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
        M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x) ∧
      (∀ x : Vec3R, x ≠ 0 → M.surfGrad x = surfaceGrad M.eval x) ∧
      (∀ x : Vec3R, x ≠ 0 →
        laplaceBeltrami M.eval x = -((M.degree : ℂ) * ((M.degree : ℂ) + 1)) * M.eval x) ∧
      (∀ x : Vec3R, x ≠ 0 → azimuthalDeriv M.eval x = Complex.I * (M.order : ℂ) * M.eval x) ∧
      (∃ x : Vec3R, x ≠ 0 ∧ M.eval x ≠ 0) := Iff.rfl

@[simp, grind =]
lemma isAngularHarmonic_iff {M : AngularHarmonic} :
    IsAngularHarmonic M ↔
      1 ≤ M.degree ∧ M.order.natAbs ≤ M.degree ∧
      ContDiffOn ℝ 2 M.eval {x : Vec3R | x ≠ 0} ∧
      (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
        M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x) ∧
      (∀ x : Vec3R, x ≠ 0 → M.surfGrad x = surfaceGrad M.eval x) ∧
      (∀ x : Vec3R, x ≠ 0 →
        laplaceBeltrami M.eval x = -((M.degree : ℂ) * ((M.degree : ℂ) + 1)) * M.eval x) ∧
      (∀ x : Vec3R, x ≠ 0 → azimuthalDeriv M.eval x = Complex.I * (M.order : ℂ) * M.eval x) ∧
      (∃ x : Vec3R, x ≠ 0 ∧ M.eval x ≠ 0) := Iff.rfl

lemma IsAngularHarmonic.one_le_degree {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    1 ≤ M.degree := hM.1

lemma IsAngularHarmonic.natAbs_order_le {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    M.order.natAbs ≤ M.degree := hM.2.1

lemma IsAngularHarmonic.contDiffOn_eval {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    ContDiffOn ℝ 2 M.eval {x : Vec3R | x ≠ 0} := hM.2.2.1

lemma IsAngularHarmonic.eval_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) : M.eval (c • x) = M.eval x := (hM.2.2.2.1 c hc x).1

lemma IsAngularHarmonic.surfGrad_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) : M.surfGrad (c • x) = M.surfGrad x := (hM.2.2.2.1 c hc x).2

lemma IsAngularHarmonic.surfGrad_eq_surfaceGrad {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) : M.surfGrad x = surfaceGrad M.eval x := hM.2.2.2.2.1 x hx

lemma IsAngularHarmonic.laplaceBeltrami_eval {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    laplaceBeltrami M.eval x = -((M.degree : ℂ) * ((M.degree : ℂ) + 1)) * M.eval x :=
  hM.2.2.2.2.2.1 x hx

lemma IsAngularHarmonic.azimuthalDeriv_eval {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    azimuthalDeriv M.eval x = Complex.I * (M.order : ℂ) * M.eval x :=
  hM.2.2.2.2.2.2.1 x hx

lemma IsAngularHarmonic.exists_eval_ne_zero {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    ∃ x : Vec3R, x ≠ 0 ∧ M.eval x ≠ 0 := hM.2.2.2.2.2.2.2

/-- Tangentiality $\hat{x} \cdot \mathrm{Grad}\, Y_n^m(x) = 0$ on $\mathbb{R}^3 \setminus \{0\}$,
derived from the exact surface-gradient coupling `M.surfGrad x = surfaceGrad M.eval x`. -/
lemma IsAngularHarmonic.dot_unitRadialNormal_surfGrad {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ M.surfGrad x = 0 := by
  rw [hM.surfGrad_eq_surfaceGrad hx]
  exact dot_unitRadialNormal_surfaceGrad M.eval hx

/-- For a genuine spherical harmonic mode, `M.surfGrad x = ‖x‖₂ • ∇(M.eval) x` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem IsAngularHarmonic.surfGrad_eq_euclidNormR_smul_grad3DC {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    M.surfGrad x = (euclidNormR x : ℂ) • grad3DC M.eval x := by
  rw [hM.surfGrad_eq_surfaceGrad hx]
  exact surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero
    ((hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp))
    (fun c hc ↦ hM.eval_smul_pos hc x)

/-- Solid harmonicity: for any `IsAngularHarmonic M`, the radial lift
$\Phi(x) = \|x\|_2^n Y_n^m(\hat{x})$ is three-dimensionally harmonic ($\Delta \Phi = 0$) on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem IsAngularHarmonic.div3DC_grad3DC_solidLift {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    div3DC (grad3DC (fun y ↦ (euclidNormR y : ℂ) ^ M.degree * M.eval y)) x = 0 := by
  let n := M.degree
  let ψ : Vec3R → ℂ := fun y ↦
    (n : ℂ) * (euclidNormR y : ℂ) ^ n * ((normSqR y : ℂ))⁻¹ * M.eval y
  have hgrad_eq : grad3DC (fun y ↦ (euclidNormR y : ℂ) ^ n * M.eval y) =ᶠ[𝓝 x]
      fun y ↦ ψ y • realToComplexVec y + (euclidNormR y : ℂ) ^ n • grad3DC M.eval y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    ext i
    simp only [grad3DC_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply,
      partialDerivC_smul_field (((contDiffAt_euclidNormR_ofReal hy).pow n).differentiableAt
        (by simp)) ((hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt
        (by simp)) i,
      partialDerivC_euclidNormR_pow n hy i, ψ]
    ring
  have hrn_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ n) x :=
    ((contDiffAt_euclidNormR_ofReal hx).pow n).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    (((hrn_diff.const_mul (n : ℂ)).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_normSqR).contDiffAt.inv
        (Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne')).differentiableAt (by simp))).mul
      ((hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)))
  have hreal_diff := differentiableAt_realToComplexVec x
  have hge_diff := differentiableAt_grad3DC (hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx))
  have hψ_euler : realToComplexVec x ⬝ᵥ grad3DC ψ x = ((n : ℂ) - 2) * ψ x := by
    have hg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n * ((t : ℂ) ^ 2)⁻¹) ((n : ℂ) - 2) 1 := by
      convert (hasDerivAt_ofReal_pow n).mul hasDerivAt_inv_ofReal_sq using 1; simp; ring
    refine dot_grad3DC_eq_of_scaling hψ_diff hg fun c hc ↦ ?_
    simp only [ψ, euclidNormR_smul_nonneg hc.le, normSqR_smul, hM.eval_smul_pos hc x,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_inv]; ring
  have hgrad_rn : grad3DC (fun y ↦ (euclidNormR y : ℂ) ^ n) x ⬝ᵥ grad3DC M.eval x = 0 := by
    have hvec : grad3DC (fun y ↦ (euclidNormR y : ℂ) ^ n) x =
        ((n : ℂ) * (euclidNormR x : ℂ) ^ n * ((normSqR x : ℂ))⁻¹) • realToComplexVec x := by
      ext i; simp [grad3DC_apply, partialDerivC_euclidNormR_pow n hx i]
    rw [hvec, smul_dotProduct,
      dot_grad3DC_eq_zero_of_homog_zero
        ((hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp))
        (fun c hc ↦ hM.eval_smul_pos hc x),
      smul_zero]
  have hnorm_ne : (normSqR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne'
  have hdiv_ge : div3DC (grad3DC M.eval) x =
      -((n : ℂ) * ((n : ℂ) + 1)) * ((normSqR x : ℂ))⁻¹ * M.eval x := by
    apply mul_left_cancel₀ hnorm_ne
    have hlap := hM.laplaceBeltrami_eval hx; rw [laplaceBeltrami_def] at hlap
    rw [hlap]; field_simp [hnorm_ne]; ring
  have h1 : DifferentiableAt ℝ (fun y ↦ ψ y • realToComplexVec y) x := hψ_diff.smul hreal_diff
  have h2 : DifferentiableAt ℝ (fun y ↦ (euclidNormR y : ℂ) ^ n • grad3DC M.eval y) x :=
    hrn_diff.smul hge_diff
  rw [div3DC_congr_nhds hgrad_eq, div3DC_add h1 h2, div3DC_smul_field hψ_diff hreal_diff,
    div3DC_realToComplexVec, dotProduct_comm, hψ_euler, div3DC_smul_field hrn_diff hge_diff,
    hgrad_rn, zero_add, hdiv_ge]
  dsimp only [ψ]; ring

/-- Degree uniqueness: two genuine spherical harmonic modes with the same angular profile on
$\mathbb{R}^3 \setminus \{0\}$ have equal degree. -/
theorem IsAngularHarmonic.degree_eq_of_eval_eq {M M' : AngularHarmonic}
    (hM : IsAngularHarmonic M) (hM' : IsAngularHarmonic M')
    (heq : ∀ x : Vec3R, x ≠ 0 → M.eval x = M'.eval x) : M.degree = M'.degree := by
  obtain ⟨x, hx, hne⟩ := hM.exists_eval_ne_zero
  have hgrad_ev : grad3DC M.eval =ᶠ[𝓝 x] grad3DC M'.eval := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hevy : M.eval =ᶠ[𝓝 y] M'.eval := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz using heq z hz
    ext i; exact partialDerivC_congr_nhds hevy i
  have hlap_eq : laplaceBeltrami M.eval x = laplaceBeltrami M'.eval x := by
    rw [laplaceBeltrami_def, laplaceBeltrami_def, div3DC_congr_nhds hgrad_ev]
  rw [hM.laplaceBeltrami_eval hx, hM'.laplaceBeltrami_eval hx, ← heq x hx] at hlap_eq
  have hprod : (M.degree : ℂ) * ((M.degree : ℂ) + 1) = (M'.degree : ℂ) * ((M'.degree : ℂ) + 1) :=
    neg_inj.mp (mul_right_cancel₀ hne hlap_eq)
  have hnat : M.degree * (M.degree + 1) = M'.degree * (M'.degree + 1) := by exact_mod_cast hprod
  nlinarith

/-- Order uniqueness: two genuine spherical harmonic modes with the same angular profile on
$\mathbb{R}^3 \setminus \{0\}$ have equal azimuthal order. -/
theorem IsAngularHarmonic.order_eq_of_eval_eq {M M' : AngularHarmonic}
    (hM : IsAngularHarmonic M) (hM' : IsAngularHarmonic M')
    (heq : ∀ x : Vec3R, x ≠ 0 → M.eval x = M'.eval x) : M.order = M'.order := by
  obtain ⟨x, hx, hne⟩ := hM.exists_eval_ne_zero
  have hev : M.eval =ᶠ[𝓝 x] M'.eval := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using heq y hy
  have haz_eq : azimuthalDeriv M.eval x = azimuthalDeriv M'.eval x := by
    rw [azimuthalDeriv_def, azimuthalDeriv_def, partialDerivC_congr_nhds hev 1,
      partialDerivC_congr_nhds hev 0]
  rw [hM.azimuthalDeriv_eval hx, hM'.azimuthalDeriv_eval hx, ← heq x hx] at haz_eq
  have hord : (M.order : ℂ) = (M'.order : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hne haz_eq)
  exact_mod_cast hord

/-- Surface gradient uniqueness: two genuine spherical harmonic modes with the same angular
profile on $\mathbb{R}^3 \setminus \{0\}$ have identical `surfGrad` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem IsAngularHarmonic.surfGrad_eq_of_eval_eq {M M' : AngularHarmonic}
    (hM : IsAngularHarmonic M) (hM' : IsAngularHarmonic M')
    (heq : ∀ x : Vec3R, x ≠ 0 → M.eval x = M'.eval x) {x : Vec3R} (hx : x ≠ 0) :
    M.surfGrad x = M'.surfGrad x := by
  have hev : M.eval =ᶠ[𝓝 x] M'.eval := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using heq y hy
  rw [hM.surfGrad_eq_surfaceGrad hx, hM'.surfGrad_eq_surfaceGrad hx, surfaceGrad_def,
    surfaceGrad_def]
  have hge : grad3DC M.eval x = grad3DC M'.eval x := by ext i; exact partialDerivC_congr_nhds hev i
  rw [hge]

/-- Solid-harmonic bridge: any mode `M : AngularHarmonic` constructed by spherical restriction from
a $C^2$, degree-$n$ homogeneous, three-dimensionally harmonic azimuthal eigenfunction
$\Phi : \mathbb{R}^3 \to \mathbb{C}$ satisfies `IsAngularHarmonic M`. -/
theorem isAngularHarmonic_of_solidHarmonic {M : AngularHarmonic} {Φ : Vec3R → ℂ}
    (hdeg : 1 ≤ M.degree) (hord : M.order.natAbs ≤ M.degree)
    (hΦ_cd : ContDiff ℝ 2 Φ)
    (hΦ_hom : ∀ c : ℝ, 0 < c → ∀ x : Vec3R, Φ (c • x) = (c : ℂ) ^ M.degree * Φ x)
    (hΦ_harm : ∀ x : Vec3R, x ≠ 0 → div3DC (grad3DC Φ) x = 0)
    (hΦ_azim : ∀ x : Vec3R, x ≠ 0 → azimuthalDeriv Φ x = Complex.I * (M.order : ℂ) * Φ x)
    (hΦ_nz : ∃ x : Vec3R, x ≠ 0 ∧ Φ x ≠ 0)
    (heval : ∀ x : Vec3R, M.eval x = Φ (unitRadialNormal x))
    (hsurf_ne : ∀ x : Vec3R, x ≠ 0 →
      M.surfGrad x = grad3DC Φ (unitRadialNormal x) -
        ((M.degree : ℂ) * Φ (unitRadialNormal x)) • realToComplexVec (unitRadialNormal x))
    (hsurf_hom : ∀ c : ℝ, 0 < c → ∀ x : Vec3R, M.surfGrad (c • x) = M.surfGrad x) :
    IsAngularHarmonic M := by
  let n := M.degree
  have hΦ_eval_eq : ∀ x : Vec3R, x ≠ 0 → M.eval x = ((euclidNormR x : ℂ) ^ n)⁻¹ * Φ x := by
    intro x hx
    rw [heval x, unitRadialNormal_def,
      hΦ_hom (euclidNormR x)⁻¹ (inv_pos.mpr (euclidNormR_pos hx)) x, Complex.ofReal_inv, inv_pow]
  have hΦ_euler : ∀ x : Vec3R, realToComplexVec x ⬝ᵥ grad3DC Φ x = (n : ℂ) * Φ x := fun x ↦
    dot_grad3DC_eq_of_scaling (hΦ_cd.differentiable (by simp) x) (hasDerivAt_ofReal_pow n)
      (fun c hc ↦ hΦ_hom c hc x)
  have hΦ_grad_hom : ∀ c : ℝ, 0 < c → ∀ x : Vec3R,
      (c : ℂ) • grad3DC Φ (c • x) = (c : ℂ) ^ n • grad3DC Φ x := by
    intro c hc x
    let L : Vec3R →L[ℝ] Vec3R := c • ContinuousLinearMap.id ℝ Vec3R
    have hcomp := (hΦ_cd.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    have hfun : Φ ∘ L = fun y ↦ (c : ℂ) ^ n • Φ y := funext fun y ↦ hΦ_hom c hc y
    ext i
    have h1 := congrArg (fun f : Vec3R →L[ℝ] ℂ ↦ f (stdBasisR i)) hcomp.fderiv
    have h2 := partialDerivC_smul_complex ((c : ℂ) ^ n) (hΦ_cd.differentiable (by simp) x) i
    rw [hfun] at h1
    rw [partialDerivC_def] at h2
    rw [h2] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, grad3DC_apply, ContinuousLinearMap.comp_apply,
      L, FunLike.coe_smul, ContinuousLinearMap.id_apply, map_smul,
      Complex.real_smul, partialDerivC_def] using h1.symm
  have hcd_eval : ContDiffOn ℝ 2 M.eval {x : Vec3R | x ≠ 0} := by
    intro x hx
    have hcomp : ContDiffAt ℝ 2 (fun y ↦ Φ (unitRadialNormal y)) x :=
      hΦ_cd.contDiffAt.comp x ((contDiffAt_unitRadialNormal hx).of_le le_top)
    have hcomp' : ContDiffAt ℝ 2 M.eval x := by simpa only [← funext heval] using hcomp
    exact hcomp'.contDiffWithinAt
  have heval_hom : ∀ c : ℝ, 0 < c → ∀ x : Vec3R, M.eval (c • x) = M.eval x := by
    intro c hc x; rw [heval, heval, unitRadialNormal_smul_pos hc x]
  have hgrad_eval : ∀ x : Vec3R, x ≠ 0 →
      grad3DC M.eval x =
        (-(n : ℂ) * ((euclidNormR x : ℂ) ^ n)⁻¹ * ((normSqR x : ℂ))⁻¹ * Φ x) •
            realToComplexVec x +
          ((euclidNormR x : ℂ) ^ n)⁻¹ • grad3DC Φ x := by
    intro x hx
    have hev : M.eval =ᶠ[𝓝 x] fun y ↦ ((euclidNormR y : ℂ) ^ n)⁻¹ * Φ y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hΦ_eval_eq y hy
    have hinv_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ n)⁻¹) x :=
      (((contDiffAt_euclidNormR_ofReal hx).pow n).inv
        (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'))).differentiableAt
        (by simp)
    ext i
    rw [grad3DC_apply, partialDerivC_congr_nhds hev i,
      partialDerivC_smul_field hinv_diff (hΦ_cd.differentiable (by simp) x) i,
      partialDerivC_inv_euclidNormR_pow n hx i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply, grad3DC_apply]
    ring
  refine ⟨hdeg, hord, hcd_eval, fun c hc x ↦ ⟨heval_hom c hc x, hsurf_hom c hc x⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hr : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
    have hdiff : DifferentiableAt ℝ M.eval x :=
      (hcd_eval.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)
    rw [surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero hdiff (fun c hc ↦ heval_hom c hc x),
      hgrad_eval x hx, hsurf_ne x hx]
    have hgh : ((euclidNormR x : ℂ)⁻¹) • grad3DC Φ (unitRadialNormal x) =
        ((euclidNormR x : ℂ) ^ n)⁻¹ • grad3DC Φ x := by
      simpa only [← unitRadialNormal_def, Complex.ofReal_inv, inv_pow] using
        hΦ_grad_hom (euclidNormR x)⁻¹ (inv_pos.mpr (euclidNormR_pos hx)) x
    have hgrad_unit : grad3DC Φ (unitRadialNormal x) =
        (euclidNormR x : ℂ) • (((euclidNormR x : ℂ) ^ n)⁻¹ • grad3DC Φ x) := by
      rw [← hgh, smul_smul, mul_inv_cancel₀ hr, one_smul]
    have hsq : (normSqR x : ℂ) = (euclidNormR x : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, euclidNormR_sq]
    rw [hgrad_unit, ← heval x, hΦ_eval_eq x hx]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply,
      unitRadialNormal_def, Complex.ofReal_mul, Complex.ofReal_inv, hsq]
    field_simp [hr]; ring
  · intro x hx
    let ψ : Vec3R → ℂ := fun y ↦
      -(n : ℂ) * ((euclidNormR y : ℂ) ^ n)⁻¹ * ((normSqR y : ℂ))⁻¹ * Φ y
    have hgrad_ev : grad3DC M.eval =ᶠ[𝓝 x]
        fun y ↦ ψ y • realToComplexVec y + ((euclidNormR y : ℂ) ^ n)⁻¹ • grad3DC Φ y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hgrad_eval y hy
    have hinv_rn_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ n)⁻¹) x :=
      (((contDiffAt_euclidNormR_ofReal hx).pow n).inv
        (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'))).differentiableAt
        (by simp)
    have hψ_diff : DifferentiableAt ℝ ψ x :=
      (((hinv_rn_diff.const_mul (-(n : ℂ))).mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_normSqR).contDiffAt.inv
          (Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne')).differentiableAt (by simp))).mul
        (hΦ_cd.differentiable (by simp) x))
    have hreal_diff := differentiableAt_realToComplexVec x
    have hgΦ_diff := differentiableAt_grad3DC (hΦ_cd.contDiffAt (x := x))
    have hψ_euler : realToComplexVec x ⬝ᵥ grad3DC ψ x = (-2 : ℂ) * ψ x := by
      refine dot_grad3DC_eq_of_scaling hψ_diff hasDerivAt_inv_ofReal_sq fun c hc ↦ ?_
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      simp only [ψ, euclidNormR_smul_nonneg hc.le, normSqR_smul, hΦ_hom c hc x,
        Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_inv]
      field_simp [hcC]; rfl
    have hgrad_inv_dot : grad3DC (fun y ↦ ((euclidNormR y : ℂ) ^ n)⁻¹) x ⬝ᵥ grad3DC Φ x =
        -(n : ℂ) * (n : ℂ) * ((euclidNormR x : ℂ) ^ n)⁻¹ * ((normSqR x : ℂ))⁻¹ * Φ x := by
      have hvec : grad3DC (fun y ↦ ((euclidNormR y : ℂ) ^ n)⁻¹) x =
          (-(n : ℂ) * ((euclidNormR x : ℂ) ^ n)⁻¹ * ((normSqR x : ℂ))⁻¹) • realToComplexVec x := by
        ext i; simp [grad3DC_apply, partialDerivC_inv_euclidNormR_pow n hx i]
      rw [hvec, smul_dotProduct, hΦ_euler x, smul_eq_mul]; ring
    have h1 : DifferentiableAt ℝ (fun y ↦ ψ y • realToComplexVec y) x := hψ_diff.smul hreal_diff
    have h2 : DifferentiableAt ℝ (fun y ↦ ((euclidNormR y : ℂ) ^ n)⁻¹ • grad3DC Φ y) x :=
      hinv_rn_diff.smul hgΦ_diff
    have hnorm_ne : (normSqR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne'
    rw [laplaceBeltrami_def, div3DC_congr_nhds hgrad_ev, div3DC_add h1 h2,
      div3DC_smul_field hψ_diff hreal_diff, div3DC_realToComplexVec, dotProduct_comm, hψ_euler,
      div3DC_smul_field hinv_rn_diff hgΦ_diff, hgrad_inv_dot, hΦ_harm x hx, mul_zero, add_zero,
      hΦ_eval_eq x hx]
    dsimp only [ψ]; field_simp [hnorm_ne]; ring
  · intro x hx
    have hg0 := congr_fun (hgrad_eval x hx) 0
    have hg1 := congr_fun (hgrad_eval x hx) 1
    simp only [grad3DC_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realToComplexVec_apply] at hg0 hg1
    rw [azimuthalDeriv_def, hg0, hg1, hΦ_eval_eq x hx]
    have haz := hΦ_azim x hx
    rw [azimuthalDeriv_def] at haz
    linear_combination ((euclidNormR x : ℂ) ^ n)⁻¹ * haz
  · obtain ⟨x, hx, hne⟩ := hΦ_nz
    refine ⟨x, hx, ?_⟩
    rw [hΦ_eval_eq x hx]
    exact mul_ne_zero
      (inv_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'))) hne

/-- Concrete sectorial spherical harmonic $Y_n^n(\hat{x}) = (\hat{x}_0 + i \hat{x}_1)^n$ together
with its exact tangential surface gradient
$\mathrm{Grad}\, Y_n^n(\hat{x}) = n (\hat{x}_0 + i \hat{x}_1)^{n-1}
((1, i, 0)^T - (\hat{x}_0 + i \hat{x}_1) \hat{x})$ on $\mathbb{S}^2$. -/
noncomputable def sectorialAngularHarmonic (n : ℕ) : AngularHarmonic where
  degree := n
  order := (n : ℤ)
  eval := fun x ↦
    let u := realToComplexVec (unitRadialNormal x)
    (u 0 + Complex.I * u 1) ^ n
  surfGrad := fun x ↦
    let u := realToComplexVec (unitRadialNormal x)
    let w := u 0 + Complex.I * u 1
    ((n : ℂ) * w ^ (n - 1)) • (![(1 : ℂ), Complex.I, 0] - w • u)

@[simp, grind =]
lemma sectorialAngularHarmonic_degree (n : ℕ) : (sectorialAngularHarmonic n).degree = n := rfl

@[simp, grind =]
lemma sectorialAngularHarmonic_order (n : ℕ) : (sectorialAngularHarmonic n).order = (n : ℤ) := rfl

lemma sectorialAngularHarmonic_eval (n : ℕ) (x : Vec3R) :
    (sectorialAngularHarmonic n).eval x =
      (realToComplexVec (unitRadialNormal x) 0 +
        Complex.I * realToComplexVec (unitRadialNormal x) 1) ^ n := rfl

lemma sectorialAngularHarmonic_surfGrad (n : ℕ) (x : Vec3R) :
    (sectorialAngularHarmonic n).surfGrad x =
      ((n : ℂ) * (realToComplexVec (unitRadialNormal x) 0 +
          Complex.I * realToComplexVec (unitRadialNormal x) 1) ^ (n - 1)) •
        (![(1 : ℂ), Complex.I, 0] -
          (realToComplexVec (unitRadialNormal x) 0 +
            Complex.I * realToComplexVec (unitRadialNormal x) 1) •
          realToComplexVec (unitRadialNormal x)) := rfl

/-- For every degree $n \ge 1$, `sectorialAngularHarmonic n` satisfies the full genuine spherical
harmonic characterization `IsAngularHarmonic`. -/
theorem isAngularHarmonic_sectorial {n : ℕ} (hn : 1 ≤ n) :
    IsAngularHarmonic (sectorialAngularHarmonic n) := by
  let L : Vec3R →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
      Complex.I •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))
  let Φ : Vec3R → ℂ := fun x ↦ (L x) ^ n
  have hL_apply (x : Vec3R) : L x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by
    simp [L, smul_eq_mul]
  have hΦ_cd : ContDiff ℝ 2 Φ := ((L.contDiff).pow n).of_le le_top
  have hΦ_pderiv (k : ℕ) (i : Fin 3) (x : Vec3R) :
      partialDerivC i (fun y ↦ (L y) ^ k) x =
        (k : ℂ) * (L x) ^ (k - 1) * L (stdBasisR i) := by
    have hpow := (L.hasFDerivAt (x := x)).pow k
    rw [partialDerivC_def, hpow.fderiv]
    simp [smul_eq_mul, mul_assoc]
  have hL_e0 : L (stdBasisR 0) = 1 := by simp [hL_apply]
  have hL_e1 : L (stdBasisR 1) = Complex.I := by simp [hL_apply]
  have hL_e2 : L (stdBasisR 2) = 0 := by simp [hL_apply]
  refine isAngularHarmonic_of_solidHarmonic (Φ := Φ) hn (by simp) hΦ_cd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c _ x
    simp only [Φ, hL_apply, sectorialAngularHarmonic_degree, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    rw [← mul_pow]; congr 1; ring
  · intro x _
    have hfn (i : Fin 3) : (fun y ↦ grad3DC Φ y i) =
        fun y ↦ ((n : ℂ) * L (stdBasisR i)) • (L y) ^ (n - 1) := by
      ext y; rw [grad3DC_apply, hΦ_pderiv n i y, smul_eq_mul]; ring
    rw [div3DC_def, Fin.sum_univ_three]
    simp_rw [hfn]
    have hd : DifferentiableAt ℝ (fun y ↦ (L y) ^ (n - 1)) x :=
      ((L.hasFDerivAt (x := x)).pow (n - 1)).differentiableAt
    rw [partialDerivC_smul_complex _ hd 0, partialDerivC_smul_complex _ hd 1,
      partialDerivC_smul_complex _ hd 2, hΦ_pderiv (n - 1) 0 x, hΦ_pderiv (n - 1) 1 x,
      hΦ_pderiv (n - 1) 2 x, hL_e0, hL_e1, hL_e2]
    linear_combination
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (L x) ^ (n - 1 - 1) * Complex.I_sq
  · intro x _
    rw [azimuthalDeriv_def, hΦ_pderiv n 1 x, hΦ_pderiv n 0 x, hL_e1, hL_e0,
      sectorialAngularHarmonic_order]
    rcases n with _ | k
    · omega
    · simp only [Nat.add_sub_cancel, Φ, pow_succ, hL_apply]
      push_cast
      linear_combination -(k + 1 : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ k * (x 1 : ℂ) *
        Complex.I_sq
  · exact ⟨stdBasisR 0, fun h0 ↦ by have := congr_fun h0 0; simp at this, by simp [Φ, hL_apply]⟩
  · intro x; simp [sectorialAngularHarmonic_eval, Φ, hL_apply]
  · intro x _
    ext i
    rw [sectorialAngularHarmonic_surfGrad, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      grad3DC_apply, hΦ_pderiv n i (unitRadialNormal x)]
    rcases n with _ | k
    · omega
    · simp only [Nat.add_sub_cancel, Φ, hL_apply, smul_eq_mul, realToComplexVec_apply,
        Pi.sub_apply, Pi.smul_apply, pow_succ]
      fin_cases i <;> simp <;> ring
  · intro c hc x; simp [sectorialAngularHarmonic_surfGrad, unitRadialNormal_smul_pos hc x]

/-- Non-vacuity witness for `IsAngularHarmonic` with nontrivial scalar evaluation and surface
gradient. -/
theorem exists_isAngularHarmonic :
    ∃ M : AngularHarmonic, M.eval ≠ 0 ∧ M.surfGrad ≠ 0 ∧ IsAngularHarmonic M := by
  have hunit : unitRadialNormal (stdBasisR 0) = stdBasisR 0 := by
    rw [unitRadialNormal_def, euclidNormR_def, normSqR_eq_sum_sq]; simp
  refine ⟨sectorialAngularHarmonic 1, ?_, ?_, isAngularHarmonic_sectorial le_rfl⟩
  · intro h0
    have hev := congr_fun h0 (stdBasisR 0)
    simp [sectorialAngularHarmonic_eval, hunit] at hev
  · intro h0
    have h1 := congr_fun (congr_fun h0 (stdBasisR 0)) 1
    simp [sectorialAngularHarmonic_surfGrad, hunit, Matrix.vecHead, Matrix.vecTail] at h1

/-- Non-tautology witness for `IsAngularHarmonic`: a degree-$1$ mode with radial (non-tangential)
`surfGrad` fails `IsAngularHarmonic`. -/
theorem exists_not_isAngularHarmonic : ∃ M : AngularHarmonic, ¬ IsAngularHarmonic M := by
  refine ⟨⟨1, 0, fun _ ↦ 1, fun x ↦ realToComplexVec (unitRadialNormal x)⟩, fun hM ↦ ?_⟩
  have hx : stdBasisR 0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
  have hdot := hM.dot_unitRadialNormal_surfGrad hx
  rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
    Complex.ofReal_one] at hdot
  exact one_ne_zero hdot

/-- Sharpness witness: a constant profile with zero `surfGrad` fails `IsAngularHarmonic`. -/
theorem not_isAngularHarmonic_const_one : ¬ IsAngularHarmonic ⟨1, 0, fun _ ↦ 1, fun _ ↦ 0⟩ := by
  intro hM
  have hx : stdBasisR 0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
  have hlap := hM.laplaceBeltrami_eval hx
  have hzero : grad3DC (fun _ : Vec3R ↦ (1 : ℂ)) = 0 := funext (grad3DC_const 1)
  simp [laplaceBeltrami_def, hzero] at hlap
  norm_num at hlap

/-- Sharpness witness: relabeling `degree` on a genuine harmonic fails `IsAngularHarmonic`. -/
theorem not_isAngularHarmonic_wrong_degree :
    ¬ IsAngularHarmonic { sectorialAngularHarmonic 1 with degree := 2 } := fun hM ↦ by
  have hdeg := hM.degree_eq_of_eval_eq (isAngularHarmonic_sectorial (n := 1) le_rfl) (fun _ _ ↦ rfl)
  simp at hdeg

/-- Sharpness witness: relabeling `order` on a genuine harmonic fails `IsAngularHarmonic`. -/
theorem not_isAngularHarmonic_wrong_order :
    ¬ IsAngularHarmonic { sectorialAngularHarmonic 1 with order := 0 } := fun hM ↦ by
  have hord := hM.order_eq_of_eval_eq (isAngularHarmonic_sectorial (n := 1) le_rfl) (fun _ _ ↦ rfl)
  simp at hord

/-- Sharpness witness: decoupling `surfGrad` from `eval` fails `IsAngularHarmonic`. -/
theorem not_isAngularHarmonic_wrong_surfGrad :
    ¬ IsAngularHarmonic { sectorialAngularHarmonic 1 with surfGrad := 0 } := fun hM ↦ by
  have hx : stdBasisR 0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
  have hunit : unitRadialNormal (stdBasisR 0) = stdBasisR 0 := by
    rw [unitRadialNormal_def, euclidNormR_def, normSqR_eq_sum_sq]; simp
  have hsg := congr_fun
    (hM.surfGrad_eq_of_eval_eq (isAngularHarmonic_sectorial (n := 1) le_rfl) (fun _ _ ↦ rfl) hx) 1
  simp [sectorialAngularHarmonic_surfGrad, hunit, Matrix.vecHead, Matrix.vecTail] at hsg
  exact Complex.I_ne_zero hsg.symm

end AngularHarmonics

/-! ### Degree Normalization Factor and Vector Spherical Harmonics -/

section VectorHarmonics

/-- Normalization factor $\sqrt{n(n+1)}$ for spherical harmonics of degree $n$. -/
noncomputable def degreeFactor (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

lemma degreeFactor_def (n : ℕ) : degreeFactor n = Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := rfl

@[simp, grind =] lemma degreeFactor_zero : degreeFactor 0 = 0 := by simp [degreeFactor]

/-- Non-negativity of `degreeFactor n`. -/
theorem degreeFactor_nonneg (n : ℕ) : 0 ≤ degreeFactor n := Real.sqrt_nonneg _

/-- Positivity of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < degreeFactor n :=
  Real.sqrt_pos.mpr (by positivity)

/-- Non-vanishing of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_ne_zero {n : ℕ} (hn : 1 ≤ n) : degreeFactor n ≠ 0 := (degreeFactor_pos hn).ne'

/-- Squaring `degreeFactor n` yields $n(n+1)$. -/
@[simp] theorem sq_degreeFactor (n : ℕ) : degreeFactor n ^ 2 = (n : ℝ) * ((n : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

/-- Complex cast non-vanishing of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_cast_ne_zero {n : ℕ} (hn : 1 ≤ n) : (degreeFactor n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (degreeFactor_ne_zero hn)

/-- Complex squared identity `((degreeFactor n : ℂ)) ^ 2 = n * (n + 1)`. -/
@[simp] theorem sq_degreeFactor_cast (n : ℕ) :
    (degreeFactor n : ℂ) ^ 2 = (n : ℂ) * ((n : ℂ) + 1) := by exact_mod_cast sq_degreeFactor n

/-- Absolute value of `degreeFactor n`. -/
@[simp] theorem abs_degreeFactor (n : ℕ) : |degreeFactor n| = degreeFactor n :=
  abs_of_nonneg (degreeFactor_nonneg n)

/-- Norm of the complex cast of `degreeFactor n`. -/
theorem norm_degreeFactor_cast (n : ℕ) : ‖(degreeFactor n : ℂ)‖ = degreeFactor n :=
  Complex.norm_of_nonneg (degreeFactor_nonneg n)

/-- First vector spherical harmonic
$U_n^m(\hat{x}) = \frac{1}{\sqrt{n(n+1)}} \mathrm{Grad}\, Y_n^m(\hat{x})$. -/
noncomputable def vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  ((degreeFactor M.degree : ℂ))⁻¹ • M.surfGrad x

lemma vectorHarmonicU_def (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicU M x = ((degreeFactor M.degree : ℂ))⁻¹ • M.surfGrad x := rfl

/-- Second vector spherical harmonic $V_n^m(\hat{x}) = \hat{x} \times U_n^m(\hat{x})$. -/
noncomputable def vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x

lemma vectorHarmonicV_def (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicV M x = realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x := rfl

@[simp] lemma vectorHarmonicV_zero (M : AngularHarmonic) : vectorHarmonicV M 0 = 0 := by
  simp [vectorHarmonicV]

/-- Radial spherical harmonic vector $Y_n^m(\hat{x}) \hat{x}$. -/
noncomputable def radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  M.eval x • realToComplexVec (unitRadialNormal x)

lemma radialHarmonicVec_def (M : AngularHarmonic) (x : Vec3R) :
    radialHarmonicVec M x = M.eval x • realToComplexVec (unitRadialNormal x) := rfl

@[simp] lemma radialHarmonicVec_zero (M : AngularHarmonic) : radialHarmonicVec M 0 = 0 := by
  simp [radialHarmonicVec]

/-- Pointwise radial orthogonality $\hat{x} \cdot U_n^m(\hat{x}) = 0$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem dot_unitRadialNormal_vectorHarmonicU {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ vectorHarmonicU M x = 0 := by
  rw [vectorHarmonicU, dotProduct_smul, hM.dot_unitRadialNormal_surfGrad hx, smul_zero]

/-- Pointwise radial orthogonality $\hat{x} \cdot V_n^m(\hat{x}) = 0$. -/
@[simp] theorem dot_unitRadialNormal_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ vectorHarmonicV M x = 0 := by
  rw [vectorHarmonicV, dot_self_cross]

/-- Pointwise bilinear orthogonality $U_n^m(\hat{x}) \cdot V_n^m(\hat{x}) = 0$. -/
@[simp] theorem dot_vectorHarmonicU_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicU M x ⬝ᵥ vectorHarmonicV M x = 0 := by rw [vectorHarmonicV, dot_cross_self]

/-- Cross-product identity $\hat{x} \times U_n^m(\hat{x}) = V_n^m(\hat{x})$. -/
@[simp] theorem cross_unitRadialNormal_vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x = vectorHarmonicV M x := rfl

/-- Cross-product identity $\hat{x} \times V_n^m(\hat{x}) = -U_n^m(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem cross_unitRadialNormal_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicV M x = -vectorHarmonicU M x := by
  have hunit : realToComplexVec (unitRadialNormal x) ⬝ᵥ
      realToComplexVec (unitRadialNormal x) = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
      Complex.ofReal_one]
  exact crossProduct_self_crossProduct_of_unit_of_ortho hunit
    (dot_unitRadialNormal_vectorHarmonicU hM hx)

/-- Cross-product vanishing $\hat{x} \times (Y_n^m(\hat{x}) \hat{x}) = 0$. -/
@[simp] theorem cross_unitRadialNormal_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ radialHarmonicVec M x = 0 := by
  rw [radialHarmonicVec, map_smul, cross_self, smul_zero]

/-- Tangential trace of $U_n^m$: $\hat{x} \times U_n^m(\hat{x}) = V_n^m(\hat{x})$. -/
@[simp] theorem tangentialTrace_vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) :
    tangentialTrace unitRadialNormal (vectorHarmonicU M) x = vectorHarmonicV M x := rfl

/-- Tangential trace of $V_n^m$: $\hat{x} \times V_n^m(\hat{x}) = -U_n^m(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem tangentialTrace_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    tangentialTrace unitRadialNormal (vectorHarmonicV M) x = -vectorHarmonicU M x :=
  cross_unitRadialNormal_vectorHarmonicV hM hx

/-- Tangential trace of the radial harmonic vector vanishes identically. -/
theorem tangentialTrace_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    tangentialTrace unitRadialNormal (radialHarmonicVec M) x = 0 :=
  cross_unitRadialNormal_radialHarmonicVec M x

/-- For any real vector $\nu \in \mathbb{R}^3$ and complex vector $u \in \mathbb{C}^3$, the
Hermitian inner product with the embedded real vector coincides with the complex dot product. -/
theorem hermitianDot_realToComplexVec_left (ν : Vec3R) (u : Vec3C) :
    hermitianDot (realToComplexVec ν) u = realToComplexVec ν ⬝ᵥ u := by
  rw [hermitianDot_def, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Hermitian inner product of a complex vector with an embedded real vector equals the conjugate
of their complex dot product. -/
theorem hermitianDot_realToComplexVec_right (u : Vec3C) (ν : Vec3R) :
    hermitianDot u (realToComplexVec ν) = star (realToComplexVec ν ⬝ᵥ u) := by
  rw [← hermitianDot_conj_symm, hermitianDot_realToComplexVec_left]

/-- Pointwise Hermitian orthogonality $\langle U_n^m(\hat{x}), Y_n^m(\hat{x})\hat{x} \rangle = 0$
on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem hermitianDot_vectorHarmonicU_radialHarmonicVec {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    hermitianDot (vectorHarmonicU M x) (radialHarmonicVec M x) = 0 := by
  rw [radialHarmonicVec, hermitianDot_smul_right, hermitianDot_realToComplexVec_right,
    dot_unitRadialNormal_vectorHarmonicU hM hx, star_zero, mul_zero]

/-- Pointwise Hermitian orthogonality $\langle Y_n^m(\hat{x})\hat{x}, U_n^m(\hat{x}) \rangle = 0$
on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem hermitianDot_radialHarmonicVec_vectorHarmonicU {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    hermitianDot (radialHarmonicVec M x) (vectorHarmonicU M x) = 0 := by
  rw [← hermitianDot_conj_symm, hermitianDot_vectorHarmonicU_radialHarmonicVec hM hx, star_zero]

/-- Hermitian orthogonality $\langle V_n^m(\hat{x}), Y_n^m(\hat{x})\hat{x} \rangle = 0$. -/
@[simp] theorem hermitianDot_vectorHarmonicV_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    hermitianDot (vectorHarmonicV M x) (radialHarmonicVec M x) = 0 := by
  rw [radialHarmonicVec, hermitianDot_smul_right, hermitianDot_realToComplexVec_right,
    dot_unitRadialNormal_vectorHarmonicV, star_zero, mul_zero]

/-- Hermitian orthogonality $\langle Y_n^m(\hat{x})\hat{x}, V_n^m(\hat{x}) \rangle = 0$. -/
@[simp] theorem hermitianDot_radialHarmonicVec_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    hermitianDot (radialHarmonicVec M x) (vectorHarmonicV M x) = 0 := by
  rw [← hermitianDot_conj_symm, hermitianDot_vectorHarmonicV_radialHarmonicVec, star_zero]

/-- Triple-product Hermitian identity
$\langle V_n^m(\hat{x}), P \rangle = -\langle U_n^m(\hat{x}), \hat{x} \times P \rangle$. -/
theorem hermitianDot_vectorHarmonicV_eq_neg_cross (M : AngularHarmonic) (x : Vec3R) (P : Vec3C) :
    hermitianDot (vectorHarmonicV M x) P =
      -hermitianDot (vectorHarmonicU M x) (realToComplexVec (unitRadialNormal x) ⨯₃ P) := by
  rw [vectorHarmonicV, hermitianDot_def, hermitianDot_def]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply,
    Complex.star_def, map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- Complex Lagrange identity: for a real unit vector $\nu \in \mathbb{R}^3$ and a complex vector
$u \in \mathbb{C}^3$ orthogonal to $\nu$, $\|\nu \times u\|_2^2 = \|u\|_2^2$. -/
theorem complexVecNormSq_cross_realToComplexVec_of_unit_of_ortho {ν : Vec3R} {u : Vec3C}
    (hν : normSqR ν = 1) (hortho : realToComplexVec ν ⬝ᵥ u = 0) :
    complexVecNormSq (realToComplexVec ν ⨯₃ u) = complexVecNormSq u := by
  apply Complex.ofReal_injective
  rw [← hermitianDot_self, ← hermitianDot_self]
  have hlag : hermitianDot (realToComplexVec ν ⨯₃ u) (realToComplexVec ν ⨯₃ u) =
      (normSqR ν : ℂ) * hermitianDot u u -
        star (realToComplexVec ν ⬝ᵥ u) * (realToComplexVec ν ⬝ᵥ u) := by
    rw [hermitianDot_def, hermitianDot_def, normSqR_eq_sum_sq, dotProduct]
    simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply,
      Complex.star_def, map_add, map_sub, map_mul, Complex.conj_ofReal,
      Complex.ofReal_add, Complex.ofReal_pow]
    ring
  rw [hlag, hν, hortho, Complex.ofReal_one, one_mul, star_zero, mul_zero, sub_zero]

/-- Pointwise norm equality $\|V_n^m(\hat{x})\|_2^2 = \|U_n^m(\hat{x})\|_2^2$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem complexVecNormSq_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    complexVecNormSq (vectorHarmonicV M x) = complexVecNormSq (vectorHarmonicU M x) := by
  rw [vectorHarmonicV]
  exact complexVecNormSq_cross_realToComplexVec_of_unit_of_ortho
    (normSqR_unitRadialNormal hx) (dot_unitRadialNormal_vectorHarmonicU hM hx)

/-- Pointwise norm equality $\|Y_n^m(\hat{x}) \hat{x}\|_2^2 = |Y_n^m(\hat{x})|^2$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem complexVecNormSq_radialHarmonicVec (M : AngularHarmonic) {x : Vec3R} (hx : x ≠ 0) :
    complexVecNormSq (radialHarmonicVec M x) = ‖M.eval x‖ ^ 2 := by
  have hunit : complexVecNormSq (realToComplexVec (unitRadialNormal x)) = 1 := by
    apply Complex.ofReal_injective
    rw [← hermitianDot_self, hermitianDot_realToComplexVec_left, realToComplexVec_dotProduct,
      ← normSqR_def, normSqR_unitRadialNormal hx, Complex.ofReal_one]
  rw [radialHarmonicVec, complexVecNormSq_smul, hunit, mul_one]

/-- Positive radial scaling invariance $U_n^m(c x) = U_n^m(x)$ for $c > 0$. -/
theorem vectorHarmonicU_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    vectorHarmonicU M (c • x) = vectorHarmonicU M x := by
  rw [vectorHarmonicU, hM.surfGrad_smul_pos hc x, vectorHarmonicU]

/-- Positive radial scaling invariance $V_n^m(c x) = V_n^m(x)$ for $c > 0$. -/
theorem vectorHarmonicV_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    vectorHarmonicV M (c • x) = vectorHarmonicV M x := by
  rw [vectorHarmonicV, unitRadialNormal_smul_pos hc x, vectorHarmonicU_smul_pos hM hc x,
    vectorHarmonicV]

/-- Positive radial scaling invariance $(Y_n^m \hat{x})(c x) = (Y_n^m \hat{x})(x)$ for $c > 0$. -/
theorem radialHarmonicVec_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    radialHarmonicVec M (c • x) = radialHarmonicVec M x := by
  rw [radialHarmonicVec, hM.eval_smul_pos hc x, unitRadialNormal_smul_pos hc x, radialHarmonicVec]

/-- On $\mathbb{R}^3 \setminus \{0\}$, $U_n^m$ of a genuine spherical harmonic mode equals the
normalized spherical surface gradient $\delta_n^{-1} \mathrm{Grad}_{\mathbb{S}^2} Y_n^m$. -/
theorem vectorHarmonicU_eq_inv_degreeFactor_smul_surfaceGrad {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    vectorHarmonicU M x = ((degreeFactor M.degree : ℂ))⁻¹ • surfaceGrad M.eval x := by
  rw [vectorHarmonicU_def, hM.surfGrad_eq_surfaceGrad hx]

/-- Surface divergence of the first vector spherical harmonic:
$\mathrm{Div}_{\mathbb{S}^2} U_n^m(\hat{x}) = -\sqrt{n(n+1)}\, Y_n^m(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem surfaceDiv_vectorHarmonicU {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    surfaceDiv (vectorHarmonicU M) x = -(degreeFactor M.degree : ℂ) * M.eval x := by
  have hev : vectorHarmonicU M =ᶠ[𝓝 x]
      fun y ↦ ((degreeFactor M.degree : ℂ))⁻¹ • surfaceGrad M.eval y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact vectorHarmonicU_eq_inv_degreeFactor_smul_surfaceGrad hM hy
  have hsg_ev : surfaceGrad M.eval =ᶠ[𝓝 x]
      fun y ↦ (euclidNormR y : ℂ) • grad3DC M.eval y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact surfaceGrad_eq_euclidNormR_smul_grad3DC_of_homog_zero
      ((hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by simp))
      (fun c hc ↦ hM.eval_smul_pos hc y)
  have hsg_diff : DifferentiableAt ℝ (surfaceGrad M.eval) x :=
    ((((contDiffAt_euclidNormR_ofReal hx).differentiableAt (by simp)).smul
      (differentiableAt_grad3DC (hM.contDiffOn_eval.contDiffAt
        (isOpen_ne.mem_nhds hx)))) : DifferentiableAt ℝ
      (fun y ↦ (euclidNormR y : ℂ) • grad3DC M.eval y) x).congr_of_eventuallyEq hsg_ev
  have hd_ne : (degreeFactor M.degree : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hM.one_le_degree
  rw [surfaceDiv_congr_nhds hev, surfaceDiv_smul _ hsg_diff,
    surfaceDiv_surfaceGrad_eq_laplaceBeltrami hx hM.contDiffOn_eval
      (fun c hc y ↦ hM.eval_smul_pos hc y),
    hM.laplaceBeltrami_eval hx, ← sq_degreeFactor_cast M.degree]
  field_simp [hd_ne]

private lemma vectorHarmonicV_eventuallyEq {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    vectorHarmonicV M =ᶠ[𝓝 x]
      fun y ↦ ((degreeFactor M.degree : ℂ))⁻¹ • (realToComplexVec y ⨯₃ grad3DC M.eval y) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hr : (euclidNormR y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne'
  rw [vectorHarmonicV_def, vectorHarmonicU_def, hM.surfGrad_eq_euclidNormR_smul_grad3DC hy,
    unitRadialNormal_def, realToComplexVec_smul, Complex.ofReal_inv,
    map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hr, mul_one]

private lemma differentiableAt_cross_grad3DC {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y ↦ realToComplexVec y ⨯₃ grad3DC f y) x := by
  have hp (j : Fin 3) : DifferentiableAt ℝ (partialDerivC j f) x :=
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR j)).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hc (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    (contDiff_coordC j).differentiable (by simp) x
  refine differentiableAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp only [cross_apply, realToComplexVec_apply, grad3DC_apply]
  · exact ((hc 1).mul (hp 2)).sub ((hc 2).mul (hp 1))
  · exact ((hc 2).mul (hp 0)).sub ((hc 0).mul (hp 2))
  · exact ((hc 0).mul (hp 1)).sub ((hc 1).mul (hp 0))

/-- Three-dimensional divergence-freeness of the second vector spherical harmonic:
$\nabla \cdot V_n^m = 0$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem div3DC_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    div3DC (vectorHarmonicV M) x = 0 := by
  have hcd_e : ContDiffAt ℝ 2 M.eval x := hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx)
  have hp (j : Fin 3) : DifferentiableAt ℝ (partialDerivC j M.eval) x :=
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR j)).differentiableAt.comp x
      ((hcd_e.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hc (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    (contDiff_coordC j).differentiable (by simp) x
  have hm (i j : Fin 3) :
      DifferentiableAt ℝ (fun y : Vec3R ↦ (y i : ℂ) * partialDerivC j M.eval y) x :=
    (hc i).mul (hp j)
  rw [div3DC_congr_nhds (vectorHarmonicV_eventuallyEq hM hx),
    div3DC_smul _ (differentiableAt_cross_grad3DC hcd_e)]
  suffices hdivA : div3DC (fun y ↦ realToComplexVec y ⨯₃ grad3DC M.eval y) x = 0 by
    rw [hdivA, mul_zero]
  rw [div3DC_def, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply, grad3DC_apply]
  rw [partialDerivC_sub (hm 1 2) (hm 2 1), partialDerivC_sub (hm 2 0) (hm 0 2),
    partialDerivC_sub (hm 0 1) (hm 1 0),
    partialDerivC_smul_field (hc 1) (hp 2), partialDerivC_smul_field (hc 2) (hp 1),
    partialDerivC_smul_field (hc 2) (hp 0), partialDerivC_smul_field (hc 0) (hp 2),
    partialDerivC_smul_field (hc 0) (hp 1), partialDerivC_smul_field (hc 1) (hp 0)]
  simp only [partialDerivC_coordC, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add]
  rw [partialDerivC_comm hcd_e 0 2, partialDerivC_comm hcd_e 0 1, partialDerivC_comm hcd_e 1 2]
  ring

/-- Surface divergence-freeness of the second vector spherical harmonic:
$\mathrm{Div}_{\mathbb{S}^2} V_n^m(\hat{x}) = 0$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem surfaceDiv_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) : surfaceDiv (vectorHarmonicV M) x = 0 := by
  rw [surfaceDiv_def, div3DC_vectorHarmonicV hM hx, mul_zero]

/-- Differentiability of $U_n^m$ at any $x \ne 0$ for a genuine spherical harmonic mode. -/
theorem differentiableAt_vectorHarmonicU {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) : DifferentiableAt ℝ (vectorHarmonicU M) x := by
  have hU_ev : vectorHarmonicU M =ᶠ[𝓝 x]
      ((degreeFactor M.degree : ℂ))⁻¹ • fun y ↦ (euclidNormR y : ℂ) • grad3DC M.eval y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [vectorHarmonicU_def, hM.surfGrad_eq_euclidNormR_smul_grad3DC hy]; rfl
  have h1 : DifferentiableAt ℝ (fun y ↦ (euclidNormR y : ℂ) • grad3DC M.eval y) x :=
    ((contDiffAt_euclidNormR_ofReal hx).differentiableAt (by simp)).smul
      (differentiableAt_grad3DC (hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx)))
  exact (h1.const_smul _).congr_of_eventuallyEq hU_ev

/-- Differentiability of $V_n^m$ at any $x \ne 0$ for a genuine spherical harmonic mode. -/
theorem differentiableAt_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) : DifferentiableAt ℝ (vectorHarmonicV M) x := by
  have hA := differentiableAt_cross_grad3DC (hM.contDiffOn_eval.contDiffAt (isOpen_ne.mem_nhds hx))
  have hV_ev : vectorHarmonicV M =ᶠ[𝓝 x]
      ((degreeFactor M.degree : ℂ))⁻¹ • fun y ↦ realToComplexVec y ⨯₃ grad3DC M.eval y :=
    vectorHarmonicV_eventuallyEq hM hx
  exact (hA.const_smul _).congr_of_eventuallyEq hV_ev

/-- Surface divergence of a single-mode tangential vector field $g_1 U_n^m + g_2 V_n^m$:
$\mathrm{Div}_{\mathbb{S}^2}(g_1 U_n^m + g_2 V_n^m) = -\sqrt{n(n+1)}\, g_1\, Y_n^m$ on
$\mathbb{R}^3 \setminus \{0\}$. Only the $U_n^m$ component contributes to $\mathrm{Div}$,
explaining the asymmetric weights $\sqrt{n(n+1)}$ vs $1/\sqrt{n(n+1)}$ in
$H^{-1/2}(\mathrm{Div})$. -/
theorem surfaceDiv_vectorHarmonic_combo {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    (g₁ g₂ : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    surfaceDiv (fun y ↦ g₁ • vectorHarmonicU M y + g₂ • vectorHarmonicV M y) x =
      (-(degreeFactor M.degree : ℂ) * g₁) * M.eval x := by
  have hU_diff := differentiableAt_vectorHarmonicU hM hx
  have hV_diff := differentiableAt_vectorHarmonicV hM hx
  have hU1 : DifferentiableAt ℝ (fun y ↦ g₁ • vectorHarmonicU M y) x := hU_diff.const_smul g₁
  have hV1 : DifferentiableAt ℝ (fun y ↦ g₂ • vectorHarmonicV M y) x := hV_diff.const_smul g₂
  rw [surfaceDiv_add hU1 hV1, surfaceDiv_smul g₁ hU_diff, surfaceDiv_smul g₂ hV_diff,
    surfaceDiv_vectorHarmonicU hM hx, surfaceDiv_vectorHarmonicV hM hx]
  ring

end VectorHarmonics

/-! ### Azimuthal Index Range and Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ Spectral Norm -/

section HMinusHalfDivNorm

/-- Azimuthal order range $\{-n, -n + 1, \dots, n\} \subset \mathbb{Z}$ for degree $n$. -/
def azimuthalRange (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

lemma azimuthalRange_def (n : ℕ) : azimuthalRange n = Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership characterization: $m \in \{-n, \dots, n\}$ if and only if $|m| \le n$. -/
@[simp, grind =]
theorem order_mem_azimuthalRange {n : ℕ} {m : ℤ} : m ∈ azimuthalRange n ↔ m.natAbs ≤ n := by
  rw [azimuthalRange, Finset.mem_Icc]; omega

/-- Cardinality of the azimuthal index range: $|\{-n, \dots, n\}| = 2n + 1$. -/
@[simp]
theorem card_azimuthalRange (n : ℕ) : (azimuthalRange n).card = 2 * n + 1 := by
  rw [azimuthalRange, Int.card_Icc]; omega

/-- Single-mode contribution $\sqrt{n(n+1)} |g_1|^2 + \frac{1}{\sqrt{n(n+1)}} |g_2|^2$ to the
Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm. -/
noncomputable def hMinusHalfDivModeNormSq (n : ℕ) (g₁ g₂ : ℂ) : ℝ :=
  degreeFactor n * ‖g₁‖ ^ 2 + (degreeFactor n)⁻¹ * ‖g₂‖ ^ 2

lemma hMinusHalfDivModeNormSq_def (n : ℕ) (g₁ g₂ : ℂ) :
    hMinusHalfDivModeNormSq n g₁ g₂ =
      degreeFactor n * ‖g₁‖ ^ 2 + (degreeFactor n)⁻¹ * ‖g₂‖ ^ 2 := rfl

@[simp]
lemma hMinusHalfDivModeNormSq_zero (n : ℕ) : hMinusHalfDivModeNormSq n 0 0 = 0 := by
  simp [hMinusHalfDivModeNormSq]

/-- Non-negativity of `hMinusHalfDivModeNormSq`. -/
theorem hMinusHalfDivModeNormSq_nonneg (n : ℕ) (g₁ g₂ : ℂ) :
    0 ≤ hMinusHalfDivModeNormSq n g₁ g₂ := by
  rw [hMinusHalfDivModeNormSq]; have hd : 0 ≤ degreeFactor n := degreeFactor_nonneg n; positivity

/-- Finite-mode $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm over a finite index set $S$. -/
noncomputable def hMinusHalfDivFinsetNormSq {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivFinsetNormSq_def {ι : Type*} (S : Finset ι) (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivFinsetNormSq S deg g₁ g₂ =
      ∑ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

@[simp]
lemma hMinusHalfDivFinsetNormSq_empty {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivFinsetNormSq (∅ : Finset ι) deg g₁ g₂ = 0 := by simp [hMinusHalfDivFinsetNormSq]

/-- Non-negativity of `hMinusHalfDivFinsetNormSq`. -/
theorem hMinusHalfDivFinsetNormSq_nonneg {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) : 0 ≤ hMinusHalfDivFinsetNormSq S deg g₁ g₂ :=
  Finset.sum_nonneg fun i _ ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i)

/-- Full-series Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm over $\iota$. -/
noncomputable def hMinusHalfDivNormSq {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑' i : ι, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivNormSq_def {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivNormSq deg g₁ g₂ = ∑' i : ι, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

/-- Non-negativity of `hMinusHalfDivNormSq`. -/
theorem hMinusHalfDivNormSq_nonneg {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    0 ≤ hMinusHalfDivNormSq deg g₁ g₂ :=
  tsum_nonneg fun i ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i)

/-- Mode-wise multiplier bound for `hMinusHalfDivFinsetNormSq`. -/
theorem hMinusHalfDivFinsetNormSq_le_of_mode_le {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hmode : ∀ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    hMinusHalfDivFinsetNormSq S deg g₁ g₂ ≤ M ^ 2 * hMinusHalfDivFinsetNormSq S deg f₁ f₂ := by
  rw [hMinusHalfDivFinsetNormSq, hMinusHalfDivFinsetNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum hmode

/-- Summability transfer for `hMinusHalfDivModeNormSq` under a uniform mode-wise bound. -/
theorem summable_hMinusHalfDivModeNormSq_of_mode_le {ι : Type*} (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hsum : Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i))
    (hmode : ∀ i, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) :=
  Summable.of_nonneg_of_le (fun i ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i))
    hmode (hsum.mul_left (M ^ 2))

/-- Mode-wise multiplier bound for the full-series Parseval norm `hMinusHalfDivNormSq`. -/
theorem hMinusHalfDivNormSq_le_of_mode_le {ι : Type*} (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hsum : Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i))
    (hmode : ∀ i, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    hMinusHalfDivNormSq deg g₁ g₂ ≤ M ^ 2 * hMinusHalfDivNormSq deg f₁ f₂ := by
  rw [hMinusHalfDivNormSq, hMinusHalfDivNormSq, ← tsum_mul_left]
  exact (summable_hMinusHalfDivModeNormSq_of_mode_le deg f₁ f₂ g₁ g₂ M hsum hmode).tsum_le_tsum
    hmode (hsum.mul_left (M ^ 2))

/-- Shifted Laplace--Beltrami Sobolev weight $\sqrt{1 + n(n+1)}$ corresponding to
$(I - \Delta_{\mathbb{S}^2})^{1/2}$ on degree-$n$ spherical harmonics. -/
noncomputable def sobolevDegreeWeight (n : ℕ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) * ((n : ℝ) + 1))

lemma sobolevDegreeWeight_def (n : ℕ) :
    sobolevDegreeWeight n = Real.sqrt (1 + (n : ℝ) * ((n : ℝ) + 1)) := rfl

/-- Positivity of `sobolevDegreeWeight n` for all $n \in \mathbb{N}$. -/
theorem sobolevDegreeWeight_pos (n : ℕ) : 0 < sobolevDegreeWeight n :=
  Real.sqrt_pos.mpr (by positivity)

/-- Squaring `sobolevDegreeWeight n` yields $1 + n(n+1)$. -/
@[simp]
theorem sq_sobolevDegreeWeight (n : ℕ) :
    sobolevDegreeWeight n ^ 2 = 1 + (n : ℝ) * ((n : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

/-- Single-mode $H^{-1/2}(\mathrm{Div}; \mathbb{S}^2)$ Sobolev graph squared norm
$\|g\|_{H^{-1/2}}^2 + \|\mathrm{Div}_{\mathbb{S}^2} g\|_{H^{-1/2}}^2$ for
$g = g_1 U_n^m + g_2 V_n^m$, where $\mathrm{Div}_{\mathbb{S}^2} g = -\sqrt{n(n+1)}\, g_1\, Y_n^m$
by `surfaceDiv_vectorHarmonic_combo`. -/
noncomputable def hMinusHalfDivGraphModeNormSq (n : ℕ) (g₁ g₂ : ℂ) : ℝ :=
  (sobolevDegreeWeight n)⁻¹ * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) +
    (sobolevDegreeWeight n)⁻¹ * ‖-(degreeFactor n : ℂ) * g₁‖ ^ 2

lemma hMinusHalfDivGraphModeNormSq_def (n : ℕ) (g₁ g₂ : ℂ) :
    hMinusHalfDivGraphModeNormSq n g₁ g₂ =
      (sobolevDegreeWeight n)⁻¹ * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) +
        (sobolevDegreeWeight n)⁻¹ * ‖-(degreeFactor n : ℂ) * g₁‖ ^ 2 := rfl

/-- Non-negativity of `hMinusHalfDivGraphModeNormSq`. -/
theorem hMinusHalfDivGraphModeNormSq_nonneg (n : ℕ) (g₁ g₂ : ℂ) :
    0 ≤ hMinusHalfDivGraphModeNormSq n g₁ g₂ := by
  rw [hMinusHalfDivGraphModeNormSq_def]; have hw := sobolevDegreeWeight_pos n; positivity

/-- Closed form of `hMinusHalfDivGraphModeNormSq`:
$\sqrt{1 + n(n+1)}\,|g_1|^2 + (1 + n(n+1))^{-1/2}\,|g_2|^2$. -/
theorem hMinusHalfDivGraphModeNormSq_eq (n : ℕ) (g₁ g₂ : ℂ) :
    hMinusHalfDivGraphModeNormSq n g₁ g₂ =
      sobolevDegreeWeight n * ‖g₁‖ ^ 2 + (sobolevDegreeWeight n)⁻¹ * ‖g₂‖ ^ 2 := by
  have hw_ne : sobolevDegreeWeight n ≠ 0 := (sobolevDegreeWeight_pos n).ne'
  rw [hMinusHalfDivGraphModeNormSq_def, norm_mul, norm_neg, norm_degreeFactor_cast, mul_pow,
    sq_degreeFactor]
  field_simp [hw_ne]
  rw [sq_sobolevDegreeWeight]
  ring

/-- Sharp two-sided equivalence between `hMinusHalfDivModeNormSq` and the Sobolev
$H^{-1/2}(\mathrm{Div}; \mathbb{S}^2)$ graph squared norm for every degree $n \ge 1$. -/
theorem hMinusHalfDivGraphModeNormSq_bounds {n : ℕ} (hn : 1 ≤ n) (g₁ g₂ : ℂ) :
    Real.sqrt (2 / 3) * hMinusHalfDivModeNormSq n g₁ g₂ ≤
        hMinusHalfDivGraphModeNormSq n g₁ g₂ ∧
      hMinusHalfDivGraphModeNormSq n g₁ g₂ ≤
        Real.sqrt (3 / 2) * hMinusHalfDivModeNormSq n g₁ g₂ := by
  have hnn : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hd_pos : 0 < degreeFactor n := degreeFactor_pos hn
  have hw_pos : 0 < sobolevDegreeWeight n := sobolevDegreeWeight_pos n
  have hle_w : degreeFactor n ≤ sobolevDegreeWeight n :=
    Real.sqrt_le_sqrt (by linarith)
  have hw_le : sobolevDegreeWeight n ≤ Real.sqrt (3 / 2) * degreeFactor n := by
    rw [sobolevDegreeWeight_def, degreeFactor_def, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv_le : (sobolevDegreeWeight n)⁻¹ ≤ (degreeFactor n)⁻¹ := inv_anti₀ hd_pos hle_w
  have hge_inv : Real.sqrt (2 / 3) * (degreeFactor n)⁻¹ ≤ (sobolevDegreeWeight n)⁻¹ := by
    have hmul : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]; norm_num
    have hstep : Real.sqrt (2 / 3) * sobolevDegreeWeight n ≤ degreeFactor n := by
      calc Real.sqrt (2 / 3) * sobolevDegreeWeight n
        _ ≤ Real.sqrt (2 / 3) * (Real.sqrt (3 / 2) * degreeFactor n) :=
            mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg _)
        _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * degreeFactor n := by ring
        _ = degreeFactor n := by rw [hmul, one_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hd_pos, ← div_eq_inv_mul, le_div_iff₀ hw_pos]
    exact hstep
  have hsqrt23_le1 : Real.sqrt (2 / 3) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1_le_sqrt32 : 1 ≤ Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hMinusHalfDivGraphModeNormSq_eq, hMinusHalfDivModeNormSq_def]
  constructor
  · rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hd_pos.le hsqrt23_le1).trans hle_w)
        (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hge_inv (sq_nonneg _))
  · rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hw_le (sq_nonneg _))
      (mul_le_mul_of_nonneg_right
        (hinv_le.trans (le_mul_of_one_le_left (inv_nonneg.mpr hd_pos.le) h1_le_sqrt32))
        (sq_nonneg _))

/-- Finite-mode $H^{-1/2}(\mathrm{Div}; \mathbb{S}^2)$ Sobolev graph squared norm. -/
noncomputable def hMinusHalfDivGraphFinsetNormSq {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑ i ∈ S, hMinusHalfDivGraphModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivGraphFinsetNormSq_def {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivGraphFinsetNormSq S deg g₁ g₂ =
      ∑ i ∈ S, hMinusHalfDivGraphModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

/-- Full-series $H^{-1/2}(\mathrm{Div}; \mathbb{S}^2)$ Sobolev graph squared norm. -/
noncomputable def hMinusHalfDivGraphNormSq {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑' i : ι, hMinusHalfDivGraphModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivGraphNormSq_def {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivGraphNormSq deg g₁ g₂ =
      ∑' i : ι, hMinusHalfDivGraphModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

/-- Two-sided norm equivalence on finite mode sets $S$ with degree $\ge 1$. -/
theorem hMinusHalfDivGraphFinsetNormSq_bounds {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) (hdeg : ∀ i ∈ S, 1 ≤ deg i) :
    Real.sqrt (2 / 3) * hMinusHalfDivFinsetNormSq S deg g₁ g₂ ≤
        hMinusHalfDivGraphFinsetNormSq S deg g₁ g₂ ∧
      hMinusHalfDivGraphFinsetNormSq S deg g₁ g₂ ≤
        Real.sqrt (3 / 2) * hMinusHalfDivFinsetNormSq S deg g₁ g₂ := by
  rw [hMinusHalfDivGraphFinsetNormSq_def, hMinusHalfDivFinsetNormSq_def, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi ↦ (hMinusHalfDivGraphModeNormSq_bounds (hdeg i hi) _ _).1,
    Finset.sum_le_sum fun i hi ↦ (hMinusHalfDivGraphModeNormSq_bounds (hdeg i hi) _ _).2⟩

/-- Summability equivalence between `hMinusHalfDivGraphModeNormSq` and `hMinusHalfDivModeNormSq`
for degrees $\ge 1$. -/
theorem summable_hMinusHalfDivGraphModeNormSq_iff {ι : Type*} (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) (hdeg : ∀ i, 1 ≤ deg i) :
    (Summable fun i ↦ hMinusHalfDivGraphModeNormSq (deg i) (g₁ i) (g₂ i)) ↔
      Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) := by
  constructor
  · intro hsum
    have hinv_pos : (0 : ℝ) < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by positivity)
    refine Summable.of_nonneg_of_le (fun i ↦ hMinusHalfDivModeNormSq_nonneg _ _ _) (fun i ↦ ?_)
      (hsum.mul_left (Real.sqrt (2 / 3))⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀' hinv_pos]
    exact (hMinusHalfDivGraphModeNormSq_bounds (hdeg i) (g₁ i) (g₂ i)).1
  · intro hsum
    exact Summable.of_nonneg_of_le (fun i ↦ hMinusHalfDivGraphModeNormSq_nonneg _ _ _)
      (fun i ↦ (hMinusHalfDivGraphModeNormSq_bounds (hdeg i) (g₁ i) (g₂ i)).2)
      (hsum.mul_left (Real.sqrt (3 / 2)))

/-- Full-series two-sided norm equivalence between `hMinusHalfDivNormSq` and the Sobolev
$H^{-1/2}(\mathrm{Div}; \mathbb{S}^2)$ graph squared norm `hMinusHalfDivGraphNormSq`. -/
theorem hMinusHalfDivGraphNormSq_bounds {ι : Type*} (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) (hdeg : ∀ i, 1 ≤ deg i)
    (hsum : Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i)) :
    Real.sqrt (2 / 3) * hMinusHalfDivNormSq deg g₁ g₂ ≤
        hMinusHalfDivGraphNormSq deg g₁ g₂ ∧
      hMinusHalfDivGraphNormSq deg g₁ g₂ ≤
        Real.sqrt (3 / 2) * hMinusHalfDivNormSq deg g₁ g₂ := by
  have hsumG := (summable_hMinusHalfDivGraphModeNormSq_iff deg g₁ g₂ hdeg).mpr hsum
  rw [hMinusHalfDivGraphNormSq_def, hMinusHalfDivNormSq_def, ← tsum_mul_left, ← tsum_mul_left]
  exact ⟨(hsum.mul_left _).tsum_le_tsum
      (fun i ↦ (hMinusHalfDivGraphModeNormSq_bounds (hdeg i) (g₁ i) (g₂ i)).1) hsumG,
    hsumG.tsum_le_tsum
      (fun i ↦ (hMinusHalfDivGraphModeNormSq_bounds (hdeg i) (g₁ i) (g₂ i)).2)
      (hsum.mul_left _)⟩

end HMinusHalfDivNorm

end Electromagnetism
