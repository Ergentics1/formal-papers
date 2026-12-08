module

public import PaperLib.Analysis.Electromagnetism.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Piola Transformations, Transformation Optics, and Boundary Trace Invariance

This module develops covariant field pull-backs, contravariant current push-forwards, material
tensor push-forwards and pull-backs, the pointwise Piola curl transformation identity (under
explicit column curl-freeness, automatically from $C^2$ regularity via Schwarz symmetry, and for
constant Jacobians), invariance and bijective equivalence of time-harmonic Maxwell equations (for
both real dissipative and general complex material tensors), and tangential boundary trace
invariance and spherical radial-angular trace scaling.

## Main declarations

* Transformation operators: `Electromagnetism.jacobianMat3D`, `Electromagnetism.pullbackField`,
  `Electromagnetism.pushforwardCurrent`, `Electromagnetism.pushforwardTensor`,
  `Electromagnetism.pushforwardComplexTensor`, `Electromagnetism.pullbackTensor`,
  `Electromagnetism.pullbackComplexTensor`.
* Algebraic and round-trip identities: `Electromagnetism.jacobianMat3D_mulVec`,
  `Electromagnetism.pullbackField_inv`, `Electromagnetism.pushforwardCurrent_inv`,
  `Electromagnetism.pushforwardTensor_inv`, `Electromagnetism.pushforwardComplexTensor_inv`,
  `Electromagnetism.pullbackTensor_pushforwardTensor`,
  `Electromagnetism.pullbackComplexTensor_pushforwardComplexTensor`,
  `Electromagnetism.quadFormR_pushforwardTensor`,
  `Electromagnetism.pushforwardTensor_relPermittivity`,
  `Electromagnetism.pushforward_mulVec_transpose_mulVec`.
* Piola curl identities: `Electromagnetism.grad3DC_comp`,
  `Electromagnetism.curl3DC_pullbackField`, `Electromagnetism.curl3DC_pullbackField_of_symm`,
  `Electromagnetism.curl3DC_pullbackField_const`.
* Transformation invariance of Maxwell's equations:
  `Electromagnetism.differentiableAt_pullbackField`,
  `Electromagnetism.satisfiesComplexMaxwellEquations_pullback`,
  `Electromagnetism.satisfiesComplexMaxwellEquations_pullback_iff`,
  `Electromagnetism.satisfiesMaxwellEquations_pullback`,
  `Electromagnetism.satisfiesMaxwellEquations_pullback_iff`.
* Tangential boundary traces: `Electromagnetism.tangentialTrace_pullbackField_of_id`,
  `Electromagnetism.crossProduct_radial_angular_smul`,
  `Electromagnetism.tangentialTrace_pullbackField_sphere_scale`.
-/

public section

namespace Electromagnetism

open Matrix
open scoped Matrix Topology

/-! ### Jacobian Matrix, Field Pull-Back, Current Push-Forward, and Tensor Push-Forward -/

section TransformationOperators

/-- Classical $3 \times 3$ Jacobian matrix $DF(x)_{ij} = \partial_j F_i(x)$ via `fderiv ℝ`. -/
@[expose] noncomputable def jacobianMat3D (F : Vec3R → Vec3R) (x : Vec3R) : Mat3R :=
  Matrix.of fun i j ↦ fderiv ℝ F x (stdBasisR j) i

lemma jacobianMat3D_def (F : Vec3R → Vec3R) (x : Vec3R) :
    jacobianMat3D F x = Matrix.of fun i j ↦ fderiv ℝ F x (stdBasisR j) i := rfl

@[simp, grind =] lemma jacobianMat3D_apply (F : Vec3R → Vec3R) (x : Vec3R) (i j : Fin 3) :
    jacobianMat3D F x i j = fderiv ℝ F x (stdBasisR j) i := rfl

/-- Action of `jacobianMat3D F x` on any vector $v \in \mathbb{R}^3$ recovers `fderiv ℝ F x v`. -/
theorem jacobianMat3D_mulVec (F : Vec3R → Vec3R) (x v : Vec3R) :
    jacobianMat3D F x *ᵥ v = fderiv ℝ F x v := by
  have hv : v = ∑ j : Fin 3, v j • stdBasisR j := by ext i; simp
  conv_rhs => rw [hv]
  rw [map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, jacobianMat3D_apply, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Matrix formula for the Jacobian from an explicit `HasFDerivAt` witness. -/
theorem jacobianMat3D_eq_of_hasFDerivAt {F : Vec3R → Vec3R} {L : Vec3R →L[ℝ] Vec3R} {x : Vec3R}
    (hF : HasFDerivAt F L x) :
    jacobianMat3D F x = Matrix.of fun i j ↦ L (stdBasisR j) i := by
  ext i j; rw [jacobianMat3D_apply, hF.fderiv]; rfl

/-- Covariant pull-back $(F^{-1})^* E(\tilde{x}) = M_{\mathrm{inv}}(F_{\mathrm{inv}}(\tilde{x}))^T
E(F_{\mathrm{inv}}(\tilde{x}))$. -/
@[expose] def pullbackField (F_inv : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (E : Vec3R → Vec3C) (x_tilde : Vec3R) : Vec3C :=
  realToComplexMat (M_inv (F_inv x_tilde))ᵀ *ᵥ E (F_inv x_tilde)

lemma pullbackField_def (F_inv : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (E : Vec3R → Vec3C) (x_tilde : Vec3R) :
    pullbackField F_inv M_inv E x_tilde =
      realToComplexMat (M_inv (F_inv x_tilde))ᵀ *ᵥ E (F_inv x_tilde) := rfl

@[simp, grind =] lemma pullbackField_apply (F_inv : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (E : Vec3R → Vec3C) (x_tilde : Vec3R) :
    pullbackField F_inv M_inv E x_tilde =
      realToComplexMat (M_inv (F_inv x_tilde))ᵀ *ᵥ E (F_inv x_tilde) := rfl

lemma pullbackField_zero (F_inv : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R) (x_tilde : Vec3R) :
    pullbackField F_inv M_inv 0 x_tilde = 0 := by simp [pullbackField]

/-- Contravariant push-forward $\tilde{J}(\tilde{x}) = (\det M(x))^{-1} M(x) J(x)$ with
$x = F_{\mathrm{inv}}(\tilde{x})$. -/
@[expose] noncomputable def pushforwardCurrent (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (x_tilde : Vec3R) : Vec3C :=
  (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
    (realToComplexMat (M (F_inv x_tilde)) *ᵥ J (F_inv x_tilde))

lemma pushforwardCurrent_def (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (x_tilde : Vec3R) :
    pushforwardCurrent F_inv M J x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) *ᵥ J (F_inv x_tilde)) := rfl

@[simp, grind =] lemma pushforwardCurrent_apply (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (x_tilde : Vec3R) :
    pushforwardCurrent F_inv M J x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) *ᵥ J (F_inv x_tilde)) := rfl

lemma pushforwardCurrent_zero (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (x_tilde : Vec3R) : pushforwardCurrent F_inv M 0 x_tilde = 0 := by simp [pushforwardCurrent]

/-- Push-forward $(F_* \gamma)(\tilde{x}) = (\det M(x))^{-1} M(x) \gamma(x) M(x)^T$ of a real
material tensor $\gamma$. -/
@[expose] noncomputable def pushforwardTensor (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3R) (x_tilde : Vec3R) : Mat3R :=
  ((M (F_inv x_tilde)).det)⁻¹ •
    (M (F_inv x_tilde) * γ (F_inv x_tilde) * (M (F_inv x_tilde))ᵀ)

lemma pushforwardTensor_def (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3R) (x_tilde : Vec3R) :
    pushforwardTensor F_inv M γ x_tilde =
      ((M (F_inv x_tilde)).det)⁻¹ •
        (M (F_inv x_tilde) * γ (F_inv x_tilde) * (M (F_inv x_tilde))ᵀ) := rfl

@[simp, grind =] lemma pushforwardTensor_apply (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3R) (x_tilde : Vec3R) :
    pushforwardTensor F_inv M γ x_tilde =
      ((M (F_inv x_tilde)).det)⁻¹ •
        (M (F_inv x_tilde) * γ (F_inv x_tilde) * (M (F_inv x_tilde))ᵀ) := rfl

lemma pushforwardTensor_zero (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (x_tilde : Vec3R) : pushforwardTensor F_inv M (fun _ ↦ 0) x_tilde = 0 := by
  simp [pushforwardTensor]

/-- Push-forward $(F_* \gamma)(\tilde{x}) = (\det M(x))^{-1} M(x) \gamma(x) M(x)^T$ of a complex
material tensor $\gamma$. -/
@[expose] noncomputable def pushforwardComplexTensor (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3C) (x_tilde : Vec3R) : Mat3C :=
  (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
    (realToComplexMat (M (F_inv x_tilde)) * γ (F_inv x_tilde) *
      realToComplexMat (M (F_inv x_tilde))ᵀ)

lemma pushforwardComplexTensor_def (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3C) (x_tilde : Vec3R) :
    pushforwardComplexTensor F_inv M γ x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) * γ (F_inv x_tilde) *
          realToComplexMat (M (F_inv x_tilde))ᵀ) := rfl

@[simp, grind =] lemma pushforwardComplexTensor_apply (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3C) (x_tilde : Vec3R) :
    pushforwardComplexTensor F_inv M γ x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) * γ (F_inv x_tilde) *
          realToComplexMat (M (F_inv x_tilde))ᵀ) := rfl

lemma pushforwardComplexTensor_zero (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (x_tilde : Vec3R) : pushforwardComplexTensor F_inv M (fun _ ↦ 0) x_tilde = 0 := by
  simp [pushforwardComplexTensor]

/-- Pull-back $(F^* \tilde{\gamma})(x) = (F^{-1})_* \tilde{\gamma}(x)$ of a real material
tensor. -/
@[expose] noncomputable def pullbackTensor (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3R) (x : Vec3R) : Mat3R :=
  pushforwardTensor F M_inv γ_tilde x

lemma pullbackTensor_def (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3R) (x : Vec3R) :
    pullbackTensor F M_inv γ_tilde x = pushforwardTensor F M_inv γ_tilde x := rfl

@[simp, grind =] lemma pullbackTensor_apply (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3R) (x : Vec3R) :
    pullbackTensor F M_inv γ_tilde x =
      ((M_inv (F x)).det)⁻¹ • (M_inv (F x) * γ_tilde (F x) * (M_inv (F x))ᵀ) := rfl

/-- Pull-back $(F^* \tilde{\gamma})(x) = (F^{-1})_* \tilde{\gamma}(x)$ of a complex material
tensor. -/
@[expose] noncomputable def pullbackComplexTensor (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3C) (x : Vec3R) : Mat3C :=
  pushforwardComplexTensor F M_inv γ_tilde x

lemma pullbackComplexTensor_def (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3C) (x : Vec3R) :
    pullbackComplexTensor F M_inv γ_tilde x = pushforwardComplexTensor F M_inv γ_tilde x := rfl

@[simp, grind =] lemma pullbackComplexTensor_apply (F : Vec3R → Vec3R) (M_inv : Vec3R → Mat3R)
    (γ_tilde : Vec3R → Mat3C) (x : Vec3R) :
    pullbackComplexTensor F M_inv γ_tilde x =
      (((M_inv (F x)).det : ℂ)⁻¹) •
        (realToComplexMat (M_inv (F x)) * γ_tilde (F x) * realToComplexMat (M_inv (F x))ᵀ) := rfl

/-- Complexification of a pushed-forward real tensor agrees with `pushforwardComplexTensor`. -/
theorem realToComplexMat_pushforwardTensor (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3R) (x_tilde : Vec3R) :
    realToComplexMat (pushforwardTensor F_inv M γ x_tilde) =
      pushforwardComplexTensor F_inv M (fun x ↦ realToComplexMat (γ x)) x_tilde := by
  rw [pushforwardTensor_apply, pushforwardComplexTensor_apply, realToComplexMat_smul,
    realToComplexMat_mul, realToComplexMat_mul, Complex.ofReal_inv]

/-- Compatibility of `relPermittivity` with `pushforwardTensor` and `pushforwardComplexTensor`. -/
theorem pushforwardTensor_relPermittivity (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (ε σ : Vec3R → Mat3R) (ω : ℝ) (x_tilde : Vec3R) :
    relPermittivity (pushforwardTensor F_inv M ε) (pushforwardTensor F_inv M σ) ω x_tilde =
      pushforwardComplexTensor F_inv M (relPermittivity ε σ ω) x_tilde := by
  rw [relPermittivity_apply, pushforwardComplexTensor_apply, relPermittivity_apply,
    realToComplexMat_pushforwardTensor, realToComplexMat_pushforwardTensor,
    pushforwardComplexTensor_apply, pushforwardComplexTensor_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_comm (((M (F_inv x_tilde)).det : ℂ)⁻¹)]

/-- Quadratic form transformation law for `pushforwardTensor`:
$\xi^T (F_* \gamma)(\tilde{x}) \xi = (\det M(x))^{-1} (M(x)^T \xi)^T \gamma(x) (M(x)^T \xi)$. -/
theorem quadFormR_pushforwardTensor (F_inv : Vec3R → Vec3R) (M : Vec3R → Mat3R)
    (γ : Vec3R → Mat3R) (x_tilde : Vec3R) (ξ : Vec3R) :
    quadFormR (pushforwardTensor F_inv M γ x_tilde) ξ =
      ((M (F_inv x_tilde)).det)⁻¹ *
        quadFormR (γ (F_inv x_tilde)) ((M (F_inv x_tilde))ᵀ *ᵥ ξ) := by
  rw [pushforwardTensor_apply, quadFormR_smul]
  congr 1
  simp only [quadFormR_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.transpose_apply]
  ring

/-- Cancellation identity for a pushed-forward complex tensor acting on a pulled-back vector:
if $M_{\mathrm{inv}} M = I$, then
$((\det M)^{-1} M \gamma M^T) (M_{\mathrm{inv}}^T v) = (\det M)^{-1} M (\gamma v)$. -/
theorem pushforward_mulVec_transpose_mulVec {M M_inv : Mat3R} {γ : Mat3C} {v : Vec3C}
    (h_inv : M_inv * M = 1) :
    ((((M.det : ℂ)⁻¹) • (realToComplexMat M * γ * realToComplexMat Mᵀ)) *ᵥ
      (realToComplexMat M_invᵀ *ᵥ v)) =
      ((M.det : ℂ)⁻¹) • (realToComplexMat M *ᵥ (γ *ᵥ v)) := by
  have hT : realToComplexMat Mᵀ * realToComplexMat M_invᵀ = 1 := by
    rw [← realToComplexMat_mul, ← Matrix.transpose_mul, h_inv, Matrix.transpose_one,
      realToComplexMat_one]
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hT,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- Inverse round-trip identity for `pullbackField`. -/
theorem pullbackField_inv {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    (E : Vec3R → Vec3C) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pullbackField F (fun y ↦ M (F_inv y)) (pullbackField F_inv M_inv E) x = E x := by
  have hT : realToComplexMat (M x)ᵀ * realToComplexMat (M_inv x)ᵀ = 1 := by
    rw [← realToComplexMat_mul, ← Matrix.transpose_mul, hM, Matrix.transpose_one,
      realToComplexMat_one]
  rw [pullbackField_apply, pullbackField_apply, hF, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]

/-- Inverse round-trip identity for `pushforwardCurrent`. -/
theorem pushforwardCurrent_inv {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    (J : Vec3R → Vec3C) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pushforwardCurrent F (fun y ↦ M_inv (F_inv y)) (pushforwardCurrent F_inv M J) x = J x := by
  have hdet_mul : (M_inv x).det * (M x).det = 1 := by rw [← Matrix.det_mul, hM, Matrix.det_one]
  have hdetC : (((M_inv x).det : ℂ)⁻¹) * (((M x).det : ℂ)⁻¹) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, hdet_mul, Complex.ofReal_one, inv_one]
  have hMC : realToComplexMat (M_inv x) * realToComplexMat (M x) = 1 := by
    rw [← realToComplexMat_mul, hM, realToComplexMat_one]
  rw [pushforwardCurrent_apply, pushforwardCurrent_apply, hF, Matrix.mulVec_smul, smul_smul,
    hdetC, one_smul, Matrix.mulVec_mulVec, hMC, Matrix.one_mulVec]

/-- Inverse round-trip identity for `pushforwardTensor`. -/
theorem pushforwardTensor_inv {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    (γ : Vec3R → Mat3R) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pushforwardTensor F (fun y ↦ M_inv (F_inv y)) (pushforwardTensor F_inv M γ) x = γ x := by
  have hdet_mul : (M_inv x).det * (M x).det = 1 := by rw [← Matrix.det_mul, hM, Matrix.det_one]
  have hdet_inv : ((M_inv x).det)⁻¹ * ((M x).det)⁻¹ = 1 := by rw [← mul_inv, hdet_mul, inv_one]
  have hMT : (M x)ᵀ * (M_inv x)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
  rw [pushforwardTensor_apply, pushforwardTensor_apply, hF, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hdet_inv, one_smul]
  calc M_inv x * (M x * γ x * (M x)ᵀ) * (M_inv x)ᵀ
      = (M_inv x * M x) * γ x * ((M x)ᵀ * (M_inv x)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = γ x := by rw [hM, hMT, Matrix.one_mul, Matrix.mul_one]

/-- Inverse round-trip identity for `pushforwardComplexTensor`. -/
theorem pushforwardComplexTensor_inv {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    (γ : Vec3R → Mat3C) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pushforwardComplexTensor F (fun y ↦ M_inv (F_inv y))
      (pushforwardComplexTensor F_inv M γ) x = γ x := by
  have hdet_mul : (M_inv x).det * (M x).det = 1 := by rw [← Matrix.det_mul, hM, Matrix.det_one]
  have hdetC : (((M_inv x).det : ℂ)⁻¹) * (((M x).det : ℂ)⁻¹) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, hdet_mul, Complex.ofReal_one, inv_one]
  have hMC : realToComplexMat (M_inv x) * realToComplexMat (M x) = 1 := by
    rw [← realToComplexMat_mul, hM, realToComplexMat_one]
  have hMT : realToComplexMat (M x)ᵀ * realToComplexMat (M_inv x)ᵀ = 1 := by
    rw [← realToComplexMat_mul, ← Matrix.transpose_mul, hM, Matrix.transpose_one,
      realToComplexMat_one]
  rw [pushforwardComplexTensor_apply, pushforwardComplexTensor_apply, hF, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hdetC, one_smul]
  calc realToComplexMat (M_inv x) *
        (realToComplexMat (M x) * γ x * realToComplexMat (M x)ᵀ) *
        realToComplexMat (M_inv x)ᵀ
      = (realToComplexMat (M_inv x) * realToComplexMat (M x)) * γ x *
          (realToComplexMat (M x)ᵀ * realToComplexMat (M_inv x)ᵀ) := by
            simp only [Matrix.mul_assoc]
    _ = γ x := by rw [hMC, hMT, Matrix.one_mul, Matrix.mul_one]

/-- Pulling back the push-forward tensor $F_* \gamma$ recovers $\gamma(x)$. -/
theorem pullbackTensor_pushforwardTensor {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    (γ : Vec3R → Mat3R) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pullbackTensor F (fun y ↦ M_inv (F_inv y)) (pushforwardTensor F_inv M γ) x = γ x :=
  pushforwardTensor_inv γ hF hM

/-- Pulling back the complex push-forward tensor $F_* \gamma$ recovers $\gamma(x)$. -/
theorem pullbackComplexTensor_pushforwardComplexTensor {F F_inv : Vec3R → Vec3R}
    {M M_inv : Vec3R → Mat3R} (γ : Vec3R → Mat3C) {x : Vec3R}
    (hF : F_inv (F x) = x) (hM : M_inv x * M x = 1) :
    pullbackComplexTensor F (fun y ↦ M_inv (F_inv y))
      (pushforwardComplexTensor F_inv M γ) x = γ x :=
  pushforwardComplexTensor_inv γ hF hM

end TransformationOperators

/-! ### Pointwise Piola Curl Transformation Identity -/

section PiolaCurl

/-- Chain rule for the gradient of a scalar composition $\varphi \circ F_{\mathrm{inv}}$:
$\nabla (\varphi \circ F_{\mathrm{inv}})(\tilde{x}) =
DF_{\mathrm{inv}}(\tilde{x})^T (\nabla \varphi)(F_{\mathrm{inv}}(\tilde{x}))$. -/
theorem grad3DC_comp {φ : Vec3R → ℂ} {F_inv : Vec3R → Vec3R} {x_tilde : Vec3R}
    (hφ : DifferentiableAt ℝ φ (F_inv x_tilde)) (hF : DifferentiableAt ℝ F_inv x_tilde) :
    grad3DC (fun y ↦ φ (F_inv y)) x_tilde =
      realToComplexMat (jacobianMat3D F_inv x_tilde)ᵀ *ᵥ grad3DC φ (F_inv x_tilde) := by
  have hcomp : HasFDerivAt (fun y ↦ φ (F_inv y))
      ((fderiv ℝ φ (F_inv x_tilde)).comp (fderiv ℝ F_inv x_tilde)) x_tilde :=
    hφ.hasFDerivAt.comp x_tilde hF.hasFDerivAt
  ext i
  rw [grad3DC_apply, partialDerivC_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ F_inv x_tilde (stdBasisR i) =
      ∑ m : Fin 3, (fderiv ℝ F_inv x_tilde (stdBasisR i) m) • stdBasisR m := by
    ext k; simp
  rw [hv, map_sum]
  simp only [map_smul, Complex.real_smul, Matrix.mulVec, dotProduct, realToComplexMat_apply,
    Matrix.transpose_apply, jacobianMat3D_apply, grad3DC_apply, partialDerivC_def]

/-- Pointwise Piola curl transformation under explicit curl-freeness of the columns of
$M_{\mathrm{inv}}(F_{\mathrm{inv}}(\cdot))^T$:
$\tilde{\nabla} \times ((F^{-1})^* u)(\tilde{x}) =
(\det M(x))^{-1} M(x) (\nabla \times u)(x)$ where $x = F_{\mathrm{inv}}(\tilde{x})$. -/
theorem curl3DC_pullbackField {F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    {u : Vec3R → Vec3C} {x_tilde : Vec3R}
    (hu : DifferentiableAt ℝ u (F_inv x_tilde))
    (hF : DifferentiableAt ℝ F_inv x_tilde)
    (hJ : jacobianMat3D F_inv x_tilde = M_inv (F_inv x_tilde))
    (h_inv : M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1)
    (hdM : ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde)
    (hcurlM : ∀ m : Fin 3, curl3DC
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m))
        x_tilde = 0) :
    curl3DC (pullbackField F_inv M_inv u) x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC u (F_inv x_tilde)) := by
  let v : Fin 3 → Vec3R → Vec3C := fun m y ↦
    realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)
  let c : Fin 3 → Vec3R → ℂ := fun m y ↦ u (F_inv y) m
  let t : Fin 3 → Vec3R → Vec3C := fun m y ↦ c m y • v m y
  have hdecomp : pullbackField F_inv M_inv u = fun y ↦ t 0 y + (t 1 y + t 2 y) := by
    ext y i
    simp only [pullbackField_apply, t, c, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, realToComplexVec_apply, stdBasisR_apply]
    simp only [Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
    ring
  have hdc : ∀ m : Fin 3, DifferentiableAt ℝ (c m) x_tilde := fun m ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) m).differentiableAt.comp
      (F_inv x_tilde) hu).comp x_tilde hF
  have hd_term : ∀ m : Fin 3, DifferentiableAt ℝ (t m) x_tilde := fun m ↦
    (hdc m).smul (hdM m)
  have hd_12 : DifferentiableAt ℝ (fun y ↦ t 1 y + t 2 y) x_tilde := (hd_term 1).add (hd_term 2)
  have hcurl_term : ∀ m : Fin 3,
      curl3DC (t m) x_tilde = grad3DC (c m) x_tilde ⨯₃ v m x_tilde := fun m ↦ by
    rw [curl3DC_smul_field (hdc m) (hdM m), hcurlM m, smul_zero, add_zero]
  rw [hdecomp, curl3DC_add (hd_term 0) hd_12, curl3DC_add (hd_term 1) (hd_term 2),
    hcurl_term 0, hcurl_term 1, hcurl_term 2]
  have hsum_eq : grad3DC (c 0) x_tilde ⨯₃ v 0 x_tilde +
      (grad3DC (c 1) x_tilde ⨯₃ v 1 x_tilde + grad3DC (c 2) x_tilde ⨯₃ v 2 x_tilde) =
      ∑ m : Fin 3, grad3DC (c m) x_tilde ⨯₃ v m x_tilde := by
    rw [Fin.sum_univ_three, add_assoc]
  rw [hsum_eq]
  have hMC : realToComplexMat (M_inv (F_inv x_tilde)) *
      realToComplexMat (M (F_inv x_tilde)) = 1 := by
    rw [← realToComplexMat_mul, h_inv, realToComplexMat_one]
  have hdet_mul : (M_inv (F_inv x_tilde)).det * (M (F_inv x_tilde)).det = 1 := by
    rw [← Matrix.det_mul, h_inv, Matrix.det_one]
  have hdet_inv : ((M_inv (F_inv x_tilde)).det : ℂ) = ((M (F_inv x_tilde)).det : ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Complex.ofReal_mul, hdet_mul, Complex.ofReal_one]
  have hterm_eq : ∀ m : Fin 3,
      grad3DC (c m) x_tilde ⨯₃ v m x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ
            (grad3DC (fun y ↦ u y m) (F_inv x_tilde) ⨯₃ realToComplexVec (stdBasisR m))) := by
    intro m
    have hum : DifferentiableAt ℝ (fun y ↦ u y m) (F_inv x_tilde) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) m).differentiableAt.comp
        (F_inv x_tilde) hu
    have hgrad : grad3DC (c m) x_tilde =
        (realToComplexMat (M_inv (F_inv x_tilde)))ᵀ *ᵥ
          grad3DC (fun y ↦ u y m) (F_inv x_tilde) := by
      rw [← realToComplexMat_transpose, ← hJ]
      exact grad3DC_comp hum hF
    have hv_m : v m x_tilde =
        (realToComplexMat (M_inv (F_inv x_tilde)))ᵀ *ᵥ realToComplexVec (stdBasisR m) := by
      rw [← realToComplexMat_transpose]
    rw [hgrad, hv_m, crossProduct_transpose_mulVec_of_mul_eq_one hMC, realToComplexMat_det,
      hdet_inv]
  simp_rw [hterm_eq, ← Finset.smul_sum, ← Matrix.mulVec_sum,
    ← curl3DC_eq_sum_grad3DC_cross_stdBasis]

private theorem col_eq_grad3DC_nhds {F_inv : Vec3R → Vec3R} {M_inv : Vec3R → Mat3R}
    {x_tilde : Vec3R} (hF : ∀ m : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F_inv y m) x_tilde)
    (hJ_nhds : (fun y ↦ M_inv (F_inv y)) =ᶠ[nhds x_tilde] jacobianMat3D F_inv) (m : Fin 3) :
    (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) =ᶠ[
      nhds x_tilde] grad3DC (fun y ↦ (F_inv y m : ℂ)) := by
  have h1 : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun y ↦ F_inv y k) x_tilde :=
    fun k ↦ (hF k).of_le one_le_two
  have hF_nhds : ∀ᶠ y in nhds x_tilde, DifferentiableAt ℝ F_inv y := by
    have hall : ∀ k : Fin 3, ∀ᶠ y in nhds x_tilde, DifferentiableAt ℝ (fun z ↦ F_inv z k) y :=
      fun k ↦ ((h1 k).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
    filter_upwards [hall 0, hall 1, hall 2] with y h0 h1' h2
    exact differentiableAt_pi.mpr fun k ↦ by fin_cases k <;> assumption
  filter_upwards [hJ_nhds, hF_nhds] with y hy hdy
  have hdm : DifferentiableAt ℝ (fun z : Vec3R ↦ F_inv z m) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt.comp y hdy
  have hcomp : HasFDerivAt (fun z ↦ (F_inv z m : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun z : Vec3R ↦ F_inv z m) y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hdm.hasFDerivAt
  have hf_m : fderiv ℝ (fun z : Vec3R ↦ F_inv z m) y =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).comp (fderiv ℝ F_inv y) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).hasFDerivAt.comp y
      hdy.hasFDerivAt).fderiv
  ext i
  rw [grad3DC_apply, partialDerivC_def, hcomp.fderiv, hf_m, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  simp only [hy, Matrix.mulVec, dotProduct, Fin.sum_univ_three, realToComplexMat_apply,
    Matrix.transpose_apply, jacobianMat3D_apply, realToComplexVec_apply, stdBasisR_apply]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add]

private theorem differentiableAt_grad3DC_of_contDiffAt {φ : Vec3R → ℂ} {x : Vec3R}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (grad3DC φ) x := by
  have h2 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) φ x := hφ
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    h2.fderiv_right_succ.differentiableAt one_ne_zero
  have heq : grad3DC φ = fun y i ↦ fderiv ℝ φ y (stdBasisR i) := by
    ext y i; rw [grad3DC_apply, partialDerivC_def]
  rw [heq]
  exact differentiableAt_pi.mpr fun i ↦ hdf.clm_apply (differentiableAt_const (stdBasisR i))

private theorem curl_col_eq_zero_of_symm {F_inv : Vec3R → Vec3R} {M_inv : Vec3R → Mat3R}
    {x_tilde : Vec3R} (hF : ContDiffAt ℝ 2 F_inv x_tilde)
    (hJ_nhds : (fun y ↦ M_inv (F_inv y)) =ᶠ[nhds x_tilde] jacobianMat3D F_inv) (m : Fin 3) :
    DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde ∧
    curl3DC
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde =
      0 := by
  have hF_coord : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F_inv y k) x_tilde :=
    contDiffAt_pi.mp hF
  have hFm : ContDiffAt ℝ 2 (fun y ↦ (F_inv y m : ℂ)) x_tilde :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x_tilde (hF_coord m)
  have hcol : (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) =ᶠ[
      nhds x_tilde] grad3DC (fun y ↦ (F_inv y m : ℂ)) :=
    col_eq_grad3DC_nhds hF_coord hJ_nhds m
  refine ⟨(differentiableAt_grad3DC_of_contDiffAt hFm).congr_of_eventuallyEq hcol, ?_⟩
  rw [curl3DC_congr_nhds hcol, curl3DC_grad3DC hFm]

/-- Pointwise Piola curl transformation when $F_{\mathrm{inv}}$ is $C^2$ at $\tilde{x}$ and
$M_{\mathrm{inv}} \circ F_{\mathrm{inv}} = DF_{\mathrm{inv}}$ on a neighborhood of $\tilde{x}$:
column differentiability and curl-freeness follow automatically from Schwarz symmetry. -/
theorem curl3DC_pullbackField_of_symm {F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R}
    {u : Vec3R → Vec3C} {x_tilde : Vec3R}
    (hu : DifferentiableAt ℝ u (F_inv x_tilde))
    (hF : ContDiffAt ℝ 2 F_inv x_tilde)
    (hJ_nhds : (fun y ↦ M_inv (F_inv y)) =ᶠ[nhds x_tilde] jacobianMat3D F_inv)
    (h_inv : M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1) :
    curl3DC (pullbackField F_inv M_inv u) x_tilde =
      (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
        (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC u (F_inv x_tilde)) := by
  have hdF : DifferentiableAt ℝ F_inv x_tilde :=
    (hF.of_le one_le_two).differentiableAt one_ne_zero
  exact curl3DC_pullbackField hu hdF hJ_nhds.self_of_nhds.symm h_inv
    (fun m ↦ (curl_col_eq_zero_of_symm hF hJ_nhds m).1)
    (fun m ↦ (curl_col_eq_zero_of_symm hF hJ_nhds m).2)

/-- Pointwise Piola curl transformation for an affine map $F_{\mathrm{inv}}$ with constant
Jacobian $M_{\mathrm{inv}}$ and inverse $M$ ($M_{\mathrm{inv}} M = I$):
$\tilde{\nabla} \times ((F^{-1})^* u)(\tilde{x}) = (\det M)^{-1} M (\nabla \times u)(x)$. -/
theorem curl3DC_pullbackField_const {F_inv : Vec3R → Vec3R} {M M_inv : Mat3R}
    {u : Vec3R → Vec3C} {x_tilde : Vec3R}
    (hu : DifferentiableAt ℝ u (F_inv x_tilde))
    (hF : DifferentiableAt ℝ F_inv x_tilde)
    (hJ : jacobianMat3D F_inv x_tilde = M_inv)
    (h_inv : M_inv * M = 1) :
    curl3DC (pullbackField F_inv (fun _ ↦ M_inv) u) x_tilde =
      ((M.det : ℂ)⁻¹) • (realToComplexMat M *ᵥ curl3DC u (F_inv x_tilde)) :=
  curl3DC_pullbackField (M := fun _ ↦ M) (M_inv := fun _ ↦ M_inv) hu hF hJ h_inv
    (fun _ ↦ differentiableAt_const _) (fun _ ↦ curl3DC_const _ _)

end PiolaCurl

/-! ### Transformation Optics Invariance of Time-Harmonic Maxwell Equations -/

section MaxwellInvariance

private lemma differentiableAt_transpose_mulVec_comp {A : Vec3R → Mat3R} {g : Vec3R → Vec3R}
    {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u (g x)) (hg : DifferentiableAt ℝ g x)
    (hA : ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (A y)ᵀ *ᵥ realToComplexVec (stdBasisR m)) x) :
    DifferentiableAt ℝ (fun y ↦ realToComplexMat (A y)ᵀ *ᵥ u (g y)) x := by
  let v : Fin 3 → Vec3R → Vec3C := fun m y ↦
    realToComplexMat (A y)ᵀ *ᵥ realToComplexVec (stdBasisR m)
  let c : Fin 3 → Vec3R → ℂ := fun m y ↦ u (g y) m
  let t : Fin 3 → Vec3R → Vec3C := fun m y ↦ c m y • v m y
  have hdecomp : (fun y ↦ realToComplexMat (A y)ᵀ *ᵥ u (g y)) =
      fun y ↦ t 0 y + (t 1 y + t 2 y) := by
    ext y i
    simp only [t, c, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, realToComplexVec_apply, stdBasisR_apply]
    simp only [Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]; ring
  have hdc : ∀ m : Fin 3, DifferentiableAt ℝ (c m) x := fun m ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) m).differentiableAt.comp
      (g x) hu).comp x hg
  have hd_term : ∀ m : Fin 3, DifferentiableAt ℝ (t m) x := fun m ↦ (hdc m).smul (hA m)
  rw [hdecomp]
  exact (hd_term 0).add ((hd_term 1).add (hd_term 2))

/-- Pointwise differentiability of the covariant pull-back field $(F^{-1})^* u$. -/
theorem differentiableAt_pullbackField {F_inv : Vec3R → Vec3R} {M_inv : Vec3R → Mat3R}
    {u : Vec3R → Vec3C} {x_tilde : Vec3R}
    (hu : DifferentiableAt ℝ u (F_inv x_tilde))
    (hF : DifferentiableAt ℝ F_inv x_tilde)
    (hdM : ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde) :
    DifferentiableAt ℝ (pullbackField F_inv M_inv u) x_tilde :=
  differentiableAt_transpose_mulVec_comp hu hF hdM

/-- Transformation invariance of time-harmonic Maxwell equations with general complex tensors
$(\varepsilon, \mu)$ under any coordinate map satisfying the Piola curl identity. -/
theorem satisfiesComplexMaxwellEquations_pullback {Ω Ω_tilde : Set Vec3R}
    {F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R} {ε μ : Vec3R → Mat3C}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hMax : SatisfiesComplexMaxwellEquations Ω ε μ J ω E H)
    (hMaps : ∀ x_tilde ∈ Ω_tilde, F_inv x_tilde ∈ Ω)
    (h_inv : ∀ x_tilde ∈ Ω_tilde, M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1)
    (hdF_inv : ∀ x_tilde ∈ Ω_tilde, DifferentiableAt ℝ F_inv x_tilde)
    (hdM_inv : ∀ x_tilde ∈ Ω_tilde, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde)
    (hcurlE : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv E) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC E (F_inv x_tilde)))
    (hcurlH : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv H) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC H (F_inv x_tilde))) :
    SatisfiesComplexMaxwellEquations Ω_tilde
      (pushforwardComplexTensor F_inv M ε) (pushforwardComplexTensor F_inv M μ)
      (pushforwardCurrent F_inv M J) ω
      (pullbackField F_inv M_inv E) (pullbackField F_inv M_inv H) := by
  intro x_tilde hx
  rcases hMax (F_inv x_tilde) (hMaps x_tilde hx) with ⟨hdE, hdH, hE, hH⟩
  have hinv := h_inv x_tilde hx
  refine ⟨differentiableAt_pullbackField hdE (hdF_inv x_tilde hx) (hdM_inv x_tilde hx),
    differentiableAt_pullbackField hdH (hdF_inv x_tilde hx) (hdM_inv x_tilde hx), ?_, ?_⟩
  · rw [hcurlE x_tilde hx, hE, Matrix.mulVec_smul, smul_comm, pullbackField_apply,
      pushforwardComplexTensor_apply, pushforward_mulVec_transpose_mulVec hinv]
  · rw [hcurlH x_tilde hx, hH, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
      smul_comm (((M (F_inv x_tilde)).det : ℂ)⁻¹), pullbackField_apply,
      pushforwardComplexTensor_apply, pushforwardCurrent_apply,
      pushforward_mulVec_transpose_mulVec hinv]

/-- Two-way equivalence of time-harmonic Maxwell equations with general complex tensors under a
bijective coordinate transformation on an open domain $\Omega$. -/
theorem satisfiesComplexMaxwellEquations_pullback_iff {Ω Ω_tilde : Set Vec3R}
    {F F_inv : Vec3R → Vec3R} {M M_inv : Vec3R → Mat3R} {ε μ : Vec3R → Mat3C}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hOpen : IsOpen Ω)
    (hMaps : ∀ x_tilde ∈ Ω_tilde, F_inv x_tilde ∈ Ω)
    (hMapsF : ∀ x ∈ Ω, F x ∈ Ω_tilde)
    (hFF_inv : ∀ x ∈ Ω, F_inv (F x) = x)
    (h_inv : ∀ x_tilde ∈ Ω_tilde, M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1)
    (hdet : ∀ x ∈ Ω, (M x).det ≠ 0)
    (hdF : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hdF_inv : ∀ x_tilde ∈ Ω_tilde, DifferentiableAt ℝ F_inv x_tilde)
    (hdM : ∀ x ∈ Ω, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M y)ᵀ *ᵥ realToComplexVec (stdBasisR m)) x)
    (hdM_inv : ∀ x_tilde ∈ Ω_tilde, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde)
    (hcurlE : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv E) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC E (F_inv x_tilde)))
    (hcurlH : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv H) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC H (F_inv x_tilde))) :
    SatisfiesComplexMaxwellEquations Ω_tilde
      (pushforwardComplexTensor F_inv M ε) (pushforwardComplexTensor F_inv M μ)
      (pushforwardCurrent F_inv M J) ω
      (pullbackField F_inv M_inv E) (pullbackField F_inv M_inv H) ↔
      SatisfiesComplexMaxwellEquations Ω ε μ J ω E H := by
  refine ⟨?_, fun h ↦
    satisfiesComplexMaxwellEquations_pullback h hMaps h_inv hdF_inv hdM_inv hcurlE hcurlH⟩
  intro hMax_tilde x hx
  have hx_tilde : F x ∈ Ω_tilde := hMapsF x hx
  have hFx : F_inv (F x) = x := hFF_inv x hx
  have hinv_Fx : M_inv (F_inv (F x)) * M (F_inv (F x)) = 1 := h_inv (F x) hx_tilde
  have hinv_x : M_inv x * M x = 1 := by rwa [hFx] at hinv_Fx
  have hMC : realToComplexMat (M_inv x) * realToComplexMat (M x) = 1 := by
    rw [← realToComplexMat_mul, hinv_x, realToComplexMat_one]
  have hdetC : ((M x).det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdet x hx)
  have hcancel : ∀ u v : Vec3C,
      (((M x).det : ℂ)⁻¹) • (realToComplexMat (M x) *ᵥ u) =
        (((M x).det : ℂ)⁻¹) • (realToComplexMat (M x) *ᵥ v) → u = v := by
    intro u v heq
    have h1 := congr_arg (fun w : Vec3C ↦ ((M x).det : ℂ) • (realToComplexMat (M_inv x) *ᵥ w)) heq
    simpa [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hdetC, one_smul,
      Matrix.mulVec_mulVec, hMC] using h1
  rcases hMax_tilde (F x) hx_tilde with ⟨hdE_tilde, hdH_tilde, hE_tilde, hH_tilde⟩
  have hrec : ∀ u : Vec3R → Vec3C,
      u =ᶠ[𝓝 x] fun y ↦ realToComplexMat (M y)ᵀ *ᵥ pullbackField F_inv M_inv u (F y) := by
    intro u
    filter_upwards [hOpen.mem_nhds hx] with y hy
    have hFy : F_inv (F y) = y := hFF_inv y hy
    have hinv_y : M_inv y * M y = 1 := by simpa [hFy] using h_inv (F y) (hMapsF y hy)
    have hT : realToComplexMat (M y)ᵀ * realToComplexMat (M_inv y)ᵀ = 1 := by
      rw [← realToComplexMat_mul, ← Matrix.transpose_mul, hinv_y, Matrix.transpose_one,
        realToComplexMat_one]
    rw [pullbackField_apply, hFy, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  have hdE : DifferentiableAt ℝ E x :=
    (differentiableAt_transpose_mulVec_comp hdE_tilde (hdF x hx) (hdM x hx)).congr_of_eventuallyEq
      (hrec E)
  have hdH : DifferentiableAt ℝ H x :=
    (differentiableAt_transpose_mulVec_comp hdH_tilde (hdF x hx) (hdM x hx)).congr_of_eventuallyEq
      (hrec H)
  rw [hcurlE (F x) hx_tilde, pullbackField_apply, pushforwardComplexTensor_apply,
    pushforward_mulVec_transpose_mulVec hinv_Fx, smul_comm (Complex.I * (ω : ℂ)), hFx] at hE_tilde
  rw [← Matrix.mulVec_smul (realToComplexMat (M x)) (Complex.I * (ω : ℂ))] at hE_tilde
  rw [hcurlH (F x) hx_tilde, pullbackField_apply, pushforwardComplexTensor_apply,
    pushforwardCurrent_apply, pushforward_mulVec_transpose_mulVec hinv_Fx,
    smul_comm (-Complex.I * (ω : ℂ)), ← smul_add, hFx] at hH_tilde
  rw [← Matrix.mulVec_smul (realToComplexMat (M x)) (-Complex.I * (ω : ℂ)),
    ← Matrix.mulVec_add] at hH_tilde
  exact ⟨hdE, hdH, hcancel _ _ hE_tilde, hcancel _ _ hH_tilde⟩

/-- Transformation invariance of time-harmonic Maxwell equations with real material tensors
$(\varepsilon, \mu, \sigma)$ under any coordinate map satisfying the Piola curl identity. -/
theorem satisfiesMaxwellEquations_pullback {Ω Ω_tilde : Set Vec3R}
    {F_inv : Vec3R → Vec3R} {M M_inv ε μ σ : Vec3R → Mat3R}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hMax : SatisfiesMaxwellEquations Ω ε μ σ J ω E H)
    (hMaps : ∀ x_tilde ∈ Ω_tilde, F_inv x_tilde ∈ Ω)
    (h_inv : ∀ x_tilde ∈ Ω_tilde, M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1)
    (hdF_inv : ∀ x_tilde ∈ Ω_tilde, DifferentiableAt ℝ F_inv x_tilde)
    (hdM_inv : ∀ x_tilde ∈ Ω_tilde, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde)
    (hcurlE : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv E) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC E (F_inv x_tilde)))
    (hcurlH : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv H) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC H (F_inv x_tilde))) :
    SatisfiesMaxwellEquations Ω_tilde
      (pushforwardTensor F_inv M ε) (pushforwardTensor F_inv M μ) (pushforwardTensor F_inv M σ)
      (pushforwardCurrent F_inv M J) ω
      (pullbackField F_inv M_inv E) (pullbackField F_inv M_inv H) := by
  have hC :=
    satisfiesComplexMaxwellEquations_pullback hMax hMaps h_inv hdF_inv hdM_inv hcurlE hcurlH
  rw [satisfiesMaxwellEquations_def]
  have hε : relPermittivity (pushforwardTensor F_inv M ε) (pushforwardTensor F_inv M σ) ω =
      pushforwardComplexTensor F_inv M (relPermittivity ε σ ω) :=
    funext (pushforwardTensor_relPermittivity F_inv M ε σ ω)
  have hμ : (fun x ↦ realToComplexMat (pushforwardTensor F_inv M μ x)) =
      pushforwardComplexTensor F_inv M (fun x ↦ realToComplexMat (μ x)) :=
    funext (realToComplexMat_pushforwardTensor F_inv M μ)
  rwa [hε, hμ]

/-- Two-way equivalence of time-harmonic Maxwell equations with real material tensors under a
bijective coordinate transformation on an open domain $\Omega$. -/
theorem satisfiesMaxwellEquations_pullback_iff {Ω Ω_tilde : Set Vec3R}
    {F F_inv : Vec3R → Vec3R} {M M_inv ε μ σ : Vec3R → Mat3R}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hOpen : IsOpen Ω)
    (hMaps : ∀ x_tilde ∈ Ω_tilde, F_inv x_tilde ∈ Ω)
    (hMapsF : ∀ x ∈ Ω, F x ∈ Ω_tilde)
    (hFF_inv : ∀ x ∈ Ω, F_inv (F x) = x)
    (h_inv : ∀ x_tilde ∈ Ω_tilde, M_inv (F_inv x_tilde) * M (F_inv x_tilde) = 1)
    (hdet : ∀ x ∈ Ω, (M x).det ≠ 0)
    (hdF : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hdF_inv : ∀ x_tilde ∈ Ω_tilde, DifferentiableAt ℝ F_inv x_tilde)
    (hdM : ∀ x ∈ Ω, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M y)ᵀ *ᵥ realToComplexVec (stdBasisR m)) x)
    (hdM_inv : ∀ x_tilde ∈ Ω_tilde, ∀ m : Fin 3, DifferentiableAt ℝ
      (fun y ↦ realToComplexMat (M_inv (F_inv y))ᵀ *ᵥ realToComplexVec (stdBasisR m)) x_tilde)
    (hcurlE : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv E) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC E (F_inv x_tilde)))
    (hcurlH : ∀ x_tilde ∈ Ω_tilde,
      curl3DC (pullbackField F_inv M_inv H) x_tilde =
        (((M (F_inv x_tilde)).det : ℂ)⁻¹) •
          (realToComplexMat (M (F_inv x_tilde)) *ᵥ curl3DC H (F_inv x_tilde))) :
    SatisfiesMaxwellEquations Ω_tilde
      (pushforwardTensor F_inv M ε) (pushforwardTensor F_inv M μ) (pushforwardTensor F_inv M σ)
      (pushforwardCurrent F_inv M J) ω
      (pullbackField F_inv M_inv E) (pullbackField F_inv M_inv H) ↔
      SatisfiesMaxwellEquations Ω ε μ σ J ω E H := by
  have hε : relPermittivity (pushforwardTensor F_inv M ε) (pushforwardTensor F_inv M σ) ω =
      pushforwardComplexTensor F_inv M (relPermittivity ε σ ω) :=
    funext (pushforwardTensor_relPermittivity F_inv M ε σ ω)
  have hμ : (fun x ↦ realToComplexMat (pushforwardTensor F_inv M μ x)) =
      pushforwardComplexTensor F_inv M (fun x ↦ realToComplexMat (μ x)) :=
    funext (realToComplexMat_pushforwardTensor F_inv M μ)
  rw [satisfiesMaxwellEquations_def, satisfiesMaxwellEquations_def, hε, hμ]
  exact satisfiesComplexMaxwellEquations_pullback_iff hOpen hMaps hMapsF hFF_inv h_inv hdet
    hdF hdF_inv hdM hdM_inv hcurlE hcurlH

end MaxwellInvariance

/-! ### Boundary Tangential Trace Invariance and Radial-Angular Scaling -/

section BoundaryTraces

/-- Pointwise boundary tangential trace invariance: if $F_{\mathrm{inv}}(x) = x$ and
$M_{\mathrm{inv}}(x) = I$, then $(\nu \times (F^{-1})^* E)(x) = (\nu \times E)(x)$. -/
theorem tangentialTrace_pullbackField_of_id {F_inv : Vec3R → Vec3R} {M_inv : Vec3R → Mat3R}
    {ν : Vec3R → Vec3R} {E : Vec3R → Vec3C} {x : Vec3R}
    (hF : F_inv x = x) (hM : M_inv x = 1) :
    tangentialTrace ν (pullbackField F_inv M_inv E) x = tangentialTrace ν E x := by
  rw [tangentialTrace_apply, pullbackField_apply, hF, hM, Matrix.transpose_one,
    realToComplexMat_one, Matrix.one_mulVec, tangentialTrace_apply]

/-- Radial-angular cross-product scaling over any commutative ring:
$\nu \times (c \nu + \lambda w) = \lambda (\nu \times w)$. -/
theorem crossProduct_radial_angular_smul {R : Type*} [CommRing R] (ν w : Fin 3 → R) (c s : R) :
    ν ⨯₃ (c • ν + s • w) = s • (ν ⨯₃ w) := by
  rw [map_add, map_smul, map_smul, cross_self, smul_zero, zero_add]

/-- Spherical radial-angular tangential trace scaling for a pull-back field: if at $x$ the
inverse-transpose Jacobian splits the field into a radial component plus $s$ times the
pulled-back vector, then $(\nu \times (F^{-1})^* E)(x) = s (\nu(x) \times E(F_{\mathrm{inv}}
(x)))$. -/
theorem tangentialTrace_pullbackField_sphere_scale {F_inv : Vec3R → Vec3R} {M_inv : Vec3R → Mat3R}
    {ν : Vec3R → Vec3R} {E : Vec3R → Vec3C} {x : Vec3R} {c s : ℂ}
    (hdecomp : realToComplexMat (M_inv (F_inv x))ᵀ *ᵥ E (F_inv x) =
      c • realToComplexVec (ν x) + s • E (F_inv x)) :
    tangentialTrace ν (pullbackField F_inv M_inv E) x =
      s • (realToComplexVec (ν x) ⨯₃ E (F_inv x)) := by
  rw [tangentialTrace_apply, pullbackField_apply, hdecomp, crossProduct_radial_angular_smul]

end BoundaryTraces

end Electromagnetism
