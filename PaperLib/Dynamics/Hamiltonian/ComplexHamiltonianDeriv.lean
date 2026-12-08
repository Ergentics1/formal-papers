module

public import PaperLib.Dynamics.Hamiltonian.AnalyticStrip
public import PaperLib.Dynamics.Hamiltonian.StripFourierSolver
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complexified Matrix, Jacobian, and Hamiltonian Derivative Calculus

This module provides the operator-norm matrix calculus, Jacobian Schwarz symmetry, and
complexified Hamiltonian gradient/Hessian Taylor bounds used by the direct Lagrangian-graph
KAM Newton step in `PaperLib.Dynamics.Hamiltonian.LagrangianKamNewton`.

## Main results

* `Dynamics.isUnit_of_norm_sub_le` — Neumann-series invertibility and inverse-norm bound for
  perturbations of an invertible complex matrix under `Matrix.Norms.Operator`.
* `Dynamics.fderiv_comp_ringInverse_apply` — derivative of the matrix inverse
  `∂_v (A⁻¹) = -A⁻¹ (∂_v A) A⁻¹`.
* `Dynamics.jac`, `Dynamics.fderiv_jac_eq_jac_dirDeriv` — Jacobian matrix of a complex vector
  field and Schwarz commutation `∂_v (jac u) = jac (∂_v u)`.
* `Dynamics.gradTheta`, `Dynamics.gradAction`, `Dynamics.hessTT`, `Dynamics.hessTI`,
  `Dynamics.hessIT`, `Dynamics.hessII` — partial gradients and symmetric partial Hessians of a
  complexified Hamiltonian `H`.
* `Dynamics.hamiltonian_cauchy_and_taylor_bounds` — uniform Cauchy derivative bounds, Lipschitz
  bounds, and quadratic Taylor remainder estimates on a shrunken strip-ball product.
-/

open scoped Topology Matrix Matrix.Norms.Operator
open Set Filter

namespace Dynamics

@[expose] public section

/-! ### Reality predicates for vectors and matrices -/

section RealityPredicates

/-- A complex vector-valued function `u : (ι → ℂ) → (ι → ℂ)` is real-valued on real inputs if
every coordinate satisfies `IsRealOnReal`. -/
def IsRealVecOnReal {ι : Type*} (u : (ι → ℂ) → (ι → ℂ)) : Prop :=
  ∀ i : ι, IsRealOnReal (fun z ↦ u z i)

/-- A complex matrix-valued function `A : (ι → ℂ) → Matrix ι ι ℂ` is real-valued on real inputs
if every entry satisfies `IsRealOnReal`. -/
def IsRealMatOnReal {ι : Type*} (A : (ι → ℂ) → Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, IsRealOnReal (fun z ↦ A z i j)

/-- A constant complex matrix `M : Matrix ι ι ℂ` has real entries. -/
def IsRealMatrix {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, (M i j).im = 0

@[simp]
lemma isRealVecOnReal_iff {ι : Type*} {u : (ι → ℂ) → (ι → ℂ)} :
    IsRealVecOnReal u ↔ ∀ i : ι, ∀ x : ι → ℝ, (u (ofRealVec x) i).im = 0 := Iff.rfl

@[simp]
lemma isRealMatOnReal_iff {ι : Type*} {A : (ι → ℂ) → Matrix ι ι ℂ} :
    IsRealMatOnReal A ↔ ∀ i j : ι, ∀ x : ι → ℝ, (A (ofRealVec x) i j).im = 0 := Iff.rfl

@[simp]
lemma isRealMatrix_iff {ι : Type*} {M : Matrix ι ι ℂ} :
    IsRealMatrix M ↔ ∀ i j : ι, (M i j).im = 0 := Iff.rfl

lemma isRealOnReal_zero {ι : Type*} : IsRealOnReal (fun _ : ι → ℂ ↦ (0 : ℂ)) :=
  fun _ ↦ Complex.zero_im

lemma isRealOnReal_add {ι : Type*} {f g : (ι → ℂ) → ℂ}
    (hf : IsRealOnReal f) (hg : IsRealOnReal g) : IsRealOnReal (fun z ↦ f z + g z) :=
  fun x ↦ by simp [hf x, hg x]

lemma isRealOnReal_sub {ι : Type*} {f g : (ι → ℂ) → ℂ}
    (hf : IsRealOnReal f) (hg : IsRealOnReal g) : IsRealOnReal (fun z ↦ f z - g z) :=
  fun x ↦ by simp [hf x, hg x]

lemma isRealOnReal_neg {ι : Type*} {f : (ι → ℂ) → ℂ} (hf : IsRealOnReal f) :
    IsRealOnReal (fun z ↦ -f z) :=
  fun x ↦ by simp [hf x]

lemma isRealOnReal_mul {ι : Type*} {f g : (ι → ℂ) → ℂ}
    (hf : IsRealOnReal f) (hg : IsRealOnReal g) : IsRealOnReal (fun z ↦ f z * g z) :=
  fun x ↦ by simp [Complex.mul_im, hf x, hg x]

lemma isRealOnReal_sum {ι α : Type*} {s : Finset α} {f : α → (ι → ℂ) → ℂ}
    (hf : ∀ a ∈ s, IsRealOnReal (f a)) : IsRealOnReal (fun z ↦ ∑ a ∈ s, f a z) := by
  intro x
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun a ha ↦ hf a ha x

lemma isRealVecOnReal_zero {ι : Type*} :
    IsRealVecOnReal (fun _ : ι → ℂ ↦ (0 : ι → ℂ)) :=
  fun _ _ ↦ Complex.zero_im

lemma isRealVecOnReal_add {ι : Type*} {u v : (ι → ℂ) → (ι → ℂ)}
    (hu : IsRealVecOnReal u) (hv : IsRealVecOnReal v) :
    IsRealVecOnReal (fun z ↦ u z + v z) :=
  fun i ↦ isRealOnReal_add (hu i) (hv i)

lemma isRealVecOnReal_sub {ι : Type*} {u v : (ι → ℂ) → (ι → ℂ)}
    (hu : IsRealVecOnReal u) (hv : IsRealVecOnReal v) :
    IsRealVecOnReal (fun z ↦ u z - v z) :=
  fun i ↦ isRealOnReal_sub (hu i) (hv i)

lemma isRealVecOnReal_neg {ι : Type*} {u : (ι → ℂ) → (ι → ℂ)} (hu : IsRealVecOnReal u) :
    IsRealVecOnReal (fun z ↦ -u z) :=
  fun i ↦ isRealOnReal_neg (hu i)

lemma isRealVecOnReal_const_ofRealVec {ι : Type*} (c : ι → ℝ) :
    IsRealVecOnReal (fun _ : ι → ℂ ↦ ofRealVec c) :=
  fun i _ ↦ Complex.ofReal_im (c i)

lemma isRealVecOnReal_mulVec {ι : Type*} [Fintype ι] {A : (ι → ℂ) → Matrix ι ι ℂ}
    {u : (ι → ℂ) → (ι → ℂ)} (hA : IsRealMatOnReal A) (hu : IsRealVecOnReal u) :
    IsRealVecOnReal (fun z ↦ A z *ᵥ u z) := by
  intro i
  change IsRealOnReal (fun z ↦ ∑ j : ι, A z i j * u z j)
  exact isRealOnReal_sum fun j _ ↦ isRealOnReal_mul (hA i j) (hu j)

lemma isRealMatOnReal_one {ι : Type*} [DecidableEq ι] :
    IsRealMatOnReal (fun _ : ι → ℂ ↦ (1 : Matrix ι ι ℂ)) := by
  intro i j _
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma isRealMatOnReal_add {ι : Type*} {A B : (ι → ℂ) → Matrix ι ι ℂ}
    (hA : IsRealMatOnReal A) (hB : IsRealMatOnReal B) :
    IsRealMatOnReal (fun z ↦ A z + B z) :=
  fun i j ↦ isRealOnReal_add (hA i j) (hB i j)

lemma isRealMatOnReal_sub {ι : Type*} {A B : (ι → ℂ) → Matrix ι ι ℂ}
    (hA : IsRealMatOnReal A) (hB : IsRealMatOnReal B) :
    IsRealMatOnReal (fun z ↦ A z - B z) :=
  fun i j ↦ isRealOnReal_sub (hA i j) (hB i j)

lemma isRealMatOnReal_transpose {ι : Type*} {A : (ι → ℂ) → Matrix ι ι ℂ}
    (hA : IsRealMatOnReal A) : IsRealMatOnReal (fun z ↦ (A z)ᵀ) :=
  fun i j ↦ hA j i

lemma isRealMatOnReal_mul {ι : Type*} [Fintype ι] {A B : (ι → ℂ) → Matrix ι ι ℂ}
    (hA : IsRealMatOnReal A) (hB : IsRealMatOnReal B) :
    IsRealMatOnReal (fun z ↦ A z * B z) := by
  intro i j
  change IsRealOnReal (fun z ↦ ∑ k : ι, A z i k * B z k j)
  exact isRealOnReal_sum fun k _ ↦ isRealOnReal_mul (hA i k) (hB k j)

/-- A constant real-entry invertible complex matrix has a real-entry `Ring.inverse`. -/
theorem isRealMatrix_ringInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M) (hreal : IsRealMatrix M) :
    IsRealMatrix (Ring.inverse M) := by
  have hmap : M.map (starRingEnd ℂ) = M := by
    ext i j
    simp [Matrix.map_apply, Complex.conj_eq_iff_im.mpr (hreal i j)]
  have hmul : M * (Ring.inverse M).map (starRingEnd ℂ) = 1 := by
    calc
      M * (Ring.inverse M).map (starRingEnd ℂ)
        = M.map (starRingEnd ℂ) * (Ring.inverse M).map (starRingEnd ℂ) := by rw [hmap]
      _ = (M * Ring.inverse M).map (starRingEnd ℂ) :=
          (Matrix.map_mul (f := starRingEnd ℂ)).symm
      _ = (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) := by rw [Ring.mul_inverse_cancel M hM]
      _ = 1 := by
          ext i j
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hconj : (Ring.inverse M).map (starRingEnd ℂ) = Ring.inverse M := by
    calc
      (Ring.inverse M).map (starRingEnd ℂ)
        = (Ring.inverse M * M) * (Ring.inverse M).map (starRingEnd ℂ) := by
            rw [Ring.inverse_mul_cancel M hM, one_mul]
      _ = Ring.inverse M * (M * (Ring.inverse M).map (starRingEnd ℂ)) := by rw [Matrix.mul_assoc]
      _ = Ring.inverse M := by rw [hmul, mul_one]
  intro i j
  have hij : starRingEnd ℂ (Ring.inverse M i j) = Ring.inverse M i j := by
    simpa [Matrix.map_apply] using congrFun (congrFun hconj i) j
  exact Complex.conj_eq_iff_im.mp hij

theorem isRealMatOnReal_ringInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → ℂ) → Matrix ι ι ℂ}
    (hunit : ∀ x : ι → ℝ, IsUnit (A (ofRealVec x))) (hA : IsRealMatOnReal A) :
    IsRealMatOnReal (fun z ↦ Ring.inverse (A z)) := by
  intro i j x
  exact isRealMatrix_ringInverse (hunit x) (fun a b ↦ hA a b x) i j

/-- The zeroth Fourier coefficient (torus mean) of a real-on-real function is real. -/
theorem im_stripFourierCoeff_zero_of_isRealOnReal {ι : Type*} [Fintype ι]
    {g : (ι → ℂ) → ℂ} (hg : IsRealOnReal g) :
    (stripFourierCoeff g 0).im = 0 := by
  have h := stripFourierCoeff_neg_of_isRealOnReal hg 0
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- A real directional derivative of a complex-differentiable real-on-real function is real on
real inputs. -/
theorem im_fderiv_ofRealVec_eq_zero {ι : Type*} [Finite ι] {g : (ι → ℂ) → ℂ}
    (hg : IsRealOnReal g) {x : ι → ℝ} (hdiff : DifferentiableAt ℂ g (ofRealVec x))
    (v : ι → ℝ) :
    (fderiv ℂ g (ofRealVec x) (ofRealVec v)).im = 0 := by
  rcases nonempty_fintype ι with ⟨_⟩
  let γ : ℝ → (ι → ℂ) := fun t ↦ ofRealVec (x + t • v)
  have hγ : HasDerivAt γ (ofRealVec v) 0 := by
    have hfun : γ = fun t : ℝ ↦ ofRealVec x + t • ofRealVec v := by
      ext t i; simp [γ, ofRealVec_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ofRealVec v) |>.const_add (ofRealVec x)
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℂ g (ofRealVec x) (ofRealVec v)) 0 := by
    have hγ0 : γ 0 = ofRealVec x := by simp [γ]
    have hd : HasFDerivAt g ((fderiv ℂ g (ofRealVec x)).restrictScalars ℝ) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt.restrictScalars ℝ
    exact hd.comp_hasDerivAt 0 hγ
  have him : HasDerivAt (fun t : ℝ ↦ ((g ∘ γ) t).im)
      ((fderiv ℂ g (ofRealVec x) (ofRealVec v)).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hzero : (fun t : ℝ ↦ ((g ∘ γ) t).im) = fun _ ↦ (0 : ℝ) := by
    ext t; exact hg (x + t • v)
  rw [hzero] at him
  exact him.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

end RealityPredicates

/-! ### Matrix operator-norm & inversion calculus -/

section MatrixCalculus

private lemma norm_transpose_le_aux {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖Aᵀ‖₊ ≤ (Fintype.card ι : NNReal) * ‖A‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ ↦ ?_
  calc
    ∑ j : ι, ‖Aᵀ i j‖₊ ≤ ∑ _j : ι, ‖A‖₊ :=
      Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm A j i
    _ = (Fintype.card ι : NNReal) * ‖A‖₊ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Operator-norm bound for matrix transpose under `Matrix.Norms.Operator`. -/
theorem norm_transpose_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖Aᵀ‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  exact_mod_cast norm_transpose_le_aux A

/-- The operator norm of the identity matrix is at most `1`. -/
theorem norm_one_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h1 : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) := rfl
  rw [h1, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- Neumann-series invertibility for `1 + X` with `‖X‖ ≤ 1 / 2`. -/
theorem isUnit_one_add_of_norm_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1 / 2) : IsUnit (1 + X) := by
  have hneg : ‖-X‖ < 1 := by rw [norm_neg]; linarith
  simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg

/-- Operator-norm bound `‖(1 + X)⁻¹‖ ≤ 2` whenever `‖X‖ ≤ 1 / 2`. -/
theorem norm_ringInverse_one_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 + X)‖ ≤ 2 := by
  have hu : IsUnit (1 + X) := isUnit_one_add_of_norm_le_half hX
  set B : Matrix ι ι ℂ := Ring.inverse (1 + X)
  have hmul : (1 + X) * B = 1 := Ring.mul_inverse_cancel (1 + X) hu
  have hB : B = 1 - X * B := by
    have hadd : B + X * B = 1 := by simpa [add_mul, one_mul] using hmul
    exact eq_sub_of_add_eq hadd
  have hle : ‖B‖ ≤ 1 + (1 / 2) * ‖B‖ := by
    calc
      ‖B‖ = ‖1 - X * B‖ := by conv_lhs => rw [hB]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖X * B‖ := norm_sub_le _ _
      _ ≤ 1 + ‖X‖ * ‖B‖ := add_le_add norm_one_matrix_le (Matrix.linfty_opNorm_mul X B)
      _ ≤ 1 + (1 / 2) * ‖B‖ := by gcongr
  linarith

/-- Perturbation of an invertible complex matrix: if `‖M₀⁻¹‖ * ‖M - M₀‖ ≤ 1 / 2`, then `M` is
invertible and `‖M⁻¹‖ ≤ 2 * ‖M₀⁻¹‖`. -/
theorem isUnit_of_norm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M : Matrix ι ι ℂ} (hM₀ : IsUnit M₀)
    (h : ‖Ring.inverse M₀‖ * ‖M - M₀‖ ≤ 1 / 2) :
    IsUnit M ∧ ‖Ring.inverse M‖ ≤ 2 * ‖Ring.inverse M₀‖ := by
  set X : Matrix ι ι ℂ := Ring.inverse M₀ * (M - M₀)
  have hX : ‖X‖ ≤ 1 / 2 := (Matrix.linfty_opNorm_mul _ _).trans h
  have hfac : M₀ * (1 + X) = M := by
    calc
      M₀ * (1 + X) = M₀ + M₀ * (Ring.inverse M₀ * (M - M₀)) := by rw [mul_add, mul_one]
      _ = M₀ + (M₀ * Ring.inverse M₀) * (M - M₀) := by rw [Matrix.mul_assoc]
      _ = M₀ + (M - M₀) := by rw [Ring.mul_inverse_cancel M₀ hM₀, one_mul]
      _ = M := add_sub_cancel _ _
  have hu1 : IsUnit (1 + X) := isUnit_one_add_of_norm_le_half hX
  have hM : IsUnit M := hfac ▸ hM₀.mul hu1
  have hinv_eq : Ring.inverse M = Ring.inverse (1 + X) * Ring.inverse M₀ := by
    rcases hM₀ with ⟨u₀, rfl⟩
    rcases hu1 with ⟨u₁, hu₁⟩
    rw [← hfac, ← hu₁, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  refine ⟨hM, ?_⟩
  rw [hinv_eq]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ringInverse_one_add_le hX) (norm_nonneg _))

/-- Transpose preserves invertibility of square matrices. -/
theorem isUnit_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) : IsUnit Aᵀ := by
  refine ⟨⟨Aᵀ, (Ring.inverse A)ᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, Ring.inverse_mul_cancel A hA, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Ring.mul_inverse_cancel A hA, Matrix.transpose_one]

/-- The inverse of a transpose is the transpose of the inverse. -/
theorem ringInverse_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) : Ring.inverse Aᵀ = (Ring.inverse A)ᵀ := by
  let u : (Matrix ι ι ℂ)ˣ := ⟨Aᵀ, (Ring.inverse A)ᵀ,
    by rw [← Matrix.transpose_mul, Ring.inverse_mul_cancel A hA, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Ring.mul_inverse_cancel A hA, Matrix.transpose_one]⟩
  have hu : (u : Matrix ι ι ℂ) = Aᵀ := rfl
  rw [← hu, Ring.inverse_unit]
  rfl

/-- Transpose as a continuous `ℂ`-linear map on `Matrix ι ι ℂ`. -/
def transposeCLM (ι : Type*) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  { toFun := Matrix.transpose
    map_add' := fun _ _ ↦ Matrix.transpose_add _ _
    map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _
    cont := continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp (continuous_apply j) }

@[simp]
lemma transposeCLM_apply {ι : Type*} (A : Matrix ι ι ℂ) :
    transposeCLM ι A = Aᵀ := rfl

/-- Matrix-vector multiplication as a continuous `ℂ`-bilinear map. -/
noncomputable def matMulVecCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℂ →L[ℂ] (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ A *ᵥ v
          map_add' := fun v w ↦ Matrix.mulVec_add A v w
          map_smul' := fun c v ↦ Matrix.mulVec_smul A c v }
      map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun c A ↦ by ext v i; simp [Matrix.smul_mulVec] }
    1
    fun A v ↦ by simpa using Matrix.linfty_opNorm_mulVec A v

@[simp]
lemma matMulVecCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    matMulVecCLM ι A v = A *ᵥ v := rfl

/-- Matrix multiplication as a continuous `ℂ`-bilinear map. -/
noncomputable def matMulCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := fun B C ↦ Matrix.mul_add A B C
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1
    fun A B ↦ by simpa using Matrix.linfty_opNorm_mul A B

@[simp]
lemma matMulCLM_apply {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    matMulCLM ι A B = A * B := rfl

/-- Fréchet derivative of `z ↦ Ring.inverse (A z)`. -/
theorem hasFDerivAt_comp_ringInverse {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {A' : E →L[ℂ] Matrix ι ι ℂ} {z : E}
    (hA : HasFDerivAt A A' z) (hu : IsUnit (A z)) :
    HasFDerivAt (fun w ↦ Ring.inverse (A w))
      ((-(ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ)
        (Ring.inverse (A z)) (Ring.inverse (A z)))).comp A') z := by
  rcases hu with ⟨u, hu⟩
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu] at hinv
  have hval : ((↑u⁻¹ : Matrix ι ι ℂ)) = Ring.inverse (A z) := by
    rw [← hu, Ring.inverse_unit]
  rw [hval] at hinv
  exact hinv.comp z hA

/-- Directional derivative formula `∂_v (A⁻¹) = -A⁻¹ (∂_v A) A⁻¹`. -/
theorem fderiv_comp_ringInverse_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {z : E} (hA : DifferentiableAt ℂ A z) (hu : IsUnit (A z)) (v : E) :
    fderiv ℂ (fun w ↦ Ring.inverse (A w)) z v =
      -(Ring.inverse (A z) * fderiv ℂ A z v * Ring.inverse (A z)) := by
  have hd := hasFDerivAt_comp_ringInverse hA.hasFDerivAt hu
  have h := congrArg (fun L : E →L[ℂ] Matrix ι ι ℂ ↦ L v) hd.fderiv
  refine h.trans ?_
  change -(ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (Ring.inverse (A z))
    (Ring.inverse (A z)) (fderiv ℂ A z v)) = _
  rw [ContinuousLinearMap.mulLeftRight_apply]

theorem differentiableOn_comp_ringInverse {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {U : Set E} (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) (hu : ∀ z ∈ U, IsUnit (A z)) :
    DifferentiableOn ℂ (fun z ↦ Ring.inverse (A z)) U := by
  intro z hz
  exact (hasFDerivAt_comp_ringInverse ((hA z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    (hu z hz)).differentiableAt.differentiableWithinAt

theorem fderiv_mat_transpose_apply {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {z : E} (hA : DifferentiableAt ℂ A z) (v : E) :
    fderiv ℂ (fun w ↦ (A w)ᵀ) z v = (fderiv ℂ A z v)ᵀ := by
  rcases nonempty_fintype ι with ⟨_⟩
  have hd := (transposeCLM ι).hasFDerivAt.comp z hA.hasFDerivAt
  exact congrArg (fun L : E →L[ℂ] Matrix ι ι ℂ ↦ L v) hd.fderiv

theorem differentiableOn_mat_transpose {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {U : Set E} (hA : DifferentiableOn ℂ A U) :
    DifferentiableOn ℂ (fun w ↦ (A w)ᵀ) U := by
  rcases nonempty_fintype ι with ⟨_⟩
  intro z hz
  have h := (transposeCLM ι).differentiableAt.comp_differentiableWithinAt z (hA z hz)
  exact h

theorem fderiv_mat_mul_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix ι ι ℂ} {z : E}
    (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) (v : E) :
    fderiv ℂ (fun w ↦ A w * B w) z v =
      fderiv ℂ A z v * B z + A z * fderiv ℂ B z v := by
  have hbm : IsBoundedBilinearMap ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.1 * p.2) :=
    (matMulCLM ι).isBoundedBilinearMap
  have hd := (hbm.hasFDerivAt (A z, B z)).comp z (hA.hasFDerivAt.prodMk hB.hasFDerivAt)
  have h := congrArg (fun L : E →L[ℂ] Matrix ι ι ℂ ↦ L v) hd.fderiv
  refine h.trans ?_
  change A z * fderiv ℂ B z v + fderiv ℂ A z v * B z = _
  exact add_comm _ _

theorem differentiableOn_mat_mul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix ι ι ℂ} {U : Set E}
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (fun w ↦ A w * B w) U := by
  intro z hz
  have hbm : IsBoundedBilinearMap ℂ (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.1 * p.2) :=
    (matMulCLM ι).isBoundedBilinearMap
  have h := (hbm.hasFDerivAt (A z, B z)).differentiableAt.comp_differentiableWithinAt z
    ((hA z hz).prodMk (hB z hz))
  exact h

theorem fderiv_mat_mulVec_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {u : E → (ι → ℂ)} {z : E}
    (hA : DifferentiableAt ℂ A z) (hu : DifferentiableAt ℂ u z) (v : E) :
    fderiv ℂ (fun w ↦ A w *ᵥ u w) z v =
      (fderiv ℂ A z v) *ᵥ u z + A z *ᵥ (fderiv ℂ u z v) := by
  have hmv : IsBoundedBilinearMap ℂ (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.1 *ᵥ p.2) :=
    (matMulVecCLM ι).isBoundedBilinearMap
  have hd := (hmv.hasFDerivAt (A z, u z)).comp z (hA.hasFDerivAt.prodMk hu.hasFDerivAt)
  have h := congrArg (fun L : E →L[ℂ] (ι → ℂ) ↦ L v) hd.fderiv
  refine h.trans ?_
  change A z *ᵥ fderiv ℂ u z v + fderiv ℂ A z v *ᵥ u z = _
  exact add_comm _ _

theorem differentiableOn_mat_mulVec {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix ι ι ℂ} {u : E → (ι → ℂ)} {U : Set E}
    (hA : DifferentiableOn ℂ A U) (hu : DifferentiableOn ℂ u U) :
    DifferentiableOn ℂ (fun w ↦ A w *ᵥ u w) U := by
  intro z hz
  have hmv : IsBoundedBilinearMap ℂ (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.1 *ᵥ p.2) :=
    (matMulVecCLM ι).isBoundedBilinearMap
  have h := (hmv.hasFDerivAt (A z, u z)).differentiableAt.comp_differentiableWithinAt z
    ((hA z hz).prodMk (hu z hz))
  exact h

end MatrixCalculus

/-! ### Jacobian matrix calculus and Schwarz commutation -/

section JacobianCalculus

/-- Isometric conversion from continuous `ℂ`-linear endomorphisms of `ι → ℂ` to `Matrix ι ι ℂ`. -/
noncomputable def toMatrixCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ LinearMap.toMatrix' L.toLinearMap
      map_add' := fun L₁ L₂ ↦ by
        ext i j; simp [LinearMap.toMatrix'_apply]
      map_smul' := fun c L ↦ by
        ext i j; simp [LinearMap.toMatrix'_apply] }
    1
    fun L ↦ by simp

@[simp]
lemma toMatrixCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    toMatrixCLM ι L = LinearMap.toMatrix' L.toLinearMap := rfl

/-- The complex Jacobian matrix of `u : (ι → ℂ) → (ι → ℂ)` at `z`. -/
noncomputable def jac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → (ι → ℂ)) (z : ι → ℂ) : Matrix ι ι ℂ :=
  toMatrixCLM ι (fderiv ℂ u z)

@[simp]
lemma jac_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → (ι → ℂ)) (z v : ι → ℂ) :
    jac u z *ᵥ v = fderiv ℂ u z v := by
  change Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap) v = _
  rw [Matrix.toLin'_toMatrix']
  rfl

lemma jac_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → (ι → ℂ)) (z : ι → ℂ) (i j : ι) :
    jac u z i j = fderiv ℂ u z (Pi.single j 1) i := by
  simp [jac, LinearMap.toMatrix'_apply]

lemma jac_apply_eq_fderiv_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ} (hu : DifferentiableAt ℂ u z) (i j : ι) :
    jac u z i j = fderiv ℂ (fun w ↦ u w i) z (Pi.single j 1) := by
  rw [jac_apply]
  have hd : HasFDerivAt (fun w ↦ u w i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp (fderiv ℂ u z)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt.comp z hu.hasFDerivAt
  exact (congrArg (fun L : (ι → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1)) hd.fderiv).symm

@[simp]
lemma norm_jac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → (ι → ℂ)) (z : ι → ℂ) :
    ‖jac u z‖ = ‖fderiv ℂ u z‖ :=
  Matrix.linfty_opNorm_toMatrix (fderiv ℂ u z)

lemma jac_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) :
    jac (fun _ : ι → ℂ ↦ (0 : ι → ℂ)) z = 0 := by
  ext i j; simp [jac_apply]

lemma jac_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c z : ι → ℂ) :
    jac (fun _ : ι → ℂ ↦ c) z = 0 := by
  ext i j; simp [jac_apply]

lemma jac_id {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) :
    jac (fun w : ι → ℂ ↦ w) z = 1 := by
  ext i j
  rw [jac_apply, fderiv_fun_id, ContinuousLinearMap.id_apply]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma jac_add {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ}
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) :
    jac (fun w ↦ u w + v w) z = jac u z + jac v z := by
  ext i j
  simp [jac_apply, fderiv_fun_add hu hv]

lemma jac_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ}
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) :
    jac (fun w ↦ u w - v w) z = jac u z - jac v z := by
  ext i j
  simp [jac_apply, fderiv_fun_sub hu hv]

/-- Lift coordinatewise bounded periodic holomorphicity on `complexStrip ι s` to `AnalyticOnNhd ℂ`
for vector-valued maps `u : (ι → ℂ) → (ι → ℂ)`. -/
theorem analyticOnNhd_vec_of_differentiableOn_complexStrip {ι : Type*} [Fintype ι] {s M : ℝ}
    (hs : 0 < s) {u : (ι → ℂ) → (ι → ℂ)}
    (hu_diff : DifferentiableOn ℂ u (complexStrip ι s))
    (hu_per : IsTwoPiPeriodicOnC u (complexStrip ι s))
    (hu_bd : ∀ z ∈ complexStrip ι s, ‖u z‖ ≤ M) :
    AnalyticOnNhd ℂ u (complexStrip ι s) := by
  intro z hz
  refine AnalyticAt.pi fun i ↦ ?_
  refine analyticOnNhd_of_differentiableOn_complexStrip hs (M := M) ?_ ?_ ?_ z hz
  · intro w hw
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ)
      i).differentiableAt.comp_differentiableWithinAt w (hu_diff w hw)
  · intro w hw k
    exact congrFun (hu_per w hw k) i
  · intro w hw
    exact (norm_le_pi_norm (u w) i).trans (hu_bd w hw)

theorem differentiableOn_jac {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hu : AnalyticOnNhd ℂ u U) :
    DifferentiableOn ℂ (jac u) U := by
  intro z hz
  have hf : DifferentiableAt ℂ (fderiv ℂ u) z := (hu.fderiv_of_isOpen hU z hz).differentiableAt
  exact ((toMatrixCLM ι).differentiableAt.comp z hf).differentiableWithinAt

theorem isTwoPiPeriodicOnC_jac {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    {u : (ι → ℂ) → (ι → ℂ)} (hu_diff : DifferentiableOn ℂ u (complexStrip ι s))
    (hu_per : IsTwoPiPeriodicOnC u (complexStrip ι s)) :
    IsTwoPiPeriodicOnC (jac u) (complexStrip ι s) := by
  intro z hz k
  have hopen := isOpen_complexStrip (ι := ι) s
  have hshift : z + twoPiLatticeComplex k ∈ complexStrip ι s :=
    add_twoPiLatticeComplex_mem_complexStrip hz k
  have hev : (fun w ↦ u (w + twoPiLatticeComplex k)) =ᶠ[𝓝 z] u := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ hu_per w hw k
  have hd : HasFDerivAt (fun w ↦ u (w + twoPiLatticeComplex k))
      (fderiv ℂ u (z + twoPiLatticeComplex k)) z := by
    have h1 := ((hu_diff _ hshift).differentiableAt (hopen.mem_nhds hshift)).hasFDerivAt
    simpa using h1.comp z ((hasFDerivAt_id z).add_const (twoPiLatticeComplex k))
  have hfeq : fderiv ℂ u (z + twoPiLatticeComplex k) = fderiv ℂ u z := by
    rw [← hd.fderiv, hev.fderiv_eq]
  simp [jac, hfeq]

theorem isRealMatOnReal_jac {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} (hs : 0 < s)
    {u : (ι → ℂ) → (ι → ℂ)} (hu_diff : DifferentiableOn ℂ u (complexStrip ι s))
    (hu_real : IsRealVecOnReal u) :
    IsRealMatOnReal (jac u) := by
  intro i j x
  change (jac u (ofRealVec x) i j).im = 0
  have hx : ofRealVec x ∈ complexStrip ι s := ofRealVec_mem_complexStrip hs x
  have hdu : DifferentiableAt ℂ u (ofRealVec x) :=
    (hu_diff _ hx).differentiableAt ((isOpen_complexStrip s).mem_nhds hx)
  rw [jac_apply_eq_fderiv_coord hdu i j]
  have hsingle : (Pi.single j (1 : ℂ) : ι → ℂ) = ofRealVec (Pi.single j (1 : ℝ)) := by
    ext k; by_cases hk : k = j <;> simp [ofRealVec_apply, hk]
  rw [hsingle]
  exact im_fderiv_ofRealVec_eq_zero (hu_real i)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).differentiableAt.comp
      (ofRealVec x) hdu)
    (Pi.single j (1 : ℝ))

/-- Schwarz commutation for the Jacobian: `∂_v (jac u) = jac (∂_v u)`. -/
theorem fderiv_jac_eq_jac_dirDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hu : AnalyticOnNhd ℂ u U) {z : ι → ℂ} (hz : z ∈ U) (v : ι → ℂ) :
    fderiv ℂ (jac u) z v = jac (fun w ↦ fderiv ℂ u w v) z := by
  have hfan : AnalyticAt ℂ (fderiv ℂ u) z := hu.fderiv_of_isOpen hU z hz
  have hfdiff : DifferentiableAt ℂ (fderiv ℂ u) z := hfan.differentiableAt
  have hjac_fd : HasFDerivAt (jac u) ((toMatrixCLM ι).comp (fderiv ℂ (fderiv ℂ u) z)) z :=
    (toMatrixCLM ι).hasFDerivAt.comp z hfdiff.hasFDerivAt
  have hdir_fd : HasFDerivAt (fun w ↦ fderiv ℂ u w v)
      ((ContinuousLinearMap.apply ℂ (ι → ℂ) v).comp (fderiv ℂ (fderiv ℂ u) z)) z :=
    (ContinuousLinearMap.apply ℂ (ι → ℂ) v).hasFDerivAt.comp z hfdiff.hasFDerivAt
  have hsymm := (hu z hz).contDiffAt.isSymmSndFDerivAt_of_omega
  ext i j
  rw [hjac_fd.fderiv, ContinuousLinearMap.comp_apply, toMatrixCLM_apply, LinearMap.toMatrix'_apply,
    jac_apply, hdir_fd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact congrFun (hsymm v (Pi.single j 1)) i

end JacobianCalculus

/-! ### Complexified Hamiltonian gradients, Hessians, Cauchy bounds, and Taylor remainder -/

section HamiltonianCalculus

/-- Angle gradient `∂_θ H` of a complexified Hamiltonian `H : (ι → ℂ) × (ι → ℂ) → ℂ`. -/
noncomputable def gradTheta {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : ι → ℂ :=
  fun i ↦ fderiv ℂ H p (Pi.single i 1, 0)

/-- Action gradient `∂_I H` of a complexified Hamiltonian `H : (ι → ℂ) × (ι → ℂ) → ℂ`. -/
noncomputable def gradAction {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : ι → ℂ :=
  fun i ↦ fderiv ℂ H p (0, Pi.single i 1)

/-- Partial Hessian `∂_{θθ} H`. -/
noncomputable def hessTT {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ fderiv ℂ (gradTheta H) p (Pi.single j 1, 0) i

/-- Partial Hessian `∂_{θI} H` (differentiating `∂_θ H` with respect to `I`). -/
noncomputable def hessTI {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ fderiv ℂ (gradTheta H) p (0, Pi.single j 1) i

/-- Partial Hessian `∂_{Iθ} H` (differentiating `∂_I H` with respect to `θ`). -/
noncomputable def hessIT {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ fderiv ℂ (gradAction H) p (Pi.single j 1, 0) i

/-- Partial Hessian `∂_{II} H`. -/
noncomputable def hessII {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ fderiv ℂ (gradAction H) p (0, Pi.single j 1) i

@[simp]
lemma gradTheta_apply {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) (i : ι) :
    gradTheta H p i = fderiv ℂ H p (Pi.single i 1, 0) := rfl

@[simp]
lemma gradAction_apply {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) (i : ι) :
    gradAction H p i = fderiv ℂ H p (0, Pi.single i 1) := rfl

private lemma pair_decomp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    (v, w) = (∑ i : ι, v i • (Pi.single i (1 : ℂ), (0 : ι → ℂ))) +
      ∑ i : ι, w i • ((0 : ι → ℂ), Pi.single i (1 : ℂ)) := by
  apply Prod.ext <;> ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

/-- Total derivative of `H` in terms of `gradTheta H` and `gradAction H`. -/
theorem fderiv_eq_dot_gradTheta_add_gradAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) (v w : ι → ℂ) :
    fderiv ℂ H p (v, w) =
      (∑ i : ι, gradTheta H p i * v i) + ∑ i : ι, gradAction H p i * w i := by
  conv_lhs => rw [pair_decomp_single v w]
  rw [map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [map_smul, smul_eq_mul, mul_comm]; rfl
  · rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- Chain rule for `z ↦ H (θ z, I z)`. -/
theorem fderiv_comp_pair_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {θ I : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ}
    (hH : DifferentiableAt ℂ H (θ z, I z))
    (hθ : DifferentiableAt ℂ θ z) (hI : DifferentiableAt ℂ I z) (v : ι → ℂ) :
    fderiv ℂ (fun w ↦ H (θ w, I w)) z v =
      (∑ i : ι, gradTheta H (θ z, I z) i * fderiv ℂ θ z v i) +
      ∑ i : ι, gradAction H (θ z, I z) i * fderiv ℂ I z v i := by
  have hd : HasFDerivAt (fun w ↦ H (θ w, I w))
      ((fderiv ℂ H (θ z, I z)).comp ((fderiv ℂ θ z).prod (fderiv ℂ I z))) z :=
    hH.hasFDerivAt.comp z (hθ.hasFDerivAt.prodMk hI.hasFDerivAt)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  exact fderiv_eq_dot_gradTheta_add_gradAction H (θ z, I z) _ _

/-- Analyticity of `gradTheta H` and `gradAction H` from `AnalyticOnNhd ℂ H U`. -/
theorem analyticOnNhd_gradTheta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) : AnalyticOnNhd ℂ (gradTheta H) U := by
  intro p hp
  refine AnalyticAt.pi fun i ↦ ?_
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : ι → ℂ))).analyticAt _).comp
    (hH.fderiv_of_isOpen hU p hp)

theorem analyticOnNhd_gradAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) : AnalyticOnNhd ℂ (gradAction H) U := by
  intro p hp
  refine AnalyticAt.pi fun i ↦ ?_
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ι → ℂ), Pi.single i (1 : ℂ))).analyticAt _).comp
    (hH.fderiv_of_isOpen hU p hp)

/-- Total derivative of `gradTheta H` in terms of `hessTT H` and `hessTI H`. -/
theorem fderiv_gradTheta_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) (v w : ι → ℂ) :
    fderiv ℂ (gradTheta H) p (v, w) = hessTT H p *ᵥ v + hessTI H p *ᵥ w := by
  conv_lhs => rw [pair_decomp_single v w]
  rw [map_add, map_sum, map_sum]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, hessTT, hessTI,
    Matrix.of_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Total derivative of `gradAction H` in terms of `hessIT H` and `hessII H`. -/
theorem fderiv_gradAction_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℂ) × (ι → ℂ) → ℂ) (p : (ι → ℂ) × (ι → ℂ)) (v w : ι → ℂ) :
    fderiv ℂ (gradAction H) p (v, w) = hessIT H p *ᵥ v + hessII H p *ᵥ w := by
  conv_lhs => rw [pair_decomp_single v w]
  rw [map_add, map_sum, map_sum]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, hessIT, hessII,
    Matrix.of_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma fderiv_grad_coord_eq_sndFDeriv {ι : Type*} [Fintype ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U)
    (e₁ e₂ : (ι → ℂ) × (ι → ℂ)) :
    fderiv ℂ (fun q ↦ fderiv ℂ H q e₁) p e₂ = fderiv ℂ (fderiv ℂ H) p e₂ e₁ := by
  have hd : DifferentiableAt ℂ (fderiv ℂ H) p := (hH.fderiv_of_isOpen hU p hp).differentiableAt
  have hcomp : HasFDerivAt (fun q ↦ fderiv ℂ H q e₁)
      ((ContinuousLinearMap.apply ℂ ℂ e₁).comp (fderiv ℂ (fderiv ℂ H) p)) p :=
    (ContinuousLinearMap.apply ℂ ℂ e₁).hasFDerivAt.comp p hd.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma fderiv_gradTheta_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U)
    (e : (ι → ℂ) × (ι → ℂ)) (i : ι) :
    fderiv ℂ (gradTheta H) p e i = fderiv ℂ (fderiv ℂ H) p e (Pi.single i 1, 0) := by
  have hd : DifferentiableAt ℂ (gradTheta H) p :=
    (analyticOnNhd_gradTheta hU hH p hp).differentiableAt
  have hproj : HasFDerivAt (fun q ↦ gradTheta H q i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
        (fderiv ℂ (gradTheta H) p)) p :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt.comp p hd.hasFDerivAt
  have heq : fderiv ℂ (gradTheta H) p e i =
      fderiv ℂ (fun q ↦ fderiv ℂ H q (Pi.single i 1, 0)) p e :=
    (congrArg (fun L : ((ι → ℂ) × (ι → ℂ)) →L[ℂ] ℂ ↦ L e) hproj.fderiv).symm
  rw [heq, fderiv_grad_coord_eq_sndFDeriv hU hH hp]

private lemma fderiv_gradAction_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U)
    (e : (ι → ℂ) × (ι → ℂ)) (i : ι) :
    fderiv ℂ (gradAction H) p e i = fderiv ℂ (fderiv ℂ H) p e (0, Pi.single i 1) := by
  have hd : DifferentiableAt ℂ (gradAction H) p :=
    (analyticOnNhd_gradAction hU hH p hp).differentiableAt
  have hproj : HasFDerivAt (fun q ↦ gradAction H q i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
        (fderiv ℂ (gradAction H) p)) p :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt.comp p hd.hasFDerivAt
  have heq : fderiv ℂ (gradAction H) p e i =
      fderiv ℂ (fun q ↦ fderiv ℂ H q (0, Pi.single i 1)) p e :=
    (congrArg (fun L : ((ι → ℂ) × (ι → ℂ)) →L[ℂ] ℂ ↦ L e) hproj.fderiv).symm
  rw [heq, fderiv_grad_coord_eq_sndFDeriv hU hH hp]

/-- Symmetry of the partial Hessians of a complex-analytic Hamiltonian. -/
theorem hessTT_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U) :
    (hessTT H p)ᵀ = hessTT H p := by
  have hsymm := (hH p hp).contDiffAt.isSymmSndFDerivAt_of_omega
  ext i j
  simp only [Matrix.transpose_apply, hessTT, Matrix.of_apply]
  rw [fderiv_gradTheta_entry hU hH hp, fderiv_gradTheta_entry hU hH hp]
  exact hsymm _ _

theorem hessII_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U) :
    (hessII H p)ᵀ = hessII H p := by
  have hsymm := (hH p hp).contDiffAt.isSymmSndFDerivAt_of_omega
  ext i j
  simp only [Matrix.transpose_apply, hessII, Matrix.of_apply]
  rw [fderiv_gradAction_entry hU hH hp, fderiv_gradAction_entry hU hH hp]
  exact hsymm _ _

theorem hessTI_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {U : Set ((ι → ℂ) × (ι → ℂ))} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ H U) {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ U) :
    (hessTI H p)ᵀ = hessIT H p := by
  have hsymm := (hH p hp).contDiffAt.isSymmSndFDerivAt_of_omega
  ext i j
  simp only [Matrix.transpose_apply, hessTI, hessIT, Matrix.of_apply]
  rw [fderiv_gradTheta_entry hU hH hp, fderiv_gradAction_entry hU hH hp]
  exact hsymm _ _

/-- Chain rule for the Jacobian of `z ↦ gradTheta H (θ z, I z)`. -/
theorem jac_gradTheta_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {θ I : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ}
    (hH : DifferentiableAt ℂ (gradTheta H) (θ z, I z))
    (hθ : DifferentiableAt ℂ θ z) (hI : DifferentiableAt ℂ I z) :
    jac (fun w ↦ gradTheta H (θ w, I w)) z =
      hessTT H (θ z, I z) * jac θ z + hessTI H (θ z, I z) * jac I z := by
  have hd := hH.hasFDerivAt.comp z (hθ.hasFDerivAt.prodMk hI.hasFDerivAt)
  have hcomp : (fun w ↦ gradTheta H (θ w, I w)) = gradTheta H ∘ fun x ↦ (θ x, I x) := rfl
  ext i j
  rw [jac_apply, hcomp, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderiv_gradTheta_apply]
  have h1 : (hessTT H (θ z, I z) * jac θ z + hessTI H (θ z, I z) * jac I z) i j =
      ((hessTT H (θ z, I z) * jac θ z + hessTI H (θ z, I z) * jac I z) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  rw [h1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jac_mulVec, jac_mulVec]

/-- Chain rule for the Jacobian of `z ↦ gradAction H (θ z, I z)`. -/
theorem jac_gradAction_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} {θ I : (ι → ℂ) → (ι → ℂ)} {z : ι → ℂ}
    (hH : DifferentiableAt ℂ (gradAction H) (θ z, I z))
    (hθ : DifferentiableAt ℂ θ z) (hI : DifferentiableAt ℂ I z) :
    jac (fun w ↦ gradAction H (θ w, I w)) z =
      hessIT H (θ z, I z) * jac θ z + hessII H (θ z, I z) * jac I z := by
  have hd := hH.hasFDerivAt.comp z (hθ.hasFDerivAt.prodMk hI.hasFDerivAt)
  have hcomp : (fun w ↦ gradAction H (θ w, I w)) = gradAction H ∘ fun x ↦ (θ x, I x) := rfl
  ext i j
  rw [jac_apply, hcomp, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderiv_gradAction_apply]
  have h1 : (hessIT H (θ z, I z) * jac θ z + hessII H (θ z, I z) * jac I z) i j =
      ((hessIT H (θ z, I z) * jac θ z + hessII H (θ z, I z) * jac I z) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  rw [h1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jac_mulVec, jac_mulVec]

/-- Angle periodicity of `gradTheta H`, `gradAction H`, and `hessII H`. -/
theorem grad_hessII_twoPiPeriodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s r : ℝ} {y₀ : ι → ℝ} {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH_an : AnalyticOnNhd ℂ H (complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r))
    (hH_per : ∀ θ ∈ complexStrip ι s, ∀ y ∈ Metric.ball (ofRealVec y₀) r, ∀ k : ι → ℤ,
      H (θ + twoPiLatticeComplex k, y) = H (θ, y))
    {θ y : ι → ℂ} (hθ : θ ∈ complexStrip ι s) (hy : y ∈ Metric.ball (ofRealVec y₀) r)
    (k : ι → ℤ) :
    gradTheta H (θ + twoPiLatticeComplex k, y) = gradTheta H (θ, y) ∧
    gradAction H (θ + twoPiLatticeComplex k, y) = gradAction H (θ, y) ∧
    hessII H (θ + twoPiLatticeComplex k, y) = hessII H (θ, y) := by
  have hU_open : IsOpen (complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r) :=
    (isOpen_complexStrip s).prod Metric.isOpen_ball
  have hshift_eq : ∀ q ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r,
      H (q.1 + twoPiLatticeComplex k, q.2) = H q := fun q hq ↦ hH_per q.1 hq.1 q.2 hq.2 k
  have hshift_fun : (fun w : (ι → ℂ) × (ι → ℂ) ↦ (w.1 + twoPiLatticeComplex k, w.2)) =
      fun w ↦ w + (twoPiLatticeComplex k, (0 : ι → ℂ)) := by
    ext w <;> simp
  have hf_eq : ∀ q ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r,
      fderiv ℂ H (q.1 + twoPiLatticeComplex k, q.2) = fderiv ℂ H q := by
    intro q hq
    have hq' : (q.1 + twoPiLatticeComplex k, q.2) ∈
        complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r :=
      ⟨add_twoPiLatticeComplex_mem_complexStrip hq.1 k, hq.2⟩
    have hev : (H ∘ fun w : (ι → ℂ) × (ι → ℂ) ↦ (w.1 + twoPiLatticeComplex k, w.2)) =ᶠ[𝓝 q] H :=
      Filter.eventually_of_mem (hU_open.mem_nhds hq) hshift_eq
    have h1 := (hH_an _ hq').differentiableAt.hasFDerivAt
    have hmap : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ (w.1 + twoPiLatticeComplex k, w.2))
        (ContinuousLinearMap.id ℂ ((ι → ℂ) × (ι → ℂ))) q := by
      rw [hshift_fun]
      exact (hasFDerivAt_id q).add_const (twoPiLatticeComplex k, (0 : ι → ℂ))
    have hd := h1.comp q hmap
    rw [ContinuousLinearMap.comp_id] at hd
    rw [← hd.fderiv, hev.fderiv_eq]
  have hp : (θ, y) ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r := ⟨hθ, hy⟩
  have hgt : gradTheta H (θ + twoPiLatticeComplex k, y) = gradTheta H (θ, y) := by
    ext i; simp [gradTheta, hf_eq (θ, y) hp]
  have hga : gradAction H (θ + twoPiLatticeComplex k, y) = gradAction H (θ, y) := by
    ext i; simp [gradAction, hf_eq (θ, y) hp]
  have hga_eq : ∀ q ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r,
      gradAction H (q.1 + twoPiLatticeComplex k, q.2) = gradAction H q := by
    intro q hq; ext i; simp [gradAction, hf_eq q hq]
  have hga_an := analyticOnNhd_gradAction hU_open hH_an
  have hp' : (θ + twoPiLatticeComplex k, y) ∈
      complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r :=
    ⟨add_twoPiLatticeComplex_mem_complexStrip hθ k, hy⟩
  have hev2 : (gradAction H ∘ fun w : (ι → ℂ) × (ι → ℂ) ↦ (w.1 + twoPiLatticeComplex k, w.2))
      =ᶠ[𝓝 (θ, y)] gradAction H :=
    Filter.eventually_of_mem (hU_open.mem_nhds hp) hga_eq
  have h1' := (hga_an _ hp').differentiableAt.hasFDerivAt
  have hmap' : HasFDerivAt (fun w : (ι → ℂ) × (ι → ℂ) ↦ (w.1 + twoPiLatticeComplex k, w.2))
      (ContinuousLinearMap.id ℂ ((ι → ℂ) × (ι → ℂ))) (θ, y) := by
    rw [hshift_fun]
    exact (hasFDerivAt_id (θ, y)).add_const (twoPiLatticeComplex k, (0 : ι → ℂ))
  have hd2 := h1'.comp (θ, y) hmap'
  rw [ContinuousLinearMap.comp_id] at hd2
  have hfd2 : fderiv ℂ (gradAction H) (θ + twoPiLatticeComplex k, y) =
      fderiv ℂ (gradAction H) (θ, y) := by
    rw [← hd2.fderiv, hev2.fderiv_eq]
  refine ⟨hgt, hga, ?_⟩
  ext i j; simp [hessII, hfd2]

private lemma im_fderiv_prod_real_eq_zero {ι : Type*} [Fintype ι]
    {G : (ι → ℂ) × (ι → ℂ) → ℂ} {r : ℝ} {y₀ : ι → ℝ}
    (hG_real : ∀ θ : ι → ℝ, ∀ y ∈ Metric.ball y₀ r, (G (ofRealVec θ, ofRealVec y)).im = 0)
    {θ y : ι → ℝ} (hy : y ∈ Metric.ball y₀ r)
    (hdiff : DifferentiableAt ℂ G (ofRealVec θ, ofRealVec y))
    (v w : ι → ℝ) :
    (fderiv ℂ G (ofRealVec θ, ofRealVec y) (ofRealVec v, ofRealVec w)).im = 0 := by
  let γ : ℝ → (ι → ℂ) × (ι → ℂ) := fun t ↦ (ofRealVec (θ + t • v), ofRealVec (y + t • w))
  have hγ : HasDerivAt γ (ofRealVec v, ofRealVec w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ofRealVec (θ + t • v)) (ofRealVec v) 0 := by
      have hf : (fun t : ℝ ↦ ofRealVec (θ + t • v)) = fun t ↦ ofRealVec θ + t • ofRealVec v := by
        ext t i; simp [ofRealVec_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [hf]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ofRealVec v) |>.const_add (ofRealVec θ)
    have h2 : HasDerivAt (fun t : ℝ ↦ ofRealVec (y + t • w)) (ofRealVec w) 0 := by
      have hf : (fun t : ℝ ↦ ofRealVec (y + t • w)) = fun t ↦ ofRealVec y + t • ofRealVec w := by
        ext t i; simp [ofRealVec_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [hf]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ofRealVec w) |>.const_add (ofRealVec y)
    exact h1.prodMk h2
  have hcomp : HasDerivAt (G ∘ γ)
      (fderiv ℂ G (ofRealVec θ, ofRealVec y) (ofRealVec v, ofRealVec w)) 0 := by
    have hγ0 : γ 0 = (ofRealVec θ, ofRealVec y) := by simp [γ]
    have hd : HasFDerivAt G ((fderiv ℂ G (ofRealVec θ, ofRealVec y)).restrictScalars ℝ) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt.restrictScalars ℝ
    exact hd.comp_hasDerivAt 0 hγ
  have him : HasDerivAt (fun t : ℝ ↦ ((G ∘ γ) t).im)
      ((fderiv ℂ G (ofRealVec θ, ofRealVec y) (ofRealVec v, ofRealVec w)).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hcont : Continuous (fun t : ℝ ↦ y + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • w ∈ Metric.ball y₀ r := by
    have h0 : y + (0 : ℝ) • w ∈ Metric.ball y₀ r := by simpa using hy
    exact hcont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0)
  have hev0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ ((G ∘ γ) t).im := by
    filter_upwards [hmem_nhds] with t ht
    exact (hG_real (θ + t • v) (y + t • w) ht).symm
  exact (him.congr_of_eventuallyEq hev0).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- Reality of `gradTheta H`, `gradAction H`, and `hessII H` on real inputs. -/
theorem grad_hessII_real_on_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s r : ℝ} (hs : 0 < s) {y₀ : ι → ℝ} {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH_an : AnalyticOnNhd ℂ H (complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r))
    (hH_real : ∀ θ : ι → ℝ, ∀ y ∈ Metric.ball y₀ r, (H (ofRealVec θ, ofRealVec y)).im = 0)
    {θ y : ι → ℝ} (hy : y ∈ Metric.ball y₀ r) :
    (∀ i, (gradTheta H (ofRealVec θ, ofRealVec y) i).im = 0) ∧
    (∀ i, (gradAction H (ofRealVec θ, ofRealVec y) i).im = 0) ∧
    IsRealMatrix (hessII H (ofRealVec θ, ofRealVec y)) := by
  have hU_open : IsOpen (complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r) :=
    (isOpen_complexStrip s).prod Metric.isOpen_ball
  have hmem : ∀ θ' : ι → ℝ, ∀ y' ∈ Metric.ball y₀ r,
      (ofRealVec θ', ofRealVec y') ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r := by
    intro θ' y' hy'
    refine ⟨ofRealVec_mem_complexStrip hs θ', ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy' ⊢
    have hsub : ofRealVec y' - ofRealVec y₀ = ofRealVec (y' - y₀) := by
      ext i; simp [ofRealVec_apply]
    rw [hsub, norm_ofRealVec]
    exact hy'
  have hsingle : ∀ j : ι, (Pi.single j (1 : ℂ) : ι → ℂ) = ofRealVec (Pi.single j (1 : ℝ)) := by
    intro j; ext k; by_cases hk : k = j <;> simp [ofRealVec_apply, hk]
  have hzero : (0 : ι → ℂ) = ofRealVec (0 : ι → ℝ) := by ext k; simp [ofRealVec_apply]
  have hgt : ∀ θ' : ι → ℝ, ∀ y' ∈ Metric.ball y₀ r, ∀ i,
      (gradTheta H (ofRealVec θ', ofRealVec y') i).im = 0 := by
    intro θ' y' hy' i
    rw [gradTheta_apply, hsingle i, hzero]
    exact im_fderiv_prod_real_eq_zero hH_real hy'
      (hH_an _ (hmem θ' y' hy')).differentiableAt (Pi.single i 1) 0
  have hga : ∀ θ' : ι → ℝ, ∀ y' ∈ Metric.ball y₀ r, ∀ i,
      (gradAction H (ofRealVec θ', ofRealVec y') i).im = 0 := by
    intro θ' y' hy' i
    rw [gradAction_apply, hsingle i, hzero]
    exact im_fderiv_prod_real_eq_zero hH_real hy'
      (hH_an _ (hmem θ' y' hy')).differentiableAt 0 (Pi.single i 1)
  refine ⟨hgt θ y hy, hga θ y hy, fun i j ↦ ?_⟩
  have hga_an := analyticOnNhd_gradAction hU_open hH_an
  have hdiff_ga : DifferentiableAt ℂ (gradAction H) (ofRealVec θ, ofRealVec y) :=
    (hga_an _ (hmem θ y hy)).differentiableAt
  have hproj : HasFDerivAt (fun q ↦ gradAction H q i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).comp
        (fderiv ℂ (gradAction H) (ofRealVec θ, ofRealVec y))) (ofRealVec θ, ofRealVec y) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt.comp
      (ofRealVec θ, ofRealVec y) hdiff_ga.hasFDerivAt
  have hcoord_eq : hessII H (ofRealVec θ, ofRealVec y) i j =
      fderiv ℂ (fun q ↦ gradAction H q i) (ofRealVec θ, ofRealVec y) (0, Pi.single j 1) := by
    change fderiv ℂ (gradAction H) (ofRealVec θ, ofRealVec y) (0, Pi.single j 1) i = _
    exact (congrArg (fun L : ((ι → ℂ) × (ι → ℂ)) →L[ℂ] ℂ ↦ L (0, Pi.single j 1))
      hproj.fderiv).symm
  rw [hcoord_eq, hsingle j, hzero]
  exact im_fderiv_prod_real_eq_zero (fun θ' y' hy' ↦ hga θ' y' hy' i) hy
    hproj.differentiableAt 0 (Pi.single j 1)

/-- Ball inclusion inside a product of a complex strip and an action ball. -/
lemma ball_subset_complexStrip_prod_ball {ι : Type*} [Fintype ι]
    {s₀ r₀ s₁ r₁ ρ : ℝ} {y₀ : ι → ℝ} {p : (ι → ℂ) × (ι → ℂ)}
    (hp : p ∈ complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁)
    (hρs : ρ ≤ s₀ - s₁) (hρr : ρ ≤ r₀ - r₁) :
    Metric.ball p ρ ⊆ complexStrip ι s₀ ×ˢ Metric.ball (ofRealVec y₀) r₀ := by
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  refine ⟨?_, ?_⟩
  · have hq1 : q.1 ∈ Metric.ball p.1 (s₀ - s₁) := by
      rw [Metric.mem_ball]; exact hq.1.trans_le hρs
    have hp1 : p.1 ∈ complexStrip ι (s₀ - (s₀ - s₁)) := by
      simpa [sub_sub_cancel] using hp.1
    exact ball_subset_complexStrip hp1 hq1
  · have hp2 : p.2 ∈ Metric.ball (ofRealVec y₀) r₁ := hp.2
    rw [Metric.mem_ball] at hp2 ⊢
    calc
      dist q.2 (ofRealVec y₀) ≤ dist q.2 p.2 + dist p.2 (ofRealVec y₀) := dist_triangle _ _ _
      _ < ρ + r₁ := add_lt_add hq.2 hp2
      _ ≤ r₀ := by linarith

/-- Convexity of `complexStrip ι s` over `ℝ`. -/
lemma convex_complexStrip {ι : Type*} (s : ℝ) : Convex ℝ (complexStrip ι s) := by
  intro x hx y hy a b ha hb hab i
  have h1 : (a • x + b • y) i = (a : ℂ) * x i + (b : ℂ) * y i := by
    simp [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  simp only [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  calc
    |a * (x i).im + b * (y i).im| ≤ |a * (x i).im| + |b * (y i).im| := abs_add_le _ _
    _ = a * |(x i).im| + b * |(y i).im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * s + b * s := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy i
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hx i
          · exact add_lt_add (mul_lt_mul_of_pos_left (hx i) ha')
              (mul_lt_mul_of_pos_left (hy i) hb')
    _ = s := by rw [← add_mul, hab, one_mul]

/-- General quadratic Taylor remainder on a convex open set from a second-derivative bound. -/
theorem norm_taylor_remainder_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g : E → F} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg'_diff : DifferentiableOn ℂ (fderiv ℂ g) U)
    (hbd2 : ∀ z ∈ U, ‖fderiv ℂ (fderiv ℂ g) z‖ ≤ C₂)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    ‖g q - g p - fderiv ℂ g p (q - p)‖ ≤ C₂ * ‖q - p‖ ^ 2 := by
  have hseg_sub : segment ℝ p q ⊆ U := hU_conv.segment_subset hp hq
  have hg'_lip : ∀ z ∈ segment ℝ p q,
      ‖(fderiv ℂ g z).restrictScalars ℝ - (fderiv ℂ g p).restrictScalars ℝ‖ ≤ C₂ * ‖q - p‖ := by
    intro z hz
    have hzU : z ∈ U := hseg_sub hz
    have hnorm_restrict :
        ‖(fderiv ℂ g z).restrictScalars ℝ - (fderiv ℂ g p).restrictScalars ℝ‖ =
          ‖fderiv ℂ g z - fderiv ℂ g p‖ := by
      have hsub : (fderiv ℂ g z).restrictScalars ℝ - (fderiv ℂ g p).restrictScalars ℝ =
          (fderiv ℂ g z - fderiv ℂ g p).restrictScalars ℝ := rfl
      rw [hsub, ContinuousLinearMap.norm_restrictScalars]
    rw [hnorm_restrict]
    have hmvt := hU_conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℂ g) (C := C₂)
      (fun w hw ↦ ((hg'_diff w hw).differentiableAt (hU_open.mem_nhds hw)).restrictScalars ℝ)
      (fun w hw ↦ by
        have hd := (hg'_diff w hw).differentiableAt (hU_open.mem_nhds hw)
        rw [hd.hasFDerivAt.restrictScalars ℝ |>.fderiv,
          ContinuousLinearMap.norm_restrictScalars]
        exact hbd2 w hw)
      hp hzU
    have hzx : ‖z - p‖ ≤ ‖q - p‖ := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hEq : a • p + b • q - p = b • (q - p) := by
        calc
          a • p + b • q - p = a • p + b • q - (a + b) • p := by rw [hab, one_smul]
          _ = a • p + b • q - (a • p + b • p) := by rw [add_smul]
          _ = b • q - b • p := by abel
          _ = b • (q - p) := (smul_sub b q p).symm
      rw [hEq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hzx hC₂)
  have hmvt2 := (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := g) (f' := fun z ↦ (fderiv ℂ g z).restrictScalars ℝ)
    (φ := (fderiv ℂ g p).restrictScalars ℝ) (C := C₂ * ‖q - p‖)
    (fun z hz ↦
      (((hg_diff z (hseg_sub hz)).differentiableAt
        (hU_open.mem_nhds (hseg_sub hz))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hg'_lip (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [sq, mul_assoc] using hmvt2

/-- Uniform Cauchy derivative bounds, Lipschitz Hessian bound, and quadratic Taylor remainders for
a bounded complex-analytic Hamiltonian on a shrunken strip-ball product. -/
theorem hamiltonian_cauchy_and_taylor_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s₀ r₀ s₁ r₁ M_H : ℝ} (hs : s₁ < s₀) (hr : r₁ < r₀)
    (hM : 0 ≤ M_H) {y₀ : ι → ℝ} {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH_an : AnalyticOnNhd ℂ H (complexStrip ι s₀ ×ˢ Metric.ball (ofRealVec y₀) r₀))
    (hH_bd : ∀ p ∈ complexStrip ι s₀ ×ˢ Metric.ball (ofRealVec y₀) r₀, ‖H p‖ ≤ M_H) :
    let ρ := min (s₀ - s₁) (r₀ - r₁)
    let U₁ := complexStrip ι s₁ ×ˢ Metric.ball (ofRealVec y₀) r₁
    0 < ρ ∧
    (∀ p ∈ U₁, ‖gradTheta H p‖ ≤ 3 * M_H / ρ ∧ ‖gradAction H p‖ ≤ 3 * M_H / ρ) ∧
    (∀ p ∈ U₁, ‖hessTT H p‖ ≤ 9 * M_H / ρ ^ 2 ∧ ‖hessTI H p‖ ≤ 9 * M_H / ρ ^ 2 ∧
      ‖hessIT H p‖ ≤ 9 * M_H / ρ ^ 2 ∧ ‖hessII H p‖ ≤ 9 * M_H / ρ ^ 2) ∧
    (∀ p ∈ U₁, ∀ q ∈ U₁, ‖hessII H q - hessII H p‖ ≤ (27 * M_H / ρ ^ 3) * ‖q - p‖) ∧
    (∀ p ∈ U₁, ∀ q ∈ U₁,
      ‖gradAction H q - gradAction H p -
        (hessIT H p *ᵥ (q.1 - p.1) + hessII H p *ᵥ (q.2 - p.2))‖ ≤
        (27 * M_H / ρ ^ 3) * ‖q - p‖ ^ 2) ∧
    (∀ p ∈ U₁, ∀ q ∈ U₁,
      ‖gradTheta H q - gradTheta H p -
        (hessTT H p *ᵥ (q.1 - p.1) + hessTI H p *ᵥ (q.2 - p.2))‖ ≤
        (27 * M_H / ρ ^ 3) * ‖q - p‖ ^ 2) := by
  intro ρ U₁
  have hρ_pos : 0 < ρ := lt_min (sub_pos.mpr hs) (sub_pos.mpr hr)
  have hρ3_pos : 0 < ρ / 3 := by positivity
  let U0 := complexStrip ι s₀ ×ˢ Metric.ball (ofRealVec y₀) r₀
  let Ua := complexStrip ι (s₁ + 2 * (ρ / 3)) ×ˢ Metric.ball (ofRealVec y₀) (r₁ + 2 * (ρ / 3))
  let Ub := complexStrip ι (s₁ + ρ / 3) ×ˢ Metric.ball (ofRealVec y₀) (r₁ + ρ / 3)
  have hU0_open : IsOpen U0 := (isOpen_complexStrip s₀).prod Metric.isOpen_ball
  have hUb_open : IsOpen Ub := (isOpen_complexStrip _).prod Metric.isOpen_ball
  have hU1_open : IsOpen U₁ := (isOpen_complexStrip s₁).prod Metric.isOpen_ball
  have hU1_conv : Convex ℝ U₁ := (convex_complexStrip s₁).prod (convex_ball _ _)
  have hUa_sub : Ua ⊆ U0 := Set.prod_mono
    (complexStrip_mono (by have := min_le_left (s₀ - s₁) (r₀ - r₁); linarith))
    (Metric.ball_subset_ball (by have := min_le_right (s₀ - s₁) (r₀ - r₁); linarith))
  have hUb_sub : Ub ⊆ Ua := Set.prod_mono
    (complexStrip_mono (by linarith)) (Metric.ball_subset_ball (by linarith))
  have hU1_sub : U₁ ⊆ Ub := Set.prod_mono
    (complexStrip_mono (by linarith)) (Metric.ball_subset_ball (by linarith))
  have hgt_an0 := analyticOnNhd_gradTheta hU0_open hH_an
  have hga_an0 := analyticOnNhd_gradAction hU0_open hH_an
  -- Step 1: ‖gradTheta H p‖, ‖gradAction H p‖ ≤ 3 * M_H / ρ on Ua
  have hgrad_Ua : ∀ p ∈ Ua, ‖gradTheta H p‖ ≤ 3 * M_H / ρ ∧ ‖gradAction H p‖ ≤ 3 * M_H / ρ := by
    intro p hp
    have hball : Metric.ball p (ρ / 3) ⊆ U0 :=
      ball_subset_complexStrip_prod_ball hp
        (by have := min_le_left (s₀ - s₁) (r₀ - r₁); linarith)
        (by have := min_le_right (s₀ - s₁) (r₀ - r₁); linarith)
    have hfd := norm_fderiv_le_of_ball_subset hρ3_pos hM hball hH_an.differentiableOn hH_bd
    have hdiv : M_H / (ρ / 3) = 3 * M_H / ρ := by ring
    rw [hdiv] at hfd
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_,
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
    · rw [gradTheta_apply]
      have hsingle : ‖((Pi.single i (1 : ℂ) : ι → ℂ), (0 : ι → ℂ))‖ ≤ 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          by_cases h : j = i <;> simp [h]
      exact ((fderiv ℂ H p).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hsingle).trans hfd)
    · rw [gradAction_apply]
      have hsingle : ‖((0 : ι → ℂ), (Pi.single i (1 : ℂ) : ι → ℂ))‖ ≤ 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          by_cases h : j = i <;> simp [h]
      exact ((fderiv ℂ H p).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hsingle).trans hfd)
  -- Step 2: ‖fderiv ℂ (gradTheta H) p‖, ‖fderiv ℂ (gradAction H) p‖ ≤ 9 * M_H / ρ^2 on Ub
  have hfd_grad_Ub : ∀ p ∈ Ub,
      ‖fderiv ℂ (gradTheta H) p‖ ≤ 9 * M_H / ρ ^ 2 ∧
      ‖fderiv ℂ (gradAction H) p‖ ≤ 9 * M_H / ρ ^ 2 := by
    intro p hp
    have hball : Metric.ball p (ρ / 3) ⊆ Ua :=
      ball_subset_complexStrip_prod_ball hp (by linarith) (by linarith)
    have hdiv : (3 * M_H / ρ) / (ρ / 3) = 9 * M_H / ρ ^ 2 := by
      field_simp [hρ_pos.ne']; ring
    have h1 := norm_fderiv_le_of_ball_subset hρ3_pos (by positivity : 0 ≤ 3 * M_H / ρ) hball
      (hgt_an0.mono hUa_sub).differentiableOn (fun q hq ↦ (hgrad_Ua q hq).1)
    have h2 := norm_fderiv_le_of_ball_subset hρ3_pos (by positivity : 0 ≤ 3 * M_H / ρ) hball
      (hga_an0.mono hUa_sub).differentiableOn (fun q hq ↦ (hgrad_Ua q hq).2)
    rw [hdiv] at h1 h2
    exact ⟨h1, h2⟩
  -- Step 3: ‖fderiv ℂ (fderiv ℂ (grad*)) p‖ ≤ 27 * M_H / ρ^3 on U1
  have hfd2_U1 : ∀ p ∈ U₁,
      ‖fderiv ℂ (fderiv ℂ (gradTheta H)) p‖ ≤ 27 * M_H / ρ ^ 3 ∧
      ‖fderiv ℂ (fderiv ℂ (gradAction H)) p‖ ≤ 27 * M_H / ρ ^ 3 := by
    intro p hp
    have hball : Metric.ball p (ρ / 3) ⊆ Ub :=
      ball_subset_complexStrip_prod_ball hp (by linarith) (by linarith)
    have hdiv : (9 * M_H / ρ ^ 2) / (ρ / 3) = 27 * M_H / ρ ^ 3 := by
      field_simp [hρ_pos.ne']; ring
    have h1 := norm_fderiv_le_of_ball_subset hρ3_pos (by positivity : 0 ≤ 9 * M_H / ρ ^ 2) hball
      ((hgt_an0.mono (hUb_sub.trans hUa_sub)).fderiv_of_isOpen hUb_open).differentiableOn
      (fun q hq ↦ (hfd_grad_Ub q hq).1)
    have h2 := norm_fderiv_le_of_ball_subset hρ3_pos (by positivity : 0 ≤ 9 * M_H / ρ ^ 2) hball
      ((hga_an0.mono (hUb_sub.trans hUa_sub)).fderiv_of_isOpen hUb_open).differentiableOn
      (fun q hq ↦ (hfd_grad_Ub q hq).2)
    rw [hdiv] at h1 h2
    exact ⟨h1, h2⟩
  -- Bound each Hessian block by ‖fderiv ℂ (grad*) p‖
  have hhess_le : ∀ p,
      ‖hessTT H p‖ ≤ ‖fderiv ℂ (gradTheta H) p‖ ∧
      ‖hessTI H p‖ ≤ ‖fderiv ℂ (gradTheta H) p‖ ∧
      ‖hessIT H p‖ ≤ ‖fderiv ℂ (gradAction H) p‖ ∧
      ‖hessII H p‖ ≤ ‖fderiv ℂ (gradAction H) p‖ := by
    intro p
    have mk_le : ∀ (M : Matrix ι ι ℂ) (L : ((ι → ℂ) × (ι → ℂ)) →L[ℂ] (ι → ℂ))
        (hM : ∀ v : ι → ℂ, ‖M *ᵥ v‖ ≤ ‖L‖ * ‖v‖), ‖M‖ ≤ ‖L‖ := by
      intro M L hM
      rw [Matrix.linfty_opNorm_eq_opNorm]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) hM
    refine ⟨mk_le _ _ fun v ↦ ?_, mk_le _ _ fun v ↦ ?_,
            mk_le _ _ fun v ↦ ?_, mk_le _ _ fun v ↦ ?_⟩
    · have h := fderiv_gradTheta_apply H p v 0
      simp only [Matrix.mulVec_zero, add_zero] at h
      rw [← h]
      exact ((fderiv ℂ (gradTheta H) p).le_opNorm (v, 0)).trans (by simp [Prod.norm_def])
    · have h := fderiv_gradTheta_apply H p 0 v
      simp only [Matrix.mulVec_zero, zero_add] at h
      rw [← h]
      exact ((fderiv ℂ (gradTheta H) p).le_opNorm (0, v)).trans (by simp [Prod.norm_def])
    · have h := fderiv_gradAction_apply H p v 0
      simp only [Matrix.mulVec_zero, add_zero] at h
      rw [← h]
      exact ((fderiv ℂ (gradAction H) p).le_opNorm (v, 0)).trans (by simp [Prod.norm_def])
    · have h := fderiv_gradAction_apply H p 0 v
      simp only [Matrix.mulVec_zero, zero_add] at h
      rw [← h]
      exact ((fderiv ℂ (gradAction H) p).le_opNorm (0, v)).trans (by simp [Prod.norm_def])
  refine ⟨hρ_pos, fun p hp ↦ hgrad_Ua p (hUb_sub (hU1_sub hp)), fun p hp ↦ ?_,
    fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hb := hfd_grad_Ub p (hU1_sub hp)
    have hh := hhess_le p
    exact ⟨hh.1.trans hb.1, hh.2.1.trans hb.1, hh.2.2.1.trans hb.2, hh.2.2.2.trans hb.2⟩
  · -- Lipschitz bound for hessII H
    have hdiff_sub : ‖hessII H q - hessII H p‖ ≤
        ‖fderiv ℂ (gradAction H) q - fderiv ℂ (gradAction H) p‖ := by
      rw [Matrix.linfty_opNorm_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖(hessII H q - hessII H p) *ᵥ v‖ ≤ _
      have h1 := fderiv_gradAction_apply H q 0 v
      have h2 := fderiv_gradAction_apply H p 0 v
      simp only [Matrix.mulVec_zero, zero_add] at h1 h2
      rw [Matrix.sub_mulVec, ← h1, ← h2, ← sub_apply]
      exact ((fderiv ℂ (gradAction H) q - fderiv ℂ (gradAction H) p).le_opNorm (0, v)).trans
        (by simp [Prod.norm_def])
    have hmvt := hU1_conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℂ (gradAction H)) (C := 27 * M_H / ρ ^ 3)
      (fun w hw ↦ (((hga_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).fderiv_of_isOpen
        hU1_open w hw).differentiableAt).restrictScalars ℝ)
      (fun w hw ↦ by
        have hd := ((hga_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).fderiv_of_isOpen
          hU1_open w hw).differentiableAt
        rw [hd.hasFDerivAt.restrictScalars ℝ |>.fderiv,
          ContinuousLinearMap.norm_restrictScalars]
        exact (hfd2_U1 w hw).2)
      hp hq
    exact hdiff_sub.trans hmvt
  · -- Quadratic Taylor remainder for gradAction H
    have htay := norm_taylor_remainder_le hU1_open hU1_conv
      (C₂ := 27 * M_H / ρ ^ 3) (by positivity)
      (hga_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).differentiableOn
      ((hga_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).fderiv_of_isOpen
        hU1_open).differentiableOn
      (fun z hz ↦ (hfd2_U1 z hz).2) hp hq
    have hlin : fderiv ℂ (gradAction H) p (q - p) =
        hessIT H p *ᵥ (q.1 - p.1) + hessII H p *ᵥ (q.2 - p.2) :=
      fderiv_gradAction_apply H p (q.1 - p.1) (q.2 - p.2)
    rwa [hlin] at htay
  · -- Quadratic Taylor remainder for gradTheta H
    have htay := norm_taylor_remainder_le hU1_open hU1_conv
      (C₂ := 27 * M_H / ρ ^ 3) (by positivity)
      (hgt_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).differentiableOn
      ((hgt_an0.mono (hU1_sub.trans (hUb_sub.trans hUa_sub))).fderiv_of_isOpen
        hU1_open).differentiableOn
      (fun z hz ↦ (hfd2_U1 z hz).1) hp hq
    have hlin : fderiv ℂ (gradTheta H) p (q - p) =
        hessTT H p *ᵥ (q.1 - p.1) + hessTI H p *ᵥ (q.2 - p.2) :=
      fderiv_gradTheta_apply H p (q.1 - p.1) (q.2 - p.2)
    rwa [hlin] at htay

end HamiltonianCalculus

end

end Dynamics
