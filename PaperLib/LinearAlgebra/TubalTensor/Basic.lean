module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Third-Order Tubal Tensor Algebra, Mode-t Gradients, Mode-3 DFT, and Mode-3 LTNN

This module develops the core multilinear and spectral calculus of third-order tensors
`TubalTensor.Tensor3 R I₁ I₂ I₃ := Fin I₁ → Fin I₂ → Fin I₃ → R` inside `namespace TubalTensor`:

1. **Canonical multiway array bridge, slices, tube fibers, and mode-`n` unfoldings**:
   `TubalTensor.tensor3EquivPi` and `TubalTensor.tensor3LinearEquivPi` identify `Tensor3 R I₁ I₂ I₃`
   with the canonical multiway coordinate arrays of `PaperLib.LinearAlgebra.TensorProduct`, while
   `frontalSlice`, `horizontalSlice`, `lateralSlice`, `tubeFiber`, `mode1Unfold`–`mode3Unfold`, and
   `mode1Fold`–`mode3Fold` provide Kolda–Bader matricizations with exact Frobenius inner-product and
   norm isometries (`frobInner`, `frobNorm`, `tensor3EuclideanLinearEquiv`).
2. **Mode-1, mode-2, and mode-3 matrix–tensor products**:
   `mode1Prod`, `mode2Prod`, `mode3Prod`, unfolded matrix identities (`mode3Unfold_mode3Prod`),
   Frobenius inner-product adjointness, and norm preservation under `Matrix.IsOrthonormalCols`
   (`frobNorm_mode3Prod_of_isOrthonormalCols` and `tubeFiber_norm_mode3Prod_of_isOrthonormalCols`).
3. **Periodic circulant differences, mode-`t` gradients, and Helmholtz variational inversion**:
   `circDiffMatrix`, `modeGrad`, `modeGradTranspose`, adjointness, coercivity of
   `id + modeGradTranspose t ∘ modeGrad t` (`frobInner_helmholtz_self`), linear bijectivity
   (`helmholtzLinearEquiv`), and quadratic variational optimality
   (`helmholtz_variational_optimality`, `helmholtz_variational_optimality_le`).
4. **Mode-3 DFT, circular t-product, real t-SVD, and mode-3 LTNN**:
   `dftMatrix`, `ofRealTensor`, `mode3DFT`, `mode3IDFT`, circular tube convolution `tProd`,
   `tTranspose`, `tEye`, `IsOrthogonalTensor`, `IsFDiagonal`, `RealTSVD`, and the mode-3
   logarithmic tensor nuclear norm `ltnnNorm` with its zero baseline and global lower bound
   (`ltnnNorm_zero_le`).

## Main declarations

- `TubalTensor.Tensor3`, `TubalTensor.mkCoord3`, `TubalTensor.tensor3EquivPi`,
  `TubalTensor.tensor3LinearEquivPi`, `TubalTensor.tensor3EuclideanLinearEquiv`.
- `TubalTensor.frontalSlice`, `TubalTensor.horizontalSlice`, `TubalTensor.lateralSlice`,
  `TubalTensor.tubeFiber`, `TubalTensor.mode1Unfold`, `TubalTensor.mode2Unfold`,
  `TubalTensor.mode3Unfold`, `TubalTensor.mode1Fold`, `TubalTensor.mode2Fold`,
  `TubalTensor.mode3Fold`, `TubalTensor.frobInner`, `TubalTensor.frobNorm`,
  `TubalTensor.norm_tensor3EuclideanLinearEquiv`.
- `TubalTensor.mode1Prod`, `TubalTensor.mode2Prod`, `TubalTensor.mode3Prod`,
  `TubalTensor.mode3Unfold_mode3Prod`, `TubalTensor.frobNorm_mode3Prod_of_isOrthonormalCols`,
  `TubalTensor.tubeFiber_norm_mode3Prod_of_isOrthonormalCols`.
- `TubalTensor.circDiffMatrix`, `TubalTensor.modeGrad`, `TubalTensor.modeGradTranspose`,
  `TubalTensor.frobInner_modeGrad_left`, `TubalTensor.frobInner_helmholtz_self`,
  `TubalTensor.helmholtzLinearMap`, `TubalTensor.helmholtzLinearEquiv`,
  `TubalTensor.helmholtz_variational_optimality`,
  `TubalTensor.helmholtz_variational_optimality_le`.
- `TubalTensor.dftMatrix`, `TubalTensor.ofRealTensor`, `TubalTensor.mode3DFT`,
  `TubalTensor.mode3IDFT`, `TubalTensor.tProd`, `TubalTensor.tTranspose`, `TubalTensor.tEye`,
  `TubalTensor.IsOrthogonalTensor`, `TubalTensor.IsFDiagonal`, `TubalTensor.RealTSVD`,
  `TubalTensor.ltnnNorm`, `TubalTensor.ltnnNorm_zero`, `TubalTensor.ltnnNorm_zero_le`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace TubalTensor

/-! ### 1. Third-Order Tensor Carrier, Multiway Array Bridge, Slices, and Unfoldings -/

/-- The space of third-order arrays of shape `I₁ × I₂ × I₃` with entries in `R`. -/
abbrev Tensor3 (R : Type*) (I₁ I₂ I₃ : ℕ) : Type _ :=
  Fin I₁ → Fin I₂ → Fin I₃ → R

/-- Dependent multi-index constructor `(i, j, k) ↦ ((m : Fin 3) → Fin (![I₁, I₂, I₃] m))`. -/
def mkCoord3 {I₁ I₂ I₃ : ℕ} (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    (m : Fin 3) → Fin (![I₁, I₂, I₃] m)
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

/-- Equivalence between `Tensor3 R I₁ I₂ I₃` and dependent multiway coordinate arrays over
`Fin 3`. -/
def tensor3EquivPi (R : Type*) (I₁ I₂ I₃ : ℕ) :
    Tensor3 R I₁ I₂ I₃ ≃ (((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → R) where
  toFun X θ := X (θ 0) (θ 1) (θ 2)
  invFun G i j k := G (mkCoord3 i j k)
  left_inv _ := rfl
  right_inv G := by
    ext θ; dsimp only; congr 1; ext m; rcases m with ⟨_ | _ | _ | _, h⟩ <;> [rfl; rfl; rfl; omega]

/-- `R`-linear equivalence between `Tensor3 R I₁ I₂ I₃` and multiway coordinate arrays over
`Fin 3`. -/
def tensor3LinearEquivPi (R : Type*) [Semiring R] (I₁ I₂ I₃ : ℕ) :
    Tensor3 R I₁ I₂ I₃ ≃ₗ[R] (((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → R) where
  toEquiv := tensor3EquivPi R I₁ I₂ I₃
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ℝ`-linear equivalence between `Tensor3 ℝ I₁ I₂ I₃` and `EuclideanSpace ℝ`. -/
noncomputable def tensor3EuclideanLinearEquiv (I₁ I₂ I₃ : ℕ) :
    Tensor3 ℝ I₁ I₂ I₃ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin I₁ × Fin I₂ × Fin I₃) where
  toFun X := WithLp.toLp 2 fun p ↦ X p.1 p.2.1 p.2.2
  invFun v i j k := v.ofLp (i, j, k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section SlicesUnfold

variable {R : Type*} {I₁ I₂ I₃ : ℕ}

/-- The `k`-th frontal slice `X(:, :, k) : Matrix (Fin I₁) (Fin I₂) R`. -/
def frontalSlice (X : Tensor3 R I₁ I₂ I₃) (k : Fin I₃) : Matrix (Fin I₁) (Fin I₂) R :=
  Matrix.of fun i j ↦ X i j k

@[simp, grind =]
theorem frontalSlice_apply (X : Tensor3 R I₁ I₂ I₃) (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) :
    frontalSlice X k i j = X i j k := rfl

/-- The `i`-th horizontal slice `X(i, :, :) : Matrix (Fin I₂) (Fin I₃) R`. -/
def horizontalSlice (X : Tensor3 R I₁ I₂ I₃) (i : Fin I₁) : Matrix (Fin I₂) (Fin I₃) R :=
  Matrix.of fun j k ↦ X i j k

@[simp, grind =]
theorem horizontalSlice_apply (X : Tensor3 R I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    horizontalSlice X i j k = X i j k := rfl

/-- The `j`-th lateral slice `X(:, j, :) : Matrix (Fin I₁) (Fin I₃) R`. -/
def lateralSlice (X : Tensor3 R I₁ I₂ I₃) (j : Fin I₂) : Matrix (Fin I₁) (Fin I₃) R :=
  Matrix.of fun i k ↦ X i j k

@[simp, grind =]
theorem lateralSlice_apply (X : Tensor3 R I₁ I₂ I₃) (j : Fin I₂) (i : Fin I₁) (k : Fin I₃) :
    lateralSlice X j i k = X i j k := rfl

/-- The `(i, j)` mode-3 tube fiber `X(i, j, :) : Fin I₃ → R`. -/
def tubeFiber (X : Tensor3 R I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) : Fin I₃ → R :=
  fun k ↦ X i j k

@[simp, grind =]
theorem tubeFiber_apply (X : Tensor3 R I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    tubeFiber X i j k = X i j k := rfl

/-- Mode-1 matricization `X_{(1)} : Matrix (Fin I₁) (Fin I₂ × Fin I₃) R`. -/
def mode1Unfold (X : Tensor3 R I₁ I₂ I₃) : Matrix (Fin I₁) (Fin I₂ × Fin I₃) R :=
  Matrix.of fun i p ↦ X i p.1 p.2

/-- Inverse mode-1 folding. -/
def mode1Fold (M : Matrix (Fin I₁) (Fin I₂ × Fin I₃) R) : Tensor3 R I₁ I₂ I₃ :=
  fun i j k ↦ M i (j, k)

@[simp, grind =]
theorem mode1Fold_mode1Unfold (X : Tensor3 R I₁ I₂ I₃) : mode1Fold (mode1Unfold X) = X := rfl

@[simp, grind =]
theorem mode1Unfold_mode1Fold (M : Matrix (Fin I₁) (Fin I₂ × Fin I₃) R) :
    mode1Unfold (mode1Fold M) = M := by ext i ⟨j, k⟩; rfl

/-- Mode-2 matricization `X_{(2)} : Matrix (Fin I₂) (Fin I₁ × Fin I₃) R`. -/
def mode2Unfold (X : Tensor3 R I₁ I₂ I₃) : Matrix (Fin I₂) (Fin I₁ × Fin I₃) R :=
  Matrix.of fun j p ↦ X p.1 j p.2

/-- Inverse mode-2 folding. -/
def mode2Fold (M : Matrix (Fin I₂) (Fin I₁ × Fin I₃) R) : Tensor3 R I₁ I₂ I₃ :=
  fun i j k ↦ M j (i, k)

@[simp, grind =]
theorem mode2Fold_mode2Unfold (X : Tensor3 R I₁ I₂ I₃) : mode2Fold (mode2Unfold X) = X := rfl

@[simp, grind =]
theorem mode2Unfold_mode2Fold (M : Matrix (Fin I₂) (Fin I₁ × Fin I₃) R) :
    mode2Unfold (mode2Fold M) = M := by ext j ⟨i, k⟩; rfl

/-- Mode-3 matricization `X_{(3)} : Matrix (Fin I₃) (Fin I₁ × Fin I₂) R`. -/
def mode3Unfold (X : Tensor3 R I₁ I₂ I₃) : Matrix (Fin I₃) (Fin I₁ × Fin I₂) R :=
  Matrix.of fun k p ↦ X p.1 p.2 k

@[simp, grind =]
theorem mode3Unfold_apply (X : Tensor3 R I₁ I₂ I₃) (k : Fin I₃) (p : Fin I₁ × Fin I₂) :
    mode3Unfold X k p = X p.1 p.2 k := rfl

/-- Inverse mode-3 folding. -/
def mode3Fold (M : Matrix (Fin I₃) (Fin I₁ × Fin I₂) R) : Tensor3 R I₁ I₂ I₃ :=
  fun i j k ↦ M k (i, j)

@[simp, grind =]
theorem mode3Fold_apply (M : Matrix (Fin I₃) (Fin I₁ × Fin I₂) R)
    (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    mode3Fold M i j k = M k (i, j) := rfl

@[simp, grind =]
theorem mode3Fold_mode3Unfold (X : Tensor3 R I₁ I₂ I₃) : mode3Fold (mode3Unfold X) = X := rfl

@[simp, grind =]
theorem mode3Unfold_mode3Fold (M : Matrix (Fin I₃) (Fin I₁ × Fin I₂) R) :
    mode3Unfold (mode3Fold M) = M := by ext k ⟨i, j⟩; rfl

end SlicesUnfold

/-! ### 2. Frobenius Inner Product, Norm, and Mode-1/2/3 Matrix–Tensor Products -/

section FrobeniusAndModeProd

variable {𝕜 : Type*} [RCLike 𝕜] {I₁ I₂ I₃ : ℕ}

/-- Sesquilinear Frobenius inner product `∑ i j k, star (X i j k) * Y i j k` on `Tensor3 𝕜`. -/
def frobInner (X Y : Tensor3 𝕜 I₁ I₂ I₃) : 𝕜 :=
  ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, star (X i j k) * Y i j k

theorem frobInner_def (X Y : Tensor3 𝕜 I₁ I₂ I₃) :
    frobInner X Y = ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, star (X i j k) * Y i j k := rfl

/-- Frobenius norm `‖X‖_F = √(RCLike.re (frobInner X X))` on `Tensor3 𝕜`. -/
noncomputable def frobNorm (X : Tensor3 𝕜 I₁ I₂ I₃) : ℝ :=
  Real.sqrt (RCLike.re (frobInner X X))

theorem frobNorm_def (X : Tensor3 𝕜 I₁ I₂ I₃) :
    frobNorm X = Real.sqrt (RCLike.re (frobInner X X)) := rfl

theorem frobInner_self_nonneg (X : Tensor3 𝕜 I₁ I₂ I₃) : 0 ≤ RCLike.re (frobInner X X) := by
  simp only [frobInner, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul]
  exact_mod_cast sq_nonneg ‖X i j k‖

theorem frobNorm_sq (X : Tensor3 𝕜 I₁ I₂ I₃) :
    frobNorm X ^ 2 = RCLike.re (frobInner X X) :=
  Real.sq_sqrt (frobInner_self_nonneg X)

theorem frobNorm_nonneg (X : Tensor3 𝕜 I₁ I₂ I₃) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

/-- Frobenius norm squared decomposes across frontal slices. -/
theorem frobNorm_sq_eq_sum_frontalSlice (X : Tensor3 𝕜 I₁ I₂ I₃) :
    frobNorm X ^ 2 =
      ∑ k : Fin I₃, ∑ i : Fin I₁, ∑ j : Fin I₂, ‖frontalSlice X k i j‖ ^ 2 := by
  rw [frobNorm_sq, frobInner]
  simp_rw [map_sum RCLike.re]
  conv_lhs => rw [Finset.sum_comm]; enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def, RCLike.conj_mul, frontalSlice_apply]
  norm_cast

/-- Frobenius norm squared decomposes across `(i, j)` tube fibers. -/
theorem frobNorm_sq_eq_sum_tubeFiber (X : Tensor3 𝕜 I₁ I₂ I₃) :
    frobNorm X ^ 2 = ∑ i : Fin I₁, ∑ j : Fin I₂, ‖WithLp.toLp 2 (tubeFiber X i j)‖ ^ 2 := by
  rw [frobNorm_sq, frobInner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin I₃ ↦ 𝕜) (WithLp.toLp 2 (tubeFiber X i j))]
  simp only [RCLike.star_def, RCLike.conj_mul, tubeFiber_apply]
  norm_cast

/-- The `EuclideanSpace` norm of `tensor3EuclideanLinearEquiv I₁ I₂ I₃ X` equals `frobNorm X`. -/
theorem norm_tensor3EuclideanLinearEquiv (X : Tensor3 ℝ I₁ I₂ I₃) :
    ‖tensor3EuclideanLinearEquiv I₁ I₂ I₃ X‖ = frobNorm X := by
  have hsq : ‖tensor3EuclideanLinearEquiv I₁ I₂ I₃ X‖ ^ 2 = frobNorm X ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : Fin I₁ × Fin I₂ × Fin I₃ ↦ ℝ) (tensor3EuclideanLinearEquiv I₁ I₂ I₃ X),
      frobNorm_sq, frobInner]
    simp only [Real.norm_eq_abs, Fintype.sum_prod_type, RCLike.re_to_real, star_trivial, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    change |X i j k| * |X i j k| = X i j k * X i j k
    rw [← abs_mul]
    exact abs_mul_self (X i j k)
  exact (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).1 hsq

end FrobeniusAndModeProd

section ModeProducts

variable {R : Type*} [Semiring R] {I₁ I₂ I₃ K : ℕ}

/-- Mode-1 product `A ×₁ B : Tensor3 R K I₂ I₃`. -/
def mode1Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₁) R) : Tensor3 R K I₂ I₃ :=
  fun k j l ↦ ∑ i : Fin I₁, B k i * A i j l

/-- Mode-2 product `A ×₂ B : Tensor3 R I₁ K I₃`. -/
def mode2Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₂) R) : Tensor3 R I₁ K I₃ :=
  fun i k l ↦ ∑ j : Fin I₂, B k j * A i j l

/-- Mode-3 product `A ×₃ B : Tensor3 R I₁ I₂ K`. -/
def mode3Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₃) R) : Tensor3 R I₁ I₂ K :=
  fun i j k ↦ ∑ l : Fin I₃, B k l * A i j l

@[simp, grind =]
theorem mode1Prod_apply (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₁) R)
    (k : Fin K) (j : Fin I₂) (l : Fin I₃) :
    mode1Prod A B k j l = ∑ i : Fin I₁, B k i * A i j l := rfl

@[simp, grind =]
theorem mode2Prod_apply (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₂) R)
    (i : Fin I₁) (k : Fin K) (l : Fin I₃) :
    mode2Prod A B i k l = ∑ j : Fin I₂, B k j * A i j l := rfl

@[simp, grind =]
theorem mode3Prod_apply (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₃) R)
    (i : Fin I₁) (j : Fin I₂) (k : Fin K) :
    mode3Prod A B i j k = ∑ l : Fin I₃, B k l * A i j l := rfl

/-- Unfolded matricization law `(A ×₃ B)_{(3)} = B * A_{(3)}`. -/
theorem mode3Unfold_mode3Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₃) R) :
    mode3Unfold (mode3Prod A B) = B * mode3Unfold A := by
  ext k ⟨i, j⟩; rfl

/-- Unfolded matricization law `(A ×₁ B)_{(1)} = B * A_{(1)}`. -/
theorem mode1Unfold_mode1Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₁) R) :
    mode1Unfold (mode1Prod A B) = B * mode1Unfold A := by
  ext k ⟨j, l⟩; rfl

/-- Unfolded matricization law `(A ×₂ B)_{(2)} = B * A_{(2)}`. -/
theorem mode2Unfold_mode2Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₂) R) :
    mode2Unfold (mode2Prod A B) = B * mode2Unfold A := by
  ext k ⟨i, l⟩; rfl

theorem mode3Prod_one (A : Tensor3 R I₁ I₂ I₃) :
    mode3Prod A (1 : Matrix (Fin I₃) (Fin I₃) R) = A := by
  ext i j k
  simp [mode3Prod_apply, Matrix.one_apply]

theorem mode3Prod_mode3Prod {M : ℕ} (A : Tensor3 R I₁ I₂ I₃)
    (B : Matrix (Fin K) (Fin I₃) R) (C : Matrix (Fin M) (Fin K) R) :
    mode3Prod (mode3Prod A B) C = mode3Prod A (C * B) := by
  rw [← mode3Fold_mode3Unfold (mode3Prod (mode3Prod A B) C),
    ← mode3Fold_mode3Unfold (mode3Prod A (C * B)),
    mode3Unfold_mode3Prod, mode3Unfold_mode3Prod, mode3Unfold_mode3Prod, Matrix.mul_assoc]

/-- Tube fibers transform under `mode3Prod` by matrix-vector multiplication `B *ᵥ A(i, j, :)`. -/
theorem tubeFiber_mode3Prod (A : Tensor3 R I₁ I₂ I₃) (B : Matrix (Fin K) (Fin I₃) R)
    (i : Fin I₁) (j : Fin I₂) :
    tubeFiber (mode3Prod A B) i j = B.mulVec (tubeFiber A i j) := by
  ext k; rfl

/-- Orthonormal columns preserve Euclidean tube-fiber norms under `mode3Prod`. -/
theorem tubeFiber_norm_mode3Prod_of_isOrthonormalCols {S L : ℕ}
    (C : Tensor3 ℝ I₁ I₂ L) {R : Matrix (Fin S) (Fin L) ℝ} (hR : R.IsOrthonormalCols)
    (i : Fin I₁) (j : Fin I₂) :
    ‖WithLp.toLp 2 (tubeFiber (mode3Prod C R) i j)‖ = ‖WithLp.toLp 2 (tubeFiber C i j)‖ := by
  have hsq : ‖WithLp.toLp 2 (tubeFiber (mode3Prod C R) i j)‖ ^ 2 =
      ‖WithLp.toLp 2 (tubeFiber C i j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin S ↦ ℝ), PiLp.norm_sq_eq_of_L2 (fun _ : Fin L ↦ ℝ)]
    simp only [Real.norm_eq_abs, sq_abs, tubeFiber_mode3Prod, Matrix.mulVec, dotProduct]
    have hexpand : ∀ k : Fin S, (∑ l : Fin L, R k l * tubeFiber C i j l) ^ 2 =
        ∑ l₁ : Fin L, ∑ l₂ : Fin L,
          (R k l₁ * R k l₂) * (tubeFiber C i j l₁ * tubeFiber C i j l₂) := by
      intro k; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hgram : ∀ l₂ : Fin L, (∑ k : Fin S, R k l₁ * R k l₂) = if l₁ = l₂ then 1 else 0 := by
      intro l₂
      have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.1 hR) l₁) l₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    simp_rw [← Finset.sum_mul, hgram, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ ite_eq_right fun heq ↦ False.elim (hne heq.symm))
      (fun h ↦ False.elim (h (Finset.mem_univ l₁))), ite_eq_left rfl, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Orthonormal columns preserve the tensor Frobenius norm under `mode3Prod`. -/
theorem frobNorm_mode3Prod_of_isOrthonormalCols {S L : ℕ}
    (C : Tensor3 ℝ I₁ I₂ L) {R : Matrix (Fin S) (Fin L) ℝ} (hR : R.IsOrthonormalCols) :
    frobNorm (mode3Prod C R) = frobNorm C := by
  have hsq : frobNorm (mode3Prod C R) ^ 2 = frobNorm C ^ 2 := by
    rw [frobNorm_sq_eq_sum_tubeFiber, frobNorm_sq_eq_sum_tubeFiber]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tubeFiber_norm_mode3Prod_of_isOrthonormalCols C hR i j]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).1 hsq

end ModeProducts

/-! ### 3. Periodic Circulant Difference, Mode-t Gradients, and Helmholtz Inversion -/

section Helmholtz

variable {I₁ I₂ I₃ : ℕ}

/-- Periodic forward-difference row-circulant matrix `D_m : Matrix (Fin m) (Fin m) R`
with `D_m(i, j) = δ_{j, (i+1) mod m} - δ_{j, i}`. -/
def circDiffMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    (if (j : ℕ) = ((i : ℕ) + 1) % m then (1 : R) else 0) - (if j = i then 1 else 0)

/-- Mode-`t` periodic forward-difference gradient `∇_t(X)` for `t ∈ Fin 3`. -/
def modeGrad {R : Type*} [Ring R] (t : Fin 3) (X : Tensor3 R I₁ I₂ I₃) : Tensor3 R I₁ I₂ I₃ :=
  if t = 0 then mode1Prod X (circDiffMatrix R I₁)
  else if t = 1 then mode2Prod X (circDiffMatrix R I₂)
  else mode3Prod X (circDiffMatrix R I₃)

/-- Frobenius adjoint `∇_t^T(Y)` of `modeGrad t` for `t ∈ Fin 3`. -/
def modeGradTranspose {R : Type*} [Ring R] (t : Fin 3) (Y : Tensor3 R I₁ I₂ I₃) :
    Tensor3 R I₁ I₂ I₃ :=
  if t = 0 then mode1Prod Y (circDiffMatrix R I₁).transpose
  else if t = 1 then mode2Prod Y (circDiffMatrix R I₂).transpose
  else mode3Prod Y (circDiffMatrix R I₃).transpose

@[simp]
theorem modeGrad_zero {R : Type*} [Ring R] (X : Tensor3 R I₁ I₂ I₃) :
    modeGrad 0 X = mode1Prod X (circDiffMatrix R I₁) := rfl

@[simp]
theorem modeGrad_one {R : Type*} [Ring R] (X : Tensor3 R I₁ I₂ I₃) :
    modeGrad 1 X = mode2Prod X (circDiffMatrix R I₂) := by
  simp [modeGrad]

@[simp]
theorem modeGrad_two {R : Type*} [Ring R] (X : Tensor3 R I₁ I₂ I₃) :
    modeGrad 2 X = mode3Prod X (circDiffMatrix R I₃) := by
  simp [modeGrad]

@[simp]
theorem modeGradTranspose_zero {R : Type*} [Ring R] (Y : Tensor3 R I₁ I₂ I₃) :
    modeGradTranspose 0 Y = mode1Prod Y (circDiffMatrix R I₁).transpose := rfl

@[simp]
theorem modeGradTranspose_one {R : Type*} [Ring R] (Y : Tensor3 R I₁ I₂ I₃) :
    modeGradTranspose 1 Y = mode2Prod Y (circDiffMatrix R I₂).transpose := by
  simp [modeGradTranspose]

@[simp]
theorem modeGradTranspose_two {R : Type*} [Ring R] (Y : Tensor3 R I₁ I₂ I₃) :
    modeGradTranspose 2 Y = mode3Prod Y (circDiffMatrix R I₃).transpose := by
  simp [modeGradTranspose]

/-- Frobenius inner-product adjointness `⟨∇_t(X), Y⟩_F = ⟨X, ∇_t^T(Y)⟩_F` over `ℝ`. -/
theorem frobInner_modeGrad_left (t : Fin 3) (X Y : Tensor3 ℝ I₁ I₂ I₃) :
    frobInner (modeGrad t X) Y = frobInner X (modeGradTranspose t Y) := by
  fin_cases t
  · change frobInner (modeGrad 0 X) Y = frobInner X (modeGradTranspose 0 Y)
    rw [modeGrad_zero, modeGradTranspose_zero]
    simp only [frobInner, star_trivial, mode1Prod_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, i', 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => enter [2, i']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i' _ ↦ by ring
  · change frobInner (modeGrad 1 X) Y = frobInner X (modeGradTranspose 1 Y)
    rw [modeGrad_one, modeGradTranspose_one]
    simp only [frobInner, star_trivial, mode2Prod_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, j']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
  · change frobInner (modeGrad 2 X) Y = frobInner X (modeGradTranspose 2 Y)
    rw [modeGrad_two, modeGradTranspose_two]
    simp only [frobInner, star_trivial, mode3Prod_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Coercivity identity `⟨X, (I + ∇_t^T ∇_t)(X)⟩_F = ‖X‖_F^2 + ‖∇_t(X)‖_F^2`. -/
theorem frobInner_helmholtz_self (t : Fin 3) (X : Tensor3 ℝ I₁ I₂ I₃) :
    frobInner X (X + modeGradTranspose t (modeGrad t X)) =
      frobNorm X ^ 2 + frobNorm (modeGrad t X) ^ 2 := by
  have hadd : frobInner X (X + modeGradTranspose t (modeGrad t X)) =
      frobInner X X + frobInner X (modeGradTranspose t (modeGrad t X)) := by
    simp only [frobInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd, ← frobInner_modeGrad_left, frobNorm_sq, frobNorm_sq, RCLike.re_to_real,
    RCLike.re_to_real]

private lemma modeGrad_add (t : Fin 3) (X Y : Tensor3 ℝ I₁ I₂ I₃) :
    modeGrad t (X + Y) = modeGrad t X + modeGrad t Y := by
  fin_cases t
  · change modeGrad 0 (X + Y) = modeGrad 0 X + modeGrad 0 Y
    rw [modeGrad_zero, modeGrad_zero, modeGrad_zero]
    ext i j k; simp [mode1Prod_apply, mul_add, Finset.sum_add_distrib]
  · change modeGrad 1 (X + Y) = modeGrad 1 X + modeGrad 1 Y
    rw [modeGrad_one, modeGrad_one, modeGrad_one]
    ext i j k; simp [mode2Prod_apply, mul_add, Finset.sum_add_distrib]
  · change modeGrad 2 (X + Y) = modeGrad 2 X + modeGrad 2 Y
    rw [modeGrad_two, modeGrad_two, modeGrad_two]
    ext i j k; simp [mode3Prod_apply, mul_add, Finset.sum_add_distrib]

private lemma modeGradTranspose_add (t : Fin 3) (X Y : Tensor3 ℝ I₁ I₂ I₃) :
    modeGradTranspose t (X + Y) = modeGradTranspose t X + modeGradTranspose t Y := by
  fin_cases t
  · change modeGradTranspose 0 (X + Y) = modeGradTranspose 0 X + modeGradTranspose 0 Y
    rw [modeGradTranspose_zero, modeGradTranspose_zero, modeGradTranspose_zero]
    ext i j k; simp [mode1Prod_apply, mul_add, Finset.sum_add_distrib]
  · change modeGradTranspose 1 (X + Y) = modeGradTranspose 1 X + modeGradTranspose 1 Y
    rw [modeGradTranspose_one, modeGradTranspose_one, modeGradTranspose_one]
    ext i j k; simp [mode2Prod_apply, mul_add, Finset.sum_add_distrib]
  · change modeGradTranspose 2 (X + Y) = modeGradTranspose 2 X + modeGradTranspose 2 Y
    rw [modeGradTranspose_two, modeGradTranspose_two, modeGradTranspose_two]
    ext i j k; simp [mode3Prod_apply, mul_add, Finset.sum_add_distrib]

private lemma modeGrad_smul (t : Fin 3) (c : ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) :
    modeGrad t (c • X) = c • modeGrad t X := by
  fin_cases t
  · change modeGrad 0 (c • X) = c • modeGrad 0 X
    rw [modeGrad_zero, modeGrad_zero]; ext i j k
    simp only [mode1Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGrad 1 (c • X) = c • modeGrad 1 X
    rw [modeGrad_one, modeGrad_one]; ext i j k
    simp only [mode2Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGrad 2 (c • X) = c • modeGrad 2 X
    rw [modeGrad_two, modeGrad_two]; ext i j k
    simp only [mode3Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma modeGradTranspose_smul (t : Fin 3) (c : ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) :
    modeGradTranspose t (c • X) = c • modeGradTranspose t X := by
  fin_cases t
  · change modeGradTranspose 0 (c • X) = c • modeGradTranspose 0 X
    rw [modeGradTranspose_zero, modeGradTranspose_zero]; ext i j k
    simp only [mode1Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGradTranspose 1 (c • X) = c • modeGradTranspose 1 X
    rw [modeGradTranspose_one, modeGradTranspose_one]; ext i j k
    simp only [mode2Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGradTranspose 2 (c • X) = c • modeGradTranspose 2 X
    rw [modeGradTranspose_two, modeGradTranspose_two]; ext i j k
    simp only [mode3Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The discrete Helmholtz linear operator `X ↦ X + ∇_t^T(∇_t(X))` as an `ℝ`-linear map. -/
def helmholtzLinearMap (t : Fin 3) (I₁ I₂ I₃ : ℕ) :
    Tensor3 ℝ I₁ I₂ I₃ →ₗ[ℝ] Tensor3 ℝ I₁ I₂ I₃ where
  toFun X := X + modeGradTranspose t (modeGrad t X)
  map_add' X Y := by
    rw [modeGrad_add, modeGradTranspose_add]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply, modeGrad_smul, modeGradTranspose_smul, smul_add]

/-- The discrete Helmholtz linear operator `X ↦ X + ∇_t^T(∇_t(X))` as an `ℝ`-linear
automorphism of `Tensor3 ℝ I₁ I₂ I₃`. -/
noncomputable def helmholtzLinearEquiv (t : Fin 3) (I₁ I₂ I₃ : ℕ) :
    Tensor3 ℝ I₁ I₂ I₃ ≃ₗ[ℝ] Tensor3 ℝ I₁ I₂ I₃ :=
  LinearEquiv.ofInjectiveEndo (helmholtzLinearMap t I₁ I₂ I₃) fun X Y hXY ↦ by
    have hsub : helmholtzLinearMap t I₁ I₂ I₃ (X - Y) = 0 := by
      rw [map_sub, hXY, sub_self]
    have hcoerc := frobInner_helmholtz_self t (X - Y)
    change frobInner (X - Y) (helmholtzLinearMap t I₁ I₂ I₃ (X - Y)) = _ at hcoerc
    rw [hsub] at hcoerc
    have hzero_in : frobInner (X - Y) (0 : Tensor3 ℝ I₁ I₂ I₃) = 0 := by simp [frobInner]
    rw [hzero_in] at hcoerc
    have hsq0 : frobNorm (X - Y) ^ 2 = 0 := by
      have h1 : 0 ≤ frobNorm (X - Y) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ frobNorm (modeGrad t (X - Y)) ^ 2 := sq_nonneg _
      linarith
    have hnorm0 : frobNorm (X - Y) = 0 := sq_eq_zero_iff.1 hsq0
    ext i j k
    have hsum0 : ∑ a : Fin I₁, ∑ b : Fin I₂, ∑ c : Fin I₃, (X - Y) a b c ^ 2 = 0 := by
      have hs := frobNorm_sq (X - Y)
      rw [hnorm0] at hs
      simpa [frobInner, sq] using hs.symm
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1
      hsum0 i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1 hi0 j (Finset.mem_univ j)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).1
      hj0 k (Finset.mem_univ k)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hk0)

/-- **Exact quadratic variational identity of Helmholtz inversion**: for `μ > 0`
(kept for variational positivity; the algebraic identity itself holds for all `μ : ℝ`),
`G* = (helmholtzLinearEquiv t I₁ I₂ I₃).symm (A + modeGradTranspose t B)` satisfies
`J(G) = J(G*) + μ * (‖G - G*‖_F^2 + ‖∇_t(G - G*)‖_F^2)`.
See `helmholtz_variational_optimality_le` for the resulting lower bound
`J(G*) + μ * ‖G - G*‖_F^2 ≤ J(G)`. -/
theorem helmholtz_variational_optimality {μ : ℝ} (hμ : 0 < μ) (t : Fin 3)
    (A B G : Tensor3 ℝ I₁ I₂ I₃) :
    let G_opt := (helmholtzLinearEquiv t I₁ I₂ I₃).symm (A + modeGradTranspose t B)
    μ * frobNorm (G - A) ^ 2 + μ * frobNorm (B - modeGrad t G) ^ 2 =
      μ * frobNorm (G_opt - A) ^ 2 + μ * frobNorm (B - modeGrad t G_opt) ^ 2 +
        μ * (frobNorm (G - G_opt) ^ 2 + frobNorm (modeGrad t (G - G_opt)) ^ 2) := by
  intro G_opt
  have heq : G_opt + modeGradTranspose t (modeGrad t G_opt) = A + modeGradTranspose t B :=
    (helmholtzLinearEquiv t I₁ I₂ I₃).apply_symm_apply _
  set H : Tensor3 ℝ I₁ I₂ I₃ := G - G_opt
  have h1 : frobNorm (G - A) ^ 2 =
      frobNorm (G_opt - A) ^ 2 + 2 * frobInner (G_opt - A) H + frobNorm H ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, RCLike.re_to_real, RCLike.re_to_real,
      RCLike.re_to_real, frobInner, frobInner, frobInner, frobInner]
    simp only [star_trivial, Pi.sub_apply, H]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hgrad_sub : B - modeGrad t G = (B - modeGrad t G_opt) - modeGrad t H := by
    have hlin : modeGrad t G - modeGrad t G_opt = modeGrad t H := by
      have hdecomp : G = H + G_opt := (sub_add_cancel G G_opt).symm
      conv_lhs => rw [hdecomp]
      rw [modeGrad_add]; abel
    ext i j k
    have hij := congr_fun (congr_fun (congr_fun hlin i) j) k
    simp only [Pi.sub_apply] at hij ⊢; linarith
  have h2 : frobNorm (B - modeGrad t G) ^ 2 =
      frobNorm (B - modeGrad t G_opt) ^ 2 - 2 * frobInner (B - modeGrad t G_opt) (modeGrad t H) +
        frobNorm (modeGrad t H) ^ 2 := by
    rw [hgrad_sub, frobNorm_sq, frobNorm_sq, frobNorm_sq, RCLike.re_to_real, RCLike.re_to_real,
      RCLike.re_to_real, frobInner, frobInner, frobInner, frobInner]
    simp only [star_trivial, Pi.sub_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have horth : frobInner (G_opt - A) H - frobInner (B - modeGrad t G_opt) (modeGrad t H) = 0 := by
    have hs : frobInner (B - modeGrad t G_opt) (modeGrad t H) =
        frobInner (modeGrad t H) (B - modeGrad t G_opt) := by
      simp only [frobInner, star_trivial]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hs, frobInner_modeGrad_left]
    have hsymm : frobInner H (modeGradTranspose t (B - modeGrad t G_opt)) =
        frobInner (modeGradTranspose t (B - modeGrad t G_opt)) H := by
      simp only [frobInner, star_trivial]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsymm]
    have hdiff_eq : (G_opt - A) - modeGradTranspose t (B - modeGrad t G_opt) = 0 := by
      have hlin : modeGradTranspose t B - modeGradTranspose t (modeGrad t G_opt) =
          modeGradTranspose t (B - modeGrad t G_opt) := by
        have hdecomp : B = (B - modeGrad t G_opt) + modeGrad t G_opt :=
          (sub_add_cancel B (modeGrad t G_opt)).symm
        conv_lhs => rw [hdecomp]
        rw [modeGradTranspose_add]; abel
      ext i j k
      have hij1 := congr_fun (congr_fun (congr_fun heq i) j) k
      have hij2 := congr_fun (congr_fun (congr_fun hlin i) j) k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hij1 hij2 ⊢; linarith
    calc frobInner (G_opt - A) H - frobInner (modeGradTranspose t (B - modeGrad t G_opt)) H
        = frobInner ((G_opt - A) - modeGradTranspose t (B - modeGrad t G_opt)) H := by
          simp only [frobInner, star_trivial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      _ = 0 := by rw [hdiff_eq]; simp [frobInner]
  have _ := hμ
  rw [h1, h2]
  calc μ * (frobNorm (G_opt - A) ^ 2 + 2 * frobInner (G_opt - A) H + frobNorm H ^ 2) +
        μ * (frobNorm (B - modeGrad t G_opt) ^ 2 -
          2 * frobInner (B - modeGrad t G_opt) (modeGrad t H) + frobNorm (modeGrad t H) ^ 2)
      = μ * frobNorm (G_opt - A) ^ 2 + μ * frobNorm (B - modeGrad t G_opt) ^ 2 +
          μ * (frobNorm H ^ 2 + frobNorm (modeGrad t H) ^ 2) +
          2 * μ * (frobInner (G_opt - A) H - frobInner (B - modeGrad t G_opt) (modeGrad t H)) := by
          ring
    _ = _ := by rw [horth]; ring

/-- **Quadratic variational lower bound of Helmholtz inversion**: for `μ > 0`,
`G* = (helmholtzLinearEquiv t I₁ I₂ I₃).symm (A + modeGradTranspose t B)` satisfies
`J(G*) + μ * ‖G - G*‖_F^2 ≤ J(G)` for every `G : Tensor3 ℝ I₁ I₂ I₃`. -/
theorem helmholtz_variational_optimality_le {μ : ℝ} (hμ : 0 < μ) (t : Fin 3)
    (A B G : Tensor3 ℝ I₁ I₂ I₃) :
    let G_opt := (helmholtzLinearEquiv t I₁ I₂ I₃).symm (A + modeGradTranspose t B)
    μ * frobNorm (G_opt - A) ^ 2 + μ * frobNorm (B - modeGrad t G_opt) ^ 2 +
        μ * frobNorm (G - G_opt) ^ 2 ≤
      μ * frobNorm (G - A) ^ 2 + μ * frobNorm (B - modeGrad t G) ^ 2 := by
  intro G_opt
  rw [helmholtz_variational_optimality hμ t A B G]
  have hgrad : 0 ≤ μ * frobNorm (modeGrad t (G - G_opt)) ^ 2 :=
    mul_nonneg hμ.le (sq_nonneg _)
  linarith

end Helmholtz

/-! ### 4. Mode-3 DFT, Circular t-Product, Real t-SVD, and Mode-3 LTNN -/

section Mode3DFTAndLTNN

variable {I₁ I₂ I₃ I₄ : ℕ}

/-- Unnormalized `m × m` complex discrete Fourier matrix `F_m(k, t) = exp(-2π i k t / m)`. -/
noncomputable def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun k t ↦
    Complex.exp (-2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (m : ℂ))

/-- Canonical inclusion of a real third-order tensor into `Tensor3 ℂ I₁ I₂ I₃`. -/
def ofRealTensor (X : Tensor3 ℝ I₁ I₂ I₃) : Tensor3 ℂ I₁ I₂ I₃ :=
  fun i j k ↦ (X i j k : ℂ)

@[simp, grind =]
theorem ofRealTensor_apply (X : Tensor3 ℝ I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    ofRealTensor X i j k = (X i j k : ℂ) := rfl

/-- Mode-3 discrete Fourier transform `X̄ = X ×₃ F_{I₃}`. -/
noncomputable def mode3DFT (X : Tensor3 ℂ I₁ I₂ I₃) : Tensor3 ℂ I₁ I₂ I₃ :=
  mode3Prod X (dftMatrix I₃)

theorem mode3DFT_def (X : Tensor3 ℂ I₁ I₂ I₃) :
    mode3DFT X = mode3Prod X (dftMatrix I₃) := rfl

/-- Mode-3 inverse discrete Fourier transform `Ŷ ×₃ (I₃⁻¹ • F_{I₃}ᴴ)`. -/
noncomputable def mode3IDFT (Y : Tensor3 ℂ I₁ I₂ I₃) : Tensor3 ℂ I₁ I₂ I₃ :=
  mode3Prod Y (((I₃ : ℂ)⁻¹) • (dftMatrix I₃).conjTranspose)

/-- Circular tube convolution t-product `A *ₜ B : Tensor3 R I₁ I₄ I₃` (for `0 < I₃`). -/
def tProd {R : Type*} [Semiring R] [NeZero I₃]
    (A : Tensor3 R I₁ I₂ I₃) (B : Tensor3 R I₂ I₄ I₃) : Tensor3 R I₁ I₄ I₃ :=
  fun i₁ i₄ t ↦
    ∑ j : Fin I₂, ∑ s : Fin I₃,
      A i₁ j ⟨((t : ℕ) + I₃ - (s : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩ * B j i₄ s

/-- Tensor conjugate transpose `Xᴴ : Tensor3 𝕜 I₂ I₁ I₃` (transposing frontal slices and
reversing mode-3 indices modulo `I₃`). -/
def tTranspose {𝕜 : Type*} [Star 𝕜] [NeZero I₃] (X : Tensor3 𝕜 I₁ I₂ I₃) :
    Tensor3 𝕜 I₂ I₁ I₃ :=
  fun i₂ i₁ t ↦
    star (X i₁ i₂ ⟨(I₃ - (t : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩)

/-- Identity tensor `I_{m, I₃} : Tensor3 R m m I₃` with identity at frontal slice `0` and `0`
elsewhere. -/
def tEye (R : Type*) [Zero R] [One R] (m : ℕ) : Tensor3 R m m I₃ :=
  fun i j t ↦ if i = j ∧ (t : ℕ) = 0 then 1 else 0

/-- A square real tensor `Q : Tensor3 ℝ m m I₃` is orthogonal if `Qᵀ *ₜ Q = I` and `Q *ₜ Qᵀ = I`. -/
def IsOrthogonalTensor {m : ℕ} [NeZero I₃] (Q : Tensor3 ℝ m m I₃) : Prop :=
  tProd (tTranspose Q) Q = tEye ℝ m ∧ tProd Q (tTranspose Q) = tEye ℝ m

/-- A tensor `S : Tensor3 R I₁ I₂ I₃` is f-diagonal if every frontal slice is diagonal. -/
def IsFDiagonal {R : Type*} [Zero R] (S : Tensor3 R I₁ I₂ I₃) : Prop :=
  ∀ (i : Fin I₁) (j : Fin I₂) (k : Fin I₃), (i : ℕ) ≠ (j : ℕ) → S i j k = 0

/-- Real t-SVD factorization `X = U *ₜ S *ₜ Vᵀ` with orthogonal `U`, `V` and f-diagonal `S`
whose Fourier diagonal entries are real and nonnegative. -/
structure RealTSVD (I₁ I₂ I₃ : ℕ) [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) where
  /-- Left orthogonal tensor factor `U : Tensor3 ℝ I₁ I₁ I₃`. -/
  U : Tensor3 ℝ I₁ I₁ I₃
  /-- Middle f-diagonal singular-value tensor `S : Tensor3 ℝ I₁ I₂ I₃`. -/
  S : Tensor3 ℝ I₁ I₂ I₃
  /-- Right orthogonal tensor factor `V : Tensor3 ℝ I₂ I₂ I₃`. -/
  V : Tensor3 ℝ I₂ I₂ I₃
  orth_U : IsOrthogonalTensor U
  orth_V : IsOrthogonalTensor V
  fdiag_S : IsFDiagonal S
  eq_tProd : X = tProd U (tProd S (tTranspose V))
  fourier_diag_re : ∀ (j : Fin (min I₁ I₂)) (k : Fin I₃),
    0 ≤ (frontalSlice (mode3DFT (ofRealTensor S)) k
      ⟨j, lt_of_lt_of_le j.2 (min_le_left _ _)⟩
      ⟨j, lt_of_lt_of_le j.2 (min_le_right _ _)⟩).re
  fourier_diag_im : ∀ (j : Fin (min I₁ I₂)) (k : Fin I₃),
    (frontalSlice (mode3DFT (ofRealTensor S)) k
      ⟨j, lt_of_lt_of_le j.2 (min_le_left _ _)⟩
      ⟨j, lt_of_lt_of_le j.2 (min_le_right _ _)⟩).im = 0

/-- Mode-3 logarithmic tensor nuclear norm
`‖X‖_{LTNN, ε} = (1 / I₃) ∑_{k < I₃} ∑_{j < min(I₁, I₂)} log(σ_j(X̄(:, :, k)) + ε)`. -/
noncomputable def ltnnNorm (ε : ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) : ℝ :=
  ((I₃ : ℝ)⁻¹) * ∑ k : Fin I₃, ∑ j : Fin (min I₁ I₂),
    Real.log ((Matrix.toEuclideanLin
      (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j + ε)

theorem ltnnNorm_def (ε : ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) :
    ltnnNorm ε X = ((I₃ : ℝ)⁻¹) * ∑ k : Fin I₃, ∑ j : Fin (min I₁ I₂),
      Real.log ((Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j + ε) := rfl

/-- At `X = 0`, `ltnnNorm ε 0 = min(I₁, I₂) * log ε` for `0 < I₃`. -/
theorem ltnnNorm_zero {ε : ℝ} {I₁ I₂ I₃ : ℕ} (hI₃ : 0 < I₃) :
    ltnnNorm ε (0 : Tensor3 ℝ I₁ I₂ I₃) = (min I₁ I₂ : ℝ) * Real.log ε := by
  have h0 : ∀ k : Fin I₃,
      frontalSlice (mode3DFT (ofRealTensor (0 : Tensor3 ℝ I₁ I₂ I₃))) k = 0 := fun k ↦ by
    ext i j; simp [frontalSlice, mode3DFT, mode3Prod_apply, ofRealTensor]
  rw [ltnnNorm_def]
  have hI₃_ne : (I₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI₃.ne'
  simp only [h0, map_zero, LinearMap.singularValues_zero, Finsupp.coe_zero, Pi.zero_apply,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hI₃_ne]

/-- **Global lower bound at `0`**: for `0 < ε` and `0 < I₃`,
`ltnnNorm ε 0 ≤ ltnnNorm ε X` for every `X : Tensor3 ℝ I₁ I₂ I₃`. -/
theorem ltnnNorm_zero_le {ε : ℝ} (hε : 0 < ε) {I₁ I₂ I₃ : ℕ} (hI₃ : 0 < I₃)
    (X : Tensor3 ℝ I₁ I₂ I₃) :
    ltnnNorm ε (0 : Tensor3 ℝ I₁ I₂ I₃) ≤ ltnnNorm ε X := by
  rw [ltnnNorm_zero hI₃, ltnnNorm_def]
  have hI₃_pos : (0 : ℝ) < (I₃ : ℝ) := Nat.cast_pos.2 hI₃
  have hI₃_ne : (I₃ : ℝ) ≠ 0 := hI₃_pos.ne'
  have hsum : (I₃ : ℝ) * ((min I₁ I₂ : ℝ) * Real.log ε) ≤
      ∑ k : Fin I₃, ∑ j : Fin (min I₁ I₂),
        Real.log ((Matrix.toEuclideanLin
          (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j + ε) := by
    calc (I₃ : ℝ) * ((min I₁ I₂ : ℝ) * Real.log ε)
        = ∑ _k : Fin I₃, ∑ _j : Fin (min I₁ I₂), Real.log ε := by
          simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
          Real.log_le_log hε (by
            linarith [(Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues_nonneg j])
  calc (min I₁ I₂ : ℝ) * Real.log ε
      = (I₃ : ℝ)⁻¹ * ((I₃ : ℝ) * ((min I₁ I₂ : ℝ) * Real.log ε)) := by field_simp [hI₃_ne]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hI₃_pos.le)

end Mode3DFTAndLTNN

end TubalTensor

end
