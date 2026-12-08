module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

/-!
# Toeplitz Persymmetry, the Gohberg--Semencul Formula, and Norm Stability

This module develops the algebraic and operator-norm theory of the Gohberg--Semencul inversion
formula for Toeplitz matrices:

1. **Toeplitz inverse persymmetry**: every Toeplitz matrix satisfies `T.antitranspose = T`; and
   every invertible Toeplitz matrix over a commutative ring satisfies `(T⁻¹).antitranspose = T⁻¹`,
   identifying its top/bottom rows with reversed boundary columns `T⁻¹ *ᵥ e₀` and `T⁻¹ *ᵥ e_{n-1}`.
2. **Gohberg--Semencul triangular factors and inversion theorem**: `Matrix.gsfLower`,
   `Matrix.gsfUpper`, `Matrix.gsfStrictLower`, `Matrix.gsfStrictUpper`, `Matrix.gsfCore`, and
   `Matrix.gsfInv`, together with transpose duality via `Fin.rev`, Toeplitz closure, and the
   Gohberg--Semencul inversion formula over commutative rings
   (`Matrix.IsToeplitz.smul_inv_eq_gsfCore`) and fields (`Matrix.IsToeplitz.inv_eq_gsfInv`).
3. **Induced `ℓ¹`/`ℓ∞` operator norms, `ℓ¹` condition number, and GSF stability**:
   submultiplicativity and identity formulas for `Matrix.maxColL1Norm` and `Matrix.maxRowL1Norm`,
   `Matrix.l1CondNumber`, exact `ℓ¹`/`ℓ∞` norms of GSF triangular factors, and uniform `ℓ¹`, `ℓ∞`,
   and `ℓ²` perturbation bounds for `Matrix.gsfInv`.
4. **Low-dimensional witnesses**: an explicit invertible non-symmetric `Fin 3` Toeplitz matrix and
   a `Fin 2` exchange-matrix sharpness witness showing necessity of `x 0 ≠ 0`.

## Main declarations

- `Matrix.IsToeplitz.antitranspose_eq`, `Matrix.IsToeplitz.antitranspose_inv_eq`,
  `Matrix.IsToeplitz.inv_apply_rev`, `Matrix.IsToeplitz.inv_mulVec_single_zero_apply_zero_eq_last`.
- `Matrix.gsfLower`, `Matrix.gsfUpper`, `Matrix.gsfStrictLower`, `Matrix.gsfStrictUpper`,
  `Matrix.gsfCore`, `Matrix.gsfInv`, `Matrix.gsfUpper_eq_transpose_gsfLower`,
  `Matrix.gsfStrictUpper_eq_transpose_gsfStrictLower`.
- `Matrix.IsToeplitz.smul_inv_eq_gsfCore`, `Matrix.IsToeplitz.inv_eq_gsfInv`,
  `Matrix.IsToeplitz.inv_eq_gsfInv_apply`.
- `Matrix.maxRowL1Norm_mul_le`, `Matrix.maxColL1Norm_mul_le`, `Matrix.l1CondNumber`,
  `Matrix.one_le_l1CondNumber`, `Matrix.maxColL1Norm_gsfLower`, `Matrix.maxRowL1Norm_gsfLower`,
  `Matrix.maxColL1Norm_gsfUpper`, `Matrix.maxRowL1Norm_gsfUpper`,
  `Matrix.maxColL1Norm_gsfStrictLower_le`, `Matrix.maxRowL1Norm_gsfStrictLower_le`,
  `Matrix.maxColL1Norm_gsfStrictUpper_le`, `Matrix.maxRowL1Norm_gsfStrictUpper_le`,
  `Matrix.maxColL1Norm_gsfInv_sub_gsfInv_le`, `Matrix.maxRowL1Norm_gsfInv_sub_gsfInv_le`,
  `Matrix.l2_opNorm_gsfInv_sub_gsfInv_le`.
- `Matrix.exists_gsfInv_fin_three`, `Matrix.exists_isToeplitz_gsfInv_ne_inv_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Toeplitz Inverse Persymmetry -/

section ToeplitzPersymmetry

variable {n : ℕ} {R : Type*}

/-- Every Toeplitz matrix is invariant under `Matrix.antitranspose` (persymmetric). -/
theorem IsToeplitz.antitranspose_eq {A : Matrix (Fin n) (Fin n) R} (hA : A.IsToeplitz) :
    A.antitranspose = A := by
  ext i j
  rw [antitranspose_apply]
  refine hA j.rev i.rev i j ?_
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

/-- The inverse of an invertible Toeplitz matrix over a commutative ring is persymmetric. -/
theorem IsToeplitz.antitranspose_inv_eq [CommRing R] {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsToeplitz) (hU : IsUnit T) : (T⁻¹).antitranspose = T⁻¹ := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  have hmul : (T⁻¹).antitranspose * T = 1 := by
    calc (T⁻¹).antitranspose * T
        = (T⁻¹).antitranspose * T.antitranspose := by rw [hT.antitranspose_eq]
      _ = (T * T⁻¹).antitranspose := (antitranspose_mul T T⁻¹).symm
      _ = (1 : Matrix (Fin n) (Fin n) R).antitranspose := by rw [mul_nonsing_inv T hdet]
      _ = 1 := antitranspose_one
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Entrywise persymmetry of the inverse of an invertible Toeplitz matrix. -/
theorem IsToeplitz.inv_apply_rev [CommRing R] {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsToeplitz) (hU : IsUnit T) (i j : Fin n) :
    T⁻¹ i j = T⁻¹ j.rev i.rev := by
  simpa only [antitranspose_apply] using congr_fun (congr_fun (hT.antitranspose_inv_eq hU).symm i) j

/-- For `n ≥ 1`, the `(0, 0)`-entry of `T⁻¹` equals the `(n - 1, n - 1)`-entry (`ξ₀ = η_{n-1}`). -/
theorem IsToeplitz.inv_mulVec_single_zero_apply_zero_eq_last [CommRing R] [NeZero n]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (hU : IsUnit T) :
    (T⁻¹ *ᵥ Pi.single 0 (1 : R)) 0 =
      (T⁻¹ *ᵥ Pi.single (0 : Fin n).rev (1 : R)) (0 : Fin n).rev := by
  simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply]
  exact hT.inv_apply_rev hU 0 0

/-- Row `0` of `T⁻¹` is the reversal of its last column `y = T⁻¹ *ᵥ e_{n-1}`. -/
theorem IsToeplitz.inv_apply_zero_row [CommRing R] [NeZero n]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (hU : IsUnit T) (j : Fin n) :
    T⁻¹ 0 j = (T⁻¹ *ᵥ Pi.single (0 : Fin n).rev (1 : R)) j.rev := by
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using
    hT.inv_apply_rev hU 0 j

/-- Row `n - 1` of `T⁻¹` is the reversal of its first column `x = T⁻¹ *ᵥ e₀`. -/
theorem IsToeplitz.inv_apply_last_row [CommRing R] [NeZero n]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (hU : IsUnit T) (j : Fin n) :
    T⁻¹ (0 : Fin n).rev j = (T⁻¹ *ᵥ Pi.single (0 : Fin n) (1 : R)) j.rev := by
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, Fin.rev_rev, col_apply] using
    hT.inv_apply_rev hU (0 : Fin n).rev j

end ToeplitzPersymmetry

/-! ### 2. Gohberg--Semencul Triangular Factors -/

section GSFFactors

variable {n : ℕ} {R : Type*}

section Zero

variable [Zero R]

/-- The lower-triangular Toeplitz factor $L_x$ with first column `x : Fin n → R`. -/
def gsfLower (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : j.val ≤ i.val then x ⟨i.val - j.val, by omega⟩ else 0

/-- Definitional expansion of `Matrix.gsfLower`. -/
theorem gsfLower_def (x : Fin n → R) :
    gsfLower x = Matrix.of fun i j ↦ if h : j.val ≤ i.val then x ⟨i.val - j.val, by omega⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.gsfLower`. -/
@[simp, grind =]
theorem gsfLower_apply (x : Fin n → R) (i j : Fin n) :
    gsfLower x i j = if h : j.val ≤ i.val then x ⟨i.val - j.val, by omega⟩ else 0 := rfl

/-- The upper-triangular Toeplitz factor $R_y$ with last column `y : Fin n → R` and first row
`y_{n-1}, y_{n-2}, …, y₀`. -/
def gsfUpper (y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : i.val ≤ j.val then y ⟨n - 1 + i.val - j.val, by omega⟩ else 0

/-- Definitional expansion of `Matrix.gsfUpper`. -/
theorem gsfUpper_def (y : Fin n → R) :
    gsfUpper y = Matrix.of fun i j ↦
      if h : i.val ≤ j.val then y ⟨n - 1 + i.val - j.val, by omega⟩ else 0 := rfl

/-- Entrywise evaluation of `Matrix.gsfUpper`. -/
@[simp, grind =]
theorem gsfUpper_apply (y : Fin n → R) (i j : Fin n) :
    gsfUpper y i j = if h : i.val ≤ j.val then y ⟨n - 1 + i.val - j.val, by omega⟩ else 0 := rfl

/-- The strictly lower-triangular Toeplitz factor $L_y^0$ with first subdiagonal `y₀` and zero
diagonal. -/
def gsfStrictLower (y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : j.val < i.val then y ⟨i.val - j.val - 1, by omega⟩ else 0

/-- Definitional expansion of `Matrix.gsfStrictLower`. -/
theorem gsfStrictLower_def (y : Fin n → R) :
    gsfStrictLower y = Matrix.of fun i j ↦
      if h : j.val < i.val then y ⟨i.val - j.val - 1, by omega⟩ else 0 := rfl

/-- Entrywise evaluation of `Matrix.gsfStrictLower`. -/
@[simp, grind =]
theorem gsfStrictLower_apply (y : Fin n → R) (i j : Fin n) :
    gsfStrictLower y i j = if h : j.val < i.val then y ⟨i.val - j.val - 1, by omega⟩ else 0 := rfl

/-- The strictly upper-triangular Toeplitz factor $R_x^0$ with last column `[x₁, …, x_{n-1}, 0]ᵀ`
and zero diagonal. -/
def gsfStrictUpper (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : i.val < j.val then x ⟨n + i.val - j.val, by omega⟩ else 0

/-- Definitional expansion of `Matrix.gsfStrictUpper`. -/
theorem gsfStrictUpper_def (x : Fin n → R) :
    gsfStrictUpper x = Matrix.of fun i j ↦
      if h : i.val < j.val then x ⟨n + i.val - j.val, by omega⟩ else 0 := rfl

/-- Entrywise evaluation of `Matrix.gsfStrictUpper`. -/
@[simp, grind =]
theorem gsfStrictUpper_apply (x : Fin n → R) (i j : Fin n) :
    gsfStrictUpper x i j = if h : i.val < j.val then x ⟨n + i.val - j.val, by omega⟩ else 0 := rfl

/-- Transpose duality: `gsfUpper y = (gsfLower (y ∘ Fin.rev))ᵀ`. -/
theorem gsfUpper_eq_transpose_gsfLower (y : Fin n → R) :
    gsfUpper y = (gsfLower (y ∘ Fin.rev))ᵀ := by
  ext i j
  simp only [gsfUpper_apply, transpose_apply, gsfLower_apply, Function.comp_apply]
  split_ifs with hij
  · congr 1; ext; simp only [Fin.val_rev]; omega
  · rfl

/-- Transpose duality: `gsfStrictUpper x = (gsfStrictLower (x ∘ Fin.rev))ᵀ`. -/
theorem gsfStrictUpper_eq_transpose_gsfStrictLower (x : Fin n → R) :
    gsfStrictUpper x = (gsfStrictLower (x ∘ Fin.rev))ᵀ := by
  ext i j
  simp only [gsfStrictUpper_apply, transpose_apply, gsfStrictLower_apply, Function.comp_apply]
  split_ifs with hij
  · congr 1; ext; simp only [Fin.val_rev]; omega
  · rfl

@[simp, grind =] theorem gsfLower_zero : gsfLower (0 : Fin n → R) = 0 := by
  ext i j; simp

@[simp, grind =] theorem gsfUpper_zero : gsfUpper (0 : Fin n → R) = 0 := by
  ext i j; simp

@[simp, grind =] theorem gsfStrictLower_zero : gsfStrictLower (0 : Fin n → R) = 0 := by
  ext i j; simp

@[simp, grind =] theorem gsfStrictUpper_zero : gsfStrictUpper (0 : Fin n → R) = 0 := by
  ext i j; simp

/-- Every lower-triangular Gohberg--Semencul factor `gsfLower x` is Toeplitz. -/
theorem isToeplitz_gsfLower (x : Fin n → R) : (gsfLower x).IsToeplitz := by
  rw [isToeplitz_def]
  intro i₁ j₁ i₂ j₂ h
  simp only [gsfLower_apply]
  split_ifs with h1 h2
  · congr 1; ext; dsimp; omega
  · omega
  · omega
  · rfl

/-- Every upper-triangular Gohberg--Semencul factor `gsfUpper y` is Toeplitz. -/
theorem isToeplitz_gsfUpper (y : Fin n → R) : (gsfUpper y).IsToeplitz := by
  rw [gsfUpper_eq_transpose_gsfLower]
  exact (isToeplitz_gsfLower _).transpose

/-- Every strictly lower-triangular Gohberg--Semencul factor `gsfStrictLower y` is Toeplitz. -/
theorem isToeplitz_gsfStrictLower (y : Fin n → R) : (gsfStrictLower y).IsToeplitz := by
  rw [isToeplitz_def]
  intro i₁ j₁ i₂ j₂ h
  simp only [gsfStrictLower_apply]
  split_ifs with h1 h2
  · congr 1; ext; dsimp; omega
  · omega
  · omega
  · rfl

/-- Every strictly upper-triangular Gohberg--Semencul factor `gsfStrictUpper x` is Toeplitz. -/
theorem isToeplitz_gsfStrictUpper (x : Fin n → R) : (gsfStrictUpper x).IsToeplitz := by
  rw [gsfStrictUpper_eq_transpose_gsfStrictLower]
  exact (isToeplitz_gsfStrictLower _).transpose

end Zero

section AddCommGroup

variable [AddCommGroup R]

@[simp, grind =] theorem gsfLower_add (x₁ x₂ : Fin n → R) :
    gsfLower (x₁ + x₂) = gsfLower x₁ + gsfLower x₂ := by
  ext i j; simp only [gsfLower_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfLower_neg (x : Fin n → R) : gsfLower (-x) = -gsfLower x := by
  ext i j; simp only [gsfLower_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfLower_sub (x₁ x₂ : Fin n → R) :
    gsfLower (x₁ - x₂) = gsfLower x₁ - gsfLower x₂ := by
  ext i j; simp only [gsfLower_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfUpper_add (y₁ y₂ : Fin n → R) :
    gsfUpper (y₁ + y₂) = gsfUpper y₁ + gsfUpper y₂ := by
  ext i j; simp only [gsfUpper_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfUpper_neg (y : Fin n → R) : gsfUpper (-y) = -gsfUpper y := by
  ext i j; simp only [gsfUpper_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfUpper_sub (y₁ y₂ : Fin n → R) :
    gsfUpper (y₁ - y₂) = gsfUpper y₁ - gsfUpper y₂ := by
  ext i j; simp only [gsfUpper_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictLower_add (y₁ y₂ : Fin n → R) :
    gsfStrictLower (y₁ + y₂) = gsfStrictLower y₁ + gsfStrictLower y₂ := by
  ext i j; simp only [gsfStrictLower_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictLower_neg (y : Fin n → R) :
    gsfStrictLower (-y) = -gsfStrictLower y := by
  ext i j; simp only [gsfStrictLower_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictLower_sub (y₁ y₂ : Fin n → R) :
    gsfStrictLower (y₁ - y₂) = gsfStrictLower y₁ - gsfStrictLower y₂ := by
  ext i j; simp only [gsfStrictLower_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictUpper_add (x₁ x₂ : Fin n → R) :
    gsfStrictUpper (x₁ + x₂) = gsfStrictUpper x₁ + gsfStrictUpper x₂ := by
  ext i j; simp only [gsfStrictUpper_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictUpper_neg (x : Fin n → R) :
    gsfStrictUpper (-x) = -gsfStrictUpper x := by
  ext i j; simp only [gsfStrictUpper_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictUpper_sub (x₁ x₂ : Fin n → R) :
    gsfStrictUpper (x₁ - x₂) = gsfStrictUpper x₁ - gsfStrictUpper x₂ := by
  ext i j; simp only [gsfStrictUpper_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp

end AddCommGroup

section SMul

variable {S : Type*} [Zero R] [SMulZeroClass S R]

@[simp, grind =] theorem gsfLower_smul (c : S) (x : Fin n → R) :
    gsfLower (c • x) = c • gsfLower x := by
  ext i j; simp only [gsfLower_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfUpper_smul (c : S) (y : Fin n → R) :
    gsfUpper (c • y) = c • gsfUpper y := by
  ext i j; simp only [gsfUpper_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictLower_smul (c : S) (y : Fin n → R) :
    gsfStrictLower (c • y) = c • gsfStrictLower y := by
  ext i j; simp only [gsfStrictLower_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

@[simp, grind =] theorem gsfStrictUpper_smul (c : S) (x : Fin n → R) :
    gsfStrictUpper (c • x) = c • gsfStrictUpper x := by
  ext i j; simp only [gsfStrictUpper_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

end SMul

section KernelAndInv

/-- The unnormalized Gohberg--Semencul kernel `L_x * R_y - L_y^0 * R_x^0`. -/
def gsfCore [Ring R] (x y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  gsfLower x * gsfUpper y - gsfStrictLower y * gsfStrictUpper x

/-- Definitional expansion of `Matrix.gsfCore`. -/
theorem gsfCore_def [Ring R] (x y : Fin n → R) :
    gsfCore x y = gsfLower x * gsfUpper y - gsfStrictLower y * gsfStrictUpper x := rfl

@[simp, grind =] theorem gsfCore_zero_left [Ring R] (y : Fin n → R) :
    gsfCore (0 : Fin n → R) y = 0 := by
  simp [gsfCore_def]

@[simp, grind =] theorem gsfCore_zero_right [Ring R] (x : Fin n → R) :
    gsfCore x (0 : Fin n → R) = 0 := by
  simp [gsfCore_def]

/-- The Gohberg--Semencul approximate inverse `(x 0)⁻¹ • (L_x * R_y - L_y^0 * R_x^0)`. -/
def gsfInv [DivisionRing R] [NeZero n] (x y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (x 0)⁻¹ • gsfCore x y

/-- Definitional expansion of `Matrix.gsfInv`. -/
theorem gsfInv_def [DivisionRing R] [NeZero n] (x y : Fin n → R) :
    gsfInv x y = (x 0)⁻¹ • gsfCore x y := rfl

/-- Expanded factor form of `Matrix.gsfInv` over a field. -/
theorem gsfInv_eq_smul_sub [Field R] [NeZero n] (x y : Fin n → R) :
    gsfInv x y = gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
      gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) := by
  rw [gsfInv_def, gsfCore_def, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, gsfLower_smul,
    gsfStrictUpper_smul]

end KernelAndInv

end GSFFactors

/-! ### 3. The Gohberg--Semencul Toeplitz Inversion Theorem -/

section GSFInversion

private lemma gsfCore_row_zero {m : ℕ} {R : Type*} [Ring R] (x y : Fin (m + 1) → R)
    (j : Fin (m + 1)) : gsfCore x y 0 j = x 0 * y j.rev := by
  rw [gsfCore_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ k : Fin (m + 1), gsfLower x 0 k * gsfUpper y k j) = x 0 * y j.rev := by
    rw [Finset.sum_eq_single 0]
    · simp only [gsfLower_apply, gsfUpper_apply, Fin.val_zero, zero_le, ↓reduceDIte, tsub_zero,
        add_zero]
      congr 2; ext; simp only [Fin.val_rev]; omega
    · intro k _ hk
      have hk0 : ¬ k.val ≤ (0 : Fin (m + 1)).val := by
        have hkval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp only [Fin.val_zero]; omega
      rw [gsfLower_apply, dite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h2 : (∑ k : Fin (m + 1), gsfStrictLower y 0 k * gsfStrictUpper x k j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [gsfStrictLower_apply]
  rw [h1, h2, sub_zero]

private lemma gsfCore_col_zero {m : ℕ} {R : Type*} [Ring R] (x y : Fin (m + 1) → R)
    (i : Fin (m + 1)) : gsfCore x y i 0 = x i * y (Fin.last m) := by
  rw [gsfCore_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ k : Fin (m + 1), gsfLower x i k * gsfUpper y k 0) = x i * y (Fin.last m) := by
    rw [Finset.sum_eq_single 0]
    · simp only [gsfLower_apply, gsfUpper_apply, Fin.val_zero, zero_le, ↓reduceDIte, tsub_zero,
        Nat.add_zero]
      rfl
    · intro k _ hk
      have hk0 : ¬ k.val ≤ (0 : Fin (m + 1)).val := by
        have hkval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp only [Fin.val_zero]; omega
      rw [gsfUpper_apply, dite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h2 : (∑ k : Fin (m + 1), gsfStrictLower y i k * gsfStrictUpper x k 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [gsfStrictUpper_apply]
  rw [h1, h2, sub_zero]

private lemma gsfLower_mul_gsfUpper_succ_sub {m : ℕ} {R : Type*} [Ring R] (x y : Fin (m + 1) → R)
    (i j : Fin m) :
    (gsfLower x * gsfUpper y) i.succ j.succ - (gsfLower x * gsfUpper y) i.castSucc j.castSucc =
      x i.succ * y j.succ.rev := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : gsfLower x i.succ 0 * gsfUpper y 0 j.succ = x i.succ * y j.succ.rev := by
    simp only [gsfLower_apply, gsfUpper_apply, Fin.val_zero, zero_le, ↓reduceDIte, tsub_zero,
      add_zero]
    congr 2; ext; simp only [Fin.val_rev]; omega
  have htail : (∑ k : Fin m, gsfLower x i.succ k.succ * gsfUpper y k.succ j.succ) =
      ∑ k : Fin (m + 1), gsfLower x i.castSucc k * gsfUpper y k j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hlast : gsfLower x i.castSucc (Fin.last m) * gsfUpper y (Fin.last m) j.castSucc = 0 := by
      have hj : ¬ (Fin.last m : Fin (m + 1)).val ≤ j.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [gsfUpper_apply, dite_eq_right_iff.mpr fun h ↦ (hj h).elim, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gsfLower_apply, gsfUpper_apply, Fin.val_succ, Fin.val_castSucc]
    have hL : (if h : k.val + 1 ≤ i.val + 1 then x ⟨i.val + 1 - (k.val + 1), by omega⟩ else 0) =
        (if h : k.val ≤ i.val then x ⟨i.val - k.val, by omega⟩ else 0) := by
      split_ifs with h1 h2
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    have hU : (if h : k.val + 1 ≤ j.val + 1 then
          y ⟨m + 1 - 1 + (k.val + 1) - (j.val + 1), by omega⟩ else 0) =
        (if h : k.val ≤ j.val then y ⟨m + 1 - 1 + k.val - j.val, by omega⟩ else 0) := by
      split_ifs with h1 h2
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    rw [hL, hU]
  rw [h0, htail, add_sub_cancel_right]

private lemma gsfStrictLower_mul_gsfStrictUpper_succ_sub {m : ℕ} {R : Type*} [Ring R]
    (x y : Fin (m + 1) → R) (i j : Fin m) :
    (gsfStrictLower y * gsfStrictUpper x) i.succ j.succ -
        (gsfStrictLower y * gsfStrictUpper x) i.castSucc j.castSucc =
      y i.castSucc * x j.castSucc.rev := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : gsfStrictLower y i.succ 0 * gsfStrictUpper x 0 j.succ =
      y i.castSucc * x j.castSucc.rev := by
    simp only [gsfStrictLower_apply, gsfStrictUpper_apply, Fin.val_zero, Fin.val_succ,
      Nat.zero_lt_succ, ↓reduceDIte]
    have h1 : (⟨i.val + 1 - 0 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
      Fin.ext (by simp)
    have h2 : (⟨m + 1 + 0 - (j.val + 1), by omega⟩ : Fin (m + 1)) = j.castSucc.rev :=
      Fin.ext (by simp [Fin.val_rev])
    rw [h1, h2]
  have htail : (∑ k : Fin m, gsfStrictLower y i.succ k.succ * gsfStrictUpper x k.succ j.succ) =
      ∑ k : Fin (m + 1), gsfStrictLower y i.castSucc k * gsfStrictUpper x k j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hlast : gsfStrictLower y i.castSucc (Fin.last m) *
        gsfStrictUpper x (Fin.last m) j.castSucc = 0 := by
      have hj : ¬ (Fin.last m : Fin (m + 1)).val < j.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [gsfStrictUpper_apply, dite_eq_right_iff.mpr fun h ↦ (hj h).elim, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gsfStrictLower_apply, gsfStrictUpper_apply, Fin.val_succ, Fin.val_castSucc]
    have hL : (if h : k.val + 1 < i.val + 1 then
          y ⟨i.val + 1 - (k.val + 1) - 1, by omega⟩ else 0) =
        (if h : k.val < i.val then y ⟨i.val - k.val - 1, by omega⟩ else 0) := by
      split_ifs with h1 h2
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    have hU : (if h : k.val + 1 < j.val + 1 then
          x ⟨m + 1 + (k.val + 1) - (j.val + 1), by omega⟩ else 0) =
        (if h : k.val < j.val then x ⟨m + 1 + k.val - j.val, by omega⟩ else 0) := by
      split_ifs with h1 h2
      · congr 1; ext; dsimp; omega
      · omega
      · omega
      · rfl
    rw [hL, hU]
  rw [h0, htail, add_sub_cancel_right]

private lemma gsfCore_succ_sub {m : ℕ} {R : Type*} [Ring R] (x y : Fin (m + 1) → R)
    (i j : Fin m) :
    gsfCore x y i.succ j.succ - gsfCore x y i.castSucc j.castSucc =
      x i.succ * y j.succ.rev - y i.castSucc * x j.castSucc.rev := by
  simp only [gsfCore_def, Matrix.sub_apply]
  have h1 := gsfLower_mul_gsfUpper_succ_sub x y i j
  have h2 := gsfStrictLower_mul_gsfStrictUpper_succ_sub x y i j
  calc
    (gsfLower x * gsfUpper y) i.succ j.succ - (gsfStrictLower y * gsfStrictUpper x) i.succ j.succ -
        ((gsfLower x * gsfUpper y) i.castSucc j.castSucc -
          (gsfStrictLower y * gsfStrictUpper x) i.castSucc j.castSucc) =
        ((gsfLower x * gsfUpper y) i.succ j.succ -
          (gsfLower x * gsfUpper y) i.castSucc j.castSucc) -
        ((gsfStrictLower y * gsfStrictUpper x) i.succ j.succ -
          (gsfStrictLower y * gsfStrictUpper x) i.castSucc j.castSucc) := by abel
    _ = x i.succ * y j.succ.rev - y i.castSucc * x j.castSucc.rev := by rw [h1, h2]

private lemma eq_of_row_zero_col_zero_succ_sub {m : ℕ} {R : Type*} [AddCommGroup R]
    {M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hrow : ∀ j, M 0 j = N 0 j) (hcol : ∀ i, M i 0 = N i 0)
    (hstep : ∀ i j : Fin m, M i.succ j.succ - M i.castSucc j.castSucc =
      N i.succ j.succ - N i.castSucc j.castSucc) : M = N := by
  ext i j
  have hnat : ∀ k a b : ℕ, (ha : a < m + 1) → (hb : b < m + 1) →
      min a b = k → M ⟨a, ha⟩ ⟨b, hb⟩ = N ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb hmin
      rcases Nat.min_eq_zero_iff.mp hmin with rfl | rfl
      · exact hrow ⟨b, hb⟩
      · exact hcol ⟨a, ha⟩
    | succ k ih =>
      intro a b ha hb hmin
      have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      let i' : Fin m := ⟨a - 1, by omega⟩
      let j' : Fin m := ⟨b - 1, by omega⟩
      have hi'_succ : i'.succ = ⟨a, ha⟩ := Fin.ext (by dsimp [i']; omega)
      have hj'_succ : j'.succ = ⟨b, hb⟩ := Fin.ext (by dsimp [j']; omega)
      have hprev := ih (a - 1) (b - 1) (by omega) (by omega) (by omega)
      have hst := hstep i' j'
      rw [hi'_succ, hj'_succ] at hst
      change M ⟨a, ha⟩ ⟨b, hb⟩ - M i'.castSucc j'.castSucc =
        N ⟨a, ha⟩ ⟨b, hb⟩ - N i'.castSucc j'.castSucc at hst
      have hcast_eq : M i'.castSucc j'.castSucc = N i'.castSucc j'.castSucc := hprev
      rw [hcast_eq] at hst
      exact sub_left_inj.mp hst
  exact hnat (min i.val j.val) i.val j.val i.isLt j.isLt rfl

private lemma inv_displacement_of_isToeplitz {m : ℕ} {R : Type*} [CommRing R]
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hT : T.IsToeplitz) (hU : IsUnit T)
    {x y : Fin (m + 1) → R} (hx : T *ᵥ x = Pi.single 0 1)
    (hy : T *ᵥ y = Pi.single (0 : Fin (m + 1)).rev 1) {u : Rˣ} (hx0 : x 0 = u) (i j : Fin m) :
    (u : R) * (T⁻¹ i.succ j.succ - T⁻¹ i.castSucc j.castSucc) =
      x i.succ * y j.succ.rev - y i.castSucc * x j.castSucc.rev := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  have hTS : T * T⁻¹ = 1 := mul_nonsing_inv T hdet
  have hST : T⁻¹ * T = 1 := nonsing_inv_mul T hdet
  have hx_eq : x = T⁻¹ *ᵥ Pi.single 0 1 := by
    calc x = (T⁻¹ * T) *ᵥ x := by rw [hST, one_mulVec]
      _ = T⁻¹ *ᵥ Pi.single 0 1 := by rw [← mulVec_mulVec, hx]
  have hy_eq : y = T⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)).rev 1 := by
    calc y = (T⁻¹ * T) *ᵥ y := by rw [hST, one_mulVec]
      _ = T⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)).rev 1 := by rw [← mulVec_mulVec, hy]
  have hym : y (0 : Fin (m + 1)).rev = (u : R) := by
    rw [hy_eq, ← hx0, hx_eq]; exact (hT.inv_mulVec_single_zero_apply_zero_eq_last hU).symm
  have hrow0 (k : Fin (m + 1)) : T⁻¹ 0 k = y k.rev := by
    rw [hy_eq]; exact hT.inv_apply_zero_row hU k
  have hrowm (k : Fin (m + 1)) : T⁻¹ (0 : Fin (m + 1)).rev k = x k.rev := by
    rw [hx_eq]; exact hT.inv_apply_last_row hU k
  let ui : R := (u⁻¹ : Rˣ)
  let Tm : Matrix (Fin m) (Fin m) R := T.submatrix Fin.castSucc Fin.castSucc
  have hTm_succ : T.submatrix Fin.succ Fin.succ = Tm := by
    ext r s; exact hT r.succ s.succ r.castSucc s.castSucc (by simp)
  let A : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun r s ↦ T⁻¹ r.succ s.succ - ui * (x r.succ * y s.succ.rev)
  let B : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun r s ↦ T⁻¹ r.castSucc s.castSucc - ui * (y r.castSucc * x s.castSucc.rev)
  have hTmA : Tm * A = 1 := by
    ext r s
    rw [Matrix.mul_apply, ← hTm_succ]
    simp only [submatrix_apply, A, Matrix.of_apply]
    have hTS_rs : (T * T⁻¹) r.succ s.succ = (1 : Matrix (Fin m) (Fin m) R) r s := by
      simp [hTS, Matrix.one_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hTS_rs
    have hx_r : (T *ᵥ x) r.succ = 0 := by rw [hx, Pi.single_eq_of_ne (Fin.succ_ne_zero r)]
    rw [mulVec, dotProduct, Fin.sum_univ_succ] at hx_r
    have hsum1 : (∑ k : Fin m, T r.succ k.succ * T⁻¹ k.succ s.succ) =
        (1 : Matrix (Fin m) (Fin m) R) r s - T r.succ 0 * y s.succ.rev := by
      rw [← hrow0 s.succ]; exact eq_sub_of_add_eq' hTS_rs
    have hsum2 : (∑ k : Fin m, T r.succ k.succ * x k.succ) = -(T r.succ 0 * (u : R)) := by
      rw [← hx0]; exact eq_neg_of_add_eq_zero_right hx_r
    calc ∑ k : Fin m, T r.succ k.succ *
          (T⁻¹ k.succ s.succ - ui * (x k.succ * y s.succ.rev))
        = (∑ k : Fin m, T r.succ k.succ * T⁻¹ k.succ s.succ) -
            (ui * y s.succ.rev) * ∑ k : Fin m, T r.succ k.succ * x k.succ := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 : Matrix (Fin m) (Fin m) R) r s - T r.succ 0 * y s.succ.rev -
            (ui * y s.succ.rev) * (-(T r.succ 0 * (u : R))) := by rw [hsum1, hsum2]
      _ = (1 : Matrix (Fin m) (Fin m) R) r s := by
          have huu : ui * (u : R) = 1 := Units.inv_mul u
          calc (1 : Matrix (Fin m) (Fin m) R) r s - T r.succ 0 * y s.succ.rev -
                (ui * y s.succ.rev) * (-(T r.succ 0 * (u : R)))
              = (1 : Matrix (Fin m) (Fin m) R) r s - T r.succ 0 * y s.succ.rev +
                  (ui * (u : R)) * (T r.succ 0 * y s.succ.rev) := by ring
            _ = (1 : Matrix (Fin m) (Fin m) R) r s := by rw [huu, one_mul]; ring
  have hBTm : B * Tm = 1 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [submatrix_apply, Tm, B, Matrix.of_apply]
    have hST_rs : (T⁻¹ * T) r.castSucc s.castSucc = (1 : Matrix (Fin m) (Fin m) R) r s := by
      simp [hST, Matrix.one_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hST_rs
    have hST_ms : (T⁻¹ * T) (0 : Fin (m + 1)).rev s.castSucc = 0 := by
      rw [hST, Matrix.one_apply_ne]
      rw [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.val_zero, Fin.val_castSucc]; omega
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hST_ms
    have hlast_T : T⁻¹ (0 : Fin (m + 1)).rev (Fin.last m) = (u : R) := by
      rw [hrowm (Fin.last m), ← hx0]; congr 1; ext; simp
    have hsum1 : (∑ k : Fin m, T⁻¹ r.castSucc k.castSucc * T k.castSucc s.castSucc) =
        (1 : Matrix (Fin m) (Fin m) R) r s -
          T⁻¹ r.castSucc (Fin.last m) * T (Fin.last m) s.castSucc :=
      eq_sub_of_add_eq hST_rs
    have hsum2 : (∑ k : Fin m, x k.castSucc.rev * T k.castSucc s.castSucc) =
        -((u : R) * T (Fin.last m) s.castSucc) := by
      have hs' : (∑ k : Fin m, T⁻¹ (0 : Fin (m + 1)).rev k.castSucc * T k.castSucc s.castSucc) +
          (u : R) * T (Fin.last m) s.castSucc = 0 := by
        simpa only [hlast_T] using hST_ms
      have hcongr : (∑ k : Fin m, x k.castSucc.rev * T k.castSucc s.castSucc) =
          ∑ k : Fin m, T⁻¹ (0 : Fin (m + 1)).rev k.castSucc * T k.castSucc s.castSucc :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hrowm k.castSucc]
      rw [hcongr]; exact eq_neg_of_add_eq_zero_left hs'
    have hyr : T⁻¹ r.castSucc (Fin.last m) = y r.castSucc := by
      have hrev_last : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
      rw [hy_eq, hrev_last]
      simp [mulVec_single]
    calc ∑ k : Fin m,
          (T⁻¹ r.castSucc k.castSucc - ui * (y r.castSucc * x k.castSucc.rev)) *
            T k.castSucc s.castSucc
        = (∑ k : Fin m, T⁻¹ r.castSucc k.castSucc * T k.castSucc s.castSucc) -
            (ui * y r.castSucc) * ∑ k : Fin m, x k.castSucc.rev * T k.castSucc s.castSucc := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 : Matrix (Fin m) (Fin m) R) r s - y r.castSucc * T (Fin.last m) s.castSucc -
            (ui * y r.castSucc) * (-((u : R) * T (Fin.last m) s.castSucc)) := by
          rw [hsum1, hyr, hsum2]
      _ = (1 : Matrix (Fin m) (Fin m) R) r s := by
          have huu : ui * (u : R) = 1 := Units.inv_mul u
          calc (1 : Matrix (Fin m) (Fin m) R) r s - y r.castSucc * T (Fin.last m) s.castSucc -
                (ui * y r.castSucc) * (-((u : R) * T (Fin.last m) s.castSucc))
              = (1 : Matrix (Fin m) (Fin m) R) r s - y r.castSucc * T (Fin.last m) s.castSucc +
                  (ui * (u : R)) * (y r.castSucc * T (Fin.last m) s.castSucc) := by ring
            _ = (1 : Matrix (Fin m) (Fin m) R) r s := by rw [huu, one_mul]; ring
  have hAB : A = B := by
    calc A = (B * Tm) * A := by rw [hBTm, Matrix.one_mul]
      _ = B * (Tm * A) := Matrix.mul_assoc B Tm A
      _ = B := by rw [hTmA, Matrix.mul_one]
  have hAB_ij := congr_fun (congr_fun hAB i) j
  simp only [A, B, Matrix.of_apply] at hAB_ij
  have hu_mul := congrArg ((u : R) * ·) hAB_ij
  simp only [mul_sub] at hu_mul
  have huu1 : (u : R) * (ui * (x i.succ * y j.succ.rev)) = x i.succ * y j.succ.rev := by
    rw [← mul_assoc, Units.mul_inv u, one_mul]
  have huu2 : (u : R) * (ui * (y i.castSucc * x j.castSucc.rev)) =
      y i.castSucc * x j.castSucc.rev := by
    rw [← mul_assoc, Units.mul_inv u, one_mul]
  rw [huu1, huu2] at hu_mul
  have hdiff : (u : R) * (T⁻¹ i.succ j.succ - T⁻¹ i.castSucc j.castSucc) =
      (u : R) * T⁻¹ i.succ j.succ - (u : R) * T⁻¹ i.castSucc j.castSucc := mul_sub _ _ _
  rw [hdiff]
  linear_combination hu_mul

/-- **Gohberg--Semencul Toeplitz Inversion Formula (commutative ring form)**: if `T` is an
invertible `n × n` Toeplitz matrix (`n ≥ 1`) over a commutative ring `R`, `T *ᵥ x = e₀`,
`T *ᵥ y = e_{n-1}`, and `x 0` is a unit in `R`, then `x 0 • T⁻¹ = gsfCore x y`. -/
theorem IsToeplitz.smul_inv_eq_gsfCore {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (hU : IsUnit T) {x y : Fin n → R}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    (hx0 : IsUnit (x 0)) : x 0 • T⁻¹ = gsfCore x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases hx0 with ⟨u, hu⟩
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  have hST : T⁻¹ * T = 1 := nonsing_inv_mul T hdet
  have hx_eq : x = T⁻¹ *ᵥ Pi.single 0 1 := by
    calc x = (T⁻¹ * T) *ᵥ x := by rw [hST, one_mulVec]
      _ = T⁻¹ *ᵥ Pi.single 0 1 := by rw [← mulVec_mulVec, hx]
  have hy_eq : y = T⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)).rev 1 := by
    calc y = (T⁻¹ * T) *ᵥ y := by rw [hST, one_mulVec]
      _ = T⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)).rev 1 := by rw [← mulVec_mulVec, hy]
  refine (eq_of_row_zero_col_zero_succ_sub (M := x 0 • T⁻¹) (N := gsfCore x y) ?_ ?_ ?_)
  · intro j
    rw [Matrix.smul_apply, smul_eq_mul, gsfCore_row_zero, hy_eq, hT.inv_apply_zero_row hU j]
  · intro i
    have hxi : x i = T⁻¹ i 0 := by
      rw [hx_eq]
      simp [mulVec_single]
    have hy_last : y (Fin.last m) = x 0 := by
      have hrev_last : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
      have h' : (T⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)).rev (1 : R)) (0 : Fin (m + 1)).rev =
          y (Fin.last m) := by
        rw [← hy_eq, hrev_last]
      rw [← h', ← hT.inv_mulVec_single_zero_apply_zero_eq_last hU, ← hx_eq]
    rw [Matrix.smul_apply, smul_eq_mul, gsfCore_col_zero, ← hxi, hy_last, mul_comm]
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← mul_sub, ← hu, inv_displacement_of_isToeplitz hT hU hx hy hu.symm i j,
      gsfCore_succ_sub]

/-- **Gohberg--Semencul Toeplitz Inversion Formula (field form)**: if `T` is an invertible
`n × n` Toeplitz matrix (`n ≥ 1`) over a field `K`, `T *ᵥ x = e₀`, `T *ᵥ y = e_{n-1}`, and
`x 0 ≠ 0`, then `T⁻¹ = gsfInv x y`. -/
theorem IsToeplitz.inv_eq_gsfInv {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {T : Matrix (Fin n) (Fin n) K} (hT : T.IsToeplitz) (hU : IsUnit T) {x y : Fin n → K}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    (hx0 : x 0 ≠ 0) : T⁻¹ = gsfInv x y := by
  rw [gsfInv_def, ← hT.smul_inv_eq_gsfCore hU hx hy hx0.isUnit, smul_smul, inv_mul_cancel₀ hx0,
    one_smul]

/-- **Gohberg--Semencul Toeplitz Inversion Formula** directly in terms of `T⁻¹ *ᵥ e₀` and
`T⁻¹ *ᵥ e_{n-1}`. -/
theorem IsToeplitz.inv_eq_gsfInv_apply {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {T : Matrix (Fin n) (Fin n) K} (hT : T.IsToeplitz) (hU : IsUnit T)
    (hx0 : (T⁻¹ *ᵥ Pi.single 0 (1 : K)) 0 ≠ 0) :
    T⁻¹ = gsfInv (T⁻¹ *ᵥ Pi.single 0 1) (T⁻¹ *ᵥ Pi.single (0 : Fin n).rev 1) := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  exact hT.inv_eq_gsfInv hU (by rw [mulVec_mulVec, mul_nonsing_inv T hdet, one_mulVec])
    (by rw [mulVec_mulVec, mul_nonsing_inv T hdet, one_mulVec]) hx0

end GSFInversion

/-! ### 4. Induced `ℓ¹`/`ℓ∞` Matrix Norm Algebra, `ℓ¹` Condition Number, and GSF Bounds -/

section MatrixL1Algebra

section SeminormedAddCommGroup

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup α]

/-- Difference triangle inequality for `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_sub_le (A B : Matrix ι κ α) :
    maxRowL1Norm (A - B) ≤ maxRowL1Norm A + maxRowL1Norm B := by
  simpa only [sub_eq_add_neg, maxRowL1Norm_neg] using maxRowL1Norm_add_le A (-B)

/-- Difference triangle inequality for `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_sub_le (A B : Matrix ι κ α) :
    maxColL1Norm (A - B) ≤ maxColL1Norm A + maxColL1Norm B := by
  simpa only [sub_eq_add_neg, maxColL1Norm_neg] using maxColL1Norm_add_le A (-B)

/-- Symmetry of `Matrix.maxRowL1Norm` under subtraction. -/
theorem maxRowL1Norm_sub_comm (A B : Matrix ι κ α) :
    maxRowL1Norm (A - B) = maxRowL1Norm (B - A) := by
  rw [← maxRowL1Norm_neg, neg_sub]

/-- Symmetry of `Matrix.maxColL1Norm` under subtraction. -/
theorem maxColL1Norm_sub_comm (A B : Matrix ι κ α) :
    maxColL1Norm (A - B) = maxColL1Norm (B - A) := by
  rw [← maxColL1Norm_neg, neg_sub]

end SeminormedAddCommGroup

section SeminormedRing

variable {l m n α : Type*} [Fintype l] [Fintype m] [Fintype n] [SeminormedRing α]

/-- Submultiplicativity of `Matrix.maxRowL1Norm` (`ℓ∞` operator norm):
`maxRowL1Norm (A * B) ≤ maxRowL1Norm A * maxRowL1Norm B`. -/
theorem maxRowL1Norm_mul_le (A : Matrix l m α) (B : Matrix m n α) :
    maxRowL1Norm (A * B) ≤ maxRowL1Norm A * maxRowL1Norm B := by
  refine (maxRowL1Norm_le_iff _).mpr
    ⟨mul_nonneg (maxRowL1Norm_nonneg A) (maxRowL1Norm_nonneg B), fun i ↦ ?_⟩
  calc rowL1Norm (A * B) i
      = ∑ k : n, ‖∑ j : m, A i j * B j k‖ := by simp [rowL1Norm_def, Matrix.mul_apply]
    _ ≤ ∑ k : n, ∑ j : m, ‖A i j‖ * ‖B j k‖ :=
        Finset.sum_le_sum fun k _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j : m, ‖A i j‖ * rowL1Norm B j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [rowL1Norm_def, Finset.mul_sum]
    _ ≤ ∑ j : m, ‖A i j‖ * maxRowL1Norm B :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (rowL1Norm_le_maxRowL1Norm B j) (norm_nonneg _)
    _ = rowL1Norm A i * maxRowL1Norm B := by rw [rowL1Norm_def, Finset.sum_mul]
    _ ≤ maxRowL1Norm A * maxRowL1Norm B :=
        mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm A i) (maxRowL1Norm_nonneg B)

/-- Submultiplicativity of `Matrix.maxColL1Norm` (`ℓ¹` operator norm):
`maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B`. -/
theorem maxColL1Norm_mul_le (A : Matrix l m α) (B : Matrix m n α) :
    maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B := by
  refine (maxColL1Norm_le_iff _).mpr
    ⟨mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg B), fun j ↦ ?_⟩
  calc colL1Norm (A * B) j
      = ∑ i : l, ‖∑ k : m, A i k * B k j‖ := by simp [colL1Norm_def, Matrix.mul_apply]
    _ ≤ ∑ i : l, ∑ k : m, ‖A i k‖ * ‖B k j‖ :=
        Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_mul_le _ _)
    _ = ∑ k : m, colL1Norm A k * ‖B k j‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ k : m, maxColL1Norm A * ‖B k j‖ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A k) (norm_nonneg _)
    _ = maxColL1Norm A * colL1Norm B j := by rw [colL1Norm_def, Finset.mul_sum]
    _ ≤ maxColL1Norm A * maxColL1Norm B :=
        mul_le_mul_of_nonneg_left (colL1Norm_le_maxColL1Norm B j) (maxColL1Norm_nonneg A)

/-- On a nonempty finite index type with `[NormOneClass α]`, `maxRowL1Norm 1 = 1`. -/
@[simp, grind =]
theorem maxRowL1Norm_one [DecidableEq m] [Nonempty m] [NormOneClass α] :
    maxRowL1Norm (1 : Matrix m m α) = 1 := by
  have hrow (i : m) : rowL1Norm (1 : Matrix m m α) i = 1 := by
    rw [rowL1Norm_def, Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Matrix.one_apply_ne hij.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact le_antisymm ((maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ (hrow i).le⟩)
    (by simpa [hrow i₀] using rowL1Norm_le_maxRowL1Norm (1 : Matrix m m α) i₀)

/-- On a nonempty finite index type with `[NormOneClass α]`, `maxColL1Norm 1 = 1`. -/
@[simp, grind =]
theorem maxColL1Norm_one [DecidableEq m] [Nonempty m] [NormOneClass α] :
    maxColL1Norm (1 : Matrix m m α) = 1 := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, transpose_one, maxRowL1Norm_one]

end SeminormedRing

section L1CondNumber

variable {n K : Type*} [NormedField K] [Fintype n] [DecidableEq n]

/-- The induced `ℓ¹` matrix condition number `‖A‖₁ * ‖A⁻¹‖₁ = maxColL1Norm A * maxColL1Norm A⁻¹`. -/
noncomputable def l1CondNumber (A : Matrix n n K) : ℝ :=
  maxColL1Norm A * maxColL1Norm A⁻¹

/-- Definitional expansion of `Matrix.l1CondNumber`. -/
theorem l1CondNumber_def (A : Matrix n n K) :
    A.l1CondNumber = maxColL1Norm A * maxColL1Norm A⁻¹ := rfl

@[simp, grind =] theorem l1CondNumber_zero : (0 : Matrix n n K).l1CondNumber = 0 := by
  simp [l1CondNumber_def]

/-- `Matrix.l1CondNumber` is always nonnegative. -/
theorem l1CondNumber_nonneg (A : Matrix n n K) : 0 ≤ A.l1CondNumber :=
  mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg A⁻¹)

/-- Every singular matrix (`A.det = 0`) has `A.l1CondNumber = 0`. -/
theorem l1CondNumber_eq_zero_of_det_eq_zero {A : Matrix n n K} (hA : A.det = 0) :
    A.l1CondNumber = 0 := by
  rw [l1CondNumber_def, nonsing_inv_apply_not_isUnit A (by simp [hA]), maxColL1Norm_zero, mul_zero]

/-- Inversion preserves `Matrix.l1CondNumber` unconditionally. -/
@[simp, grind =] theorem l1CondNumber_inv (A : Matrix n n K) :
    A⁻¹.l1CondNumber = A.l1CondNumber := by
  by_cases hA : IsUnit A
  · rw [l1CondNumber_def, l1CondNumber_def,
      Matrix.inv_eq_right_inv (nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)), mul_comm]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit A hnotA, l1CondNumber_zero,
      l1CondNumber_eq_zero_of_det_eq_zero hdet0]

/-- On a nonempty index type, every invertible matrix satisfies `1 ≤ A.l1CondNumber`. -/
theorem one_le_l1CondNumber [Nonempty n] {A : Matrix n n K} (hA : IsUnit A) :
    1 ≤ A.l1CondNumber := by
  calc
    (1 : ℝ) = maxColL1Norm (1 : Matrix n n K) := maxColL1Norm_one.symm
    _ = maxColL1Norm (A * A⁻¹) := by rw [mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    _ ≤ maxColL1Norm A * maxColL1Norm A⁻¹ := maxColL1Norm_mul_le A A⁻¹

end L1CondNumber

end MatrixL1Algebra

/-! ### 5. Exact GSF Factor Norms and Perturbation Stability -/

section GSFFactorNorms

variable {n : ℕ} {α : Type*} [SeminormedAddCommGroup α]

private lemma sum_norm_rev (y : Fin n → α) : (∑ k : Fin n, ‖y k.rev‖) = ∑ k : Fin n, ‖y k‖ :=
  Equiv.sum_comp Fin.revPerm fun k ↦ ‖y k‖

private lemma sum_dite_norm_le (x : Fin n → α) (p : Fin n → Prop) [DecidablePred p]
    (idx : (i : Fin n) → p i → Fin n)
    (hinj : ∀ a ha b hb, idx a ha = idx b hb → a = b) :
    (∑ i : Fin n, ‖if h : p i then x (idx i h) else 0‖) ≤ ∑ k : Fin n, ‖x k‖ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
      ‖if h : p i then x (idx i h) else 0‖) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
  rw [hzero, add_zero]
  let g : Fin n → Fin n := fun i ↦ if h : p i then idx i h else i
  have hg_eq : (∑ i ∈ Finset.univ.filter p, ‖if h : p i then x (idx i h) else 0‖) =
      ∑ i ∈ Finset.univ.filter p, ‖x (g i)‖ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hp : p i := (Finset.mem_filter.mp hi).2
    simp [g, hp]
  have hg_inj : ∀ a ∈ Finset.univ.filter p, ∀ b ∈ Finset.univ.filter p, g a = g b → a = b := by
    intro a ha b hb hab
    have hpa : p a := (Finset.mem_filter.mp ha).2
    have hpb : p b := (Finset.mem_filter.mp hb).2
    simp only [g, hpa, hpb, ↓reduceDIte] at hab
    exact hinj a hpa b hpb hab
  rw [hg_eq, ← Finset.sum_image (f := fun k ↦ ‖x k‖) hg_inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _

/-- Every column `ℓ¹` norm of `gsfLower x` is bounded by `∑ k, ‖x k‖`. -/
theorem colL1Norm_gsfLower_le (x : Fin n → α) (j : Fin n) :
    colL1Norm (gsfLower x) j ≤ ∑ k : Fin n, ‖x k‖ := by
  rw [colL1Norm_def]
  exact sum_dite_norm_le x (fun i ↦ j.val ≤ i.val) (fun i h ↦ ⟨i.val - j.val, by omega⟩)
    fun a ha b hb hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Every row `ℓ¹` norm of `gsfLower x` is bounded by `∑ k, ‖x k‖`. -/
theorem rowL1Norm_gsfLower_le (x : Fin n → α) (i : Fin n) :
    rowL1Norm (gsfLower x) i ≤ ∑ k : Fin n, ‖x k‖ := by
  rw [rowL1Norm_def]
  exact sum_dite_norm_le x (fun j ↦ j.val ≤ i.val) (fun j h ↦ ⟨i.val - j.val, by omega⟩)
    fun a ha b hb hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Exact `ℓ¹` operator norm of `Matrix.gsfLower x`: `maxColL1Norm (gsfLower x) = ∑ k, ‖x k‖`. -/
@[simp, grind =]
theorem maxColL1Norm_gsfLower (x : Fin n → α) :
    maxColL1Norm (gsfLower x) = ∑ k : Fin n, ‖x k‖ := by
  cases n with
  | zero => simp
  | succ m =>
    have h0 : colL1Norm (gsfLower x) 0 = ∑ k : Fin (m + 1), ‖x k‖ := by
      rw [colL1Norm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [gsfLower_apply]
    exact le_antisymm
      ((maxColL1Norm_le_iff _).mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        colL1Norm_gsfLower_le x⟩)
      (h0 ▸ colL1Norm_le_maxColL1Norm (gsfLower x) 0)

/-- Exact `ℓ∞` operator norm of `Matrix.gsfLower x`: `maxRowL1Norm (gsfLower x) = ∑ k, ‖x k‖`. -/
@[simp, grind =]
theorem maxRowL1Norm_gsfLower (x : Fin n → α) :
    maxRowL1Norm (gsfLower x) = ∑ k : Fin n, ‖x k‖ := by
  cases n with
  | zero => simp
  | succ m =>
    have hlast : rowL1Norm (gsfLower x) (Fin.last m) = ∑ k : Fin (m + 1), ‖x k‖ := by
      rw [rowL1Norm_def]
      calc ∑ j : Fin (m + 1), ‖gsfLower x (Fin.last m) j‖
          = ∑ j : Fin (m + 1), ‖x j.rev‖ := Finset.sum_congr rfl fun j _ ↦ by
            simp only [gsfLower_apply, Fin.val_last, Fin.is_le, ↓reduceDIte]
            congr 2; ext; simp [Fin.val_rev]
        _ = ∑ k : Fin (m + 1), ‖x k‖ := sum_norm_rev x
    exact le_antisymm
      ((maxRowL1Norm_le_iff _).mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        rowL1Norm_gsfLower_le x⟩)
      (hlast ▸ rowL1Norm_le_maxRowL1Norm (gsfLower x) (Fin.last m))

/-- Exact `ℓ¹` operator norm of `Matrix.gsfUpper y`: `maxColL1Norm (gsfUpper y) = ∑ k, ‖y k‖`. -/
@[simp, grind =]
theorem maxColL1Norm_gsfUpper (y : Fin n → α) :
    maxColL1Norm (gsfUpper y) = ∑ k : Fin n, ‖y k‖ := by
  rw [gsfUpper_eq_transpose_gsfLower, maxColL1Norm_transpose, maxRowL1Norm_gsfLower]
  exact sum_norm_rev y

/-- Exact `ℓ∞` operator norm of `Matrix.gsfUpper y`: `maxRowL1Norm (gsfUpper y) = ∑ k, ‖y k‖`. -/
@[simp, grind =]
theorem maxRowL1Norm_gsfUpper (y : Fin n → α) :
    maxRowL1Norm (gsfUpper y) = ∑ k : Fin n, ‖y k‖ := by
  rw [gsfUpper_eq_transpose_gsfLower, maxRowL1Norm_transpose, maxColL1Norm_gsfLower]
  exact sum_norm_rev y

/-- Upper bound on the `ℓ¹` operator norm of `Matrix.gsfStrictLower y`. -/
theorem maxColL1Norm_gsfStrictLower_le (y : Fin n → α) :
    maxColL1Norm (gsfStrictLower y) ≤ ∑ k : Fin n, ‖y k‖ := by
  refine (maxColL1Norm_le_iff _).mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun j ↦ ?_⟩
  rw [colL1Norm_def]
  exact sum_dite_norm_le y (fun i ↦ j.val < i.val) (fun i h ↦ ⟨i.val - j.val - 1, by omega⟩)
    fun a ha b hb hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Upper bound on the `ℓ∞` operator norm of `Matrix.gsfStrictLower y`. -/
theorem maxRowL1Norm_gsfStrictLower_le (y : Fin n → α) :
    maxRowL1Norm (gsfStrictLower y) ≤ ∑ k : Fin n, ‖y k‖ := by
  refine (maxRowL1Norm_le_iff _).mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun i ↦ ?_⟩
  rw [rowL1Norm_def]
  exact sum_dite_norm_le y (fun j ↦ j.val < i.val) (fun j h ↦ ⟨i.val - j.val - 1, by omega⟩)
    fun a ha b hb hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Upper bound on the `ℓ¹` operator norm of `Matrix.gsfStrictUpper x`. -/
theorem maxColL1Norm_gsfStrictUpper_le (x : Fin n → α) :
    maxColL1Norm (gsfStrictUpper x) ≤ ∑ k : Fin n, ‖x k‖ := by
  rw [gsfStrictUpper_eq_transpose_gsfStrictLower, maxColL1Norm_transpose]
  exact (maxRowL1Norm_gsfStrictLower_le _).trans_eq (sum_norm_rev x)

/-- Upper bound on the `ℓ∞` operator norm of `Matrix.gsfStrictUpper x`. -/
theorem maxRowL1Norm_gsfStrictUpper_le (x : Fin n → α) :
    maxRowL1Norm (gsfStrictUpper x) ≤ ∑ k : Fin n, ‖x k‖ := by
  rw [gsfStrictUpper_eq_transpose_gsfStrictLower, maxRowL1Norm_transpose]
  exact (maxColL1Norm_gsfStrictLower_le _).trans_eq (sum_norm_rev x)

end GSFFactorNorms

section GSFStability

private lemma sum_norm_inv_smul_sub_le {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    {ξ₀ ξTilde₀ : 𝕜} (hξ₀ : ξ₀ ≠ 0) {x xTilde : Fin n → 𝕜} {ε εTilde : ℝ}
    (hx : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖)
    (hxiErr : ‖ξ₀⁻¹ - ξTilde₀⁻¹‖ ≤ εTilde * ‖ξ₀⁻¹‖) :
    (∑ i : Fin n, ‖ξ₀⁻¹ • x i - ξTilde₀⁻¹ • xTilde i‖) ≤
      ‖ξ₀⁻¹‖ * (ε + (1 + ε) * εTilde) * ∑ i : Fin n, ‖x i‖ := by
  have hx_tilde : (∑ i : Fin n, ‖xTilde i‖) ≤ (1 + ε) * ∑ i : Fin n, ‖x i‖ := by
    have htri : ∀ i : Fin n, ‖xTilde i‖ ≤ ‖xTilde i - x i‖ + ‖x i‖ := fun i ↦ by
      simpa only [sub_add_cancel] using norm_add_le (xTilde i - x i) (x i)
    calc ∑ i : Fin n, ‖xTilde i‖
        ≤ ∑ i : Fin n, (‖xTilde i - x i‖ + ‖x i‖) := Finset.sum_le_sum fun i _ ↦ htri i
      _ = (∑ i : Fin n, ‖xTilde i - x i‖) + ∑ i : Fin n, ‖x i‖ := Finset.sum_add_distrib
      _ ≤ ε * (∑ i : Fin n, ‖x i‖) + ∑ i : Fin n, ‖x i‖ := add_le_add_left hx _
      _ = (1 + ε) * ∑ i : Fin n, ‖x i‖ := by ring
  have h1_sub : ‖(1 : 𝕜) - ξ₀ * ξTilde₀⁻¹‖ ≤ εTilde := by
    have heq : (1 : 𝕜) - ξ₀ * ξTilde₀⁻¹ = ξ₀ * (ξ₀⁻¹ - ξTilde₀⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ hξ₀]
    rw [heq, norm_mul]
    have hmul_inv : ‖ξ₀‖ * ‖ξ₀⁻¹‖ = 1 := by
      rw [← norm_mul, mul_inv_cancel₀ hξ₀, norm_one]
    calc ‖ξ₀‖ * ‖ξ₀⁻¹ - ξTilde₀⁻¹‖
        ≤ ‖ξ₀‖ * (εTilde * ‖ξ₀⁻¹‖) := mul_le_mul_of_nonneg_left hxiErr (norm_nonneg _)
      _ = (‖ξ₀‖ * ‖ξ₀⁻¹‖) * εTilde := by ring
      _ = εTilde := by rw [hmul_inv, one_mul]
  have hid (i : Fin n) :
      ξ₀⁻¹ • x i - ξTilde₀⁻¹ • xTilde i =
        ξ₀⁻¹ * ((x i - xTilde i) + (1 - ξ₀ * ξTilde₀⁻¹) * xTilde i) := by
    simp only [smul_eq_mul]
    calc ξ₀⁻¹ * x i - ξTilde₀⁻¹ * xTilde i
        = ξ₀⁻¹ * (x i - xTilde i) + (ξ₀⁻¹ - ξTilde₀⁻¹) * xTilde i := by ring
      _ = ξ₀⁻¹ * (x i - xTilde i) + (ξ₀⁻¹ * (1 - ξ₀ * ξTilde₀⁻¹)) * xTilde i := by
          congr 2; rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hξ₀, one_mul]
      _ = ξ₀⁻¹ * ((x i - xTilde i) + (1 - ξ₀ * ξTilde₀⁻¹) * xTilde i) := by ring
  calc ∑ i : Fin n, ‖ξ₀⁻¹ • x i - ξTilde₀⁻¹ • xTilde i‖
      = ∑ i : Fin n, ‖ξ₀⁻¹‖ * ‖(x i - xTilde i) + (1 - ξ₀ * ξTilde₀⁻¹) * xTilde i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hid i, norm_mul]
    _ = ‖ξ₀⁻¹‖ * ∑ i : Fin n, ‖(x i - xTilde i) + (1 - ξ₀ * ξTilde₀⁻¹) * xTilde i‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ‖ξ₀⁻¹‖ * ∑ i : Fin n, (‖xTilde i - x i‖ + εTilde * ‖xTilde i‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg _)
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_rev (x i) (xTilde i)).le ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right h1_sub (norm_nonneg _)
    _ = ‖ξ₀⁻¹‖ * ((∑ i : Fin n, ‖xTilde i - x i‖) + εTilde * ∑ i : Fin n, ‖xTilde i‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ‖ξ₀⁻¹‖ * (ε * (∑ i : Fin n, ‖x i‖) + εTilde * ((1 + ε) * ∑ i : Fin n, ‖x i‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hx ?_) (norm_nonneg _)
        have hεTilde : 0 ≤ εTilde :=
          nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hxiErr)
            (norm_pos_iff.mpr (inv_ne_zero hξ₀))
        exact mul_le_mul_of_nonneg_left hx_tilde hεTilde
    _ = ‖ξ₀⁻¹‖ * (ε + (1 + ε) * εTilde) * ∑ i : Fin n, ‖x i‖ := by ring

private lemma gsfInv_sub_norm_bound {n : ℕ} [NeZero n] {𝕜 : Type*} [NormedField 𝕜]
    (norm : Matrix (Fin n) (Fin n) 𝕜 → ℝ)
    (hnonneg : ∀ M, 0 ≤ norm M) (hadd : ∀ A B, norm (A + B) ≤ norm A + norm B)
    (hsub : ∀ A B, norm (A - B) ≤ norm A + norm B) (hmul : ∀ A B, norm (A * B) ≤ norm A * norm B)
    (hL : ∀ v : Fin n → 𝕜, norm (gsfLower v) ≤ ∑ i, ‖v i‖)
    (hR : ∀ v : Fin n → 𝕜, norm (gsfUpper v) ≤ ∑ i, ‖v i‖)
    (hSL : ∀ v : Fin n → 𝕜, norm (gsfStrictLower v) ≤ ∑ i, ‖v i‖)
    (hSU : ∀ v : Fin n → 𝕜, norm (gsfStrictUpper v) ≤ ∑ i, ‖v i‖)
    {x y xTilde yTilde : Fin n → 𝕜} (hx0 : x 0 ≠ 0) {ε εTilde : ℝ}
    (hx : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖)
    (hy : (∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖)
    (hxiErr : ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ εTilde * ‖(x 0)⁻¹‖) :
    norm (gsfInv x y - gsfInv xTilde yTilde) ≤
      2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
        (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
  have hnx : 0 ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hny : 0 ≤ ∑ i : Fin n, ‖y i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hx0_pos : 0 < ‖(x 0)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hx0)
  have hε : 0 ≤ ε := by
    have hpos_sum : 0 < ∑ i : Fin n, ‖x i‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr hx0)
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i)) (Finset.mem_univ 0))
    exact nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hx) hpos_sum
  have hεTilde : 0 ≤ εTilde := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hxiErr) hx0_pos
  have hy_tilde : (∑ i : Fin n, ‖yTilde i‖) ≤ (1 + ε) * ∑ i : Fin n, ‖y i‖ := by
    calc ∑ i : Fin n, ‖yTilde i‖
        ≤ ∑ i : Fin n, (‖yTilde i - y i‖ + ‖y i‖) :=
          Finset.sum_le_sum fun i _ ↦
            by simpa only [sub_add_cancel] using norm_add_le (yTilde i - y i) (y i)
      _ = (∑ i : Fin n, ‖yTilde i - y i‖) + ∑ i : Fin n, ‖y i‖ := Finset.sum_add_distrib
      _ ≤ ε * (∑ i : Fin n, ‖y i‖) + ∑ i : Fin n, ‖y i‖ := add_le_add_left hy _
      _ = (1 + ε) * ∑ i : Fin n, ‖y i‖ := by ring
  have hy_diff : (∑ i : Fin n, ‖y i - yTilde i‖) ≤ ε * ∑ i : Fin n, ‖y i‖ := by
    simpa only [norm_sub_rev] using hy
  have hx_scaled := sum_norm_inv_smul_sub_le hx0 hx hxiErr
  have h_part1 :
      norm (gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
          gsfLower ((xTilde 0)⁻¹ • xTilde) * gsfUpper yTilde) ≤
        ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
          (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
    have hL₁ : norm (gsfLower ((x 0)⁻¹ • x)) ≤ ‖(x 0)⁻¹‖ * ∑ i : Fin n, ‖x i‖ := by
      refine (hL _).trans_eq ?_
      simp [Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]
    have hR₂ : norm (gsfUpper yTilde) ≤ (1 + ε) * ∑ i : Fin n, ‖y i‖ := (hR _).trans hy_tilde
    have hLdiff : norm (gsfLower ((x 0)⁻¹ • x) - gsfLower ((xTilde 0)⁻¹ • xTilde)) ≤
        (‖(x 0)⁻¹‖ * (ε + (1 + ε) * εTilde)) * ∑ i : Fin n, ‖x i‖ := by
      rw [← gsfLower_sub]; exact (hL _).trans hx_scaled
    have hRdiff : norm (gsfUpper y - gsfUpper yTilde) ≤ ε * ∑ i : Fin n, ‖y i‖ := by
      rw [← gsfUpper_sub]; exact (hR _).trans hy_diff
    have hid1 : gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
          gsfLower ((xTilde 0)⁻¹ • xTilde) * gsfUpper yTilde =
        gsfLower ((x 0)⁻¹ • x) * (gsfUpper y - gsfUpper yTilde) +
        (gsfLower ((x 0)⁻¹ • x) - gsfLower ((xTilde 0)⁻¹ • xTilde)) * gsfUpper yTilde := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hid1]
    calc norm (gsfLower ((x 0)⁻¹ • x) * (gsfUpper y - gsfUpper yTilde) +
          (gsfLower ((x 0)⁻¹ • x) - gsfLower ((xTilde 0)⁻¹ • xTilde)) * gsfUpper yTilde)
        ≤ norm (gsfLower ((x 0)⁻¹ • x) * (gsfUpper y - gsfUpper yTilde)) +
            norm ((gsfLower ((x 0)⁻¹ • x) - gsfLower ((xTilde 0)⁻¹ • xTilde)) *
              gsfUpper yTilde) := hadd _ _
      _ ≤ norm (gsfLower ((x 0)⁻¹ • x)) * norm (gsfUpper y - gsfUpper yTilde) +
            norm (gsfLower ((x 0)⁻¹ • x) - gsfLower ((xTilde 0)⁻¹ • xTilde)) *
              norm (gsfUpper yTilde) :=
          add_le_add (hmul _ _) (hmul _ _)
      _ ≤ (‖(x 0)⁻¹‖ * ∑ i, ‖x i‖) * (ε * ∑ i, ‖y i‖) +
            (‖(x 0)⁻¹‖ * (ε + (1 + ε) * εTilde) * ∑ i, ‖x i‖) * ((1 + ε) * ∑ i, ‖y i‖) :=
          add_le_add
            (mul_le_mul hL₁ hRdiff (hnonneg _) (mul_nonneg (norm_nonneg _) hnx))
            (mul_le_mul hLdiff hR₂ (hnonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) hnx))
      _ = ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
            (∑ i, ‖x i‖) * (∑ i, ‖y i‖) := by ring
  have h_part2 :
      norm (gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) -
          gsfStrictLower yTilde * gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) ≤
        ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
          (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
    have hid2 : gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) -
          gsfStrictLower yTilde * gsfStrictUpper ((xTilde 0)⁻¹ • xTilde) =
        (gsfStrictLower y - gsfStrictLower yTilde) * gsfStrictUpper ((x 0)⁻¹ • x) +
        gsfStrictLower yTilde *
          (gsfStrictUpper ((x 0)⁻¹ • x) - gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hLdiff : norm (gsfStrictLower y - gsfStrictLower yTilde) ≤ ε * ∑ i : Fin n, ‖y i‖ := by
      rw [← gsfStrictLower_sub]; exact (hSL _).trans hy_diff
    have hR₁ : norm (gsfStrictUpper ((x 0)⁻¹ • x)) ≤ ‖(x 0)⁻¹‖ * ∑ i : Fin n, ‖x i‖ := by
      refine (hSU _).trans_eq ?_
      simp [Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]
    have hL₂ : norm (gsfStrictLower yTilde) ≤ (1 + ε) * ∑ i : Fin n, ‖y i‖ :=
      (hSL _).trans hy_tilde
    have hRdiff :
        norm (gsfStrictUpper ((x 0)⁻¹ • x) - gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) ≤
          (‖(x 0)⁻¹‖ * (ε + (1 + ε) * εTilde)) * ∑ i : Fin n, ‖x i‖ := by
      rw [← gsfStrictUpper_sub]; exact (hSU _).trans hx_scaled
    rw [hid2]
    calc norm ((gsfStrictLower y - gsfStrictLower yTilde) * gsfStrictUpper ((x 0)⁻¹ • x) +
          gsfStrictLower yTilde *
            (gsfStrictUpper ((x 0)⁻¹ • x) - gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)))
        ≤ norm ((gsfStrictLower y - gsfStrictLower yTilde) * gsfStrictUpper ((x 0)⁻¹ • x)) +
            norm
              (gsfStrictLower yTilde *
                (gsfStrictUpper ((x 0)⁻¹ • x) - gsfStrictUpper ((xTilde 0)⁻¹ • xTilde))) :=
          hadd _ _
      _ ≤ norm (gsfStrictLower y - gsfStrictLower yTilde) *
              norm (gsfStrictUpper ((x 0)⁻¹ • x)) +
            norm (gsfStrictLower yTilde) *
              norm (gsfStrictUpper ((x 0)⁻¹ • x) - gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) :=
          add_le_add (hmul _ _) (hmul _ _)
      _ ≤ (ε * ∑ i, ‖y i‖) * (‖(x 0)⁻¹‖ * ∑ i, ‖x i‖) +
            ((1 + ε) * ∑ i, ‖y i‖) * (‖(x 0)⁻¹‖ * (ε + (1 + ε) * εTilde) * ∑ i, ‖x i‖) :=
          add_le_add
            (mul_le_mul hLdiff hR₁ (hnonneg _) (mul_nonneg hε hny))
            (mul_le_mul hL₂ hRdiff (hnonneg _) (mul_nonneg (by linarith) hny))
      _ = ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
            (∑ i, ‖x i‖) * (∑ i, ‖y i‖) := by ring
  have hsplit : gsfInv x y - gsfInv xTilde yTilde =
      (gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
        gsfLower ((xTilde 0)⁻¹ • xTilde) * gsfUpper yTilde) -
      (gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) -
        gsfStrictLower yTilde * gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) := by
    rw [gsfInv_eq_smul_sub, gsfInv_eq_smul_sub]; abel
  rw [hsplit]
  calc norm ((gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
          gsfLower ((xTilde 0)⁻¹ • xTilde) * gsfUpper yTilde) -
        (gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) -
           gsfStrictLower yTilde * gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)))
      ≤ norm (gsfLower ((x 0)⁻¹ • x) * gsfUpper y -
            gsfLower ((xTilde 0)⁻¹ • xTilde) * gsfUpper yTilde) +
          norm (gsfStrictLower y * gsfStrictUpper ((x 0)⁻¹ • x) -
            gsfStrictLower yTilde * gsfStrictUpper ((xTilde 0)⁻¹ • xTilde)) := hsub _ _
    _ ≤ 2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
          (∑ i, ‖x i‖) * (∑ i, ‖y i‖) := by linarith

/-- **General `ℓ¹` Gohberg--Semencul perturbation bound**: over any normed field `𝕜` (`n ≥ 1`),
`maxColL1Norm (gsfInv x y - gsfInv xTilde yTilde)` is bounded independently of `n` in terms of
`‖(x 0)⁻¹‖`, `ε`, `εTilde`, `∑ i, ‖x i‖`, and `∑ i, ‖y i‖`. -/
theorem maxColL1Norm_gsfInv_sub_gsfInv_le {n : ℕ} [NeZero n] {𝕜 : Type*} [NormedField 𝕜]
    {x y xTilde yTilde : Fin n → 𝕜} (hx0 : x 0 ≠ 0) {ε εTilde : ℝ}
    (hx : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖)
    (hy : (∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖)
    (hxiErr : ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ εTilde * ‖(x 0)⁻¹‖) :
    maxColL1Norm (gsfInv x y - gsfInv xTilde yTilde) ≤
      2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
        (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
  exact gsfInv_sub_norm_bound (n := n) (𝕜 := 𝕜) maxColL1Norm maxColL1Norm_nonneg
    maxColL1Norm_add_le maxColL1Norm_sub_le maxColL1Norm_mul_le
    (fun v ↦ (maxColL1Norm_gsfLower v).le) (fun v ↦ (maxColL1Norm_gsfUpper v).le)
    maxColL1Norm_gsfStrictLower_le maxColL1Norm_gsfStrictUpper_le hx0 hx hy hxiErr

/-- **General `ℓ∞` Gohberg--Semencul perturbation bound**: over any normed field `𝕜` (`n ≥ 1`),
`maxRowL1Norm (gsfInv x y - gsfInv xTilde yTilde)` is bounded independently of `n`. -/
theorem maxRowL1Norm_gsfInv_sub_gsfInv_le {n : ℕ} [NeZero n] {𝕜 : Type*} [NormedField 𝕜]
    {x y xTilde yTilde : Fin n → 𝕜} (hx0 : x 0 ≠ 0) {ε εTilde : ℝ}
    (hx : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖)
    (hy : (∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖)
    (hxiErr : ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ εTilde * ‖(x 0)⁻¹‖) :
    maxRowL1Norm (gsfInv x y - gsfInv xTilde yTilde) ≤
      2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
        (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
  exact gsfInv_sub_norm_bound (n := n) (𝕜 := 𝕜) maxRowL1Norm maxRowL1Norm_nonneg
    maxRowL1Norm_add_le maxRowL1Norm_sub_le maxRowL1Norm_mul_le
    (fun v ↦ (maxRowL1Norm_gsfLower v).le) (fun v ↦ (maxRowL1Norm_gsfUpper v).le)
    maxRowL1Norm_gsfStrictLower_le maxRowL1Norm_gsfStrictUpper_le hx0 hx hy hxiErr

end GSFStability

section L2Stability

open scoped Matrix.Norms.L2Operator

/-- **General `ℓ²` Gohberg--Semencul perturbation bound**: over `[RCLike 𝕜]` (`n ≥ 1`), the
Euclidean spectral norm `‖gsfInv x y - gsfInv xTilde yTilde‖` is bounded independently of `n` via
Schur's inequality `‖M‖₂ ≤ √(‖M‖∞ ‖M‖₁)`. -/
theorem l2_opNorm_gsfInv_sub_gsfInv_le {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {x y xTilde yTilde : Fin n → 𝕜} (hx0 : x 0 ≠ 0) {ε εTilde : ℝ}
    (hx : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖)
    (hy : (∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖)
    (hxiErr : ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ εTilde * ‖(x 0)⁻¹‖) :
    ‖gsfInv x y - gsfInv xTilde yTilde‖ ≤
      2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
        (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖) := by
  have h1 := maxColL1Norm_gsfInv_sub_gsfInv_le hx0 hx hy hxiErr
  have hinf := maxRowL1Norm_gsfInv_sub_gsfInv_le hx0 hx hy hxiErr
  have hschur := l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 (gsfInv x y - gsfInv xTilde yTilde)
  set B : ℝ := 2 * ‖(x 0)⁻¹‖ * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
    (∑ i : Fin n, ‖x i‖) * (∑ i : Fin n, ‖y i‖)
  have hB : 0 ≤ B := (maxColL1Norm_nonneg _).trans h1
  have hmul :
      maxRowL1Norm (gsfInv x y - gsfInv xTilde yTilde) *
        maxColL1Norm (gsfInv x y - gsfInv xTilde yTilde) ≤ B * B :=
    mul_le_mul hinf h1 (maxColL1Norm_nonneg _) hB
  exact hschur.trans ((Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_mul_self hB))

end L2Stability

/-! ### 6. Low-Dimensional Witnesses and Sharpness Counterexamples -/

section GSFWitnesses

/-- Concrete `Fin 3` non-symmetric real Toeplitz witness verifying `IsToeplitz.inv_eq_gsfInv` and
exact GSF inverse reconstruction for `[[2, 1, 0], [-1, 2, 1], [0, -1, 2]]`. -/
theorem exists_gsfInv_fin_three :
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => 2
      | 0, 1 | 1, 2 => 1
      | 1, 0 | 2, 1 => -1
      | _, _ => 0
    let x : Fin 3 → ℝ := ![5 / 12, 2 / 12, 1 / 12]
    let y : Fin 3 → ℝ := ![1 / 12, -2 / 12, 5 / 12]
    T.IsToeplitz ∧ Tᵀ ≠ T ∧ IsUnit T ∧ T *ᵥ x = Pi.single 0 1 ∧
      T *ᵥ y = Pi.single (0 : Fin 3).rev 1 ∧ x 0 ≠ 0 ∧ T⁻¹ = gsfInv x y := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 => 2
    | 0, 1 | 1, 2 => 1
    | 1, 0 | 2, 1 => -1
    | _, _ => 0
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 2, 2 => 5 / 12
    | 1, 1 => 4 / 12
    | 1, 0 | 2, 1 => 2 / 12
    | 0, 1 | 1, 2 => -(2 / 12)
    | 0, 2 | 2, 0 => 1 / 12
  let x : Fin 3 → ℝ := ![5 / 12, 2 / 12, 1 / 12]
  let y : Fin 3 → ℝ := ![1 / 12, -2 / 12, 5 / 12]
  have hT : T.IsToeplitz := by
    rw [isToeplitz_def]
    intro i₁ j₁ i₂ j₂ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [T]
  have hT_nonsymm : Tᵀ ≠ T := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp [T] at h01
    norm_num at h01
  have hTS : T * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hST : S * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hU : IsUnit T := ⟨⟨T, S, hTS, hST⟩, rfl⟩
  have hx : T *ᵥ x = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [T, x, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hy : T *ᵥ y = Pi.single (0 : Fin 3).rev 1 := by
    ext i
    fin_cases i <;> simp [T, y, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hx0 : x 0 ≠ 0 := by norm_num [x]
  exact ⟨hT, hT_nonsymm, hU, hx, hy, hx0, hT.inv_eq_gsfInv hU hx hy hx0⟩

/-- Sharpness witness on `Fin 2`: over any field `K`, the exchange Toeplitz matrix
`[[0, 1], [1, 0]]` is invertible, yet its first inverse column has `x 0 = 0`, so
`gsfInv x y = 0 ≠ T⁻¹`. -/
theorem exists_isToeplitz_gsfInv_ne_inv_fin_two {K : Type*} [Field K] :
    let T : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then 0 else 1
    let x : Fin 2 → K := ![0, 1]
    let y : Fin 2 → K := ![1, 0]
    T.IsToeplitz ∧ IsUnit T ∧ T *ᵥ x = Pi.single 0 1 ∧
      T *ᵥ y = Pi.single (0 : Fin 2).rev 1 ∧ x 0 = 0 ∧ gsfInv x y = 0 ∧ gsfInv x y ≠ T⁻¹ := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then 0 else 1
  let x : Fin 2 → K := ![0, 1]
  let y : Fin 2 → K := ![1, 0]
  have hT : T.IsToeplitz := by
    rw [isToeplitz_def]
    intro i₁ j₁ i₂ j₂ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [T]
  have hTT : T * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : IsUnit T := ⟨⟨T, T, hTT, hTT⟩, rfl⟩
  have hx : T *ᵥ x = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [T, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hy : T *ᵥ y = Pi.single (0 : Fin 2).rev 1 := by
    ext i; fin_cases i <;> simp [T, y, mulVec, dotProduct, Fin.sum_univ_two]
  have hx0 : x 0 = 0 := rfl
  have hgsf0 : gsfInv x y = 0 := by simp [gsfInv_def, hx0]
  have hne : gsfInv x y ≠ T⁻¹ := by
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    rw [Matrix.inv_eq_right_inv hTT] at h01
    simp [gsfInv_def, hx0, T] at h01
  exact ⟨hT, hU, hx, hy, hx0, hgsf0, hne⟩

end GSFWitnesses

end Matrix
