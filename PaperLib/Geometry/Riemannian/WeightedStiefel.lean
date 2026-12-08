/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Generalized $S$-Weighted Stiefel Manifold and Grassmannian Quotient

Linear-algebraic and Riemannian geometry of $\mathrm{St}_S(d, N) = \{C \in \mathbb{R}^{d \times N}
\mid C^\top S C = I_N\}$ and $\mathrm{Gr}_S(N, d) = \mathrm{St}_S(d, N) / \mathrm{O}(N)$ with the
$S$-weighted Frobenius metric $\langle \mu, \mu' \rangle_S = \mathrm{tr}(\mu^\top S \mu')$.

## Main declarations

* `Matrix.symPart`, `Matrix.skewPart`, `Matrix.isHermitian_symPart`,
  `Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg`,
  `Matrix.frobenius_inner_symPart_skewPart`, `Matrix.frobenius_norm_sq_eq_symPart_add_skewPart`.
* `WeightedStiefel.weightedFrobInner`, `WeightedStiefel.weightedFrobNormSq`,
  `WeightedStiefel.weightedFrobNorm` with bilinearity, symmetry, `TauCeti` Frobenius bridges,
  and `Matrix.PosSemidef`/`Matrix.PosDef` nonnegativity and definiteness.
* `WeightedStiefel.IsWeightedStiefel`, `WeightedStiefel.WeightedStiefelSet`, bridges to
  `Matrix.IsOrthonormalCols` and `Matrix.stiefelMatrixSet`,
  `WeightedStiefel.IsInWeightedStiefelTangent`, `WeightedStiefel.weightedStiefelTangentSubmodule`,
  `WeightedStiefel.IsInWeightedStiefelNormal`, `WeightedStiefel.weightedStiefelProj`,
  `WeightedStiefel.weightedStiefelProjAlt`.
* `WeightedStiefel.WeightedGrassmannRel`, `WeightedStiefel.weightedGrassmannSetoid`,
  `WeightedStiefel.WeightedGrassmannian`, `WeightedStiefel.IsInWeightedGrassmannTangent`,
  `WeightedStiefel.weightedGrassmannTangentSubmodule`,
  `WeightedStiefel.IsInWeightedStiefelVertical`, `WeightedStiefel.weightedGrassmannProj`,
  `WeightedStiefel.edelman_arias_smith_decomp`,
  `WeightedStiefel.edelman_arias_smith_decomp_unique`,
  `WeightedStiefel.weightedFrobNormSq_edelman_arias_smith`.
* Explicit `[Nontrivial]` positive and negative witnesses on `Fin 3 × Fin 2` and `Fin 2`.
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Symmetric and skew-symmetric parts of real square matrices -/

namespace Matrix
section SymSkewPart
variable {n : Type*}

/-- Symmetric part $\mathrm{sym}(M) = \frac{1}{2}(M + M^\top)$ of a real square matrix. -/
noncomputable def symPart (M : Matrix n n ℝ) : Matrix n n ℝ := (2 : ℝ)⁻¹ • (M + Mᵀ)

/-- Skew-symmetric part $\mathrm{skew}(M) = \frac{1}{2}(M - M^\top)$ of a real square matrix. -/
noncomputable def skewPart (M : Matrix n n ℝ) : Matrix n n ℝ := (2 : ℝ)⁻¹ • (M - Mᵀ)

theorem symPart_def (M : Matrix n n ℝ) : symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := rfl

theorem skewPart_def (M : Matrix n n ℝ) : skewPart M = (2 : ℝ)⁻¹ • (M - Mᵀ) := rfl

@[simp, grind =] theorem symPart_apply (M : Matrix n n ℝ) (i j : n) :
    symPart M i j = (2 : ℝ)⁻¹ * (M i j + M j i) := rfl

@[simp, grind =] theorem skewPart_apply (M : Matrix n n ℝ) (i j : n) :
    skewPart M i j = (2 : ℝ)⁻¹ * (M i j - M j i) := rfl

section SymSkewIdentities
variable (M : Matrix n n ℝ)

@[simp] theorem transpose_symPart : (symPart M)ᵀ = symPart M := by ext i j; simp [add_comm]

/-- `Matrix.symPart M` is symmetric. -/
theorem isSymm_symPart : (symPart M).IsSymm := transpose_symPart M

/-- `Matrix.symPart M` is Hermitian. -/
theorem isHermitian_symPart : (symPart M).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_symPart M)

@[simp] theorem transpose_skewPart : (skewPart M)ᵀ = -skewPart M := by ext i j; simp; ring

/-- Additive splitting $M = \mathrm{sym}(M) + \mathrm{skew}(M)$. -/
@[simp] theorem symPart_add_skewPart : symPart M + skewPart M = M := by ext i j; simp; ring

/-- Transpose splitting $M^\top = \mathrm{sym}(M) - \mathrm{skew}(M)$. -/
@[simp] theorem symPart_sub_skewPart : symPart M - skewPart M = Mᵀ := by ext i j; simp; ring

@[simp] theorem symPart_transpose : symPart Mᵀ = symPart M := by ext i j; simp [add_comm]

@[simp] theorem skewPart_transpose : skewPart Mᵀ = -skewPart M := by ext i j; simp; ring

@[simp] theorem symPart_symPart : symPart (symPart M) = symPart M := by ext i j; simp; ring

@[simp] theorem skewPart_skewPart : skewPart (skewPart M) = skewPart M := by ext i j; simp; ring

@[simp] theorem symPart_skewPart : symPart (skewPart M) = 0 := by ext i j; simp; ring

@[simp] theorem skewPart_symPart : skewPart (symPart M) = 0 := by ext i j; simp; ring

/-- Fixed-point characterization of `Matrix.symPart`. -/
theorem symPart_eq_self_iff : symPart M = M ↔ M.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_symPart M, fun h ↦ Matrix.ext fun i j ↦ by
    simp [show M j i = M i j from congr_fun (congr_fun h.eq i) j]; ring⟩

/-- Fixed-point characterization of `Matrix.skewPart`. -/
theorem skewPart_eq_self_iff : skewPart M = M ↔ Mᵀ = -M :=
  ⟨fun h ↦ h ▸ transpose_skewPart M, fun h ↦ Matrix.ext fun i j ↦ by
    simp [show M j i = -M i j from congr_fun (congr_fun h i) j]; ring⟩

/-- Kernel characterization of `Matrix.symPart`. -/
theorem symPart_eq_zero_iff : symPart M = 0 ↔ Mᵀ = -M := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congr_fun (congr_fun h i) j
    simp only [symPart_apply, Matrix.zero_apply] at hij
    simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith
  · simp [show M j i = -M i j from congr_fun (congr_fun h i) j]

/-- Kernel characterization of `Matrix.skewPart`. -/
theorem skewPart_eq_zero_iff : skewPart M = 0 ↔ M.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congr_fun (congr_fun h i) j
    simp only [skewPart_apply, Matrix.zero_apply] at hij
    simp only [Matrix.transpose_apply]; linarith
  · simp [show M j i = M i j from congr_fun (congr_fun h.eq i) j]

@[simp] theorem symPart_neg : symPart (-M) = -symPart M := by ext i j; simp; ring

@[simp] theorem skewPart_neg : skewPart (-M) = -skewPart M := by ext i j; simp; ring

@[simp] theorem symPart_smul (c : ℝ) : symPart (c • M) = c • symPart M := by ext i j; simp; ring

@[simp] theorem skewPart_smul (c : ℝ) : skewPart (c • M) = c • skewPart M := by ext i j; simp; ring

end SymSkewIdentities

section SymSkewBin
variable (A B : Matrix n n ℝ)

@[simp] theorem symPart_zero : symPart (0 : Matrix n n ℝ) = 0 := by ext i j; simp

@[simp] theorem skewPart_zero : skewPart (0 : Matrix n n ℝ) = 0 := by ext i j; simp

@[simp] theorem symPart_add : symPart (A + B) = symPart A + symPart B := by ext i j; simp; ring

@[simp] theorem skewPart_add : skewPart (A + B) = skewPart A + skewPart B := by ext i j; simp; ring

@[simp] theorem symPart_sub : symPart (A - B) = symPart A - symPart B := by ext i j; simp; ring

@[simp] theorem skewPart_sub : skewPart (A - B) = skewPart A - skewPart B := by ext i j; simp; ring

end SymSkewBin

/-- Trace orthogonality: if $A^\top = A$ and $B^\top = -B$, then $\mathrm{tr}(A B) = 0$. -/
theorem trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) : (A * B).trace = 0 := by
  have htr : (A * B).trace = -(A * B).trace := by
    calc (A * B).trace = ((A * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((-B) * A).trace := by rw [Matrix.transpose_mul, hB, hA.eq]
      _ = -(A * B).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

/-- For all real square matrices $A, B$, $\mathrm{tr}(\mathrm{sym}(A)\,\mathrm{skew}(B)) = 0$. -/
theorem trace_mul_symPart_skewPart [Fintype n] (A B : Matrix n n ℝ) :
    (symPart A * skewPart B).trace = 0 :=
  trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg (isSymm_symPart A) (transpose_skewPart B)

section FrobeniusOrth
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Symmetric and skew-symmetric parts are Frobenius-orthogonal. -/
theorem frobenius_inner_symPart_skewPart [Fintype n] (A B : Matrix n n ℝ) :
    ⟪symPart A, skewPart B⟫_ℝ = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_symPart]
  exact trace_mul_symPart_skewPart A B

/-- Pythagorean splitting $\|M\|_F^2 = \|\mathrm{sym}(M)\|_F^2 + \|\mathrm{skew}(M)\|_F^2$. -/
theorem frobenius_norm_sq_eq_symPart_add_skewPart [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ‖symPart M‖ ^ 2 + ‖skewPart M‖ ^ 2 := by
  conv_lhs => rw [← symPart_add_skewPart M]
  rw [norm_add_sq_real, frobenius_inner_symPart_skewPart]; ring

end FrobeniusOrth
end SymSkewPart
end Matrix

/-! ### 2. $S$-weighted Frobenius inner product and norm -/

namespace WeightedStiefel
section WeightedFrobInner
variable {d N : Type*} [Fintype d] [Fintype N]

section WeightedFrobBilinear
variable (S : Matrix d d ℝ)

/-- $S$-weighted Frobenius pairing $\langle \mu, \mu' \rangle_S = \mathrm{tr}(\mu^\top S \mu')$. -/
def weightedFrobInner (μ μ' : Matrix d N ℝ) : ℝ := (μᵀ * S * μ').trace

/-- $S$-weighted squared Frobenius norm $\|\mu\|_S^2 = \langle \mu, \mu \rangle_S$. -/
def weightedFrobNormSq (μ : Matrix d N ℝ) : ℝ := weightedFrobInner S μ μ

/-- $S$-weighted Frobenius norm $\|\mu\|_S = \sqrt{\langle \mu, \mu \rangle_S}$ (clamping-free
whenever $S$ is positive semidefinite). -/
noncomputable def weightedFrobNorm (μ : Matrix d N ℝ) : ℝ := Real.sqrt (weightedFrobNormSq S μ)

section WeightedFrobVars
variable (μ μ' : Matrix d N ℝ)

theorem weightedFrobInner_def : weightedFrobInner S μ μ' = (μᵀ * S * μ').trace := rfl

theorem weightedFrobNormSq_def : weightedFrobNormSq S μ = weightedFrobInner S μ μ := rfl

theorem weightedFrobNorm_def : weightedFrobNorm S μ = Real.sqrt (weightedFrobNormSq S μ) := rfl

@[simp] theorem weightedFrobInner_zero_left : weightedFrobInner S 0 μ' = 0 := by
  simp [weightedFrobInner_def]

@[simp] theorem weightedFrobInner_zero_right : weightedFrobInner S μ 0 = 0 := by
  simp [weightedFrobInner_def]

@[simp] theorem weightedFrobInner_neg_left :
    weightedFrobInner S (-μ) μ' = -weightedFrobInner S μ μ' := by simp [weightedFrobInner_def]

@[simp] theorem weightedFrobInner_neg_right :
    weightedFrobInner S μ (-μ') = -weightedFrobInner S μ μ' := by simp [weightedFrobInner_def]

@[simp] theorem weightedFrobInner_smul_left (c : ℝ) :
    weightedFrobInner S (c • μ) μ' = c * weightedFrobInner S μ μ' := by simp [weightedFrobInner_def]

@[simp] theorem weightedFrobInner_smul_right (c : ℝ) :
    weightedFrobInner S μ (c • μ') = c * weightedFrobInner S μ μ' := by simp [weightedFrobInner_def]

@[simp] theorem weightedFrobNormSq_neg : weightedFrobNormSq S (-μ) = weightedFrobNormSq S μ := by
  simp [weightedFrobNormSq_def]

@[simp] theorem weightedFrobNormSq_smul (c : ℝ) :
    weightedFrobNormSq S (c • μ) = c ^ 2 * weightedFrobNormSq S μ := by
  simp [weightedFrobNormSq_def, sq, mul_assoc]

/-- `weightedFrobNorm` is always nonnegative. -/
theorem weightedFrobNorm_nonneg : 0 ≤ weightedFrobNorm S μ := Real.sqrt_nonneg _

/-- Absolute homogeneity of `weightedFrobNorm`. -/
theorem weightedFrobNorm_smul (c : ℝ) :
    weightedFrobNorm S (c • μ) = |c| * weightedFrobNorm S μ := by
  rw [weightedFrobNorm_def, weightedFrobNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, weightedFrobNorm_def]

/-- Columnwise quadratic-form expansion $\|\mu\|_S^2 = \sum_j \mu_{:,j}^\top S \mu_{:,j}$. -/
theorem weightedFrobNormSq_eq_sum_col :
    weightedFrobNormSq S μ = ∑ j : N, μ.col j ⬝ᵥ (S *ᵥ μ.col j) := by
  simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.col_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end WeightedFrobVars

@[simp] theorem weightedFrobNormSq_zero :
    weightedFrobNormSq S (0 : Matrix d N ℝ) = 0 := weightedFrobInner_zero_left S 0

@[simp] theorem weightedFrobNorm_zero :
    weightedFrobNorm S (0 : Matrix d N ℝ) = 0 := by simp [weightedFrobNorm_def]

/-- Left additivity of `weightedFrobInner`. -/
theorem weightedFrobInner_add_left (μ₁ μ₂ μ' : Matrix d N ℝ) :
    weightedFrobInner S (μ₁ + μ₂) μ' = weightedFrobInner S μ₁ μ' + weightedFrobInner S μ₂ μ' := by
  simp [weightedFrobInner_def, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `weightedFrobInner`. -/
theorem weightedFrobInner_add_right (μ μ₁' μ₂' : Matrix d N ℝ) :
    weightedFrobInner S μ (μ₁' + μ₂') = weightedFrobInner S μ μ₁' + weightedFrobInner S μ μ₂' := by
  simp [weightedFrobInner_def, Matrix.mul_add, Matrix.trace_add]

/-- Left subtractivity of `weightedFrobInner`. -/
theorem weightedFrobInner_sub_left (μ₁ μ₂ μ' : Matrix d N ℝ) :
    weightedFrobInner S (μ₁ - μ₂) μ' = weightedFrobInner S μ₁ μ' - weightedFrobInner S μ₂ μ' := by
  simp [weightedFrobInner_def, Matrix.sub_mul, Matrix.trace_sub]

/-- Right subtractivity of `weightedFrobInner`. -/
theorem weightedFrobInner_sub_right (μ μ₁' μ₂' : Matrix d N ℝ) :
    weightedFrobInner S μ (μ₁' - μ₂') = weightedFrobInner S μ μ₁' - weightedFrobInner S μ μ₂' := by
  simp [weightedFrobInner_def, Matrix.mul_sub, Matrix.trace_sub]

/-- Left finite-sum linearity of `weightedFrobInner`. -/
theorem weightedFrobInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Matrix d N ℝ) (μ' : Matrix d N ℝ) :
    weightedFrobInner S (∑ i ∈ s, f i) μ' = ∑ i ∈ s, weightedFrobInner S (f i) μ' := by
  simp [weightedFrobInner_def, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]

/-- Right finite-sum linearity of `weightedFrobInner`. -/
theorem weightedFrobInner_sum_right {ι : Type*} (s : Finset ι)
    (μ : Matrix d N ℝ) (f : ι → Matrix d N ℝ) :
    weightedFrobInner S μ (∑ i ∈ s, f i) = ∑ i ∈ s, weightedFrobInner S μ (f i) := by
  simp [weightedFrobInner_def, Matrix.mul_sum, Matrix.trace_sum]

end WeightedFrobBilinear

/-- Symmetry of `weightedFrobInner` when $S$ is symmetric. -/
theorem weightedFrobInner_comm {S : Matrix d d ℝ} (hS : S.IsSymm) (μ μ' : Matrix d N ℝ) :
    weightedFrobInner S μ μ' = weightedFrobInner S μ' μ := by
  rw [weightedFrobInner_def, ← Matrix.trace_transpose, weightedFrobInner_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- Polarization identity for `weightedFrobNormSq` when $S$ is symmetric. -/
theorem weightedFrobNormSq_add {S : Matrix d d ℝ} (hS : S.IsSymm) (μ₁ μ₂ : Matrix d N ℝ) :
    weightedFrobNormSq S (μ₁ + μ₂) =
      weightedFrobNormSq S μ₁ + 2 * weightedFrobInner S μ₁ μ₂ + weightedFrobNormSq S μ₂ := by
  rw [weightedFrobNormSq_def, weightedFrobInner_add_left, weightedFrobInner_add_right,
    weightedFrobInner_add_right, weightedFrobInner_comm hS μ₂ μ₁]
  simp only [weightedFrobNormSq_def]; ring

section FrobeniusBridge
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- At $S = I_d$, `weightedFrobInner 1` coincides with the `TauCeti` Frobenius inner product. -/
@[simp] theorem weightedFrobInner_one [DecidableEq d] (μ μ' : Matrix d N ℝ) :
    weightedFrobInner (1 : Matrix d d ℝ) μ μ' = ⟪μ, μ'⟫_ℝ := by
  rw [weightedFrobInner_def, Matrix.mul_one, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- At $S = I_d$, `weightedFrobNormSq 1` coincides with the squared Frobenius norm. -/
@[simp] theorem weightedFrobNormSq_one [DecidableEq d] (μ : Matrix d N ℝ) :
    weightedFrobNormSq (1 : Matrix d d ℝ) μ = ‖μ‖ ^ 2 := by
  rw [weightedFrobNormSq_def, weightedFrobInner_one, real_inner_self_eq_norm_sq]

/-- At $S = I_d$, `weightedFrobNorm 1` coincides with the Frobenius norm. -/
@[simp] theorem weightedFrobNorm_one [DecidableEq d] (μ : Matrix d N ℝ) :
    weightedFrobNorm (1 : Matrix d d ℝ) μ = ‖μ‖ := by
  rw [weightedFrobNorm_def, weightedFrobNormSq_one, Real.sqrt_sq (norm_nonneg μ)]

/-- Factorization law: $\langle \mu, \mu' \rangle_{O^\top O} = \langle O \mu, O \mu' \rangle_F$. -/
theorem weightedFrobInner_transpose_mul_self {k : Type*} [Fintype k]
    (O : Matrix k d ℝ) (μ μ' : Matrix d N ℝ) :
    weightedFrobInner (Oᵀ * O) μ μ' = ⟪O * μ, O * μ'⟫_ℝ := by
  rw [weightedFrobInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Factorization law for the squared norm: $\|\mu\|_{O^\top O}^2 = \|O \mu\|_F^2$. -/
theorem weightedFrobNormSq_transpose_mul_self {k : Type*} [Fintype k]
    (O : Matrix k d ℝ) (μ : Matrix d N ℝ) : weightedFrobNormSq (Oᵀ * O) μ = ‖O * μ‖ ^ 2 := by
  rw [weightedFrobNormSq_def, weightedFrobInner_transpose_mul_self, real_inner_self_eq_norm_sq]

/-- Factorization law for the norm: $\|\mu\|_{O^\top O} = \|O \mu\|_F$. -/
theorem weightedFrobNorm_transpose_mul_self {k : Type*} [Fintype k]
    (O : Matrix k d ℝ) (μ : Matrix d N ℝ) : weightedFrobNorm (Oᵀ * O) μ = ‖O * μ‖ := by
  rw [weightedFrobNorm_def, weightedFrobNormSq_transpose_mul_self, Real.sqrt_sq (norm_nonneg _)]

end FrobeniusBridge

/-- Nonnegativity of `weightedFrobNormSq` for positive semidefinite $S$. -/
theorem weightedFrobNormSq_nonneg {S : Matrix d d ℝ} (hS : S.PosSemidef) (μ : Matrix d N ℝ) :
    0 ≤ weightedFrobNormSq S μ := by
  rw [weightedFrobNormSq_eq_sum_col]
  exact Finset.sum_nonneg fun j _ ↦ by simpa using hS.dotProduct_mulVec_nonneg (μ.col j)

/-- Squaring `weightedFrobNorm` recovers `weightedFrobNormSq` when $S$ is positive semidefinite. -/
theorem sq_weightedFrobNorm {S : Matrix d d ℝ} (hS : S.PosSemidef) (μ : Matrix d N ℝ) :
    weightedFrobNorm S μ ^ 2 = weightedFrobNormSq S μ :=
  Real.sq_sqrt (weightedFrobNormSq_nonneg hS μ)

/-- Strict positivity characterization of `weightedFrobNormSq` when $S$ is positive definite. -/
theorem weightedFrobNormSq_pos_iff {S : Matrix d d ℝ} (hS : S.PosDef) {μ : Matrix d N ℝ} :
    0 < weightedFrobNormSq S μ ↔ μ ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by rw [h0, weightedFrobNormSq_zero] at hpos; exact lt_irrefl 0 hpos,
    fun hμ ↦ ?_⟩
  have hcol : ∃ j : N, μ.col j ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ (Matrix.ext fun i j ↦ congr_fun (hall j) i)
  rcases hcol with ⟨j₀, hj₀⟩
  rw [weightedFrobNormSq_eq_sum_col]
  refine Finset.sum_pos' (fun j _ ↦ by simpa using hS.posSemidef.dotProduct_mulVec_nonneg (μ.col j))
    ⟨j₀, Finset.mem_univ j₀, by simpa using hS.dotProduct_mulVec_pos hj₀⟩

/-- Definiteness of `weightedFrobNormSq` when $S$ is positive definite. -/
theorem weightedFrobNormSq_eq_zero_iff {S : Matrix d d ℝ} (hS : S.PosDef) {μ : Matrix d N ℝ} :
    weightedFrobNormSq S μ = 0 ↔ μ = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ ((weightedFrobNormSq_pos_iff hS).mpr hne).ne' h0,
    fun h0 ↦ h0 ▸ weightedFrobNormSq_zero S⟩

/-- Definiteness of `weightedFrobNorm` when $S$ is positive definite. -/
theorem weightedFrobNorm_eq_zero_iff {S : Matrix d d ℝ} (hS : S.PosDef) {μ : Matrix d N ℝ} :
    weightedFrobNorm S μ = 0 ↔ μ = 0 := by
  rw [weightedFrobNorm_def, Real.sqrt_eq_zero (weightedFrobNormSq_nonneg hS.posSemidef μ),
    weightedFrobNormSq_eq_zero_iff hS]

/-- Positivity characterization of `weightedFrobNorm` when $S$ is positive definite. -/
theorem weightedFrobNorm_pos_iff {S : Matrix d d ℝ} (hS : S.PosDef) {μ : Matrix d N ℝ} :
    0 < weightedFrobNorm S μ ↔ μ ≠ 0 := by
  rw [weightedFrobNorm_def, Real.sqrt_pos, weightedFrobNormSq_pos_iff hS]

end WeightedFrobInner

/-! ### 3. The $S$-weighted Stiefel manifold $\mathrm{St}_S(d, N)$ -/

section WeightedStiefelBase
variable {d : Type*} [Fintype d]

/-- Predicate asserting that $C \in \mathrm{St}_S(d, N)$: $C^\top S C = I_N$. -/
def IsWeightedStiefel {N : Type*} [DecidableEq N] (S : Matrix d d ℝ) (C : Matrix d N ℝ) : Prop :=
  Cᵀ * S * C = 1

@[simp, grind =] theorem isWeightedStiefel_iff {N : Type*} [DecidableEq N]
    (S : Matrix d d ℝ) (C : Matrix d N ℝ) : IsWeightedStiefel S C ↔ Cᵀ * S * C = 1 := Iff.rfl

/-- The generalized $S$-weighted Stiefel manifold as a subset of $\mathbb{R}^{d \times N}$. -/
def WeightedStiefelSet (N : Type*) [DecidableEq N] (S : Matrix d d ℝ) : Set (Matrix d N ℝ) :=
  {C : Matrix d N ℝ | IsWeightedStiefel S C}

theorem weightedStiefelSet_def (N : Type*) [DecidableEq N] (S : Matrix d d ℝ) :
    WeightedStiefelSet N S = {C : Matrix d N ℝ | IsWeightedStiefel S C} := rfl

@[simp, grind =] theorem mem_weightedStiefelSet_iff {N : Type*} [DecidableEq N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} : C ∈ WeightedStiefelSet N S ↔ IsWeightedStiefel S C :=
  Iff.rfl

/-- At $S = I_d$, `IsWeightedStiefel 1 C` coincides with `Matrix.IsOrthonormalCols C`. -/
theorem isWeightedStiefel_one_iff_isOrthonormalCols {N : Type*} [DecidableEq d] [DecidableEq N]
    (C : Matrix d N ℝ) : IsWeightedStiefel (1 : Matrix d d ℝ) C ↔ C.IsOrthonormalCols := by
  rw [isWeightedStiefel_iff, Matrix.mul_one, Matrix.isOrthonormalCols_iff]

/-- At $S = I_d$, `WeightedStiefelSet N 1` coincides with `Matrix.stiefelMatrixSet d N`. -/
theorem weightedStiefelSet_one_eq_stiefelMatrixSet {N : Type*} [DecidableEq d] [DecidableEq N] :
    WeightedStiefelSet N (1 : Matrix d d ℝ) = Matrix.stiefelMatrixSet d N := by
  ext C
  rw [mem_weightedStiefelSet_iff, Matrix.mem_stiefelMatrixSet_iff,
    isWeightedStiefel_one_iff_isOrthonormalCols]

variable {N : Type*}

/-- Predicate asserting that $\mu \in T_C \mathrm{St}_S(d, N)$:
$C^\top S \mu + \mu^\top S C = 0$. -/
def IsInWeightedStiefelTangent (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) : Prop :=
  Cᵀ * S * μ + μᵀ * S * C = 0

@[simp, grind =] theorem isInWeightedStiefelTangent_iff (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) :
    IsInWeightedStiefelTangent S C μ ↔ Cᵀ * S * μ + μᵀ * S * C = 0 := Iff.rfl

/-- The tangent space $T_C \mathrm{St}_S(d, N)$ bundled as a real `Submodule`. -/
def weightedStiefelTangentSubmodule (S : Matrix d d ℝ) (C : Matrix d N ℝ) :
    Submodule ℝ (Matrix d N ℝ) where
  carrier := {μ | IsInWeightedStiefelTangent S C μ}
  zero_mem' := by simp [isInWeightedStiefelTangent_iff]
  add_mem' {μ₁ μ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isInWeightedStiefelTangent_iff] at h₁ h₂ ⊢
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    rw [add_add_add_comm, h₁, h₂, add_zero]
  smul_mem' c {μ} hμ := by
    rw [Set.mem_ofPred_eq, isInWeightedStiefelTangent_iff] at hμ ⊢
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hμ, smul_zero]

@[simp, grind =] theorem mem_weightedStiefelTangentSubmodule_iff
    (S : Matrix d d ℝ) (C μ : Matrix d N ℝ) :
    μ ∈ weightedStiefelTangentSubmodule S C ↔ IsInWeightedStiefelTangent S C μ := Iff.rfl

section SymTangent
variable {S : Matrix d d ℝ} {C μ : Matrix d N ℝ}

/-- For symmetric $S$, $\mu \in T_C \mathrm{St}_S(d, N)$ iff
$(C^\top S \mu)^\top = -(C^\top S \mu)$. -/
theorem isInWeightedStiefelTangent_iff_transpose_eq_neg (hS : S.IsSymm) :
    IsInWeightedStiefelTangent S C μ ↔ (Cᵀ * S * μ)ᵀ = -(Cᵀ * S * μ) := by
  have htr : (Cᵀ * S * μ)ᵀ = μᵀ * S * C := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
  rw [isInWeightedStiefelTangent_iff, htr, add_eq_zero_iff_eq_neg']

/-- For symmetric $S$, $\mu \in T_C \mathrm{St}_S(d, N) \iff \mathrm{sym}(C^\top S \mu) = 0$. -/
theorem isInWeightedStiefelTangent_iff_symPart_eq_zero (hS : S.IsSymm) :
    IsInWeightedStiefelTangent S C μ ↔ Matrix.symPart (Cᵀ * S * μ) = 0 := by
  rw [isInWeightedStiefelTangent_iff_transpose_eq_neg hS, Matrix.symPart_eq_zero_iff]

/-- For symmetric $S$, $\mu \in T_C \mathrm{St}_S(d, N)$ iff
$\mathrm{skew}(C^\top S \mu) = C^\top S \mu$. -/
theorem isInWeightedStiefelTangent_iff_eq_skewPart (hS : S.IsSymm) :
    IsInWeightedStiefelTangent S C μ ↔ Matrix.skewPart (Cᵀ * S * μ) = Cᵀ * S * μ := by
  rw [isInWeightedStiefelTangent_iff_transpose_eq_neg hS, Matrix.skewPart_eq_self_iff]

end SymTangent
end WeightedStiefelBase

section WeightedStiefelNormal
variable {d N : Type*} [Fintype N]

/-- Predicate asserting that $\nu \in N_C \mathrm{St}_S(d, N) = \{C A \mid A^\top = A\}$. -/
def IsInWeightedStiefelNormal (C ν : Matrix d N ℝ) : Prop :=
  ∃ A : Matrix N N ℝ, A.IsSymm ∧ ν = C * A

@[simp, grind =] theorem isInWeightedStiefelNormal_iff (C ν : Matrix d N ℝ) :
    IsInWeightedStiefelNormal C ν ↔ ∃ A : Matrix N N ℝ, A.IsSymm ∧ ν = C * A := Iff.rfl

end WeightedStiefelNormal

section WeightedStiefelProj
variable {d N : Type*} [Fintype d] [Fintype N]

section LeftIsometry
open scoped Matrix.Norms.Frobenius InnerProductSpace
variable {S : Matrix d d ℝ} {C : Matrix d N ℝ}

/-- Left multiplication by $C \in \mathrm{St}_S(d, N)$ is an isometry into the $S$-metric. -/
theorem weightedFrobInner_mul_left [DecidableEq N] {k : Type*} [Fintype k]
    (hC : IsWeightedStiefel S C) (A B : Matrix N k ℝ) :
    weightedFrobInner S (C * A) (C * B) = ⟪A, B⟫_ℝ := by
  have hassoc : (C * A)ᵀ * S * (C * B) = Aᵀ * (Cᵀ * S * C) * B := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [weightedFrobInner_def, hassoc, hC, Matrix.mul_one,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Left multiplication by $C \in \mathrm{St}_S(d, N)$ preserves squared norms. -/
theorem weightedFrobNormSq_mul_left [DecidableEq N] {k : Type*} [Fintype k]
    (hC : IsWeightedStiefel S C) (A : Matrix N k ℝ) :
    weightedFrobNormSq S (C * A) = ‖A‖ ^ 2 := by
  rw [weightedFrobNormSq_def, weightedFrobInner_mul_left hC, real_inner_self_eq_norm_sq]

end LeftIsometry

/-- Every matrix $C \in \mathrm{St}_S(d, N)$ has squared $S$-norm equal to $|N|$. -/
theorem weightedFrobNormSq_eq_card [DecidableEq N] {S : Matrix d d ℝ} {C : Matrix d N ℝ}
    (hC : IsWeightedStiefel S C) : weightedFrobNormSq S C = Fintype.card N := by
  rw [weightedFrobNormSq_def, weightedFrobInner_def, hC, Matrix.trace_one]

/-- If $C \in \mathrm{St}_S(d, N)$ and $\nu^\top = -\nu$, then
$C \nu \in T_C \mathrm{St}_S(d, N)$. -/
theorem isInWeightedStiefelTangent_mul_of_transpose_eq_neg [DecidableEq N]
    {S : Matrix d d ℝ} {C : Matrix d N ℝ} {ν : Matrix N N ℝ}
    (hC : IsWeightedStiefel S C) (hν : νᵀ = -ν) : IsInWeightedStiefelTangent S C (C * ν) := by
  rw [isInWeightedStiefelTangent_iff]
  have h1 : Cᵀ * S * (C * ν) = ν := by
    rw [← Matrix.mul_assoc (Cᵀ * S) C ν, hC, Matrix.one_mul]
  have h2 : (C * ν)ᵀ * S * C = -ν := by
    calc (C * ν)ᵀ * S * C = νᵀ * (Cᵀ * S * C) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -ν := by rw [hC, Matrix.mul_one, hν]
  rw [h1, h2, add_neg_cancel]

/-- For symmetric $S$, normal and tangent spaces of $\mathrm{St}_S(d, N)$ are $S$-orthogonal. -/
theorem weightedFrobInner_normal_tangent_eq_zero {S : Matrix d d ℝ} (hS : S.IsSymm)
    {C ν μ : Matrix d N ℝ} (hν : IsInWeightedStiefelNormal C ν)
    (hμ : IsInWeightedStiefelTangent S C μ) : weightedFrobInner S ν μ = 0 := by
  rcases hν with ⟨A, hA, rfl⟩
  have hassoc : (C * A)ᵀ * S * μ = A * (Cᵀ * S * μ) := by
    simp only [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
  rw [weightedFrobInner_def, hassoc]
  exact Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hA
    ((isInWeightedStiefelTangent_iff_transpose_eq_neg hS).mp hμ)

section StiefelProjLinear
variable (S : Matrix d d ℝ) (C : Matrix d N ℝ)

/-- Orthogonal tangent projection $\Pi_C^{\mathrm{St}}(M) = M - C\,\mathrm{sym}(C^\top S M)$. -/
noncomputable def weightedStiefelProj (M : Matrix d N ℝ) : Matrix d N ℝ :=
  M - C * Matrix.symPart (Cᵀ * S * M)

/-- Equivalent form $(I_d - C C^\top S) M + C\,\mathrm{skew}(C^\top S M)$ of the projection. -/
noncomputable def weightedStiefelProjAlt [DecidableEq d] (M : Matrix d N ℝ) : Matrix d N ℝ :=
  (1 - C * Cᵀ * S) * M + C * Matrix.skewPart (Cᵀ * S * M)

@[simp] theorem weightedStiefelProj_zero :
    weightedStiefelProj S C 0 = 0 := by simp [weightedStiefelProj]

/-- Additivity of `weightedStiefelProj`. -/
theorem weightedStiefelProj_add (M₁ M₂ : Matrix d N ℝ) :
    weightedStiefelProj S C (M₁ + M₂) =
      weightedStiefelProj S C M₁ + weightedStiefelProj S C M₂ := by
  simp only [weightedStiefelProj, Matrix.mul_add, Matrix.symPart_add]; abel

/-- Subtractivity of `weightedStiefelProj`. -/
theorem weightedStiefelProj_sub (M₁ M₂ : Matrix d N ℝ) :
    weightedStiefelProj S C (M₁ - M₂) =
      weightedStiefelProj S C M₁ - weightedStiefelProj S C M₂ := by
  simp only [weightedStiefelProj, Matrix.mul_sub, Matrix.symPart_sub]; abel

section StiefelProjVar
variable (M : Matrix d N ℝ)

theorem weightedStiefelProj_def :
    weightedStiefelProj S C M = M - C * Matrix.symPart (Cᵀ * S * M) := rfl

theorem weightedStiefelProjAlt_def [DecidableEq d] :
    weightedStiefelProjAlt S C M = (1 - C * Cᵀ * S) * M + C * Matrix.skewPart (Cᵀ * S * M) := rfl

/-- Equivalence of the two closed-form expressions for the Stiefel tangent projection. -/
theorem weightedStiefelProj_eq_weightedStiefelProjAlt [DecidableEq d] :
    weightedStiefelProj S C M = weightedStiefelProjAlt S C M := by
  rw [weightedStiefelProj_def, weightedStiefelProjAlt_def, Matrix.sub_mul, Matrix.one_mul]
  have hsub : C * Cᵀ * S * M =
      C * Matrix.symPart (Cᵀ * S * M) + C * Matrix.skewPart (Cᵀ * S * M) := by
    rw [← Matrix.mul_add, Matrix.symPart_add_skewPart]; simp only [Matrix.mul_assoc]
  rw [hsub]; abel

@[simp] theorem weightedStiefelProj_neg :
    weightedStiefelProj S C (-M) = -weightedStiefelProj S C M := by
  simp only [weightedStiefelProj_def, Matrix.mul_neg, Matrix.symPart_neg]; abel

@[simp] theorem weightedStiefelProj_smul (c : ℝ) :
    weightedStiefelProj S C (c • M) = c • weightedStiefelProj S C M := by
  simp only [weightedStiefelProj_def, Matrix.mul_smul, Matrix.symPart_smul, smul_sub]

/-- The residual $M - \Pi_C^{\mathrm{St}}(M)$ belongs to $N_C \mathrm{St}_S(d, N)$. -/
theorem isInWeightedStiefelNormal_sub_weightedStiefelProj :
    IsInWeightedStiefelNormal C (M - weightedStiefelProj S C M) :=
  ⟨Matrix.symPart (Cᵀ * S * M), Matrix.isSymm_symPart _, by rw [weightedStiefelProj_def]; abel⟩

end StiefelProjVar
end StiefelProjLinear

section StiefelProjProps
variable {S : Matrix d d ℝ} {C : Matrix d N ℝ}

/-- For symmetric $S$ and $C \in \mathrm{St}_S(d, N)$, `weightedStiefelProj` lands in
$T_C \mathrm{St}_S(d, N)$. -/
theorem isInWeightedStiefelTangent_weightedStiefelProj [DecidableEq N] (hS : S.IsSymm)
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    IsInWeightedStiefelTangent S C (weightedStiefelProj S C M) := by
  rw [isInWeightedStiefelTangent_iff_symPart_eq_zero hS, weightedStiefelProj_def, Matrix.mul_sub,
    ← Matrix.mul_assoc (Cᵀ * S) C, hC, Matrix.one_mul, Matrix.symPart_sub, Matrix.symPart_symPart,
    sub_self]

/-- `weightedStiefelProj` fixes every tangent vector $\mu \in T_C \mathrm{St}_S(d, N)$. -/
theorem weightedStiefelProj_eq_self_of_tangent (hS : S.IsSymm) {μ : Matrix d N ℝ}
    (hμ : IsInWeightedStiefelTangent S C μ) : weightedStiefelProj S C μ = μ := by
  rw [weightedStiefelProj_def, (isInWeightedStiefelTangent_iff_symPart_eq_zero hS).mp hμ,
    Matrix.mul_zero, sub_zero]

/-- Fixed-point characterization of `weightedStiefelProj`. -/
theorem weightedStiefelProj_eq_self_iff [DecidableEq N] (hS : S.IsSymm)
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedStiefelProj S C M = M ↔ IsInWeightedStiefelTangent S C M :=
  ⟨fun h ↦ h ▸ isInWeightedStiefelTangent_weightedStiefelProj hS hC M,
    weightedStiefelProj_eq_self_of_tangent hS⟩

/-- Idempotence of `weightedStiefelProj` for symmetric $S$ and $C \in \mathrm{St}_S(d, N)$. -/
theorem weightedStiefelProj_idempotent [DecidableEq N] (hS : S.IsSymm)
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedStiefelProj S C (weightedStiefelProj S C M) = weightedStiefelProj S C M :=
  weightedStiefelProj_eq_self_of_tangent hS (isInWeightedStiefelTangent_weightedStiefelProj hS hC M)

/-- Kernel characterization: $\Pi_C^{\mathrm{St}}(M) = 0 \iff M \in N_C \mathrm{St}_S(d, N)$. -/
theorem weightedStiefelProj_eq_zero_iff_isInWeightedStiefelNormal [DecidableEq N]
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedStiefelProj S C M = 0 ↔ IsInWeightedStiefelNormal C M := by
  rw [weightedStiefelProj_def, sub_eq_zero]
  refine ⟨fun h ↦ ⟨Matrix.symPart (Cᵀ * S * M), Matrix.isSymm_symPart _, h⟩, ?_⟩
  rintro ⟨A, hA, rfl⟩
  rw [← Matrix.mul_assoc (Cᵀ * S) C A, hC, Matrix.one_mul, (Matrix.symPart_eq_self_iff A).mpr hA]

/-- Residual orthogonality: $M - \Pi_C^{\mathrm{St}}(M)$ is $S$-orthogonal to every tangent. -/
theorem weightedFrobInner_sub_weightedStiefelProj_of_tangent (hS : S.IsSymm) {μ : Matrix d N ℝ}
    (hμ : IsInWeightedStiefelTangent S C μ) (M : Matrix d N ℝ) :
    weightedFrobInner S (M - weightedStiefelProj S C M) μ = 0 :=
  weightedFrobInner_normal_tangent_eq_zero hS
    (isInWeightedStiefelNormal_sub_weightedStiefelProj S C M) hμ

end StiefelProjProps

/-- $S$-self-adjointness of `weightedStiefelProj` when $S$ is symmetric. -/
theorem weightedFrobInner_weightedStiefelProj_left {S : Matrix d d ℝ} (hS : S.IsSymm)
    (C M₁ M₂ : Matrix d N ℝ) :
    weightedFrobInner S (weightedStiefelProj S C M₁) M₂ =
      weightedFrobInner S M₁ (weightedStiefelProj S C M₂) := by
  rw [weightedStiefelProj_def, weightedStiefelProj_def, weightedFrobInner_sub_left,
    weightedFrobInner_sub_right]
  congr 1
  have htr : ∀ A B : Matrix N N ℝ,
      (Matrix.symPart A * B).trace = (Aᵀ * Matrix.symPart B).trace := fun A B ↦ by
    have h0 : (Matrix.skewPart A * Matrix.symPart B).trace = 0 := by
      rw [Matrix.trace_mul_comm]; exact Matrix.trace_mul_symPart_skewPart B A
    calc (Matrix.symPart A * B).trace
        = (Matrix.symPart A * (Matrix.symPart B + Matrix.skewPart B)).trace := by
          rw [Matrix.symPart_add_skewPart]
      _ = ((Matrix.symPart A - Matrix.skewPart A) * Matrix.symPart B).trace := by
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_symPart_skewPart, add_zero,
            Matrix.sub_mul, Matrix.trace_sub, h0, sub_zero]
      _ = (Aᵀ * Matrix.symPart B).trace := by rw [Matrix.symPart_sub_skewPart]
  simpa only [weightedFrobInner_def, Matrix.transpose_mul, Matrix.transpose_symPart,
    Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc] using htr (Cᵀ * S * M₁) (Cᵀ * S * M₂)

/-- Inner-product invariance of `weightedStiefelProj` against tangent vectors. -/
theorem weightedFrobInner_weightedStiefelProj_right_of_tangent {S : Matrix d d ℝ} (hS : S.IsSymm)
    {C μ : Matrix d N ℝ} (hμ : IsInWeightedStiefelTangent S C μ) (M : Matrix d N ℝ) :
    weightedFrobInner S μ (weightedStiefelProj S C M) = weightedFrobInner S μ M := by
  rw [← weightedFrobInner_weightedStiefelProj_left hS,
    weightedStiefelProj_eq_self_of_tangent hS hμ]

end WeightedStiefelProj

/-! ### 4. Generalized Grassmannian quotient $\mathrm{Gr}_S(N, d)$ -/

section WeightedGrassmannRel
variable {d N : Type*} [Fintype N] [DecidableEq N]

/-- Right $\mathrm{O}(N)$ equivalence relation: $C \sim C'$ iff $C' = C Q$ for some
$Q \in \mathrm{O}(N)$. -/
def WeightedGrassmannRel (C C' : Matrix d N ℝ) : Prop :=
  ∃ Q : Matrix N N ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ C' = C * Q

@[simp, grind =] theorem weightedGrassmannRel_iff (C C' : Matrix d N ℝ) :
    WeightedGrassmannRel C C' ↔
      ∃ Q : Matrix N N ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ C' = C * Q := Iff.rfl

/-- Characterization of `WeightedGrassmannRel` using `Matrix.orthogonalGroup`. -/
theorem weightedGrassmannRel_iff_mem_orthogonalGroup (C C' : Matrix d N ℝ) :
    WeightedGrassmannRel C C' ↔
      ∃ Q : Matrix N N ℝ, Q ∈ Matrix.orthogonalGroup N ℝ ∧ C' = C * Q :=
  ⟨fun ⟨Q, _, hQ2, hC'⟩ ↦ ⟨Q, (Matrix.mem_orthogonalGroup_iff N ℝ).mpr hQ2, hC'⟩,
    fun ⟨Q, hQ, hC'⟩ ↦ ⟨Q, (Matrix.mem_orthogonalGroup_iff' N ℝ).mp hQ,
      (Matrix.mem_orthogonalGroup_iff N ℝ).mp hQ, hC'⟩⟩

/-- `WeightedGrassmannRel` is an equivalence relation on $\mathbb{R}^{d \times N}$. -/
theorem equivalence_weightedGrassmannRel :
    Equivalence (WeightedGrassmannRel (d := d) (N := N)) := by
  refine ⟨fun C ↦ ⟨1, by simp, by simp, (Matrix.mul_one C).symm⟩, ?_, ?_⟩
  · rintro C C' ⟨Q, hQ1, hQ2, rfl⟩
    exact ⟨Qᵀ, by simpa using hQ2, by simpa using hQ1,
      by rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]⟩
  · rintro C₁ C₂ C₃ ⟨Q₁, hQ₁1, hQ₁2, rfl⟩ ⟨Q₂, hQ₂1, hQ₂2, rfl⟩
    refine ⟨Q₁ * Q₂, ?_, ?_, Matrix.mul_assoc C₁ Q₁ Q₂⟩
    · simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁1,
        Matrix.one_mul, hQ₂1]
    · simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, hQ₂2,
        Matrix.one_mul, hQ₁2]

/-- Right multiplication by an orthogonal matrix preserves `IsWeightedStiefel`. -/
theorem isWeightedStiefel_mul_orthogonal [Fintype d] {S : Matrix d d ℝ} {C : Matrix d N ℝ}
    {Q : Matrix N N ℝ} (hC : IsWeightedStiefel S C) (hQ : Qᵀ * Q = 1) :
    IsWeightedStiefel S (C * Q) := by
  rw [isWeightedStiefel_iff]
  calc (C * Q)ᵀ * S * (C * Q) = Qᵀ * (Cᵀ * S * C) * Q := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hC, Matrix.mul_one, hQ]

/-- `IsWeightedStiefel` is invariant under `WeightedGrassmannRel`. -/
theorem isWeightedStiefel_of_weightedGrassmannRel [Fintype d] {S : Matrix d d ℝ}
    {C C' : Matrix d N ℝ} (hC : IsWeightedStiefel S C) (hrel : WeightedGrassmannRel C C') :
    IsWeightedStiefel S C' := by
  rcases hrel with ⟨Q, hQ1, _, rfl⟩; exact isWeightedStiefel_mul_orthogonal hC hQ1

/-- The outer product $C C^\top$ is invariant under `WeightedGrassmannRel`. -/
theorem mul_transpose_eq_of_weightedGrassmannRel {C C' : Matrix d N ℝ}
    (hrel : WeightedGrassmannRel C C') : C * Cᵀ = C' * C'ᵀ := by
  rcases hrel with ⟨Q, _, hQ2, rfl⟩
  calc C * Cᵀ = C * (Q * Qᵀ) * Cᵀ := by rw [hQ2, Matrix.mul_one]
    _ = (C * Q) * (C * Q)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The setoid on $\mathrm{St}_S(d, N)$ induced by right $\mathrm{O}(N)$-equivalence. -/
def weightedGrassmannSetoid [Fintype d] (S : Matrix d d ℝ) :
    Setoid {C : Matrix d N ℝ // IsWeightedStiefel S C} where
  r C₁ C₂ := WeightedGrassmannRel C₁.1 C₂.1
  iseqv := ⟨fun C ↦ equivalence_weightedGrassmannRel.refl C.1,
    fun h ↦ equivalence_weightedGrassmannRel.symm h,
    fun h₁ h₂ ↦ equivalence_weightedGrassmannRel.trans h₁ h₂⟩

end WeightedGrassmannRel

/-- The generalized Grassmannian $\mathrm{Gr}_S(N, d) = \mathrm{St}_S(d, N) / \mathrm{O}(N)$ as
the true `Quotient` by `weightedGrassmannSetoid`. -/
def WeightedGrassmannian {d : Type*} [Fintype d] (N : Type*) [Fintype N] [DecidableEq N]
    (S : Matrix d d ℝ) : Type _ :=
  Quotient (weightedGrassmannSetoid (N := N) S)

section WeightedGrassmannSpaces
variable {d N : Type*}

/-- Predicate asserting that $\mu$ lies in the vertical space
$\mathcal{V}_C = \{C \nu \mid \nu^\top = -\nu\}$. -/
def IsInWeightedStiefelVertical [Fintype N] (C μ : Matrix d N ℝ) : Prop :=
  ∃ ν : Matrix N N ℝ, νᵀ = -ν ∧ μ = C * ν

@[simp, grind =] theorem isInWeightedStiefelVertical_iff [Fintype N] (C μ : Matrix d N ℝ) :
    IsInWeightedStiefelVertical C μ ↔ ∃ ν : Matrix N N ℝ, νᵀ = -ν ∧ μ = C * ν := Iff.rfl

variable [Fintype d]

/-- Predicate asserting that $\eta \in T_C \mathrm{Gr}_S(N, d)$: $C^\top S \eta = 0$. -/
def IsInWeightedGrassmannTangent (S : Matrix d d ℝ) (C η : Matrix d N ℝ) : Prop :=
  Cᵀ * S * η = 0

@[simp, grind =] theorem isInWeightedGrassmannTangent_iff (S : Matrix d d ℝ) (C η : Matrix d N ℝ) :
    IsInWeightedGrassmannTangent S C η ↔ Cᵀ * S * η = 0 := Iff.rfl

/-- The horizontal tangent space $T_C \mathrm{Gr}_S(N, d)$ bundled as a real `Submodule`. -/
def weightedGrassmannTangentSubmodule (S : Matrix d d ℝ) (C : Matrix d N ℝ) :
    Submodule ℝ (Matrix d N ℝ) where
  carrier := {η | IsInWeightedGrassmannTangent S C η}
  zero_mem' := by simp [isInWeightedGrassmannTangent_iff]
  add_mem' {η₁ η₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isInWeightedGrassmannTangent_iff] at h₁ h₂ ⊢
    rw [Matrix.mul_add, h₁, h₂, add_zero]
  smul_mem' c {η} hη := by
    rw [Set.mem_ofPred_eq, isInWeightedGrassmannTangent_iff] at hη ⊢
    rw [Matrix.mul_smul, hη, smul_zero]

@[simp, grind =] theorem mem_weightedGrassmannTangentSubmodule_iff
    (S : Matrix d d ℝ) (C η : Matrix d N ℝ) :
    η ∈ weightedGrassmannTangentSubmodule S C ↔ IsInWeightedGrassmannTangent S C η := Iff.rfl

/-- For symmetric $S$, every horizontal tangent vector lies in $T_C \mathrm{St}_S(d, N)$. -/
theorem IsInWeightedGrassmannTangent.isInWeightedStiefelTangent
    {S : Matrix d d ℝ} (hS : S.IsSymm) {C η : Matrix d N ℝ}
    (hη : IsInWeightedGrassmannTangent S C η) : IsInWeightedStiefelTangent S C η := by
  rw [isInWeightedStiefelTangent_iff_transpose_eq_neg hS, hη, Matrix.transpose_zero, neg_zero]

/-- Every vertical vector lies in $T_C \mathrm{St}_S(d, N)$ when $C \in \mathrm{St}_S(d, N)$. -/
theorem IsInWeightedStiefelVertical.isInWeightedStiefelTangent [Fintype N] [DecidableEq N]
    {S : Matrix d d ℝ} {C μ : Matrix d N ℝ} (hC : IsWeightedStiefel S C)
    (hμ : IsInWeightedStiefelVertical C μ) : IsInWeightedStiefelTangent S C μ := by
  rcases hμ with ⟨ν, hν, rfl⟩; exact isInWeightedStiefelTangent_mul_of_transpose_eq_neg hC hν

/-- Every matrix $C A$ is $S$-orthogonal to every horizontal tangent vector. -/
theorem weightedFrobInner_mul_left_eq_zero_of_grassmannTangent [Fintype N]
    {S : Matrix d d ℝ} {C η : Matrix d N ℝ}
    (hη : IsInWeightedGrassmannTangent S C η) (A : Matrix N N ℝ) :
    weightedFrobInner S (C * A) η = 0 := by
  have hassoc : (C * A)ᵀ * S * η = Aᵀ * (Cᵀ * S * η) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [weightedFrobInner_def, hassoc, hη, Matrix.mul_zero, Matrix.trace_zero]

/-- Every vertical vector is $S$-orthogonal to every horizontal Grassmannian tangent vector. -/
theorem weightedFrobInner_vertical_grassmannTangent_eq_zero [Fintype N]
    {S : Matrix d d ℝ} {C μ η : Matrix d N ℝ}
    (hμ : IsInWeightedStiefelVertical C μ) (hη : IsInWeightedGrassmannTangent S C η) :
    weightedFrobInner S μ η = 0 := by
  rcases hμ with ⟨ν, _, rfl⟩; exact weightedFrobInner_mul_left_eq_zero_of_grassmannTangent hη ν

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Orthogonal complement characterization of the horizontal Grassmannian tangent space. -/
theorem isInWeightedGrassmannTangent_iff_forall_vertical_orth [Fintype N]
    {S : Matrix d d ℝ} (hS : S.IsSymm) {C μ : Matrix d N ℝ}
    (hμ : IsInWeightedStiefelTangent S C μ) :
    IsInWeightedGrassmannTangent S C μ ↔
      ∀ v : Matrix d N ℝ, IsInWeightedStiefelVertical C v → weightedFrobInner S v μ = 0 := by
  refine ⟨fun hη v hv ↦ weightedFrobInner_vertical_grassmannTangent_eq_zero hv hη, fun horth ↦ ?_⟩
  rw [isInWeightedGrassmannTangent_iff]
  have h0 := horth (C * Matrix.skewPart (Cᵀ * S * μ)) ⟨_, Matrix.transpose_skewPart _, rfl⟩
  rw [(isInWeightedStiefelTangent_iff_eq_skewPart hS).mp hμ] at h0
  have hinner : weightedFrobInner S (C * (Cᵀ * S * μ)) μ = ⟪Cᵀ * S * μ, Cᵀ * S * μ⟫_ℝ := by
    rw [weightedFrobInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
  rw [hinner, inner_self_eq_zero] at h0; exact h0

end WeightedGrassmannSpaces

section WeightedGrassmannProj
variable {d N : Type*} [Fintype d] [DecidableEq d] [Fintype N]

section GrassmannProjLinear
variable (S : Matrix d d ℝ) (C : Matrix d N ℝ)

/-- The horizontal Grassmannian projection $\Pi_C^{\mathrm{Gr}}(M) = (I_d - C C^\top S) M$. -/
def weightedGrassmannProj (M : Matrix d N ℝ) : Matrix d N ℝ := (1 - C * Cᵀ * S) * M

@[simp] theorem weightedGrassmannProj_zero :
    weightedGrassmannProj S C 0 = 0 := by simp [weightedGrassmannProj]

/-- Additivity of `weightedGrassmannProj`. -/
theorem weightedGrassmannProj_add (M₁ M₂ : Matrix d N ℝ) :
    weightedGrassmannProj S C (M₁ + M₂) =
      weightedGrassmannProj S C M₁ + weightedGrassmannProj S C M₂ := by
  simp only [weightedGrassmannProj, Matrix.mul_add]

/-- Subtractivity of `weightedGrassmannProj`. -/
theorem weightedGrassmannProj_sub (M₁ M₂ : Matrix d N ℝ) :
    weightedGrassmannProj S C (M₁ - M₂) =
      weightedGrassmannProj S C M₁ - weightedGrassmannProj S C M₂ := by
  simp only [weightedGrassmannProj, Matrix.mul_sub]

section GrassmannProjVar
variable (M : Matrix d N ℝ)

theorem weightedGrassmannProj_def : weightedGrassmannProj S C M = (1 - C * Cᵀ * S) * M := rfl

/-- Expanded subtraction form $\Pi_C^{\mathrm{Gr}}(M) = M - C (C^\top S M)$. -/
theorem weightedGrassmannProj_eq_sub : weightedGrassmannProj S C M = M - C * (Cᵀ * S * M) := by
  rw [weightedGrassmannProj_def, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]

@[simp] theorem weightedGrassmannProj_neg :
    weightedGrassmannProj S C (-M) = -weightedGrassmannProj S C M := by
  simp only [weightedGrassmannProj_def, Matrix.mul_neg]

@[simp] theorem weightedGrassmannProj_smul (c : ℝ) :
    weightedGrassmannProj S C (c • M) = c • weightedGrassmannProj S C M := by
  simp only [weightedGrassmannProj_def, Matrix.mul_smul]

/-- Relation $\Pi_C^{\mathrm{St}}(M) = \Pi_C^{\mathrm{Gr}}(M) + C\,\mathrm{skew}(C^\top S M)$. -/
theorem weightedStiefelProj_eq_weightedGrassmannProj_add_skewPart :
    weightedStiefelProj S C M =
      weightedGrassmannProj S C M + C * Matrix.skewPart (Cᵀ * S * M) :=
  weightedStiefelProj_eq_weightedStiefelProjAlt S C M

end GrassmannProjVar
end GrassmannProjLinear

section GrassmannProjProps
variable {S : Matrix d d ℝ} {C : Matrix d N ℝ}

/-- For $C \in \mathrm{St}_S(d, N)$, `weightedGrassmannProj` lands in $T_C \mathrm{Gr}_S(N, d)$. -/
theorem isInWeightedGrassmannTangent_weightedGrassmannProj [DecidableEq N]
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    IsInWeightedGrassmannTangent S C (weightedGrassmannProj S C M) := by
  rw [isInWeightedGrassmannTangent_iff, weightedGrassmannProj_eq_sub, Matrix.mul_sub,
    ← Matrix.mul_assoc (Cᵀ * S) C, hC, Matrix.one_mul, sub_self]

/-- `weightedGrassmannProj` fixes every horizontal tangent vector $\eta \in T_C \mathrm{Gr}_S$. -/
theorem weightedGrassmannProj_eq_self_of_tangent {η : Matrix d N ℝ}
    (hη : IsInWeightedGrassmannTangent S C η) : weightedGrassmannProj S C η = η := by
  rw [weightedGrassmannProj_eq_sub, hη, Matrix.mul_zero, sub_zero]

/-- Fixed-point characterization of `weightedGrassmannProj`. -/
theorem weightedGrassmannProj_eq_self_iff [DecidableEq N]
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedGrassmannProj S C M = M ↔ IsInWeightedGrassmannTangent S C M :=
  ⟨fun h ↦ h ▸ isInWeightedGrassmannTangent_weightedGrassmannProj hC M,
    weightedGrassmannProj_eq_self_of_tangent⟩

/-- Idempotence of `weightedGrassmannProj` for $C \in \mathrm{St}_S(d, N)$. -/
theorem weightedGrassmannProj_idempotent [DecidableEq N]
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedGrassmannProj S C (weightedGrassmannProj S C M) = weightedGrassmannProj S C M :=
  weightedGrassmannProj_eq_self_of_tangent (isInWeightedGrassmannTangent_weightedGrassmannProj hC M)

/-- `weightedGrassmannProj` annihilates every matrix $C A$ when $C \in \mathrm{St}_S(d, N)$. -/
theorem weightedGrassmannProj_mul_left_eq_zero [DecidableEq N]
    (hC : IsWeightedStiefel S C) (A : Matrix N N ℝ) : weightedGrassmannProj S C (C * A) = 0 := by
  rw [weightedGrassmannProj_eq_sub, ← Matrix.mul_assoc (Cᵀ * S) C A, hC, Matrix.one_mul, sub_self]

/-- Composition law $\Pi_C^{\mathrm{Gr}} \circ \Pi_C^{\mathrm{St}} = \Pi_C^{\mathrm{Gr}}$. -/
theorem weightedGrassmannProj_weightedStiefelProj [DecidableEq N]
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedGrassmannProj S C (weightedStiefelProj S C M) = weightedGrassmannProj S C M := by
  rw [weightedStiefelProj_eq_weightedGrassmannProj_add_skewPart, weightedGrassmannProj_add,
    weightedGrassmannProj_idempotent hC, weightedGrassmannProj_mul_left_eq_zero hC, add_zero]

/-- Composition law $\Pi_C^{\mathrm{St}} \circ \Pi_C^{\mathrm{Gr}} = \Pi_C^{\mathrm{Gr}}$. -/
theorem weightedStiefelProj_weightedGrassmannProj [DecidableEq N] (hS : S.IsSymm)
    (hC : IsWeightedStiefel S C) (M : Matrix d N ℝ) :
    weightedStiefelProj S C (weightedGrassmannProj S C M) = weightedGrassmannProj S C M :=
  weightedStiefelProj_eq_self_of_tangent hS
    ((isInWeightedGrassmannTangent_weightedGrassmannProj hC M).isInWeightedStiefelTangent hS)

/-- Inner-product invariance of `weightedGrassmannProj` against horizontal tangent vectors. -/
theorem weightedFrobInner_weightedGrassmannProj_left_of_tangent
    {η : Matrix d N ℝ} (hη : IsInWeightedGrassmannTangent S C η) (M : Matrix d N ℝ) :
    weightedFrobInner S (weightedGrassmannProj S C M) η = weightedFrobInner S M η := by
  rw [weightedGrassmannProj_eq_sub, weightedFrobInner_sub_left,
    weightedFrobInner_mul_left_eq_zero_of_grassmannTangent hη, sub_zero]

/-- Explicit splitting $\mu = C\,\mathrm{skew}(C^\top S \mu) + \Pi_C^{\mathrm{Gr}}(\mu)$ for
$\mu \in T_C \mathrm{St}_S(d, N)$. -/
theorem weightedStiefelTangent_eq_vertical_add_horizontal (hS : S.IsSymm) {μ : Matrix d N ℝ}
    (hμ : IsInWeightedStiefelTangent S C μ) :
    μ = C * Matrix.skewPart (Cᵀ * S * μ) + weightedGrassmannProj S C μ := by
  rw [add_comm, ← weightedStiefelProj_eq_weightedGrassmannProj_add_skewPart,
    weightedStiefelProj_eq_self_of_tangent hS hμ]

end GrassmannProjProps

/-- $S$-self-adjointness of `weightedGrassmannProj` when $S$ is symmetric. -/
theorem weightedFrobInner_weightedGrassmannProj_left {S : Matrix d d ℝ} (hS : S.IsSymm)
    (C M₁ M₂ : Matrix d N ℝ) :
    weightedFrobInner S (weightedGrassmannProj S C M₁) M₂ =
      weightedFrobInner S M₁ (weightedGrassmannProj S C M₂) := by
  rw [weightedGrassmannProj_eq_sub, weightedGrassmannProj_eq_sub, weightedFrobInner_sub_left,
    weightedFrobInner_sub_right]
  congr 1
  simp only [weightedFrobInner_def, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

end WeightedGrassmannProj

section EdelmanAriasSmith
variable {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N] {S : Matrix d d ℝ} {C : Matrix d N ℝ}

/-- **Edelman–Arias–Smith orthogonal decomposition**: for symmetric $S$ and
$C \in \mathrm{St}_S(d, N)$, every $\mu \in T_C \mathrm{St}_S(d, N)$ splits orthogonally as
$\mu = C \nu + \eta$ with $\nu^\top = -\nu$ and $\eta \in T_C \mathrm{Gr}_S(N, d)$. -/
theorem edelman_arias_smith_decomp (hS : S.IsSymm) {μ : Matrix d N ℝ}
    (hC : IsWeightedStiefel S C) (hμ : IsInWeightedStiefelTangent S C μ) :
    ∃ (ν : Matrix N N ℝ) (η : Matrix d N ℝ),
      νᵀ = -ν ∧ IsInWeightedGrassmannTangent S C η ∧ μ = C * ν + η ∧
        weightedFrobInner S (C * ν) η = 0 := by
  classical
  refine ⟨Matrix.skewPart (Cᵀ * S * μ), weightedGrassmannProj S C μ,
    Matrix.transpose_skewPart _, isInWeightedGrassmannTangent_weightedGrassmannProj hC μ,
    weightedStiefelTangent_eq_vertical_add_horizontal hS hμ,
    weightedFrobInner_mul_left_eq_zero_of_grassmannTangent
      (isInWeightedGrassmannTangent_weightedGrassmannProj hC μ) _⟩

/-- **Uniqueness of the Edelman–Arias–Smith decomposition**. -/
theorem edelman_arias_smith_decomp_unique (hC : IsWeightedStiefel S C)
    {ν₁ ν₂ : Matrix N N ℝ} {η₁ η₂ : Matrix d N ℝ}
    (hη₁ : IsInWeightedGrassmannTangent S C η₁) (hη₂ : IsInWeightedGrassmannTangent S C η₂)
    (heq : C * ν₁ + η₁ = C * ν₂ + η₂) : ν₁ = ν₂ ∧ η₁ = η₂ := by
  rw [isWeightedStiefel_iff] at hC; rw [isInWeightedGrassmannTangent_iff] at hη₁ hη₂
  have hν : ν₁ = ν₂ := by
    have hmul := congrArg (fun X ↦ Cᵀ * S * X) heq
    simp only [Matrix.mul_add, ← Matrix.mul_assoc (Cᵀ * S) C, hC, Matrix.one_mul, hη₁, hη₂,
      add_zero] at hmul
    exact hmul
  exact ⟨hν, add_left_cancel (hν ▸ heq)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean norm-squared splitting**: $\|C \nu + \eta\|_S^2 = \|\nu\|_F^2 + \|\eta\|_S^2$. -/
theorem weightedFrobNormSq_edelman_arias_smith (hS : S.IsSymm) (hC : IsWeightedStiefel S C)
    (ν : Matrix N N ℝ) {η : Matrix d N ℝ} (hη : IsInWeightedGrassmannTangent S C η) :
    weightedFrobNormSq S (C * ν + η) = ‖ν‖ ^ 2 + weightedFrobNormSq S η := by
  rw [weightedFrobNormSq_add hS, weightedFrobNormSq_mul_left hC,
    weightedFrobInner_mul_left_eq_zero_of_grassmannTangent hη ν, mul_zero, add_zero]

end EdelmanAriasSmith

/-! ### 5. Explicit `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Diagonal positive definite weight matrix $S = \mathrm{diag}(1, 4, 9)$ on `Fin 3`. -/
def sampleWeightFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ ((i.1 : ℝ) + 1) ^ 2

/-- Canonical $3 \times 2$ $S$-orthonormal frame for $S = \mathrm{diag}(1, 4, 9)$. -/
noncomputable def sampleFrameFin32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then ((j.1 : ℝ) + 1)⁻¹ else 0

/-- Nonzero $2 \times 2$ skew-symmetric orthogonal matrix $J_2$ on `Fin 2`. -/
def sampleSkewOrthFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Nonzero horizontal tangent vector supported in row `2` of `Fin 3 × Fin 2`. -/
def sampleHorizFin32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0

/-- `sampleWeightFin3` is positive definite. -/
theorem sampleWeightFin3_posDef : sampleWeightFin3.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_iff_isSymm).mpr (Matrix.isSymm_diagonal _)) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hquad : star x ⬝ᵥ sampleWeightFin3 *ᵥ x = ∑ i : Fin 3, ((i.1 : ℝ) + 1) ^ 2 * x i ^ 2 := by
    simp only [dotProduct, sampleWeightFin3, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, by positivity⟩

/-- Positive and negative witnesses for `IsWeightedStiefel` on `Fin 3 × Fin 2`. -/
theorem witnesses_isWeightedStiefel_fin32 :
    IsWeightedStiefel sampleWeightFin3 sampleFrameFin32 ∧
      ¬ IsWeightedStiefel sampleWeightFin3 (0 : Matrix (Fin 3) (Fin 2) ℝ) := by
  refine ⟨?_, fun h0 ↦ by simpa using congr_fun (congr_fun h0 0) 0⟩
  rw [isWeightedStiefel_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleWeightFin3, sampleFrameFin32, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- Positive and negative witnesses for `IsInWeightedGrassmannTangent` on `Fin 3 × Fin 2`. -/
theorem witnesses_isInWeightedGrassmannTangent_fin32 :
    IsInWeightedGrassmannTangent sampleWeightFin3 sampleFrameFin32 sampleHorizFin32 ∧
      ¬ IsInWeightedGrassmannTangent sampleWeightFin3 sampleFrameFin32
        (sampleFrameFin32 * sampleSkewOrthFin2) := by
  have hC := witnesses_isWeightedStiefel_fin32.1
  refine ⟨?_, fun hbad ↦ ?_⟩
  · rw [isInWeightedGrassmannTangent_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleWeightFin3, sampleFrameFin32, sampleHorizFin32, Matrix.mul_apply,
        Fin.sum_univ_three]
  · rw [isInWeightedGrassmannTangent_iff,
      ← Matrix.mul_assoc (sampleFrameFin32ᵀ * sampleWeightFin3) sampleFrameFin32,
      hC, Matrix.one_mul] at hbad
    simpa [sampleSkewOrthFin2] using congr_fun (congr_fun hbad 1) 0

private lemma sampleHorizFin32_ne_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    sampleHorizFin32 ≠ sampleFrameFin32 * A := fun hAeq ↦ by
  have hmul := congrArg (fun X ↦ sampleFrameFin32ᵀ * sampleWeightFin3 * X) hAeq
  rw [← Matrix.mul_assoc (sampleFrameFin32ᵀ * sampleWeightFin3) sampleFrameFin32 A,
    witnesses_isWeightedStiefel_fin32.1, Matrix.one_mul,
    witnesses_isInWeightedGrassmannTangent_fin32.1] at hmul
  rw [← hmul, Matrix.mul_zero] at hAeq
  simpa [sampleHorizFin32] using congr_fun (congr_fun hAeq 2) 0

/-- Positive and negative witnesses for `IsInWeightedStiefelTangent` on `Fin 3 × Fin 2`. -/
theorem witnesses_isInWeightedStiefelTangent_fin32 :
    IsInWeightedStiefelTangent sampleWeightFin3 sampleFrameFin32
        (sampleFrameFin32 * sampleSkewOrthFin2 + sampleHorizFin32) ∧
      ¬ IsInWeightedStiefelTangent sampleWeightFin3 sampleFrameFin32 sampleFrameFin32 := by
  have hC := witnesses_isWeightedStiefel_fin32.1
  have hS : sampleWeightFin3.IsSymm := sampleWeightFin3_posDef.isHermitian
  have hJskew : sampleSkewOrthFin2ᵀ = -sampleSkewOrthFin2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleSkewOrthFin2]
  refine ⟨(weightedStiefelTangentSubmodule sampleWeightFin3 sampleFrameFin32).add_mem
    (isInWeightedStiefelTangent_mul_of_transpose_eq_neg hC hJskew)
    (witnesses_isInWeightedGrassmannTangent_fin32.1.isInWeightedStiefelTangent hS), fun hbad ↦ ?_⟩
  rw [isInWeightedStiefelTangent_iff, hC] at hbad
  have h00 := congr_fun (congr_fun hbad 0) 0; simp at h00

/-- Positive and negative witnesses for `IsInWeightedStiefelNormal` on `Fin 3 × Fin 2`. -/
theorem witnesses_isInWeightedStiefelNormal_fin32 :
    IsInWeightedStiefelNormal sampleFrameFin32 sampleFrameFin32 ∧
      ¬ IsInWeightedStiefelNormal sampleFrameFin32 sampleHorizFin32 :=
  ⟨⟨1, Matrix.isSymm_one, (Matrix.mul_one _).symm⟩,
    fun ⟨A, _, hAeq⟩ ↦ sampleHorizFin32_ne_mul A hAeq⟩

/-- Positive and negative witnesses for `IsInWeightedStiefelVertical` on `Fin 3 × Fin 2`. -/
theorem witnesses_isInWeightedStiefelVertical_fin32 :
    IsInWeightedStiefelVertical sampleFrameFin32 (sampleFrameFin32 * sampleSkewOrthFin2) ∧
      ¬ IsInWeightedStiefelVertical sampleFrameFin32 sampleHorizFin32 :=
  ⟨⟨sampleSkewOrthFin2, by ext i j; fin_cases i <;> fin_cases j <;> simp [sampleSkewOrthFin2],
      rfl⟩,
    fun ⟨ν, _, hνeq⟩ ↦ sampleHorizFin32_ne_mul ν hνeq⟩

/-- Positive and negative witnesses for `WeightedGrassmannRel` on `Fin 3 × Fin 2` and `Fin 2`. -/
theorem witnesses_weightedGrassmannRel_fin32 :
    WeightedGrassmannRel sampleFrameFin32 (sampleFrameFin32 * sampleSkewOrthFin2) ∧
      ¬ WeightedGrassmannRel sampleFrameFin32 (0 : Matrix (Fin 3) (Fin 2) ℝ) := by
  refine ⟨⟨sampleSkewOrthFin2, ?_, ?_, rfl⟩, fun hrel ↦
    witnesses_isWeightedStiefel_fin32.2
      (isWeightedStiefel_of_weightedGrassmannRel witnesses_isWeightedStiefel_fin32.1 hrel)⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sampleSkewOrthFin2, Matrix.mul_apply, Function.swap]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sampleSkewOrthFin2, Matrix.mul_apply, Function.swap]

end Witnesses
end WeightedStiefel
