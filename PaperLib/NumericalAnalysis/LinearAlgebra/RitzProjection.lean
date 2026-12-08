module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Ritz–Galerkin Subspace Projection, Deflation, and Energy Safeguards

Variational and algebraic theory of $A$-orthogonal (Ritz–Galerkin) subspace projections, deflated
two-stage subspace correction, ridge-regularized Gram normal equations, and energy-acceptance
safeguards for real symmetric positive definite matrices $A \in M_{I \times I}(\mathbb{R})$ and
arbitrary (possibly rank-deficient or empty) column matrices $W \in M_{I \times J}(\mathbb{R})$:

1. **Energy inner product and `energyQuad` / `energyNorm` bridges**: identification of the
   Euclidean `A`-inner product with `u ⬝ᵥ (A *ᵥ v)`, bridging `Matrix.energyNorm` and
   `Matrix.energyQuad`.
2. **Ritz–Galerkin coefficients and projection (`Matrix.ritzCoeff`, `Matrix.ritzProjection`)**:
   Moore–Penrose normal-equation solvability `(Wᵀ * A * W) *ᵥ ritzCoeff A W b = Wᵀ *ᵥ b` for
   arbitrary `W` via `CFC.sqrt A`, $A$-orthogonality of the Ritz error, uniqueness of `W *ᵥ y`,
   Pythagorean energy splitting, variational `IsLeast` minimization over `J → ℝ` and
   `LinearMap.range W.mulVecLin`, column-span invariance, and nonsingular inverse specialization.
3. **Deflated two-stage Ritz, ridge-regularized Gram, and energy-acceptance safeguards**: nested
   two-stage `IsLeast` energy-norm optimality chain, exact energy identity and non-increase under
   positive-semidefinite ridge regularization `R`, symmetric energy-acceptance criterion, and
   optimal nonnegative step-size safeguard `Matrix.energyAcceptedStep`.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**: concrete SPD `A` and rank-deficient `W` with
   duplicate columns exhibiting strict energy drop, span invariance, suboptimality of `R = 1`
   ridge regularization, and directional energy-acceptance separation.

## Main declarations

- `Matrix.energyNorm_eq_sqrt_energyQuad`, `Matrix.energyNorm_sq_eq_energyQuad`,
  `Matrix.energyNorm_le_iff_energyQuad_le`.
- `Matrix.ritzCoeff`, `Matrix.ritzProjection`, `Matrix.PosDef.ritzCoeff_normal_eq`,
  `Matrix.PosDef.ritzProjection_orthog`, `Matrix.PosDef.mulVec_eq_ritzProjection_of_normal_eq`,
  `Matrix.PosDef.energyQuad_sub_mulVec_eq_add`, `Matrix.PosDef.energyQuad_sub_ritzProjection_le`,
  `Matrix.PosDef.energyQuad_sub_ritzProjection_eq_iff`,
  `Matrix.PosDef.isLeast_energyQuad_sub_ritzProjection`,
  `Matrix.PosDef.energyNorm_sub_ritzProjection_le`,
  `Matrix.PosDef.isLeast_energyNorm_sub_ritzProjection`,
  `Matrix.PosDef.isLeast_energyNorm_sub_ritzProjection_range`,
  `Matrix.PosDef.ritzProjection_eq_of_range_eq`, `Matrix.PosDef.ritzCoeff_eq_inv_of_injective`,
  `Matrix.PosDef.ritzProjection_eq_inv_of_injective`,
  `Matrix.PosDef.energyQuad_sub_ritzProjection_eq_sub_of_injective`.
- `Matrix.PosDef.deflated_ritzProjection_energyNorm_chain`,
  `Matrix.PosDef.energyQuad_sub_eq_of_ridge_normal_eq`,
  `Matrix.PosDef.energyQuad_sub_le_of_ridge_normal_eq`,
  `Matrix.IsSymm.energyQuad_sub_le_iff_two_mul_dotProduct`, `Matrix.energyAcceptedStep`,
  `Matrix.PosDef.energyQuad_sub_energyAcceptedStep_le`,
  `Matrix.PosDef.energyQuad_sub_energyAcceptedStep_le_smul`,
  `Matrix.exists_ritzProjection_rankDeficient_fin_two`,
  `Matrix.exists_ridge_not_attaining_ritz_min_fin_two`,
  `Matrix.exists_energyAcceptedStep_witness_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Energy inner product and bridges between `energyQuad` and `energyNorm` -/

section EnergyQuadHelpers

private lemma dotProduct_mulVec_left {I J R : Type*} [Fintype I] [Fintype J] [CommSemiring R]
    (M : Matrix I J R) (u : J → R) (v : I → R) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec]

private lemma isSymm_dotProduct_mulVec_comm {I R : Type*} [Fintype I] [CommSemiring R]
    {A : Matrix I I R} (hA : A.IsSymm) (u v : I → R) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA.eq, dotProduct_comm]

/-- For a positive-semidefinite matrix `A` over a commutative ordered ring with trivial star,
`0 ≤ energyQuad A e` for every vector `e`. -/
theorem PosSemidef.energyQuad_nonneg {I R : Type*} [Fintype I] [CommRing R] [PartialOrder R]
    [StarRing R] [TrivialStar R] {A : Matrix I I R} (hA : A.PosSemidef) (e : I → R) :
    0 ≤ energyQuad A e := by
  simpa only [energyQuad_apply, star_trivial] using hA.dotProduct_mulVec_nonneg e

/-- Quadratic expansion of `energyQuad A (u + v)` for symmetric `A`. -/
theorem energyQuad_add {I R : Type*} [Fintype I] [CommRing R] {A : Matrix I I R}
    (hA : A.IsSymm) (u v : I → R) :
    energyQuad A (u + v) = energyQuad A u + 2 * (u ⬝ᵥ (A *ᵥ v)) + energyQuad A v := by
  simp only [energyQuad_apply, mulVec_add, add_dotProduct, dotProduct_add]
  rw [isSymm_dotProduct_mulVec_comm hA v u]; ring

/-- Quadratic expansion of `energyQuad A (u - v)` for symmetric `A`. -/
theorem energyQuad_sub {I R : Type*} [Fintype I] [CommRing R] {A : Matrix I I R}
    (hA : A.IsSymm) (u v : I → R) :
    energyQuad A (u - v) = energyQuad A u - 2 * (u ⬝ᵥ (A *ᵥ v)) + energyQuad A v := by
  simp only [energyQuad_apply, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [isSymm_dotProduct_mulVec_comm hA v u]; ring

end EnergyQuadHelpers

section EnergyNormBridge

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix I I ℝ) (u v : I → ℝ) :
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = u ⬝ᵥ (A *ᵥ v) := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_toLp, toLin'_apply,
    RCLike.inner_apply', RCLike.conj_to_real, dotProduct]

/-- Bridge between `Matrix.energyNorm` (`ConjugateGradient`) and `Matrix.energyQuad` (`Multigrid`)
over `ℝ`: `A.energyNorm (WithLp.toLp 2 v) = Real.sqrt (energyQuad A v)`. -/
@[simp, grind =] theorem energyNorm_eq_sqrt_energyQuad (A : Matrix I I ℝ) (v : I → ℝ) :
    A.energyNorm (WithLp.toLp 2 v) = Real.sqrt (energyQuad A v) := by
  rw [energyNorm_def, inner_toEuclideanLin_eq_dotProduct, RCLike.re_to_real, energyQuad_apply]

/-- For a positive-semidefinite real matrix `A`, the squared `A`-energy norm of `WithLp.toLp 2 v`
equals `energyQuad A v`. -/
theorem energyNorm_sq_eq_energyQuad {A : Matrix I I ℝ} (hA : A.PosSemidef) (v : I → ℝ) :
    (A.energyNorm (WithLp.toLp 2 v)) ^ 2 = energyQuad A v := by
  rw [energyNorm_eq_sqrt_energyQuad, Real.sq_sqrt (hA.energyQuad_nonneg v)]

/-- For a positive-semidefinite real matrix `A`, `A`-energy norm comparison on `WithLp.toLp 2`
vectors is equivalent to `energyQuad A` comparison. -/
theorem energyNorm_le_iff_energyQuad_le {A : Matrix I I ℝ} (hA : A.PosSemidef) (u v : I → ℝ) :
    A.energyNorm (WithLp.toLp 2 u) ≤ A.energyNorm (WithLp.toLp 2 v) ↔
      energyQuad A u ≤ energyQuad A v := by
  simp only [energyNorm_eq_sqrt_energyQuad, Real.sqrt_le_sqrt_iff (hA.energyQuad_nonneg v)]

end EnergyNormBridge

/-! ### 2. Ritz–Galerkin coefficients, projection, and variational optimality -/

section RitzDefs

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Canonical Ritz–Galerkin coefficient vector `(Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ b)` for symmetric
positive definite `A` and an arbitrary (possibly rank-deficient or empty) column matrix `W`. -/
noncomputable def ritzCoeff (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) : J → ℝ :=
  (Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ b)

/-- Definitional expansion of `Matrix.ritzCoeff`. -/
theorem ritzCoeff_def (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzCoeff A W b = (Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ b) := rfl

/-- The $A$-orthogonal Ritz–Galerkin projection `W *ᵥ ritzCoeff A W b` of `b` onto the column
space of `W`. -/
noncomputable def ritzProjection (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) : I → ℝ :=
  W *ᵥ ritzCoeff A W b

/-- Definitional expansion of `Matrix.ritzProjection`. -/
theorem ritzProjection_def (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzProjection A W b = W *ᵥ ritzCoeff A W b := rfl

@[simp, grind =] theorem ritzCoeff_zero_right (A : Matrix I I ℝ) (W : Matrix I J ℝ) :
    ritzCoeff A W 0 = 0 := by simp [ritzCoeff_def]

@[simp, grind =] theorem ritzProjection_zero_right (A : Matrix I I ℝ) (W : Matrix I J ℝ) :
    ritzProjection A W 0 = 0 := by simp [ritzProjection_def]

@[simp, grind =] theorem ritzCoeff_zero_cols (A : Matrix I I ℝ) (b : I → ℝ) :
    ritzCoeff A (0 : Matrix I J ℝ) b = 0 := by simp [ritzCoeff_def]

@[simp, grind =] theorem ritzProjection_zero_cols (A : Matrix I I ℝ) (b : I → ℝ) :
    ritzProjection A (0 : Matrix I J ℝ) b = 0 := by simp [ritzProjection_def]

@[simp, grind =] theorem ritzCoeff_zero_left (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzCoeff (0 : Matrix I I ℝ) W b = 0 := by simp [ritzCoeff_def]

@[simp, grind =] theorem ritzProjection_zero_left (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzProjection (0 : Matrix I I ℝ) W b = 0 := by simp [ritzProjection_def]

@[simp, grind =] theorem ritzCoeff_add (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b₁ b₂ : I → ℝ) :
    ritzCoeff A W (b₁ + b₂) = ritzCoeff A W b₁ + ritzCoeff A W b₂ := by
  simp only [ritzCoeff_def, mulVec_add]

@[simp, grind =] theorem ritzProjection_add
    (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b₁ b₂ : I → ℝ) :
    ritzProjection A W (b₁ + b₂) = ritzProjection A W b₁ + ritzProjection A W b₂ := by
  simp only [ritzProjection_def, ritzCoeff_add, mulVec_add]

@[simp, grind =] theorem ritzCoeff_smul
    (A : Matrix I I ℝ) (W : Matrix I J ℝ) (c : ℝ) (b : I → ℝ) :
    ritzCoeff A W (c • b) = c • ritzCoeff A W b := by
  simp only [ritzCoeff_def, mulVec_smul]

@[simp, grind =] theorem ritzProjection_smul
    (A : Matrix I I ℝ) (W : Matrix I J ℝ) (c : ℝ) (b : I → ℝ) :
    ritzProjection A W (c • b) = c • ritzProjection A W b := by
  simp only [ritzProjection_def, ritzCoeff_smul, mulVec_smul]

@[simp, grind =] theorem ritzCoeff_neg (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzCoeff A W (-b) = -ritzCoeff A W b := by
  simp only [ritzCoeff_def, mulVec_neg]

@[simp, grind =] theorem ritzProjection_neg (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzProjection A W (-b) = -ritzProjection A W b := by
  simp only [ritzProjection_def, ritzCoeff_neg, mulVec_neg]

/-- Subtractivity of `Matrix.ritzCoeff` in the right-hand vector. -/
theorem ritzCoeff_sub (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b₁ b₂ : I → ℝ) :
    ritzCoeff A W (b₁ - b₂) = ritzCoeff A W b₁ - ritzCoeff A W b₂ := by
  rw [sub_eq_add_neg, ritzCoeff_add, ritzCoeff_neg, ← sub_eq_add_neg]

/-- Subtractivity of `Matrix.ritzProjection` in the right-hand vector. -/
theorem ritzProjection_sub (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b₁ b₂ : I → ℝ) :
    ritzProjection A W (b₁ - b₂) = ritzProjection A W b₁ - ritzProjection A W b₂ := by
  rw [sub_eq_add_neg, ritzProjection_add, ritzProjection_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem ritzCoeff_of_isEmpty [IsEmpty J] (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzCoeff A W b = 0 := Subsingleton.elim _ _

@[simp, grind =] theorem ritzProjection_of_isEmpty [IsEmpty J]
    (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) : ritzProjection A W b = 0 := by
  rw [ritzProjection_def, ritzCoeff_of_isEmpty, mulVec_zero]

/-- `ritzProjection A W b` always lies in the column space `LinearMap.range W.mulVecLin`. -/
theorem ritzProjection_mem_range (A : Matrix I I ℝ) (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzProjection A W b ∈ LinearMap.range W.mulVecLin := ⟨ritzCoeff A W b, rfl⟩

end RitzDefs

section RitzNormalEquations

private lemma conjTranspose_mul_self_mul_pinv_mul_conjTranspose {I J R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype I] [Fintype J]
    (M : Matrix I J R) : (Mᴴ * M) * (Mᴴ * M).pinv * Mᴴ = Mᴴ := by
  let G : Matrix J J R := (Mᴴ * M).pinv
  have hG_inner : (Mᴴ * M) * G * (Mᴴ * M) = Mᴴ * M :=
    (isMoorePenroseInverse_pinv (Mᴴ * M)).isInnerInverse.mul_mul_eq_self
  let X : Matrix I J R := M * G * (Mᴴ * M) - M
  have hMX : Mᴴ * X = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Mᴴ (M * G), ← Matrix.mul_assoc Mᴴ M G, hG_inner,
      sub_self]
  have hXX : Xᴴ * X = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc (Mᴴ * M) Gᴴ Mᴴ, Matrix.sub_mul,
      Matrix.mul_assoc ((Mᴴ * M) * Gᴴ) Mᴴ X, hMX, Matrix.mul_zero, sub_self]
  have hconj := congrArg conjTranspose (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hXX))
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (Mᴴ * M) G Mᴴ] at hconj

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Unconditional Ritz–Galerkin normal equations**: for any symmetric positive definite matrix
`A : Matrix I I ℝ` and any (possibly rank-deficient or empty) column matrix `W : Matrix I J ℝ`,
`ritzCoeff A W b` solves `(Wᵀ * A * W) *ᵥ ritzCoeff A W b = Wᵀ *ᵥ b`. -/
theorem PosDef.ritzCoeff_normal_eq {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ)
    (b : I → ℝ) : (Wᵀ * A * W) *ᵥ ritzCoeff A W b = Wᵀ *ᵥ b := by
  classical
  let S : Matrix I I ℝ := CFC.sqrt A
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSu : S *ᵥ ((S * A⁻¹) *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hS_sq,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hGram : (S * W)ᴴ * (S * W) = Wᵀ * A * W := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hS_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc S S W, hS_sq, Matrix.mul_assoc]
  have hRhs : (S * W)ᴴ *ᵥ ((S * A⁻¹) *ᵥ b) = Wᵀ *ᵥ b := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hS_symm, ← mulVec_mulVec, hSu]
  rw [ritzCoeff_def, ← hGram, ← hRhs, mulVec_mulVec, mulVec_mulVec,
    conjTranspose_mul_self_mul_pinv_mul_conjTranspose (S * W)]

/-- **Galerkin residual orthogonality (matrix-vector form)**: for any symmetric positive definite
`A` and arbitrary `W`, `Wᵀ *ᵥ (b - A *ᵥ ritzProjection A W b) = 0`. -/
theorem PosDef.transpose_mulVec_sub_ritzProjection {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (b : I → ℝ) : Wᵀ *ᵥ (b - A *ᵥ ritzProjection A W b) = 0 := by
  rw [mulVec_sub, ritzProjection_def, mulVec_mulVec, mulVec_mulVec,
    hA.ritzCoeff_normal_eq W b, sub_self]

/-- **Galerkin $A$-orthogonality of the Ritz error**: for any symmetric positive definite `A`,
arbitrary `W`, error `e : I → ℝ`, and coefficient vector `y : J → ℝ`,
`(W *ᵥ y) ⬝ᵥ (A *ᵥ (e - ritzProjection A W (A *ᵥ e))) = 0`. -/
theorem PosDef.ritzProjection_orthog {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) (y : J → ℝ) :
    (W *ᵥ y) ⬝ᵥ (A *ᵥ (e - ritzProjection A W (A *ᵥ e))) = 0 := by
  rw [dotProduct_mulVec_left, mulVec_sub,
    hA.transpose_mulVec_sub_ritzProjection W (A *ᵥ e), dotProduct_zero]

/-- **Subspace $A$-orthogonality of the Ritz error**: every vector
`w ∈ LinearMap.range W.mulVecLin` is $A$-orthogonal to `e - ritzProjection A W (A *ᵥ e)`. -/
theorem PosDef.ritzProjection_orthog_mem_range {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) {w : I → ℝ} (hw : w ∈ LinearMap.range W.mulVecLin) :
    w ⬝ᵥ (A *ᵥ (e - ritzProjection A W (A *ᵥ e))) = 0 := by
  rcases hw with ⟨y, rfl⟩; exact hA.ritzProjection_orthog W e y

/-- **Idempotence of the Ritz projection operator**:
`ritzProjection A W (A *ᵥ ritzProjection A W b) = ritzProjection A W b`. -/
theorem PosDef.ritzProjection_idempotent {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (b : I → ℝ) :
    ritzProjection A W (A *ᵥ ritzProjection A W b) = ritzProjection A W b := by
  rw [ritzProjection_def, ritzProjection_def, ritzCoeff_def, mulVec_mulVec _ A W,
    mulVec_mulVec _ Wᵀ (A * W), ← Matrix.mul_assoc Wᵀ A W, hA.ritzCoeff_normal_eq W b]; rfl

/-- **Uniqueness of the Ritz projected vector**: even when `W` is rank-deficient so `y` is not
unique, every solution `y` to `(Wᵀ * A * W) *ᵥ y = Wᵀ *ᵥ b` yields
`W *ᵥ y = ritzProjection A W b`. -/
theorem PosDef.mulVec_eq_ritzProjection_of_normal_eq {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (b : I → ℝ) (y : J → ℝ) (hy : (Wᵀ * A * W) *ᵥ y = Wᵀ *ᵥ b) :
    W *ᵥ y = ritzProjection A W b := by
  have hquad : energyQuad A (W *ᵥ y - ritzProjection A W b) = 0 := by
    rw [ritzProjection_def, ← mulVec_sub, energyQuad_apply, dotProduct_mulVec_left,
      mulVec_mulVec, mulVec_mulVec, mulVec_sub, hy, hA.ritzCoeff_normal_eq W b, sub_self,
      dotProduct_zero]
  exact sub_eq_zero.mp ((hA.energyQuad_eq_zero_iff _).mp hquad)

/-- Equivalence between `W *ᵥ y = ritzProjection A W b` and the normal equations
`(Wᵀ * A * W) *ᵥ y = Wᵀ *ᵥ b` for symmetric positive definite `A`. -/
theorem PosDef.mulVec_eq_ritzProjection_iff_normal_eq {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (b : I → ℝ) (y : J → ℝ) :
    W *ᵥ y = ritzProjection A W b ↔ (Wᵀ * A * W) *ᵥ y = Wᵀ *ᵥ b := by
  refine ⟨fun h ↦ ?_, hA.mulVec_eq_ritzProjection_of_normal_eq W b y⟩
  rw [← mulVec_mulVec y (Wᵀ * A) W, ← mulVec_mulVec (W *ᵥ y) Wᵀ A, h, ritzProjection_def,
    mulVec_mulVec _ A W, mulVec_mulVec _ Wᵀ (A * W), ← Matrix.mul_assoc Wᵀ A W,
    hA.ritzCoeff_normal_eq W b]

end RitzNormalEquations

section RitzOptimality

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Pythagorean $A$-energy splitting**: for symmetric positive definite `A`, arbitrary `W`,
`e : I → ℝ`, and `y : J → ℝ`,
`energyQuad A (e - W *ᵥ y) = energyQuad A (e - p) + energyQuad A (p - W *ᵥ y)` where
`p = ritzProjection A W (A *ᵥ e)`. -/
theorem PosDef.energyQuad_sub_mulVec_eq_add {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) (y : J → ℝ) :
    energyQuad A (e - W *ᵥ y) =
      energyQuad A (e - ritzProjection A W (A *ᵥ e)) +
        energyQuad A (ritzProjection A W (A *ᵥ e) - W *ᵥ y) := by
  let p := ritzProjection A W (A *ᵥ e)
  have hsplit : e - W *ᵥ y = (e - p) + (p - W *ᵥ y) := by abel
  have horth : (e - p) ⬝ᵥ (A *ᵥ (p - W *ᵥ y)) = 0 := by
    rw [isSymm_dotProduct_mulVec_comm hA.isHermitian.isSymm]
    simpa only [p, ritzProjection_def, ← mulVec_sub] using
      hA.ritzProjection_orthog W e (ritzCoeff A W (A *ᵥ e) - y)
  rw [hsplit, energyQuad_add hA.isHermitian.isSymm, horth, mul_zero, add_zero]

/-- **Ritz–Galerkin quadratic energy optimality**: for symmetric positive definite `A` and
arbitrary `W`, `energyQuad A (e - ritzProjection A W (A *ᵥ e)) ≤ energyQuad A (e - W *ᵥ y)`. -/
theorem PosDef.energyQuad_sub_ritzProjection_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) (y : J → ℝ) :
    energyQuad A (e - ritzProjection A W (A *ᵥ e)) ≤ energyQuad A (e - W *ᵥ y) := by
  rw [hA.energyQuad_sub_mulVec_eq_add W e y]; exact le_add_of_nonneg_right (hA.energyQuad_nonneg _)

/-- **Equality characterization for Ritz–Galerkin quadratic energy minimization**:
`energyQuad A (e - ritzProjection A W (A *ᵥ e)) = energyQuad A (e - W *ᵥ y)` if and only if
`W *ᵥ y = ritzProjection A W (A *ᵥ e)`. -/
theorem PosDef.energyQuad_sub_ritzProjection_eq_iff {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) (y : J → ℝ) :
    energyQuad A (e - ritzProjection A W (A *ᵥ e)) = energyQuad A (e - W *ᵥ y) ↔
      W *ᵥ y = ritzProjection A W (A *ᵥ e) := by
  refine ⟨fun heq ↦ ?_, fun hy ↦ by rw [hy]⟩
  have hadd := hA.energyQuad_sub_mulVec_eq_add W e y; rw [← heq] at hadd
  exact (sub_eq_zero.mp ((hA.energyQuad_eq_zero_iff _).mp (by linarith))).symm

/-- **Exact `IsLeast` quadratic energy minimization** over coefficient vectors `y : J → ℝ`. -/
theorem PosDef.isLeast_energyQuad_sub_ritzProjection {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    IsLeast {r | ∃ y : J → ℝ, r = energyQuad A (e - W *ᵥ y)}
      (energyQuad A (e - ritzProjection A W (A *ᵥ e))) :=
  ⟨⟨ritzCoeff A W (A *ᵥ e), rfl⟩, fun _ ⟨y, hy⟩ ↦ hy ▸ hA.energyQuad_sub_ritzProjection_le W e y⟩

/-- **Exact `IsLeast` quadratic energy minimization** over `LinearMap.range W.mulVecLin`. -/
theorem PosDef.isLeast_energyQuad_sub_ritzProjection_range {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    IsLeast {r | ∃ w ∈ LinearMap.range W.mulVecLin, r = energyQuad A (e - w)}
      (energyQuad A (e - ritzProjection A W (A *ᵥ e))) :=
  ⟨⟨ritzProjection A W (A *ᵥ e), ritzProjection_mem_range A W (A *ᵥ e), rfl⟩,
    fun _ ⟨_, ⟨y, rfl⟩, hw⟩ ↦ hw ▸ hA.energyQuad_sub_ritzProjection_le W e y⟩

/-- **Unconditional quadratic energy non-increase**: subtracting the Ritz projection of `A *ᵥ e`
never increases `energyQuad A`. -/
theorem PosDef.energyQuad_sub_ritzProjection_le_self {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    energyQuad A (e - ritzProjection A W (A *ᵥ e)) ≤ energyQuad A e := by
  simpa only [mulVec_zero, sub_zero] using hA.energyQuad_sub_ritzProjection_le W e 0

section EnergyNormOptimality

variable [DecidableEq I]

/-- **Ritz–Galerkin $A$-energy norm optimality**: for symmetric positive definite `A` and
arbitrary `W`, `A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e))) ≤
A.energyNorm (WithLp.toLp 2 (e - W *ᵥ y))`. -/
theorem PosDef.energyNorm_sub_ritzProjection_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) (y : J → ℝ) :
    A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e))) ≤
      A.energyNorm (WithLp.toLp 2 (e - W *ᵥ y)) :=
  (energyNorm_le_iff_energyQuad_le hA.posSemidef _ _).mpr
    (hA.energyQuad_sub_ritzProjection_le W e y)

/-- **Exact `IsLeast` $A$-energy norm minimization** over coefficient vectors `y : J → ℝ`. -/
theorem PosDef.isLeast_energyNorm_sub_ritzProjection {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    IsLeast {r | ∃ y : J → ℝ, r = A.energyNorm (WithLp.toLp 2 (e - W *ᵥ y))}
      (A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e)))) :=
  ⟨⟨ritzCoeff A W (A *ᵥ e), rfl⟩, fun _ ⟨y, hy⟩ ↦ hy ▸ hA.energyNorm_sub_ritzProjection_le W e y⟩

/-- **Exact `IsLeast` $A$-energy norm minimization** over `LinearMap.range W.mulVecLin`. -/
theorem PosDef.isLeast_energyNorm_sub_ritzProjection_range {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    IsLeast {r | ∃ w ∈ LinearMap.range W.mulVecLin, r = A.energyNorm (WithLp.toLp 2 (e - w))}
      (A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e)))) :=
  ⟨⟨ritzProjection A W (A *ᵥ e), ritzProjection_mem_range A W (A *ᵥ e), rfl⟩,
    fun _ ⟨_, ⟨y, rfl⟩, hw⟩ ↦ hw ▸ hA.energyNorm_sub_ritzProjection_le W e y⟩

/-- **Unconditional $A$-energy norm non-increase**:
`A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e))) ≤ A.energyNorm (WithLp.toLp 2 e)`.
-/
theorem PosDef.energyNorm_sub_ritzProjection_le_self {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    A.energyNorm (WithLp.toLp 2 (e - ritzProjection A W (A *ᵥ e))) ≤
      A.energyNorm (WithLp.toLp 2 e) :=
  (energyNorm_le_iff_energyQuad_le hA.posSemidef _ _).mpr
    (hA.energyQuad_sub_ritzProjection_le_self W e)

end EnergyNormOptimality

/-- **Column-space invariance of Ritz projection**: if `W₁` and `W₂` span the same column
subspace `LinearMap.range W₁.mulVecLin = LinearMap.range W₂.mulVecLin`, then
`ritzProjection A W₁ b = ritzProjection A W₂ b` regardless of column rank or basis choice. -/
theorem PosDef.ritzProjection_eq_of_range_eq {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {A : Matrix I I ℝ} (hA : A.PosDef) {W₁ : Matrix I J₁ ℝ} {W₂ : Matrix I J₂ ℝ}
    (hrange : LinearMap.range W₁.mulVecLin = LinearMap.range W₂.mulVecLin) (b : I → ℝ) :
    ritzProjection A W₁ b = ritzProjection A W₂ b := by
  obtain ⟨y₁, hy₁⟩ := hrange ▸ ritzProjection_mem_range A W₂ b
  simp only [mulVecLin_apply] at hy₁
  let res : J₁ → ℝ := (W₁ᵀ * A * W₁) *ᵥ y₁ - W₁ᵀ *ᵥ b
  have hmem₂ : W₁ *ᵥ res ∈ LinearMap.range W₂.mulVecLin := hrange ▸ ⟨res, rfl⟩
  obtain ⟨y₂, hy₂⟩ := hmem₂; simp only [mulVecLin_apply] at hy₂
  have hdot : res ⬝ᵥ res = 0 := by
    calc res ⬝ᵥ res
        = res ⬝ᵥ (W₁ᵀ *ᵥ (A *ᵥ (W₁ *ᵥ y₁) - b)) := by
            simp only [res, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
      _ = (W₁ *ᵥ res) ⬝ᵥ (A *ᵥ (W₁ *ᵥ y₁) - b) := (dotProduct_mulVec_left W₁ res _).symm
      _ = (W₂ *ᵥ y₂) ⬝ᵥ (A *ᵥ ritzProjection A W₂ b - b) := by rw [hy₂, hy₁]
      _ = y₂ ⬝ᵥ (W₂ᵀ *ᵥ (A *ᵥ ritzProjection A W₂ b - b)) := dotProduct_mulVec_left W₂ y₂ _
      _ = y₂ ⬝ᵥ (-(W₂ᵀ *ᵥ (b - A *ᵥ ritzProjection A W₂ b))) := by rw [← mulVec_neg, neg_sub]
      _ = 0 := by rw [hA.transpose_mulVec_sub_ritzProjection W₂ b, neg_zero, dotProduct_zero]
  exact (hA.mulVec_eq_ritzProjection_of_normal_eq W₁ b y₁
    (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot))).symm.trans hy₁

/-- **Exact Ritz quadratic energy drop identity** (general Moore–Penrose form):
`energyQuad A (e - ritzProjection A W (A *ᵥ e)) =
  energyQuad A e - (Wᵀ *ᵥ (A *ᵥ e)) ⬝ᵥ ((Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ (A *ᵥ e)))`. -/
theorem PosDef.energyQuad_sub_ritzProjection_eq_sub {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (e : I → ℝ) :
    energyQuad A (e - ritzProjection A W (A *ᵥ e)) =
      energyQuad A e - (Wᵀ *ᵥ (A *ᵥ e)) ⬝ᵥ ((Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ (A *ᵥ e))) := by
  have hpyth := hA.energyQuad_sub_mulVec_eq_add W e 0; rw [mulVec_zero, sub_zero, sub_zero] at hpyth
  have hp : energyQuad A (ritzProjection A W (A *ᵥ e)) =
      (Wᵀ *ᵥ (A *ᵥ e)) ⬝ᵥ ((Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ (A *ᵥ e))) := by
    rw [ritzProjection_def, energyQuad_apply, dotProduct_mulVec_left, mulVec_mulVec,
      mulVec_mulVec, hA.ritzCoeff_normal_eq W (A *ᵥ e), dotProduct_comm, ritzCoeff_def]
  linarith

section InjectiveCols

variable [DecidableEq J]

/-- For full-column-rank `W` (`Function.Injective W.mulVec`), `ritzCoeff A W b` coincides with
the standard nonsingular Galerkin solve `(Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ b)`. -/
theorem PosDef.ritzCoeff_eq_inv_of_injective {A : Matrix I I ℝ} (hA : A.PosDef)
    {W : Matrix I J ℝ} (hW : Function.Injective W.mulVec) (b : I → ℝ) :
    ritzCoeff A W b = (Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ b) := by
  have hGram : (Wᵀ * A * W).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, amgCoarseMatrix_def] using
      posDef_amgCoarseMatrix hA hW
  rw [ritzCoeff_def, Matrix.IsUnit.pinv_eq_inv hGram.isUnit]

/-- For full-column-rank `W` (`Function.Injective W.mulVec`), `ritzProjection A W b` coincides
with `W *ᵥ ((Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ b))`. -/
theorem PosDef.ritzProjection_eq_inv_of_injective {A : Matrix I I ℝ} (hA : A.PosDef)
    {W : Matrix I J ℝ} (hW : Function.Injective W.mulVec) (b : I → ℝ) :
    ritzProjection A W b = W *ᵥ ((Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ b)) := by
  rw [ritzProjection_def, hA.ritzCoeff_eq_inv_of_injective hW]

/-- **Exact Ritz quadratic energy drop identity** for full-column-rank `W`:
`energyQuad A (e - ritzProjection A W (A *ᵥ e)) =
  energyQuad A e - (Wᵀ *ᵥ (A *ᵥ e)) ⬝ᵥ ((Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ (A *ᵥ e)))`. -/
theorem PosDef.energyQuad_sub_ritzProjection_eq_sub_of_injective {A : Matrix I I ℝ}
    (hA : A.PosDef) {W : Matrix I J ℝ} (hW : Function.Injective W.mulVec) (e : I → ℝ) :
    energyQuad A (e - ritzProjection A W (A *ᵥ e)) =
      energyQuad A e - (Wᵀ *ᵥ (A *ᵥ e)) ⬝ᵥ ((Wᵀ * A * W)⁻¹ *ᵥ (Wᵀ *ᵥ (A *ᵥ e))) := by
  rw [hA.energyQuad_sub_ritzProjection_eq_sub, ← ritzCoeff_def,
    hA.ritzCoeff_eq_inv_of_injective hW]

end InjectiveCols

end RitzOptimality

/-! ### 3. Deflated two-stage Ritz safeguard, ridge-regularized Gram safeguard, and step test -/

section DeflationAndRegularization

/-- **Deflated two-stage Ritz–Galerkin $A$-energy norm chain**: for symmetric positive definite
`A`, `e := A⁻¹ *ᵥ r`, `x₀ := ritzProjection A Z r`, and
`c := x₀ + ritzProjection A W (r - A *ᵥ x₀)`, establishes the full `IsLeast` energy-norm
minimization and monotone decay chain across both deflation (`Z`) and subspace (`W`) stages. -/
theorem PosDef.deflated_ritzProjection_energyNorm_chain {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    {A : Matrix I I ℝ} (hA : A.PosDef) (Z : Matrix I K ℝ) (W : Matrix I J ℝ) (r : I → ℝ) :
    let e := A⁻¹ *ᵥ r
    let x₀ := ritzProjection A Z r
    let c := x₀ + ritzProjection A W (r - A *ᵥ x₀)
    IsLeast {v | ∃ y : J → ℝ, v = A.energyNorm (WithLp.toLp 2 (e - x₀ - W *ᵥ y))}
      (A.energyNorm (WithLp.toLp 2 (e - c))) ∧
    A.energyNorm (WithLp.toLp 2 (e - c)) ≤ A.energyNorm (WithLp.toLp 2 (e - x₀)) ∧
    IsLeast {v | ∃ w ∈ LinearMap.range Z.mulVecLin, v = A.energyNorm (WithLp.toLp 2 (e - w))}
      (A.energyNorm (WithLp.toLp 2 (e - x₀))) ∧
    A.energyNorm (WithLp.toLp 2 (e - x₀)) ≤ A.energyNorm (WithLp.toLp 2 e) := by
  intro e x₀ c
  have hAe : A *ᵥ e = r := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hx₀ : x₀ = ritzProjection A Z (A *ᵥ e) := by rw [hAe]
  have hec : e - c = (e - x₀) - ritzProjection A W (A *ᵥ (e - x₀)) := by
    dsimp only [c]; rw [mulVec_sub, hAe]; abel
  exact ⟨by rw [hec]; exact hA.isLeast_energyNorm_sub_ritzProjection W (e - x₀),
    by rw [hec]; exact hA.energyNorm_sub_ritzProjection_le_self W (e - x₀),
    by rw [hx₀]; exact hA.isLeast_energyNorm_sub_ritzProjection_range Z e,
    by rw [hx₀]; exact hA.energyNorm_sub_ritzProjection_le_self Z e⟩

/-- **Exact energy identity for ridge-regularized normal equations**: if `A` is symmetric positive
definite and `(Wᵀ * A * W + R) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e)`, then
`energyQuad A (e - W *ᵥ y) - energyQuad A e =
  -(y ⬝ᵥ ((Wᵀ * A * W) *ᵥ y)) - 2 * (y ⬝ᵥ (R *ᵥ y))`. -/
theorem PosDef.energyQuad_sub_eq_of_ridge_normal_eq {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ) (R : Matrix J J ℝ)
    (e : I → ℝ) (y : J → ℝ) (hy : (Wᵀ * A * W + R) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e)) :
    energyQuad A (e - W *ᵥ y) - energyQuad A e =
      -(y ⬝ᵥ ((Wᵀ * A * W) *ᵥ y)) - 2 * (y ⬝ᵥ (R *ᵥ y)) := by
  rw [energyQuad_sub hA.isHermitian.isSymm e (W *ᵥ y),
    isSymm_dotProduct_mulVec_comm hA.isHermitian.isSymm e (W *ᵥ y),
    dotProduct_mulVec_left W y, ← hy, add_mulVec, dotProduct_add]
  simp only [energyQuad_apply, dotProduct_mulVec_left, mulVec_mulVec, Matrix.mul_assoc]; ring

/-- **Energy non-increase safeguard for positive-semidefinite ridge regularization**: if `A` is
symmetric positive definite, `R` is positive semidefinite, and
`(Wᵀ * A * W + R) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e)`, then `energyQuad A (e - W *ᵥ y) ≤ energyQuad A e`. -/
theorem PosDef.energyQuad_sub_le_of_ridge_normal_eq {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ) {R : Matrix J J ℝ}
    (hR : R.PosSemidef) (e : I → ℝ) (y : J → ℝ)
    (hy : (Wᵀ * A * W + R) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e)) :
    energyQuad A (e - W *ᵥ y) ≤ energyQuad A e := by
  have hid := hA.energyQuad_sub_eq_of_ridge_normal_eq W R e y hy
  have h1 : 0 ≤ y ⬝ᵥ ((Wᵀ * A * W) *ᵥ y) := by
    simpa only [energyQuad_apply, dotProduct_mulVec_left, mulVec_mulVec, Matrix.mul_assoc]
      using hA.energyQuad_nonneg (W *ᵥ y)
  have h2 : 0 ≤ y ⬝ᵥ (R *ᵥ y) := hR.energyQuad_nonneg y; linarith

/-- **Symmetric energy-acceptance criterion**: for any symmetric matrix `A` over an ordered
commutative ring,
`energyQuad A (e - d) ≤ energyQuad A e ↔ 0 ≤ 2 * (d ⬝ᵥ (A *ᵥ e)) - energyQuad A d`. -/
theorem IsSymm.energyQuad_sub_le_iff_two_mul_dotProduct {I R : Type*} [Fintype I]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] {A : Matrix I I R} (hA : A.IsSymm)
    (e d : I → R) :
    energyQuad A (e - d) ≤ energyQuad A e ↔ 0 ≤ 2 * (d ⬝ᵥ (A *ᵥ e)) - energyQuad A d := by
  have hquad : energyQuad A (e - d) =
      energyQuad A e - (2 * (d ⬝ᵥ (A *ᵥ e)) - energyQuad A d) := by
    rw [energyQuad_sub hA e d, isSymm_dotProduct_mulVec_comm hA e d]; ring
  rw [hquad, sub_le_iff_le_add, le_add_iff_nonneg_right]

section EnergyAcceptedStep

variable {I : Type*} [Fintype I]

/-- Optimal nonnegative step safeguard along a search direction `d` for right-hand side
`b = A *ᵥ e`: returns `(max (d ⬝ᵥ b) 0 / energyQuad A d) • d` when `0 < energyQuad A d`, and
`0` otherwise. -/
noncomputable def energyAcceptedStep (A : Matrix I I ℝ) (b d : I → ℝ) : I → ℝ :=
  if 0 < energyQuad A d then (max (d ⬝ᵥ b) 0 / energyQuad A d) • d else 0

/-- Definitional expansion of `Matrix.energyAcceptedStep`. -/
theorem energyAcceptedStep_def (A : Matrix I I ℝ) (b d : I → ℝ) :
    energyAcceptedStep A b d =
      if 0 < energyQuad A d then (max (d ⬝ᵥ b) 0 / energyQuad A d) • d else 0 := rfl

@[simp, grind =] theorem energyAcceptedStep_zero_right (A : Matrix I I ℝ) (b : I → ℝ) :
    energyAcceptedStep A b 0 = 0 := by simp [energyAcceptedStep_def]

@[simp, grind =] theorem energyAcceptedStep_zero_left (b d : I → ℝ) :
    energyAcceptedStep (0 : Matrix I I ℝ) b d = 0 := by simp [energyAcceptedStep_def]

@[simp, grind =] theorem energyAcceptedStep_zero_mid (A : Matrix I I ℝ) (d : I → ℝ) :
    energyAcceptedStep A 0 d = 0 := by simp [energyAcceptedStep_def]

/-- When `energyQuad A d ≤ 0`, `energyAcceptedStep A b d` vanishes. -/
theorem energyAcceptedStep_of_nonpos {A : Matrix I I ℝ} (b : I → ℝ) {d : I → ℝ}
    (hd : energyQuad A d ≤ 0) : energyAcceptedStep A b d = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hd (not_le.mpr h)

/-- When `0 < energyQuad A d`, `energyAcceptedStep A b d` equals
`(max (d ⬝ᵥ b) 0 / energyQuad A d) • d`. -/
theorem energyAcceptedStep_of_pos {A : Matrix I I ℝ} (b : I → ℝ) {d : I → ℝ}
    (hd : 0 < energyQuad A d) :
    energyAcceptedStep A b d = (max (d ⬝ᵥ b) 0 / energyQuad A d) • d :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- For symmetric positive definite `A` and nonzero direction `d ≠ 0`, `energyAcceptedStep A b d`
equals `(max (d ⬝ᵥ b) 0 / energyQuad A d) • d`. -/
theorem PosDef.energyAcceptedStep_eq_of_ne_zero {A : Matrix I I ℝ} (hA : A.PosDef) (b : I → ℝ)
    {d : I → ℝ} (hd : d ≠ 0) :
    energyAcceptedStep A b d = (max (d ⬝ᵥ b) 0 / energyQuad A d) • d :=
  energyAcceptedStep_of_pos b (hA.energyQuad_pos hd)

private lemma IsSymm.energyQuad_sub_smul {A : Matrix I I ℝ} (hA : A.IsSymm)
    (e d : I → ℝ) (t : ℝ) : energyQuad A (e - t • d) =
      energyQuad A e - 2 * t * (d ⬝ᵥ (A *ᵥ e)) + t ^ 2 * energyQuad A d := by
  rw [energyQuad_sub hA e (t • d), isSymm_dotProduct_mulVec_comm hA e (t • d), smul_dotProduct,
    smul_eq_mul, energyQuad_smul]; ring

/-- **Optimal nonnegative step-size minimization**: for symmetric positive definite `A`,
`energyAcceptedStep A (A *ᵥ e) d` minimizes `energyQuad A (e - α • d)` over all `α ≥ 0`. -/
theorem PosDef.energyQuad_sub_energyAcceptedStep_le_smul {A : Matrix I I ℝ} (hA : A.PosDef)
    (e d : I → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d) ≤ energyQuad A (e - α • d) := by
  by_cases hd : d = 0
  · subst hd; simp
  have hq : 0 < energyQuad A d := hA.energyQuad_pos hd
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  rw [hA.energyAcceptedStep_eq_of_ne_zero (A *ᵥ e) hd,
    hsymm.energyQuad_sub_smul, hsymm.energyQuad_sub_smul]
  set g := d ⬝ᵥ (A *ᵥ e); set q := energyQuad A d
  rcases le_total 0 g with hg | hg
  · rw [max_eq_left hg]; set α₀ := g / q
    have hα₀ : α₀ * q = g := div_mul_cancel₀ g hq.ne'
    have hdiff : (energyQuad A e - 2 * α * g + α ^ 2 * q) -
        (energyQuad A e - 2 * α₀ * g + α₀ ^ 2 * q) = q * (α - α₀) ^ 2 := by rw [← hα₀]; ring
    nlinarith [sq_nonneg (α - α₀)]
  · rw [max_eq_right hg, zero_div]; nlinarith [sq_nonneg α]

/-- **Energy non-increase of `energyAcceptedStep`**: for symmetric positive definite `A`,
`energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d) ≤ energyQuad A e`. -/
theorem PosDef.energyQuad_sub_energyAcceptedStep_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (e d : I → ℝ) : energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d) ≤ energyQuad A e := by
  simpa only [zero_smul, sub_zero] using hA.energyQuad_sub_energyAcceptedStep_le_smul e d le_rfl

/-- **Exact `IsLeast` characterization of `energyAcceptedStep`** over `α ≥ 0`. -/
theorem PosDef.isLeast_energyQuad_sub_energyAcceptedStep {A : Matrix I I ℝ} (hA : A.PosDef)
    (e d : I → ℝ) :
    IsLeast {r | ∃ α : ℝ, 0 ≤ α ∧ r = energyQuad A (e - α • d)}
      (energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d)) := by
  by_cases hd : d = 0
  · exact ⟨⟨0, le_rfl, by simp [hd]⟩, fun _ ⟨_, _, hα⟩ ↦ by simp [hd, hα]⟩
  refine ⟨⟨max (d ⬝ᵥ (A *ᵥ e)) 0 / energyQuad A d,
    div_nonneg (le_max_right _ _) (hA.energyQuad_pos hd).le,
    by rw [hA.energyAcceptedStep_eq_of_ne_zero (A *ᵥ e) hd]⟩,
    fun _ ⟨α, hα, h⟩ ↦ h ▸ hA.energyQuad_sub_energyAcceptedStep_le_smul e d hα⟩

end EnergyAcceptedStep

end DeflationAndRegularization

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses

private def witnessMatA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]

private def witnessMatW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def witnessMatW₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma witnessMatA_posDef : witnessMatA.PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma finTwo_mulVec_A (v : Fin 2 → ℝ) : witnessMatA *ᵥ v = ![4 * v 0, v 1] := by
  ext i; fin_cases i <;> simp [witnessMatA, mulVec_diagonal]

private lemma finTwo_mulVec_W (y : Fin 2 → ℝ) : witnessMatW *ᵥ y = ![y 0 + y 1, 0] := by
  ext i; fin_cases i <;> simp [witnessMatW, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]

private lemma finTwo_transpose_mulVec_W (v : Fin 2 → ℝ) : witnessMatWᵀ *ᵥ v = ![v 0, v 0] := by
  ext i; fin_cases i <;> simp [witnessMatW, mulVec, dotProduct, Matrix.of_apply]

private lemma finTwo_gram_mulVec (y : Fin 2 → ℝ) :
    (witnessMatWᵀ * witnessMatA * witnessMatW) *ᵥ y = ![4 * (y 0 + y 1), 4 * (y 0 + y 1)] := by
  rw [← mulVec_mulVec y (witnessMatWᵀ * witnessMatA) witnessMatW,
    ← mulVec_mulVec (witnessMatW *ᵥ y) witnessMatWᵀ witnessMatA, finTwo_mulVec_W,
    finTwo_mulVec_A, finTwo_transpose_mulVec_W]; simp [mul_add]

private lemma energyQuad_witnessMatA (v : Fin 2 → ℝ) :
    energyQuad witnessMatA v = 4 * v 0 ^ 2 + v 1 ^ 2 := by
  rw [energyQuad_apply, finTwo_mulVec_A]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma witness_range_eq :
    LinearMap.range witnessMatW.mulVecLin = LinearMap.range witnessMatW₁.mulVecLin := by
  have hW₁ : ∀ z : Fin 1 → ℝ, witnessMatW₁ *ᵥ z = ![z 0, 0] := fun z ↦ by
    ext i; fin_cases i <;> simp [witnessMatW₁, mulVec, dotProduct, Matrix.of_apply]
  ext x; simp only [LinearMap.mem_range, mulVecLin_apply, finTwo_mulVec_W, hW₁]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y 0 + y 1, hy⟩, fun ⟨z, hz⟩ ↦ ⟨![z 0, 0], by simpa using hz⟩⟩

/-- **Concrete `Fin 2` non-vacuity and span-invariance witness for rank-deficient Ritz projection**:
for `A = diag(4, 1)`, rank-deficient `W` with duplicate columns `(1, 0)ᵀ`, and single-column `W₁`
spanning the same subspace, exhibits strict energy drop (`1 < 5`), column-span invariance, and
strict suboptimality (`1 < 85 / 81 < 5`) of `(Wᵀ * A * W + 1) *ᵥ y_ridge = Wᵀ *ᵥ (A *ᵥ e)`. -/
theorem exists_ritzProjection_rankDeficient_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (W₁ : Matrix (Fin 2) (Fin 1) ℝ) (e y_ridge : Fin 2 → ℝ),
      A.PosDef ∧ A ≠ 1 ∧ W.col 0 = W.col 1 ∧ ¬ Function.Injective W.mulVec ∧
      LinearMap.range W.mulVecLin = LinearMap.range W₁.mulVecLin ∧
      ritzProjection A W (A *ᵥ e) = ritzProjection A W₁ (A *ᵥ e) ∧
      energyQuad A (e - ritzProjection A W (A *ᵥ e)) < energyQuad A e ∧
      (Wᵀ * A * W + 1) *ᵥ y_ridge = Wᵀ *ᵥ (A *ᵥ e) ∧
      energyQuad A (e - ritzProjection A W (A *ᵥ e)) < energyQuad A (e - W *ᵥ y_ridge) ∧
      energyQuad A (e - W *ᵥ y_ridge) < energyQuad A e := by
  let e : Fin 2 → ℝ := ![1, 1]; let y_exact : Fin 2 → ℝ := ![1, 0]
  let y_ridge : Fin 2 → ℝ := ![4 / 9, 4 / 9]
  have hA_ne : witnessMatA ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [witnessMatA] at h00
  have hnot_inj : ¬ Function.Injective witnessMatW.mulVec := fun hinj ↦ by
    have h0 : witnessMatW *ᵥ ![1, -1] = witnessMatW *ᵥ 0 := by simp [finTwo_mulVec_W]
    have h1 := congr_fun (hinj h0) 0; simp at h1
  have hnorm_exact : (witnessMatWᵀ * witnessMatA * witnessMatW) *ᵥ y_exact =
      witnessMatWᵀ *ᵥ (witnessMatA *ᵥ e) := by
    rw [finTwo_gram_mulVec, finTwo_mulVec_A, finTwo_transpose_mulVec_W]; norm_num [e, y_exact]
  have hproj_eq : ritzProjection witnessMatA witnessMatW (witnessMatA *ᵥ e) =
      witnessMatW *ᵥ y_exact := (witnessMatA_posDef.mulVec_eq_ritzProjection_of_normal_eq
    witnessMatW (witnessMatA *ᵥ e) y_exact hnorm_exact).symm
  have hridge_eq : (witnessMatWᵀ * witnessMatA * witnessMatW + 1) *ᵥ y_ridge =
      witnessMatWᵀ *ᵥ (witnessMatA *ᵥ e) := by
    rw [add_mulVec, one_mulVec, finTwo_gram_mulVec, finTwo_mulVec_A, finTwo_transpose_mulVec_W]
    ext i; fin_cases i <;> norm_num [e, y_ridge]
  have hq_e : energyQuad witnessMatA e = 5 := by rw [energyQuad_witnessMatA]; norm_num [e]
  have hq_ritz : energyQuad witnessMatA
      (e - ritzProjection witnessMatA witnessMatW (witnessMatA *ᵥ e)) = 1 := by
    rw [hproj_eq, finTwo_mulVec_W, energyQuad_witnessMatA]; norm_num [e, y_exact]
  have hq_ridge : energyQuad witnessMatA (e - witnessMatW *ᵥ y_ridge) = 85 / 81 := by
    rw [finTwo_mulVec_W, energyQuad_witnessMatA]; norm_num [e, y_ridge]
  exact ⟨witnessMatA, witnessMatW, witnessMatW₁, e, y_ridge, witnessMatA_posDef, hA_ne, rfl,
    hnot_inj, witness_range_eq, witnessMatA_posDef.ritzProjection_eq_of_range_eq
      witness_range_eq _, by linarith, hridge_eq, by linarith, by linarith⟩

/-- **Universal negative witness for `R = 1` ridge regularization on `Fin 2`**: for
`A = diag(4, 1)`, rank-deficient `W` with duplicate columns `(1, 0)ᵀ`, and `e = (1, 1)ᵀ`, every
solution `y` to `(Wᵀ * A * W + 1) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e)` satisfies
`W *ᵥ y ≠ ritzProjection A W (A *ᵥ e)` and fails to attain the exact Ritz minimum. -/
theorem exists_ridge_not_attaining_ritz_min_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ),
      A.PosDef ∧ ¬ Function.Injective W.mulVec ∧
      ∀ y : Fin 2 → ℝ, (Wᵀ * A * W + 1) *ᵥ y = Wᵀ *ᵥ (A *ᵥ e) →
        W *ᵥ y ≠ ritzProjection A W (A *ᵥ e) ∧
        energyQuad A (e - ritzProjection A W (A *ᵥ e)) < energyQuad A (e - W *ᵥ y) := by
  obtain ⟨A, W, _, e, y_ridge, hA, _, _, hnot_inj, _, _, _, hridge_eq, hlt_ridge, _⟩ :=
    exists_ritzProjection_rankDeficient_fin_two
  refine ⟨A, W, e, hA, hnot_inj, fun y hy ↦ ?_⟩
  have hposdef : (Wᵀ * A * W + 1).PosDef := PosDef.posSemidef_add
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.conjTranspose_mul_mul_same W) PosDef.one
  have hy_eq : y = y_ridge := sub_eq_zero.mp ((hposdef.energyQuad_eq_zero_iff _).mp
    (by rw [energyQuad_apply, mulVec_sub, hy, hridge_eq, sub_self, dotProduct_zero]))
  subst hy_eq; exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hlt_ridge), hlt_ridge⟩

/-- **Concrete `Fin 2` directional energy-acceptance witness**: for `A = diag(4, 1)` and
`e = (1, 1)ᵀ`, `d₁ = (1, 0)ᵀ` achieves strict energy reduction (`1 < 5`), whereas for
`d₂ = (-1, 0)ᵀ`, `energyAcceptedStep A (A *ᵥ e) d₂ = 0` preserves energy `5` while every `α > 0`
strictly increases energy. -/
theorem exists_energyAcceptedStep_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (e d₁ d₂ : Fin 2 → ℝ),
      A.PosDef ∧
      energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d₁) < energyQuad A e ∧
      energyAcceptedStep A (A *ᵥ e) d₂ = 0 ∧
      energyQuad A (e - energyAcceptedStep A (A *ᵥ e) d₂) = energyQuad A e ∧
      ∀ α : ℝ, 0 < α → energyQuad A e < energyQuad A (e - α • d₂) := by
  let e : Fin 2 → ℝ := ![1, 1]; let d₁ : Fin 2 → ℝ := ![1, 0]; let d₂ : Fin 2 → ℝ := ![-1, 0]
  have hq_e : energyQuad witnessMatA e = 5 := by rw [energyQuad_witnessMatA]; norm_num [e]
  have hq₁ : energyQuad witnessMatA d₁ = 4 := by rw [energyQuad_witnessMatA]; norm_num [d₁]
  have hq₂ : energyQuad witnessMatA d₂ = 4 := by rw [energyQuad_witnessMatA]; norm_num [d₂]
  have hd₁ : d₁ ⬝ᵥ (witnessMatA *ᵥ e) = 4 := by
    rw [finTwo_mulVec_A]; simp [dotProduct, Fin.sum_univ_two, e, d₁]
  have hd₂ : d₂ ⬝ᵥ (witnessMatA *ᵥ e) = -4 := by
    rw [finTwo_mulVec_A]; simp [dotProduct, Fin.sum_univ_two, e, d₂]
  have hstep₁ : energyAcceptedStep witnessMatA (witnessMatA *ᵥ e) d₁ = d₁ := by
    rw [energyAcceptedStep_of_pos _ (by linarith), hd₁, hq₁]; norm_num
  have hsub₁ : energyQuad witnessMatA (e - energyAcceptedStep witnessMatA (witnessMatA *ᵥ e) d₁) =
      1 := by rw [hstep₁, energyQuad_witnessMatA]; norm_num [e, d₁]
  have hstep₂ : energyAcceptedStep witnessMatA (witnessMatA *ᵥ e) d₂ = 0 := by
    rw [energyAcceptedStep_of_pos _ (by linarith), hd₂]; norm_num
  refine ⟨witnessMatA, e, d₁, d₂, witnessMatA_posDef, by linarith, hstep₂, by simp [hstep₂],
    fun α hα ↦ by rw [witnessMatA_posDef.isHermitian.isSymm.energyQuad_sub_smul e d₂ α,
      hq_e, hd₂, hq₂]; nlinarith [sq_nonneg α]⟩

end FinTwoWitnesses

end Matrix
