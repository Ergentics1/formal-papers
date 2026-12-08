module

public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Normal Constant-Row-Sum Matrices and Adiga–Rakshith Block Spectra

This module develops the algebraic and spectral theory of constant-row-sum matrices, rectangular
all-ones matrices, and `2 × 2` block matrices whose off-diagonal blocks are scalar multiples of
all-ones matrices (C. Adiga and B. R. Rakshith, *Opuscula Math.* 38 (2018), 5–13):

1. **Constant-row-sum and all-ones rectangular matrices**: `Matrix.HasConstRowSum M r` asserts that
   every row of `M : Matrix ι κ R` sums to `r`, and `Matrix.allOnes ι κ R` is the rectangular
   matrix with every entry equal to `1`, equipped with closure under linear operations, additive
   maps, column equivalences, matrix products, and left identity Kronecker lifts `(1 ⊗ₖ M)`.
2. **Adjoint eigenvectors, constant column sums, and orthogonal splitting for normal matrices**:
   over any `RCLike` scalar field `𝕜`, any normal matrix `M : Matrix ι ι 𝕜` (`[IsStarNormal M]`)
   satisfies `‖toEuclideanLin (M - c • 1)ᴴ v‖ = ‖toEuclideanLin (M - c • 1) v‖` and
   `M *ᵥ v = c • v ↔ Mᴴ *ᵥ v = star c • v`; when `M` has constant row sum `r`, it also has constant
   column sum `r` (`M * allOnes ι κ R = r • allOnes ι κ R` and
   `allOnes κ ι 𝕜 * M = r • allOnes κ ι 𝕜`), and the `(card ι - 1)`-dimensional zero-sum hyperplane
   `Matrix.onesOrthogonal 𝕜 ι` is invariant under both `toEuclideanLin M` and `toEuclideanLin Mᴴ`
   with star-normal restriction.
3. **Adiga–Rakshith block characteristic polynomial and root multiset**: for normal complex
   matrices `M₁ : Matrix ι₁ ι₁ ℂ` and `M₂ : Matrix ι₂ ι₂ ℂ` on nonempty finite index types with
   constant row sums `r₁, r₂` and `Mᵢ.charpoly = (X - C rᵢ) * qᵢ`, the characteristic polynomial of
   `fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂` equals
   `((X - C r₁) * (X - C r₂) - C (a * b * card ι₁ * card ι₂)) * q₁ * q₂`, together with its
   root-multiset decomposition and real symmetric (`Matrix.IsSymm`) specializations.
4. **Concrete block-join and non-normal separation witnesses**: the `1 × 1` baseline on `Fin 1`,
   the `4 × 4` real symmetric block join with `charpoly = (X + 1) ^ 2 * (X - 3) ^ 2` and
   `kyFanTraceNorm = 8`, the explicit real non-normal `Fin 2` separation matrix
   `[[2, -1], [0, 1]]`, and the `K_{2,2}` and `(I₂, J₂)` specializations.

## Main declarations

* `Matrix.HasConstRowSum`, `Matrix.hasConstRowSum_def`, `Matrix.hasConstRowSum_iff`,
  `Matrix.hasConstRowSum_iff_mulVec_one`, `Matrix.HasConstRowSum.mulVec_one`,
  `Matrix.hasConstRowSum_zero`, `Matrix.hasConstRowSum_diagonal_const`,
  `Matrix.hasConstRowSum_one`, `Matrix.HasConstRowSum.smul`, `Matrix.HasConstRowSum.add`,
  `Matrix.HasConstRowSum.sub`, `Matrix.HasConstRowSum.neg`, `Matrix.HasConstRowSum.map`,
  `Matrix.HasConstRowSum.submatrix_equiv`, `Matrix.HasConstRowSum.mul`,
  `Matrix.HasConstRowSum.kronecker`, `Matrix.HasConstRowSum.kronecker_one_left`
* `Matrix.allOnes`, `Matrix.allOnes_def`, `Matrix.allOnes_apply`, `Matrix.allOnes_eq_vecMulVec`,
  `Matrix.transpose_allOnes`, `Matrix.conjTranspose_allOnes`, `Matrix.map_allOnes`,
  `Matrix.isSymm_allOnes`, `Matrix.hasConstRowSum_allOnes`
* `Matrix.IsStarNormal.norm_toEuclideanLin_sub_smul_conjTranspose`,
  `Matrix.IsStarNormal.mulVec_eq_smul_iff_conjTranspose_mulVec_eq_star_smul`,
  `Matrix.IsStarNormal.conjTranspose_mulVec_one_of_hasConstRowSum`,
  `Matrix.IsStarNormal.hasConstRowSum_conjTranspose`,
  `Matrix.IsStarNormal.hasConstColSum_of_hasConstRowSum`,
  `Matrix.HasConstRowSum.mul_allOnes`,
  `Matrix.IsStarNormal.allOnes_mul_of_hasConstRowSum`,
  `Matrix.onesOrthogonal`, `Matrix.onesOrthogonal_def`, `Matrix.mem_onesOrthogonal_iff`,
  `Matrix.finrank_onesOrthogonal`,
  `Matrix.IsStarNormal.mapsTo_onesOrthogonal_of_hasConstRowSum`,
  `Matrix.IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum`,
  `Matrix.IsStarNormal.toEuclideanLin_conjTranspose_mem_onesOrthogonal_of_hasConstRowSum`,
  `Matrix.IsStarNormal.isStarNormal_restrict_onesOrthogonal_of_hasConstRowSum`
* `Matrix.HasConstRowSum.eval_charpoly_eq_zero`, `Matrix.HasConstRowSum.X_sub_C_dvd_charpoly`,
  `Matrix.HasConstRowSum.exists_charpoly_eq_X_sub_mul`,
  `Matrix.IsStarNormal.charpoly_fromBlocks_smul_allOnes`,
  `Matrix.IsStarNormal.roots_charpoly_fromBlocks_smul_allOnes`,
  `Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes`,
  `Matrix.IsSymm.roots_charpoly_fromBlocks_smul_allOnes_of_discrim_nonneg`,
  `Matrix.IsSymm.roots_charpoly_fromBlocks_allOnes`
* `Matrix.charpoly_fromBlocks_fin_one`,
  `Matrix.witnessBlockJoinSymm`, `Matrix.witnessBlockJoinSymm_charpoly_and_traceNorm`,
  `Matrix.witnessNonNormalConstRowSum`, `Matrix.witnessNonNormalConstRowSum_spec`,
  `Matrix.charpoly_fromBlocks_zero_allOnes_fin_two`,
  `Matrix.roots_charpoly_fromBlocks_zero_allOnes_fin_two`,
  `Matrix.charpoly_fromBlocks_one_allOnes_fin_two`,
  `Matrix.exists_hasConstRowSum_not_constColSum_fin_two`
-/

@[expose] public section

namespace Matrix

open scoped Kronecker Polynomial InnerProductSpace

/-! ### 1. Constant-row-sum matrices and all-ones rectangular matrices -/

section ConstRowSumAndAllOnes

/-- A rectangular matrix `M : Matrix ι κ R` has constant row sum `r` if the entries of every row
`i : ι` sum to `r`. -/
def HasConstRowSum {ι κ R : Type*} [Fintype κ] [AddCommMonoid R] (M : Matrix ι κ R) (r : R) :
    Prop :=
  ∀ i : ι, ∑ j : κ, M i j = r

/-- Definitional unfolding of `Matrix.HasConstRowSum`. -/
theorem hasConstRowSum_def {ι κ R : Type*} [Fintype κ] [AddCommMonoid R]
    (M : Matrix ι κ R) (r : R) :
    M.HasConstRowSum r = ∀ i : ι, ∑ j : κ, M i j = r :=
  rfl

/-- Logical characterization of `Matrix.HasConstRowSum`. -/
@[grind =]
theorem hasConstRowSum_iff {ι κ R : Type*} [Fintype κ] [AddCommMonoid R]
    {M : Matrix ι κ R} {r : R} :
    M.HasConstRowSum r ↔ ∀ i : ι, ∑ j : κ, M i j = r :=
  Iff.rfl

/-- Over a semiring, `M` has constant row sum `r` if and only if the all-ones vector is an
eigenvector-like right input satisfying `M *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)`. -/
theorem hasConstRowSum_iff_mulVec_one {ι κ R : Type*} [Fintype κ] [Semiring R]
    {M : Matrix ι κ R} {r : R} :
    M.HasConstRowSum r ↔ M *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1) := by
  simp [hasConstRowSum_iff, funext_iff, mulVec, dotProduct]

/-- Action of a constant-row-sum matrix on the constant-one vector. -/
theorem HasConstRowSum.mulVec_one {ι κ R : Type*} [Fintype κ] [Semiring R]
    {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) :
    M *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1) :=
  hasConstRowSum_iff_mulVec_one.mp hM

/-- The zero matrix has constant row sum `0`. -/
@[simp]
theorem hasConstRowSum_zero {ι κ R : Type*} [Fintype κ] [AddCommMonoid R] :
    (0 : Matrix ι κ R).HasConstRowSum 0 := fun _ ↦ by
  simp

/-- A constant diagonal matrix `diagonal (fun _ ↦ r)` has constant row sum `r`. -/
theorem hasConstRowSum_diagonal_const {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (r : R) :
    (diagonal fun _ : ι ↦ r).HasConstRowSum r := fun i ↦ by
  simp [diagonal_apply]

/-- The identity matrix has constant row sum `1`. -/
@[simp]
theorem hasConstRowSum_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] :
    (1 : Matrix ι ι R).HasConstRowSum 1 := by
  simpa [← diagonal_one] using hasConstRowSum_diagonal_const (ι := ι) (1 : R)

/-- Scalar multiplication scales the constant row sum by the scalar factor. -/
theorem HasConstRowSum.smul {ι κ S R : Type*} [Fintype κ] [AddCommMonoid R] [DistribSMul S R]
    {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) (c : S) :
    (c • M).HasConstRowSum (c • r) := fun i ↦ by
  change ∑ j : κ, c • M i j = c • r
  rw [← Finset.smul_sum, hM i]

/-- Addition of matrices adds their constant row sums. -/
theorem HasConstRowSum.add {ι κ R : Type*} [Fintype κ] [AddCommMonoid R]
    {M₁ M₂ : Matrix ι κ R} {r₁ r₂ : R}
    (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) :
    (M₁ + M₂).HasConstRowSum (r₁ + r₂) := fun i ↦ by
  simp [Finset.sum_add_distrib, h₁ i, h₂ i]

/-- Subtraction of matrices subtracts their constant row sums. -/
theorem HasConstRowSum.sub {ι κ R : Type*} [Fintype κ] [AddCommGroup R]
    {M₁ M₂ : Matrix ι κ R} {r₁ r₂ : R}
    (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) :
    (M₁ - M₂).HasConstRowSum (r₁ - r₂) := fun i ↦ by
  simp [Finset.sum_sub_distrib, h₁ i, h₂ i]

/-- Negation of a matrix negates its constant row sum. -/
theorem HasConstRowSum.neg {ι κ R : Type*} [Fintype κ] [AddCommGroup R]
    {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) :
    (-M).HasConstRowSum (-r) := fun i ↦ by
  simp [Finset.sum_neg_distrib, hM i]

/-- Applying an additive monoid homomorphism entrywise maps the constant row sum. -/
theorem HasConstRowSum.map {ι κ R S F : Type*} [Fintype κ] [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S]
    {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) (f : F) :
    (M.map f).HasConstRowSum (f r) := fun i ↦ by
  simpa [map_sum] using congrArg f (hM i)

/-- Reindexing rows arbitrarily and columns along an equivalence preserves `HasConstRowSum`. -/
theorem HasConstRowSum.submatrix_equiv {ι ι' κ κ' R : Type*} [Fintype κ] [Fintype κ']
    [AddCommMonoid R] {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r)
    (f : ι' → ι) (e : κ' ≃ κ) :
    (M.submatrix f e).HasConstRowSum r := fun i ↦ by
  simpa [submatrix_apply] using (e.sum_comp fun j ↦ M (f i) j).trans (hM (f i))

/-- Product of two constant-row-sum matrices has constant row sum equal to the product of their row
sums. -/
theorem HasConstRowSum.mul {ι κ μ R : Type*} [Fintype κ] [Fintype μ] [Semiring R]
    {M₁ : Matrix ι κ R} {M₂ : Matrix κ μ R} {r₁ r₂ : R}
    (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) :
    (M₁ * M₂).HasConstRowSum (r₁ * r₂) := fun i ↦ by
  calc
    ∑ k : μ, (M₁ * M₂) i k = ∑ k : μ, ∑ j : κ, M₁ i j * M₂ j k :=
      Finset.sum_congr rfl fun k _ ↦ Matrix.mul_apply ..
    _ = ∑ j : κ, M₁ i j * ∑ k : μ, M₂ j k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ j : κ, M₁ i j) * r₂ := by
      simp_rw [h₂ _]
      exact (Finset.sum_mul ..).symm
    _ = r₁ * r₂ := by rw [h₁ i]

/-- Kronecker product of two constant-row-sum matrices has constant row sum `r₁ * r₂`. -/
theorem HasConstRowSum.kronecker {m n ι κ R : Type*} [Fintype n] [Fintype κ] [Semiring R]
    {A : Matrix m n R} {M : Matrix ι κ R} {r₁ r₂ : R}
    (hA : A.HasConstRowSum r₁) (hM : M.HasConstRowSum r₂) :
    (A ⊗ₖ M).HasConstRowSum (r₁ * r₂) := fun p ↦ by
  calc
    ∑ q : n × κ, (A ⊗ₖ M) p q = ∑ j₁ : n, ∑ j₂ : κ, A p.1 j₁ * M p.2 j₂ :=
      Fintype.sum_prod_type _
    _ = ∑ j₁ : n, A p.1 j₁ * ∑ j₂ : κ, M p.2 j₂ :=
      Finset.sum_congr rfl fun j₁ _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ j₁ : n, A p.1 j₁) * r₂ := by
      simp_rw [hM p.2]
      exact (Finset.sum_mul ..).symm
    _ = r₁ * r₂ := by rw [hA p.1]

/-- Left Kronecker product with an identity matrix preserves constant row sum `r`. -/
theorem HasConstRowSum.kronecker_one_left {m ι κ R : Type*} [Fintype m] [DecidableEq m]
    [Fintype κ] [Semiring R] {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) :
    ((1 : Matrix m m R) ⊗ₖ M).HasConstRowSum r := by
  simpa using (hasConstRowSum_one (ι := m) (R := R)).kronecker hM

/-- The rectangular `ι × κ` all-ones matrix over `R`, with every entry equal to `1`. -/
def allOnes (ι κ R : Type*) [One R] : Matrix ι κ R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.allOnes`. -/
theorem allOnes_def (ι κ R : Type*) [One R] :
    allOnes ι κ R = Matrix.of fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem allOnes_apply {ι κ R : Type*} [One R] (i : ι) (j : κ) :
    allOnes ι κ R i j = 1 :=
  rfl

/-- Over any `MulOneClass`, `allOnes ι κ R` is the outer product of constant-one vectors. -/
theorem allOnes_eq_vecMulVec {ι κ R : Type*} [MulOneClass R] :
    allOnes ι κ R = vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext i j
  simp [vecMulVec_apply]

@[simp]
theorem transpose_allOnes {ι κ R : Type*} [One R] :
    (allOnes ι κ R)ᵀ = allOnes κ ι R :=
  rfl

@[simp]
theorem conjTranspose_allOnes {ι κ R : Type*} [MulOneClass R] [StarMul R] :
    (allOnes ι κ R)ᴴ = allOnes κ ι R := by
  ext i j
  simp

/-- Mapping an all-ones matrix by any `1`-preserving homomorphism produces an all-ones matrix. -/
@[simp]
theorem map_allOnes {ι κ R S F : Type*} [One R] [One S] [FunLike F R S] [OneHomClass F R S]
    (f : F) :
    (allOnes ι κ R).map f = allOnes ι κ S := by
  ext i j
  simp

/-- Every square all-ones matrix is symmetric. -/
theorem isSymm_allOnes {ι R : Type*} [One R] :
    (allOnes ι ι R).IsSymm :=
  transpose_allOnes

/-- Every `ι × κ` all-ones matrix has constant row sum `Fintype.card κ`. -/
theorem hasConstRowSum_allOnes {ι κ R : Type*} [Fintype κ] [AddCommMonoidWithOne R] :
    (allOnes ι κ R).HasConstRowSum (Fintype.card κ : R) := fun _ ↦ by
  simp

end ConstRowSumAndAllOnes

/-! ### 2. Adjoint eigenvectors, column sums, and orthogonal splitting for normal matrices -/

/-- The zero-sum hyperplane `1⊥ = (𝕜 ∙ 1)ᗮ` in `EuclideanSpace 𝕜 ι`. -/
noncomputable def onesOrthogonal (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :
    Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
  (𝕜 ∙ WithLp.toLp 2 (fun _ : ι ↦ (1 : 𝕜)))ᗮ

/-- Definitional unfolding of `Matrix.onesOrthogonal`. -/
theorem onesOrthogonal_def (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :
    onesOrthogonal 𝕜 ι = (𝕜 ∙ WithLp.toLp 2 (fun _ : ι ↦ (1 : 𝕜)))ᗮ :=
  rfl

section NormalConstColSum

/-- Right multiplication of a constant-row-sum matrix `M : Matrix ι κ R` by an all-ones matrix
`allOnes κ μ R` equals `r • allOnes ι μ R`. -/
theorem HasConstRowSum.mul_allOnes {ι κ μ R : Type*} [Fintype κ] [Semiring R]
    {M : Matrix ι κ R} {r : R} (hM : M.HasConstRowSum r) :
    M * allOnes κ μ R = r • allOnes ι μ R := by
  ext i k
  simp [Matrix.mul_apply, hM i]

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- If `M : Matrix ι ι 𝕜` is star-normal, then `(M - c • 1)ᴴ` and `M - c • 1` have the same
Euclidean norm on every vector `v : EuclideanSpace 𝕜 ι`. -/
theorem IsStarNormal.norm_toEuclideanLin_sub_smul_conjTranspose [DecidableEq ι]
    {M : Matrix ι ι 𝕜} [IsStarNormal M] (v : EuclideanSpace 𝕜 ι) (c : 𝕜) :
    ‖toEuclideanLin (M - c • 1)ᴴ v‖ = ‖toEuclideanLin (M - c • 1) v‖ := by
  set N : Matrix ι ι 𝕜 := M - c • 1
  have hN_comm : N * Nᴴ = Nᴴ * N := by
    have hMM : Mᴴ * M = M * Mᴴ := star_comm_self' M
    simp only [N, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, hMM]
    rw [mul_comm c]
    abel
  have hsq : ‖toEuclideanLin Nᴴ v‖ ^ 2 = ‖toEuclideanLin N v‖ ^ 2 := by
    have hinner : ⟪toEuclideanLin Nᴴ v, toEuclideanLin Nᴴ v⟫_𝕜 =
        ⟪toEuclideanLin N v, toEuclideanLin N v⟫_𝕜 := by
      calc
        ⟪toEuclideanLin Nᴴ v, toEuclideanLin Nᴴ v⟫_𝕜
            = ⟪(toEuclideanLin N).adjoint v, (toEuclideanLin N).adjoint v⟫_𝕜 := by
              rw [toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪(toEuclideanLin N) ((toEuclideanLin N).adjoint v), v⟫_𝕜 :=
              LinearMap.adjoint_inner_right _ _ _
        _ = ⟪toEuclideanLin (N * Nᴴ) v, v⟫_𝕜 := by
              rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_eq_toLin_orthonormal,
                toLin_mul (EuclideanSpace.basisFun ι 𝕜).toBasis
                  (EuclideanSpace.basisFun ι 𝕜).toBasis
                  (EuclideanSpace.basisFun ι 𝕜).toBasis, LinearMap.comp_apply]
        _ = ⟪toEuclideanLin (Nᴴ * N) v, v⟫_𝕜 := by rw [hN_comm]
        _ = ⟪(toEuclideanLin N).adjoint (toEuclideanLin N v), v⟫_𝕜 := by
              rw [toEuclideanLin_eq_toLin_orthonormal,
                toLin_mul (EuclideanSpace.basisFun ι 𝕜).toBasis
                  (EuclideanSpace.basisFun ι 𝕜).toBasis
                  (EuclideanSpace.basisFun ι 𝕜).toBasis, LinearMap.comp_apply,
                ← toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪toEuclideanLin N v, toEuclideanLin N v⟫_𝕜 :=
              LinearMap.adjoint_inner_left _ _ _
    have hre := congrArg RCLike.re hinner
    simpa [inner_self_eq_norm_sq (𝕜 := 𝕜)] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a star-normal matrix `M : Matrix ι ι 𝕜`, a vector `v : ι → 𝕜` is an eigenvector of `M`
with eigenvalue `c` if and only if it is an eigenvector of `Mᴴ` with eigenvalue `star c`. -/
theorem IsStarNormal.mulVec_eq_smul_iff_conjTranspose_mulVec_eq_star_smul
    {M : Matrix ι ι 𝕜} [IsStarNormal M] {v : ι → 𝕜} {c : 𝕜} :
    M *ᵥ v = c • v ↔ Mᴴ *ᵥ v = star c • v := by
  classical
  have hnorm :=
    IsStarNormal.norm_toEuclideanLin_sub_smul_conjTranspose (M := M) (WithLp.toLp 2 v) c
  have hzero : toEuclideanLin (M - c • 1)ᴴ (WithLp.toLp 2 v) = 0 ↔
      toEuclideanLin (M - c • 1) (WithLp.toLp 2 v) = 0 := by
    rw [← norm_eq_zero, hnorm, norm_eq_zero]
  have hM : toEuclideanLin (M - c • 1) (WithLp.toLp 2 v) = 0 ↔ M *ᵥ v = c • v := by
    rw [← (WithLp.equiv 2 (ι → 𝕜)).injective.eq_iff]
    simp [toLpLin_apply, sub_eq_zero]
  have hM_adj : toEuclideanLin (M - c • 1)ᴴ (WithLp.toLp 2 v) = 0 ↔ Mᴴ *ᵥ v = star c • v := by
    rw [← (WithLp.equiv 2 (ι → 𝕜)).injective.eq_iff]
    simp [toLpLin_apply, conjTranspose_sub, conjTranspose_smul, sub_eq_zero]
  exact hM.symm.trans (hzero.symm.trans hM_adj)

/-- If `M : Matrix ι ι 𝕜` is star-normal and has constant row sum `r`, then the constant-one vector
is an eigenvector of `Mᴴ` with eigenvalue `star r`. -/
theorem IsStarNormal.conjTranspose_mulVec_one_of_hasConstRowSum {M : Matrix ι ι 𝕜}
    [IsStarNormal M] {r : 𝕜} (hM : M.HasConstRowSum r) :
    Mᴴ *ᵥ (fun _ ↦ 1) = star r • (fun _ ↦ 1) :=
  IsStarNormal.mulVec_eq_smul_iff_conjTranspose_mulVec_eq_star_smul.mp hM.mulVec_one

/-- If `M : Matrix ι ι 𝕜` is star-normal and has constant row sum `r`, then `Mᴴ` has constant row
sum `star r`. -/
theorem IsStarNormal.hasConstRowSum_conjTranspose {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜}
    (hM : M.HasConstRowSum r) :
    Mᴴ.HasConstRowSum (star r) :=
  hasConstRowSum_iff_mulVec_one.mpr (IsStarNormal.conjTranspose_mulVec_one_of_hasConstRowSum hM)

/-- Every star-normal matrix `M : Matrix ι ι 𝕜` with constant row sum `r` also has constant column
sum `r`. -/
theorem IsStarNormal.hasConstColSum_of_hasConstRowSum {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜}
    (hM : M.HasConstRowSum r) (j : ι) :
    ∑ i : ι, M i j = r := by
  have hj := IsStarNormal.hasConstRowSum_conjTranspose hM j
  simpa [map_sum] using congrArg star hj

/-- Left multiplication of a star-normal constant-row-sum matrix `M : Matrix ι ι 𝕜` by a
rectangular all-ones matrix `allOnes κ ι 𝕜` equals `r • allOnes κ ι 𝕜`. -/
theorem IsStarNormal.allOnes_mul_of_hasConstRowSum {κ : Type*} {M : Matrix ι ι 𝕜} [IsStarNormal M]
    {r : 𝕜} (hM : M.HasConstRowSum r) :
    allOnes κ ι 𝕜 * M = r • allOnes κ ι 𝕜 := by
  ext k j
  simp [Matrix.mul_apply, IsStarNormal.hasConstColSum_of_hasConstRowSum hM j]

/-- A vector `w : EuclideanSpace 𝕜 ι` lies in `Matrix.onesOrthogonal 𝕜 ι` if and only if its
coordinates sum to `0`. -/
@[simp, grind =]
theorem mem_onesOrthogonal_iff (w : EuclideanSpace 𝕜 ι) :
    w ∈ onesOrthogonal 𝕜 ι ↔ ∑ i : ι, w.ofLp i = 0 := by
  rw [onesOrthogonal_def, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp [RCLike.inner_apply]

/-- For any nonempty finite index type `ι`, the zero-sum hyperplane `Matrix.onesOrthogonal 𝕜 ι`
has dimension `Fintype.card ι - 1`. -/
theorem finrank_onesOrthogonal [Nonempty ι] :
    Module.finrank 𝕜 (onesOrthogonal 𝕜 ι) = Fintype.card ι - 1 := by
  let u : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : 𝕜))
  have hu : u ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) (Classical.arbitrary ι)
    exact one_ne_zero h1
  have hsum : Module.finrank 𝕜 (𝕜 ∙ u) + Module.finrank 𝕜 (onesOrthogonal 𝕜 ι) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) :=
    (𝕜 ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, finrank_euclideanSpace] at hsum
  omega

/-- If `M : Matrix ι ι 𝕜` is star-normal with constant row sum `r`, then `Matrix.onesOrthogonal 𝕜 ι`
is invariant under `toEuclideanLin M`. -/
theorem IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum [DecidableEq ι]
    {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜} (hM : M.HasConstRowSum r)
    {w : EuclideanSpace 𝕜 ι} (hw : w ∈ onesOrthogonal 𝕜 ι) :
    toEuclideanLin M w ∈ onesOrthogonal 𝕜 ι := by
  rw [mem_onesOrthogonal_iff] at hw ⊢
  calc
    ∑ i : ι, (toEuclideanLin M w).ofLp i = ∑ i : ι, ∑ j : ι, M i j * w.ofLp j := by
      simp [toLpLin_apply, mulVec, dotProduct]
    _ = ∑ j : ι, (∑ i : ι, M i j) * w.ofLp j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
    _ = r * ∑ j : ι, w.ofLp j := by
      simp_rw [IsStarNormal.hasConstColSum_of_hasConstRowSum hM _]
      exact (Finset.mul_sum ..).symm
    _ = 0 := by rw [hw, mul_zero]

/-- If `M : Matrix ι ι 𝕜` is star-normal with constant row sum `r`, then `Matrix.onesOrthogonal 𝕜 ι`
is invariant under `toEuclideanLin Mᴴ`. -/
theorem IsStarNormal.toEuclideanLin_conjTranspose_mem_onesOrthogonal_of_hasConstRowSum
    [DecidableEq ι] {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜} (hM : M.HasConstRowSum r)
    {w : EuclideanSpace 𝕜 ι} (hw : w ∈ onesOrthogonal 𝕜 ι) :
    toEuclideanLin Mᴴ w ∈ onesOrthogonal 𝕜 ι := by
  have hM_adj : Mᴴ.HasConstRowSum (star r) := IsStarNormal.hasConstRowSum_conjTranspose hM
  have : IsStarNormal Mᴴ := ⟨by
    change Mᴴᴴ * Mᴴ = Mᴴ * Mᴴᴴ
    rw [conjTranspose_conjTranspose]
    exact (star_comm_self' M).symm⟩
  exact IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum hM_adj hw

/-- Joint invariance of `Matrix.onesOrthogonal 𝕜 ι` under both `toEuclideanLin M` and
`toEuclideanLin Mᴴ` when `M` is star-normal with constant row sum `r`. -/
theorem IsStarNormal.mapsTo_onesOrthogonal_of_hasConstRowSum [DecidableEq ι]
    {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜} (hM : M.HasConstRowSum r)
    {w : EuclideanSpace 𝕜 ι} (hw : w ∈ onesOrthogonal 𝕜 ι) :
    toEuclideanLin M w ∈ onesOrthogonal 𝕜 ι ∧ toEuclideanLin Mᴴ w ∈ onesOrthogonal 𝕜 ι :=
  ⟨IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum hM hw,
    IsStarNormal.toEuclideanLin_conjTranspose_mem_onesOrthogonal_of_hasConstRowSum hM hw⟩

/-- When `M : Matrix ι ι 𝕜` is star-normal with constant row sum `r`, the restriction of
`toEuclideanLin M` to the invariant subspace `Matrix.onesOrthogonal 𝕜 ι` is a star-normal
endomorphism. -/
theorem IsStarNormal.isStarNormal_restrict_onesOrthogonal_of_hasConstRowSum [DecidableEq ι]
    {M : Matrix ι ι 𝕜} [IsStarNormal M] {r : 𝕜} (hM : M.HasConstRowSum r) :
    IsStarNormal ((toEuclideanLin M).restrict
      (fun _ hw ↦ IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum hM hw)) := by
  let f : onesOrthogonal 𝕜 ι →ₗ[𝕜] onesOrthogonal 𝕜 ι :=
    (toEuclideanLin M).restrict
      (fun _ hw ↦ IsStarNormal.toEuclideanLin_mem_onesOrthogonal_of_hasConstRowSum hM hw)
  let g : onesOrthogonal 𝕜 ι →ₗ[𝕜] onesOrthogonal 𝕜 ι :=
    (toEuclideanLin Mᴴ).restrict
      (fun _ hw ↦
        IsStarNormal.toEuclideanLin_conjTranspose_mem_onesOrthogonal_of_hasConstRowSum hM hw)
  have hg_adj : LinearMap.adjoint f = g := by
    symm
    refine (LinearMap.eq_adjoint_iff g f).mpr fun x y ↦ ?_
    change ⟪toEuclideanLin Mᴴ x.1, y.1⟫_𝕜 = ⟪x.1, toEuclideanLin M y.1⟫_𝕜
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hcomm : g ∘ₗ f = f ∘ₗ g := by
    ext x
    change (toEuclideanLin Mᴴ (toEuclideanLin M x.1)).ofLp _ =
      (toEuclideanLin M (toEuclideanLin Mᴴ x.1)).ofLp _
    have hMM : Mᴴ * M = M * Mᴴ := star_comm_self' M
    have hlin : (toEuclideanLin Mᴴ) ∘ₗ (toEuclideanLin M) =
        (toEuclideanLin M) ∘ₗ (toEuclideanLin Mᴴ) := by
      rw [toEuclideanLin_eq_toLin_orthonormal, ← toLin_mul, ← toLin_mul, hMM]
    exact congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun hlin x.1)) _
  exact ⟨by
    change LinearMap.adjoint f ∘ₗ f = f ∘ₗ LinearMap.adjoint f
    rw [hg_adj, hcomm]⟩

end NormalConstColSum

/-! ### 3. Adiga–Rakshith normal constant-row-sum block matrix spectrum -/

section AdigaRakshith

/-- Over any field, the constant row sum `r` of a matrix `M` on a nonempty finite index type is a
root of `M.charpoly`. -/
theorem HasConstRowSum.eval_charpoly_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field F] {M : Matrix ι ι F} {r : F} (hM : M.HasConstRowSum r) :
    M.charpoly.eval r = 0 := by
  rw [eval_charpoly]
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 (Classical.arbitrary ι))
  · rw [sub_mulVec, scalar_apply]
    ext i
    simp [mulVec, dotProduct, hM i]

/-- Over any field, `X - C r` divides `M.charpoly` whenever `M` has constant row sum `r` on a
nonempty finite index type. -/
theorem HasConstRowSum.X_sub_C_dvd_charpoly {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field F] {M : Matrix ι ι F} {r : F} (hM : M.HasConstRowSum r) :
    Polynomial.X - Polynomial.C r ∣ M.charpoly :=
  Polynomial.dvd_iff_isRoot.mpr hM.eval_charpoly_eq_zero

/-- Over any field, the characteristic polynomial of a matrix `M` on a nonempty finite index type
with constant row sum `r` factors as `(X - C r) * q`. -/
theorem HasConstRowSum.exists_charpoly_eq_X_sub_mul {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field F] {M : Matrix ι ι F} {r : F} (hM : M.HasConstRowSum r) :
    ∃ q : F[X], M.charpoly = (Polynomial.X - Polynomial.C r) * q :=
  hM.X_sub_C_dvd_charpoly

/-- Equivalence splitting off a chosen pivot element `i₀ : ι` as `Unit ⊕ {i : ι // i ≠ i₀}`. -/
private def unitSumSubtypeNeEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    Unit ⊕ {i : ι // i ≠ i₀} ≃ ι where
  toFun
    | Sum.inl () => i₀
    | Sum.inr x => x.1
  invFun i := if h : i = i₀ then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨i, hi⟩ => by simp [hi]
  right_inv i := by
    by_cases h : i = i₀ <;> simp [h]

/-- Existence of a rectangular unitary change-of-basis matrix `U : Matrix ι (Unit ⊕ κ) ℂ` whose
first column is the normalized constant-one vector and whose remaining columns sum to `0`. -/
private lemma exists_unitary_const_col.{u} (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (U : Matrix ι (Unit ⊕ κ) ℂ),
      Fintype.card (Unit ⊕ κ) = Fintype.card ι ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      (∀ i : ι, U i (Sum.inl ()) = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) ∧
      ∀ k : κ, ∑ i : ι, U i (Sum.inr k) = 0 := by
  let i₀ : ι := Classical.arbitrary ι
  let κ : Type u := {i : ι // i ≠ i₀}
  have hcard : Fintype.card (Unit ⊕ κ) = Fintype.card ι :=
    Fintype.card_congr (unitSumSubtypeNeEquiv i₀)
  set c : ℂ := ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹
  have hpos_real : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : (Real.sqrt (Fintype.card ι) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_real).ne'
  have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_ne)
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun _ : ι ↦ c
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    simp only [u, RCLike.inner_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c,
      map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos_real.le, Complex.ofReal_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  let s : Set (Unit ⊕ κ) := {Sum.inl ()}
  let v : Unit ⊕ κ → EuclideanSpace ℂ ι := fun _ ↦ u
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp only [↓reduceIte, Set.domRestrict_apply, v, hu_inner]
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card (Unit ⊕ κ) := by
    rw [finrank_euclideanSpace, hcard]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb0 : b (Sum.inl ()) = u := hb (Sum.inl ()) rfl
  let a := EuclideanSpace.basisFun ι ℂ
  let U : Matrix ι (Unit ⊕ κ) ℂ := a.toBasis.toMatrix b.toBasis
  have hU_apply : ∀ (i : ι) (x : Unit ⊕ κ), U i x = (b x).ofLp i := fun _ _ ↦ rfl
  refine ⟨κ, inferInstance, inferInstance, U, hcard,
    a.toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    a.toMatrix_orthonormalBasis_self_mul_conjTranspose b, ?_, ?_⟩
  · intro i
    rw [hU_apply, hb0]
  · intro k
    have horth : ⟪b (Sum.inl ()), b (Sum.inr k)⟫_ℂ = 0 :=
      b.orthonormal.2 (by simp)
    rw [hb0, PiLp.inner_apply] at horth
    simp only [u, RCLike.inner_apply, c, map_inv₀, Complex.conj_ofReal] at horth
    have hsum : (∑ i : ι, (b (Sum.inr k)).ofLp i) * c = 0 := by
      simpa [Finset.sum_mul] using horth
    simpa [hU_apply] using (mul_eq_zero.mp hsum).resolve_right hc_ne

/-- Block-diagonalization of a complex star-normal constant-row-sum matrix under `U`. -/
private lemma conj_normal_constRowSum_eq_fromBlocks {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℂ} [IsStarNormal M] {r : ℂ} (hM : M.HasConstRowSum r)
    {U : Matrix ι (Unit ⊕ κ) ℂ}
    (hU0 : ∀ i : ι, U i (Sum.inl ()) = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹)
    (hUk : ∀ k : κ, ∑ i : ι, U i (Sum.inr k) = 0) :
    ∃ B : Matrix κ κ ℂ,
      Uᴴ * M * U = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ r) 0 0 B := by
  let B : Matrix κ κ ℂ :=
    Matrix.of fun k₁ k₂ ↦ (Uᴴ * M * U) (Sum.inr k₁) (Sum.inr k₂)
  refine ⟨B, ?_⟩
  have hpos_real : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℂ := ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹
  have hc_star : ∀ i : ι, star (U i (Sum.inl ())) = c := fun i ↦ by
    rw [hU0 i]
    simp [c, Complex.conj_ofReal]
  have hc_sq : (Fintype.card ι : ℂ) * (c * c) = 1 := by
    simp only [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos_real.le,
      Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine Matrix.ext fun x y ↦ ?_
  cases x with
  | inl u₁ =>
    cases u₁
    cases y with
    | inl u₂ =>
      cases u₂
      rw [fromBlocks_apply₁₁, of_apply, Matrix.mul_apply]
      calc
        ∑ j : ι, (Uᴴ * M) (Sum.inl ()) j * U j (Sum.inl ())
            = ∑ j : ι, (∑ i : ι, c * M i j) * c := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply, hU0 j]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [conjTranspose_apply, hc_star i]
        _ = ∑ i : ι, ∑ j : ι, (c * c) * M i j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : ι, (c * c) * r := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum, hM i]
        _ = ((Fintype.card ι : ℂ) * (c * c)) * r := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ = r := by rw [hc_sq, one_mul]
    | inr k =>
      rw [fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply]
      calc
        ∑ j : ι, (Uᴴ * M) (Sum.inl ()) j * U j (Sum.inr k)
            = ∑ j : ι, (∑ i : ι, c * M i j) * U j (Sum.inr k) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [conjTranspose_apply, hc_star i]
        _ = ∑ j : ι, (c * r) * U j (Sum.inr k) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, IsStarNormal.hasConstColSum_of_hasConstRowSum hM j]
        _ = (c * r) * ∑ j : ι, U j (Sum.inr k) := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hUk k, mul_zero]
  | inr k₁ =>
    cases y with
    | inl u₂ =>
      cases u₂
      rw [fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply]
      have hUk_star : ∑ i : ι, star (U i (Sum.inr k₁)) = 0 := by
        simpa [map_sum] using congrArg star (hUk k₁)
      calc
        ∑ j : ι, (Uᴴ * M) (Sum.inr k₁) j * U j (Sum.inl ())
            = ∑ j : ι, ∑ i : ι, (star (U i (Sum.inr k₁)) * M i j) * c := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply, hU0 j, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [conjTranspose_apply]
        _ = ∑ i : ι, star (U i (Sum.inr k₁)) * ((∑ j : ι, M i j) * c) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : ι, star (U i (Sum.inr k₁))) * (r * c) := by
              simp_rw [hM _]
              exact (Finset.sum_mul ..).symm
        _ = 0 := by rw [hUk_star, zero_mul]
    | inr k₂ =>
      rfl

/-- Compression of `a • allOnes ι₁ ι₂ ℂ` under left/right unitary constant-first-column matrices. -/
private lemma conj_smul_allOnes_eq_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (a : ℂ) {U₁ : Matrix ι₁ (Unit ⊕ κ₁) ℂ}
    {U₂ : Matrix ι₂ (Unit ⊕ κ₂) ℂ}
    (hU₁0 : ∀ i : ι₁, U₁ i (Sum.inl ()) = ((Real.sqrt (Fintype.card ι₁) : ℝ) : ℂ)⁻¹)
    (hU₁k : ∀ k : κ₁, ∑ i : ι₁, U₁ i (Sum.inr k) = 0)
    (hU₂0 : ∀ j : ι₂, U₂ j (Sum.inl ()) = ((Real.sqrt (Fintype.card ι₂) : ℝ) : ℂ)⁻¹)
    (hU₂k : ∀ k : κ₂, ∑ j : ι₂, U₂ j (Sum.inr k) = 0) :
    U₁ᴴ * (a • allOnes ι₁ ι₂ ℂ) * U₂ =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦
          a * (Real.sqrt (Fintype.card ι₁) : ℂ) * (Real.sqrt (Fintype.card ι₂) : ℂ))
        0 0 0 := by
  have hfactor : ∀ (x : Unit ⊕ κ₁) (y : Unit ⊕ κ₂),
      (U₁ᴴ * (a • allOnes ι₁ ι₂ ℂ) * U₂) x y =
        a * (∑ i : ι₁, star (U₁ i x)) * (∑ j : ι₂, U₂ j y) := fun x y ↦ by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one, mul_comm]
  have hsum₁ : ∑ i : ι₁, star (U₁ i (Sum.inl ())) = (Real.sqrt (Fintype.card ι₁) : ℂ) := by
    have hpos₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
    have hne₁ : (Real.sqrt (Fintype.card ι₁) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos₁).ne'
    have hpt : ∀ i : ι₁, star (U₁ i (Sum.inl ())) = ((Real.sqrt (Fintype.card ι₁) : ℝ) : ℂ)⁻¹ :=
      fun i ↦ by rw [hU₁0 i, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_right_cancel₀ hne₁
    rw [mul_assoc, inv_mul_cancel₀ hne₁, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos₁.le, Complex.ofReal_natCast]
  have hsum₂ : ∑ j : ι₂, U₂ j (Sum.inl ()) = (Real.sqrt (Fintype.card ι₂) : ℂ) := by
    have hpos₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr Fintype.card_pos
    have hne₂ : (Real.sqrt (Fintype.card ι₂) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos₂).ne'
    simp only [hU₂0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_right_cancel₀ hne₂
    rw [mul_assoc, inv_mul_cancel₀ hne₂, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos₂.le, Complex.ofReal_natCast]
  ext x y
  rw [hfactor]
  cases x with
  | inl u₁ =>
    cases u₁
    cases y with
    | inl u₂ =>
      cases u₂
      rw [fromBlocks_apply₁₁, of_apply, hsum₁, hsum₂]
    | inr k₂ =>
      rw [fromBlocks_apply₁₂, hU₂k k₂, mul_zero]
      rfl
  | inr k₁ =>
    have hstar : ∑ i : ι₁, star (U₁ i (Sum.inr k₁)) = 0 := by
      simpa [map_sum] using congrArg star (hU₁k k₁)
    rw [hstar, mul_zero, zero_mul]
    cases y <;> rfl

/-- Characteristic polynomial of a rectangular unitary conjugate `Uᴴ * A * U` when `U * Uᴴ = 1`
and `Fintype.card m = Fintype.card n`. -/
private lemma charpoly_conj_of_mul_conjTranspose_eq_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (U : Matrix m n ℂ)
    (hcard : Fintype.card n = Fintype.card m) (hUU : U * Uᴴ = 1) :
    (Uᴴ * A * U).charpoly = A.charpoly := by
  rw [charpoly_mul_comm_of_le (Uᴴ * A) U hcard.ge, hcard, Nat.sub_self, pow_zero, one_mul,
    ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- Characteristic polynomial of a `2 × 2` block matrix indexed by `Unit ⊕ Unit`. -/
private lemma charpoly_fromBlocks_unit {R : Type*} [CommRing R] (r₁ α β r₂ : R) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ r₁) (Matrix.of fun _ _ : Unit ↦ α)
      (Matrix.of fun _ _ : Unit ↦ β) (Matrix.of fun _ _ : Unit ↦ r₂)).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
        Polynomial.C (α * β) := by
  let e : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl () else Sum.inr ()
      left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [← charpoly_reindex e, charpoly, charmatrix, det_fin_two]
  simp [e, sub_eq_add_neg]

/-- **Adiga–Rakshith theorem (complex normal form)**: for star-normal matrices
`M₁ : Matrix ι₁ ι₁ ℂ` and `M₂ : Matrix ι₂ ι₂ ℂ` on nonempty finite index types with constant row
sums `r₁, r₂` and `Mᵢ.charpoly = (X - C rᵢ) * qᵢ`, the characteristic polynomial of
`fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂` equals
`((X - C r₁) * (X - C r₂) - C (a * b * card ι₁ * card ι₂)) * q₁ * q₂`. -/
theorem IsStarNormal.charpoly_fromBlocks_smul_allOnes {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ} [IsStarNormal M₁] [IsStarNormal M₂]
    {r₁ r₂ : ℂ} (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) (a b : ℂ)
    {q₁ q₂ : ℂ[X]}
    (hq₁ : M₁.charpoly = (Polynomial.X - Polynomial.C r₁) * q₁)
    (hq₂ : M₂.charpoly = (Polynomial.X - Polynomial.C r₂) * q₂) :
    (Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂).charpoly =
      ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
        Polynomial.C (a * b * (Fintype.card ι₁ : ℂ) * (Fintype.card ι₂ : ℂ))) * q₁ * q₂ := by
  obtain ⟨κ₁, _, _, U₁, hcard₁, _, hUU₁, hU₁0, hU₁k⟩ := exists_unitary_const_col ι₁
  obtain ⟨κ₂, _, _, U₂, hcard₂, _, hUU₂, hU₂0, hU₂k⟩ := exists_unitary_const_col ι₂
  obtain ⟨B₁, hB₁_eq⟩ := conj_normal_constRowSum_eq_fromBlocks h₁ hU₁0 hU₁k
  obtain ⟨B₂, hB₂_eq⟩ := conj_normal_constRowSum_eq_fromBlocks h₂ hU₂0 hU₂k
  have hchar_unit : ∀ r : ℂ, (Matrix.of fun _ _ : Unit ↦ r).charpoly =
      Polynomial.X - Polynomial.C r := fun r ↦ by
    have hdiag : (Matrix.of fun _ _ : Unit ↦ r) = diagonal fun _ : Unit ↦ r := by
      ext ⟨⟩ ⟨⟩; rfl
    rw [hdiag, charpoly_diagonal]
    simp
  have hB₁_char : B₁.charpoly = q₁ := by
    have hM₁_char : M₁.charpoly = (Polynomial.X - Polynomial.C r₁) * B₁.charpoly := by
      rw [← charpoly_conj_of_mul_conjTranspose_eq_one M₁ U₁ hcard₁ hUU₁, hB₁_eq,
        charpoly_fromBlocks_zero₁₂, hchar_unit]
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r₁) (hM₁_char.symm.trans hq₁)
  have hB₂_char : B₂.charpoly = q₂ := by
    have hM₂_char : M₂.charpoly = (Polynomial.X - Polynomial.C r₂) * B₂.charpoly := by
      rw [← charpoly_conj_of_mul_conjTranspose_eq_one M₂ U₂ hcard₂ hUU₂, hB₂_eq,
        charpoly_fromBlocks_zero₁₂, hchar_unit]
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r₂) (hM₂_char.symm.trans hq₂)
  let U := Matrix.fromBlocks U₁ (0 : Matrix ι₁ (Unit ⊕ κ₂) ℂ) (0 : Matrix ι₂ (Unit ⊕ κ₁) ℂ) U₂
  have hcardU : Fintype.card ((Unit ⊕ κ₁) ⊕ (Unit ⊕ κ₂)) = Fintype.card (ι₁ ⊕ ι₂) := by
    simp [Fintype.card_sum, ← hcard₁, ← hcard₂]
  have hUU : U * Uᴴ = 1 := by
    simp [U, fromBlocks_conjTranspose, fromBlocks_multiply, hUU₁, hUU₂]
  let M := Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂
  have hconjM : Uᴴ * M * U =
      Matrix.fromBlocks (U₁ᴴ * M₁ * U₁) (U₁ᴴ * (a • allOnes ι₁ ι₂ ℂ) * U₂)
        (U₂ᴴ * (b • allOnes ι₂ ι₁ ℂ) * U₁) (U₂ᴴ * M₂ * U₂) := by
    simp [U, M, fromBlocks_conjTranspose, fromBlocks_multiply]
  set α₁₂ : ℂ := a * (Real.sqrt (Fintype.card ι₁) : ℂ) * (Real.sqrt (Fintype.card ι₂) : ℂ)
  set β₂₁ : ℂ := b * (Real.sqrt (Fintype.card ι₂) : ℂ) * (Real.sqrt (Fintype.card ι₁) : ℂ)
  have hJ₁₂ := conj_smul_allOnes_eq_fromBlocks a hU₁0 hU₁k hU₂0 hU₂k
  have hJ₂₁ := conj_smul_allOnes_eq_fromBlocks b hU₂0 hU₂k hU₁0 hU₁k
  let e := Equiv.sumSumSumComm Unit κ₁ Unit κ₂
  let C₂ := Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ r₁) (Matrix.of fun _ _ : Unit ↦ α₁₂)
    (Matrix.of fun _ _ : Unit ↦ β₂₁) (Matrix.of fun _ _ : Unit ↦ r₂)
  have hreind : reindex e e (Uᴴ * M * U) =
      Matrix.fromBlocks C₂ 0 0 (Matrix.fromBlocks B₁ 0 0 B₂) := by
    rw [hconjM, hB₁_eq, hB₂_eq, hJ₁₂, hJ₂₁]
    ext (x | x) (y | y) <;> cases x <;> cases y <;> rfl
  have hαβ : α₁₂ * β₂₁ = a * b * (Fintype.card ι₁ : ℂ) * (Fintype.card ι₂ : ℂ) := by
    have hpos₁ : (0 : ℝ) ≤ Fintype.card ι₁ := Nat.cast_nonneg _
    have hpos₂ : (0 : ℝ) ≤ Fintype.card ι₂ := Nat.cast_nonneg _
    calc
      α₁₂ * β₂₁ = a * b *
          ((Real.sqrt (Fintype.card ι₁) : ℂ) * (Real.sqrt (Fintype.card ι₁) : ℂ)) *
          ((Real.sqrt (Fintype.card ι₂) : ℂ) * (Real.sqrt (Fintype.card ι₂) : ℂ)) := by ring
      _ = a * b * (Fintype.card ι₁ : ℂ) * (Fintype.card ι₂ : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos₁,
          Real.mul_self_sqrt hpos₂, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [← charpoly_conj_of_mul_conjTranspose_eq_one M U hcardU hUU, ← charpoly_reindex e, hreind,
    charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_unit, hαβ,
    hB₁_char, hB₂_char]
  ring

/-- Non-vanishing of any monic-perturbed quadratic `(X - C r₁) * (X - C r₂) - C c` over a
nontrivial commutative ring. -/
private lemma quadratic_X_sub_C_sub_C_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (r₁ r₂ c : R) :
    (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) - Polynomial.C c ≠ 0 := by
  set Q : R[X] := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)
  have hQ_deg : Q.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
      (Polynomial.monic_X_sub_C r₁).natDegree_mul (Polynomial.monic_X_sub_C r₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    rfl
  have hmonic : (Q - Polynomial.C c).Monic := by
    apply hQ_monic.sub_of_left
    calc
      (Polynomial.C c).degree ≤ 0 := Polynomial.degree_C_le
      _ < 2 := by decide
      _ = Q.degree := hQ_deg.symm
  exact hmonic.ne_zero

/-- Root multiset decomposition of `M.charpoly = (X - C r) * q` via `Multiset.erase`. -/
private lemma roots_erase_of_charpoly_eq_X_sub_C_mul {F : Type*} [Field F] [DecidableEq F]
    {p q : F[X]} {r : F} (hp_ne : p ≠ 0) (hp : p = (Polynomial.X - Polynomial.C r) * q) :
    p.roots.erase r = q.roots := by
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hp ▸ hp_ne)
  rw [hp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq_ne),
    Polynomial.roots_X_sub_C, Multiset.singleton_add, Multiset.erase_cons_head]

/-- **Adiga–Rakshith eigenvalue multiset theorem (complex normal form)**: the root multiset of
`fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂` decomposes into the root multisets
of `M₁` and `M₂` with one copy of `r₁` and `r₂` removed, plus the two roots of
`(X - C r₁) * (X - C r₂) - C (a * b * card ι₁ * card ι₂)`. -/
theorem IsStarNormal.roots_charpoly_fromBlocks_smul_allOnes {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ} [IsStarNormal M₁] [IsStarNormal M₂]
    {r₁ r₂ : ℂ} (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) (a b : ℂ) :
    (Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℂ) (b • allOnes ι₂ ι₁ ℂ) M₂).charpoly.roots =
      M₁.charpoly.roots.erase r₁ + M₂.charpoly.roots.erase r₂ +
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
          Polynomial.C (a * b * (Fintype.card ι₁ : ℂ) * (Fintype.card ι₂ : ℂ))).roots := by
  obtain ⟨q₁, hq₁⟩ := h₁.exists_charpoly_eq_X_sub_mul
  obtain ⟨q₂, hq₂⟩ := h₂.exists_charpoly_eq_X_sub_mul
  have hM₁_ne : M₁.charpoly ≠ 0 := (Matrix.charpoly_monic M₁).ne_zero
  have hM₂_ne : M₂.charpoly ≠ 0 := (Matrix.charpoly_monic M₂).ne_zero
  have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁ ▸ hM₁_ne)
  have hq₂_ne : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hM₂_ne)
  set P : ℂ[X] := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
    Polynomial.C (a * b * (Fintype.card ι₁ : ℂ) * (Fintype.card ι₂ : ℂ))
  have hP_ne : P ≠ 0 := quadratic_X_sub_C_sub_C_ne_zero _ _ _
  rw [IsStarNormal.charpoly_fromBlocks_smul_allOnes h₁ h₂ a b hq₁ hq₂,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hP_ne hq₁_ne) hq₂_ne),
    Polynomial.roots_mul (mul_ne_zero hP_ne hq₁_ne),
    roots_erase_of_charpoly_eq_X_sub_C_mul hM₁_ne hq₁,
    roots_erase_of_charpoly_eq_X_sub_C_mul hM₂_ne hq₂]
  abel

/-- **Adiga–Rakshith theorem (real symmetric form)**: for real symmetric matrices
`M₁ : Matrix ι₁ ι₁ ℝ` and `M₂ : Matrix ι₂ ι₂ ℝ` on nonempty finite index types with constant row
sums `r₁, r₂` and `Mᵢ.charpoly = (X - C rᵢ) * qᵢ`, the characteristic polynomial of
`fromBlocks M₁ (a • allOnes ι₁ ι₂ ℝ) (b • allOnes ι₂ ι₁ ℝ) M₂` equals
`((X - C r₁) * (X - C r₂) - C (a * b * card ι₁ * card ι₂)) * q₁ * q₂`. -/
theorem IsSymm.charpoly_fromBlocks_smul_allOnes {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    {r₁ r₂ : ℝ} (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) (a b : ℝ)
    {q₁ q₂ : ℝ[X]}
    (hq₁ : M₁.charpoly = (Polynomial.X - Polynomial.C r₁) * q₁)
    (hq₂ : M₂.charpoly = (Polynomial.X - Polynomial.C r₂) * q₂) :
    (Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℝ) (b • allOnes ι₂ ι₁ ℝ) M₂).charpoly =
      ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
        Polynomial.C (a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) * q₁ * q₂ := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  have hH₁ : (M₁.map f).IsHermitian := by
    ext i j
    simpa [conjTranspose_apply, f, Complex.conj_ofReal] using congrFun (congrFun hM₁ i) j
  have hH₂ : (M₂.map f).IsHermitian := by
    ext i j
    simpa [conjTranspose_apply, f, Complex.conj_ofReal] using congrFun (congrFun hM₂ i) j
  have _ : IsStarNormal (M₁.map f) := hH₁.isSelfAdjoint.isStarNormal
  have _ : IsStarNormal (M₂.map f) := hH₂.isSelfAdjoint.isStarNormal
  have hq₁c : (M₁.map f).charpoly =
      (Polynomial.X - Polynomial.C (f r₁)) * q₁.map f := by
    rw [charpoly_map, hq₁]
    simp
  have hq₂c : (M₂.map f).charpoly =
      (Polynomial.X - Polynomial.C (f r₂)) * q₂.map f := by
    rw [charpoly_map, hq₂]
    simp
  have hmap_block :
      (Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℝ) (b • allOnes ι₂ ι₁ ℝ) M₂).map f =
        Matrix.fromBlocks (M₁.map f) (f a • allOnes ι₁ ι₂ ℂ)
          (f b • allOnes ι₂ ι₁ ℂ) (M₂.map f) := by
    ext (i | i) (j | j) <;> simp [f]
  apply Polynomial.map_injective f Complex.ofReal_injective
  rw [← charpoly_map, hmap_block,
    IsStarNormal.charpoly_fromBlocks_smul_allOnes (h₁.map f) (h₂.map f) (f a) (f b) hq₁c hq₂c]
  simp [f]

/-- **Adiga–Rakshith real root multiset formula under nonnegative discriminant**: for real
symmetric matrices `M₁, M₂` with constant row sums `r₁, r₂` and
`0 ≤ (r₁ - r₂) ^ 2 + 4 * a * b * card ι₁ * card ι₂`, the root multiset of
`fromBlocks M₁ (a • allOnes ι₁ ι₂ ℝ) (b • allOnes ι₂ ι₁ ℝ) M₂` consists of
`M₁.charpoly.roots.erase r₁ + M₂.charpoly.roots.erase r₂` together with the two explicit quadratic
roots `((r₁ + r₂) ± √((r₁ - r₂) ^ 2 + 4 * a * b * card ι₁ * card ι₂)) / 2`. -/
theorem IsSymm.roots_charpoly_fromBlocks_smul_allOnes_of_discrim_nonneg {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    {r₁ r₂ : ℝ} (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) (a b : ℝ)
    (hΔ : 0 ≤ (r₁ - r₂) ^ 2 + 4 * a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) :
    (Matrix.fromBlocks M₁ (a • allOnes ι₁ ι₂ ℝ) (b • allOnes ι₂ ι₁ ℝ) M₂).charpoly.roots =
      M₁.charpoly.roots.erase r₁ + M₂.charpoly.roots.erase r₂ +
        {(r₁ + r₂ + Real.sqrt
            ((r₁ - r₂) ^ 2 + 4 * a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) / 2,
          (r₁ + r₂ - Real.sqrt
            ((r₁ - r₂) ^ 2 + 4 * a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) / 2} := by
  obtain ⟨q₁, hq₁⟩ := h₁.exists_charpoly_eq_X_sub_mul
  obtain ⟨q₂, hq₂⟩ := h₂.exists_charpoly_eq_X_sub_mul
  have hM₁_ne : M₁.charpoly ≠ 0 := (Matrix.charpoly_monic M₁).ne_zero
  have hM₂_ne : M₂.charpoly ≠ 0 := (Matrix.charpoly_monic M₂).ne_zero
  have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁ ▸ hM₁_ne)
  have hq₂_ne : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hM₂_ne)
  set c : ℝ := a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)
  set Δ : ℝ := (r₁ - r₂) ^ 2 + 4 * a * b * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)
  set s : ℝ := Real.sqrt Δ
  set x₁ : ℝ := (r₁ + r₂ + s) / 2
  set x₂ : ℝ := (r₁ + r₂ - s) / 2
  have hprod : x₁ * x₂ = r₁ * r₂ - c := by
    have hs : s ^ 2 = Δ := Real.sq_sqrt hΔ
    calc
      x₁ * x₂ = ((r₁ + r₂) ^ 2 - s ^ 2) / 4 := by ring
      _ = r₁ * r₂ - c := by rw [hs]; simp only [Δ, c]; ring
  have hsum : x₁ + x₂ = r₁ + r₂ := by simp only [x₁, x₂]; ring
  have hquad :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) - Polynomial.C c =
        (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) := by
    calc
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) - Polynomial.C c
          = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
              Polynomial.C (r₁ * r₂ - c) := by
            simp only [map_add, map_sub, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C (x₁ + x₂) * Polynomial.X +
            Polynomial.C (x₁ * x₂) := by rw [hsum, hprod]
      _ = (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) := by
            simp only [map_add, map_mul]; ring
  have hP_ne : (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero x₁) (Polynomial.X_sub_C_ne_zero x₂)
  rw [hM₁.charpoly_fromBlocks_smul_allOnes hM₂ h₁ h₂ a b hq₁ hq₂, hquad,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hP_ne hq₁_ne) hq₂_ne),
    Polynomial.roots_mul (mul_ne_zero hP_ne hq₁_ne),
    Polynomial.roots_mul hP_ne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    roots_erase_of_charpoly_eq_X_sub_C_mul hM₁_ne hq₁,
    roots_erase_of_charpoly_eq_X_sub_C_mul hM₂_ne hq₂]
  change ({x₁} + {x₂}) + q₁.roots + q₂.roots = q₁.roots + q₂.roots + (x₁ ::ₘ {x₂})
  rw [Multiset.singleton_add]
  ac_rfl

/-- **Adiga–Rakshith real root multiset formula for unit all-ones off-diagonal blocks**: for real
symmetric matrices `M₁ : Matrix ι₁ ι₁ ℝ` and `M₂ : Matrix ι₂ ι₂ ℝ` on nonempty finite index types
with constant row sums `r₁, r₂`, the root multiset of
`fromBlocks M₁ (allOnes ι₁ ι₂ ℝ) (allOnes ι₂ ι₁ ℝ) M₂` equals
`M₁.charpoly.roots.erase r₁ + M₂.charpoly.roots.erase r₂` plus the two explicit roots
`((r₁ + r₂) ± √((r₁ - r₂) ^ 2 + 4 * card ι₁ * card ι₂)) / 2`. -/
theorem IsSymm.roots_charpoly_fromBlocks_allOnes {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    {r₁ r₂ : ℝ} (h₁ : M₁.HasConstRowSum r₁) (h₂ : M₂.HasConstRowSum r₂) :
    (Matrix.fromBlocks M₁ (allOnes ι₁ ι₂ ℝ) (allOnes ι₂ ι₁ ℝ) M₂).charpoly.roots =
      M₁.charpoly.roots.erase r₁ + M₂.charpoly.roots.erase r₂ +
        {(r₁ + r₂ + Real.sqrt
            ((r₁ - r₂) ^ 2 + 4 * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) / 2,
          (r₁ + r₂ - Real.sqrt
            ((r₁ - r₂) ^ 2 + 4 * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) / 2} := by
  have hΔ : 0 ≤ (r₁ - r₂) ^ 2 + 4 * 1 * 1 * (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
    positivity
  simpa using hM₁.roots_charpoly_fromBlocks_smul_allOnes_of_discrim_nonneg hM₂ h₁ h₂ 1 1 hΔ

end AdigaRakshith

/-! ### 4. Concrete block-join and non-normal separation witnesses -/

section Witnesses

/-- Part (a) witness: `1 × 1` block-join baseline on `Fin 1`, confirming that
`fromBlocks (of fun _ _ : Fin 1 ↦ r₁) (a • allOnes (Fin 1) (Fin 1) R)
(b • allOnes (Fin 1) (Fin 1) R) (of fun _ _ : Fin 1 ↦ r₂)` has characteristic polynomial
`(X - C r₁) * (X - C r₂) - C (a * b)`. -/
theorem charpoly_fromBlocks_fin_one {R : Type*} [CommRing R] (r₁ r₂ a b : R) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ r₁) (a • allOnes (Fin 1) (Fin 1) R)
      (b • allOnes (Fin 1) (Fin 1) R) (Matrix.of fun _ _ : Fin 1 ↦ r₂)).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
        Polynomial.C (a * b) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Unit ⊕ Unit :=
    Equiv.sumCongr (Equiv.equivPUnit (Fin 1)) (Equiv.equivPUnit (Fin 1))
  have hreind :
      reindex e e (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ r₁)
        (a • allOnes (Fin 1) (Fin 1) R) (b • allOnes (Fin 1) (Fin 1) R)
        (Matrix.of fun _ _ : Fin 1 ↦ r₂)) =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ r₁) (Matrix.of fun _ _ : Unit ↦ a)
          (Matrix.of fun _ _ : Unit ↦ b) (Matrix.of fun _ _ : Unit ↦ r₂) := by
    ext (x | x) (y | y) <;> cases x <;> cases y <;> simp [e]
  rw [← charpoly_reindex e, hreind, charpoly_fromBlocks_unit]

/-- First `2 × 2` real symmetric block `M₁ = [[0, 1], [1, 0]]` for the `4 × 4` block-join witness.
-/
def witnessBlockJoinSymmLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Second `2 × 2` real symmetric block `M₂ = [[2, -1], [-1, 2]]` for the `4 × 4` block-join
witness. -/
def witnessBlockJoinSymmRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Explicit `4 × 4` real symmetric block-join witness
`fromBlocks M₁ (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ) M₂`, where
`M₁ = [[0, 1], [1, 0]]` and `M₂ = [[2, -1], [-1, 2]]`. -/
def witnessBlockJoinSymm : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks witnessBlockJoinSymmLeft (allOnes (Fin 2) (Fin 2) ℝ)
    (allOnes (Fin 2) (Fin 2) ℝ) witnessBlockJoinSymmRight

/-- Part (b) witness: the `4 × 4` real symmetric block join `witnessBlockJoinSymm` has symmetric
blocks with constant row sum `1`, characteristic polynomial `(X + 1) ^ 2 * (X - 3) ^ 2`, and
trace norm `8`. -/
theorem witnessBlockJoinSymm_charpoly_and_traceNorm :
    witnessBlockJoinSymmLeft.IsSymm ∧
      witnessBlockJoinSymmRight.IsSymm ∧
      witnessBlockJoinSymmLeft.HasConstRowSum 1 ∧
      witnessBlockJoinSymmRight.HasConstRowSum 1 ∧
      witnessBlockJoinSymm.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X - 3) ^ 2 ∧
      witnessBlockJoinSymm.kyFanTraceNorm = 8 := by
  have hsymm₁ : witnessBlockJoinSymmLeft.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessBlockJoinSymmLeft]
  have hsymm₂ : witnessBlockJoinSymmRight.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessBlockJoinSymmRight]
  have hrow₁ : witnessBlockJoinSymmLeft.HasConstRowSum 1 := fun i ↦ by
    fin_cases i <;> simp [witnessBlockJoinSymmLeft, Fin.sum_univ_two]
  have hrow₂ : witnessBlockJoinSymmRight.HasConstRowSum 1 := fun i ↦ by
    fin_cases i <;> norm_num [witnessBlockJoinSymmRight, Fin.sum_univ_two]
  have hq₁ : witnessBlockJoinSymmLeft.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + 1) := by
    rw [charpoly, charmatrix, det_fin_two]
    simp [witnessBlockJoinSymmLeft]
    ring
  have hq₂ : witnessBlockJoinSymmRight.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - 3) := by
    rw [charpoly, charmatrix, det_fin_two]
    simp only [witnessBlockJoinSymmRight, of_apply, Matrix.sub_apply, scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, Polynomial.C_ofNat, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hchar : witnessBlockJoinSymm.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X - 3) ^ 2 := by
    have h := IsSymm.charpoly_fromBlocks_smul_allOnes hsymm₁ hsymm₂ hrow₁ hrow₂ 1 1 hq₁ hq₂
    rw [one_smul, Fintype.card_fin] at h
    rw [witnessBlockJoinSymm, h]
    norm_num
    simp only [map_ofNat]
    ring
  have hB_symm : witnessBlockJoinSymm.IsSymm := by
    ext (i | i) (j | j)
    · simpa [witnessBlockJoinSymm] using congrFun (congrFun hsymm₁ i) j
    · simp [witnessBlockJoinSymm]
    · simp [witnessBlockJoinSymm]
    · simpa [witnessBlockJoinSymm] using congrFun (congrFun hsymm₂ i) j
  have hB_herm : witnessBlockJoinSymm.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hB_symm
  have htraceNorm : witnessBlockJoinSymm.kyFanTraceNorm = 8 := by
    have hroots : witnessBlockJoinSymm.charpoly.roots = {(-1 : ℝ), -1, 3, 3} := by
      have hp1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) := by
        simp [sub_eq_add_neg]
      have hp3 : (Polynomial.X - 3 : ℝ[X]) = Polynomial.X - Polynomial.C 3 := by
        simp only [Polynomial.C_ofNat]
      have hne1 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne3 : (Polynomial.X - Polynomial.C (3 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [hchar, hp1, hp3, sq, sq,
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne1) (mul_ne_zero hne3 hne3)),
        Polynomial.roots_mul (mul_ne_zero hne1 hne1),
        Polynomial.roots_mul (mul_ne_zero hne3 hne3),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      change ({-1} + {-1}) + ({3} + {3}) = (-1 : ℝ) ::ₘ -1 ::ₘ 3 ::ₘ {3}
      simp only [Multiset.singleton_add, Multiset.cons_add]
    have hmap : Multiset.map hB_herm.eigenvalues Finset.univ.val = {(-1 : ℝ), -1, 3, 3} := by
      have hre := hB_herm.roots_charpoly_eq_eigenvalues
      simpa [hroots] using hre.symm
    rw [hB_herm.kyFanTraceNorm_eq_sum_abs_eigenvalues]
    change (Finset.univ.val.map (fun i ↦ |hB_herm.eigenvalues i|)).sum = 8
    have hcomp : Finset.univ.val.map (fun i ↦ |hB_herm.eigenvalues i|) =
        (Finset.univ.val.map hB_herm.eigenvalues).map abs := by
      rw [Multiset.map_map]
      rfl
    rw [hcomp, hmap]
    norm_num
  exact ⟨hsymm₁, hsymm₂, hrow₁, hrow₂, hchar, htraceNorm⟩

/-- Explicit real non-normal `2 × 2` matrix `[[2, -1], [0, 1]]` with constant row sum `1`. -/
def witnessNonNormalConstRowSum : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then 0 else 1)

/-- Part (c) witness: `witnessNonNormalConstRowSum = [[2, -1], [0, 1]]` has constant row sum `1`,
is not star-normal, has distinct column sums `2` and `0`, and fails to preserve the zero-sum
hyperplane `1⊥` since it maps `![1, -1]` to a vector with coordinate sum `2`. -/
theorem witnessNonNormalConstRowSum_spec :
    witnessNonNormalConstRowSum.HasConstRowSum 1 ∧
      ¬ IsStarNormal witnessNonNormalConstRowSum ∧
      (∑ i : Fin 2, witnessNonNormalConstRowSum i 0 = 2) ∧
      (∑ i : Fin 2, witnessNonNormalConstRowSum i 1 = 0) ∧
      (∑ i : Fin 2, (witnessNonNormalConstRowSum *ᵥ ![1, -1]) i = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [witnessNonNormalConstRowSum, Fin.sum_univ_two]
  · intro hnorm
    have hcomm := star_comm_self' witnessNonNormalConstRowSum
    have h00 := congrFun (congrFun hcomm 0) 0
    norm_num [witnessNonNormalConstRowSum, star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  · norm_num [witnessNonNormalConstRowSum, Fin.sum_univ_two]
  · norm_num [witnessNonNormalConstRowSum, Fin.sum_univ_two]
  · norm_num [witnessNonNormalConstRowSum, Fin.sum_univ_two, mulVec, dotProduct]

/-- Concrete `Fin 2` witness: the `4 × 4` bipartite all-ones block matrix
`fromBlocks 0 (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ) 0` (the adjacency matrix of
$K_{2,2}$) has characteristic polynomial `(X ^ 2 - 4) * X ^ 2`. -/
theorem charpoly_fromBlocks_zero_allOnes_fin_two :
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ)
      (allOnes (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly =
      (Polynomial.X ^ 2 - 4) * Polynomial.X ^ 2 := by
  have hq : (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C 0) * Polynomial.X := by
    simp [charpoly_zero, sq]
  have h := IsSymm.charpoly_fromBlocks_smul_allOnes isSymm_zero isSymm_zero
    hasConstRowSum_zero hasConstRowSum_zero 1 1 hq hq
  rw [one_smul, Fintype.card_fin] at h
  rw [h]
  norm_num
  simp only [map_ofNat]
  ring

/-- Concrete `Fin 2` root-multiset witness: the eigenvalue multiset of
`fromBlocks 0 (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ) 0` is `{0, 0, 2, -2}`. -/
theorem roots_charpoly_fromBlocks_zero_allOnes_fin_two :
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ)
      (allOnes (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly.roots =
      {0, 0, 2, -2} := by
  have h := IsSymm.roots_charpoly_fromBlocks_allOnes
    (ι₁ := Fin 2) (ι₂ := Fin 2) isSymm_zero isSymm_zero hasConstRowSum_zero hasConstRowSum_zero
  have hroots0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots.erase 0 = {0} := by
    rw [charpoly_zero, Fintype.card_fin, sq,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero),
      Polynomial.roots_X, Multiset.singleton_add, Multiset.erase_cons_head]
  have hsqrt : Real.sqrt (((0 : ℝ) - 0) ^ 2 + 4 * (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (Fin 2) : ℝ)) = 4 := by
    rw [Fintype.card_fin, show ((0 : ℝ) - 0) ^ 2 + 4 * (2 : ℕ) * (2 : ℕ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [h, hroots0, hsqrt]
  norm_num
  change (2 : ℝ) ::ₘ 0 ::ₘ 0 ::ₘ {-2} = 0 ::ₘ 0 ::ₘ 2 ::ₘ {-2}
  rw [Multiset.cons_swap, Multiset.cons_inj_right]
  exact Multiset.cons_swap ..

/-- Concrete `Fin 2` witness with distinct nonzero row sums (`r₁ = 1`, `r₂ = 2`):
`fromBlocks 1 (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ)`
has characteristic polynomial `((X - 1) * (X - 2) - 4) * (X - 1) * X`. -/
theorem charpoly_fromBlocks_one_allOnes_fin_two :
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ)
      (allOnes (Fin 2) (Fin 2) ℝ) (allOnes (Fin 2) (Fin 2) ℝ)).charpoly =
      ((Polynomial.X - 1) * (Polynomial.X - 2) - 4) * (Polynomial.X - 1) * Polynomial.X := by
  have hq₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - 1) := by
    simp [charpoly_one, sq]
  have hq₂ : (allOnes (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * Polynomial.X := by
    rw [allOnes_eq_vecMulVec, charpoly_vecMulVec]
    simp only [Fintype.card_fin, dotProduct, Finset.sum_const, Finset.card_univ, mul_one,
      nsmul_eq_mul, Polynomial.smul_eq_C_mul, Nat.cast_ofNat]
    norm_num
    ring
  have hh₂ : (allOnes (Fin 2) (Fin 2) ℝ).HasConstRowSum 2 := by
    have h2 := hasConstRowSum_allOnes (ι := Fin 2) (κ := Fin 2) (R := ℝ)
    rwa [Fintype.card_fin, Nat.cast_ofNat] at h2
  have h := IsSymm.charpoly_fromBlocks_smul_allOnes isSymm_one isSymm_allOnes
    hasConstRowSum_one hh₂ 1 1 hq₁ hq₂
  rw [one_smul, Fintype.card_fin] at h
  rw [h]
  norm_num
  simp only [map_ofNat, true_or]

/-- Sharpness witness for `Matrix.IsStarNormal.hasConstColSum_of_hasConstRowSum`: on `Fin 2`, a
non-normal matrix can have constant row sum `1` while its column sums are not equal to `1`. -/
theorem exists_hasConstRowSum_not_constColSum_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.HasConstRowSum 1 ∧ ∑ i : Fin 2, M i 0 ≠ 1 := by
  refine ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, ?_, ?_⟩
  · rw [hasConstRowSum_iff]
    intro i
    simp
  · rw [Fin.sum_univ_two]
    norm_num

end Witnesses

end Matrix
